#!/usr/bin/env python3
"""Make the Atmosphere IPS patch "MarioBG-AllApps" for qlaunch (0100000000001000).

Effect (variant F): the 12th home cell shows game 12 when the list has exactly
12 titles. With 13 or more titles the 12th cell stays empty, so the theme can
put the All-apps button there.

Usage:
    python gen_allapps_ips.py <qlaunch main NSO> [<main> ...] [-o OUTDIR]

Input : exefs `main` of qlaunch, compressed or not. You must dump it yourself.
Output: OUTDIR/atmosphere/exefs_patches/MarioBG-AllApps/<BUILDID>.ips
        (OUTDIR defaults to the folder of this script).

Three patches per build:
1. Fill code (home refresh): slot 11 gets title 11 only when the count is 12.
   The script runs the original and the patched fill code for 0..13 titles in a
   small AArch64 interpreter.
2. Recycle code (launch of a title that has no slot): reuse slot 10, not slot 11.
   This keeps the 12th cell empty after such a launch when the list is full (13).
   This patch is checked by pattern only, it is NOT simulated. Known limit, in
   theory only (it needs a launch of a title that is not on the home list while
   the list holds 11 titles): the icon of title 10 is missing until the next
   refresh.

3. Hide code: with 13 or more titles the script hides slot 11 the way the firmware
   hides the All-apps button (same two calls, or the pane visible bit). The code
   runs after every home refresh and after the launch-path recycle. It sits in
   the launch function, in the room that a 12-step unrolled block leaves when it
   becomes a loop. With 12 or fewer titles the stock code shows the slot again.
   The interpreter runs this code too and checks the visible state of each slot.
   Not known: which flag the cursor navigation reads. The patch relies on the
   rule that a hidden button is not selectable, as for the stock hidden button.

The script finds every patch site by instruction pattern, checks the code
around it, and stops with an error on any mismatch.
Needs: Python 3, capstone (pip install capstone).
"""
import struct
import sys
from array import array
from pathlib import Path

from capstone import CS_ARCH_ARM64, CS_MODE_ARM, Cs
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG

NAME = "MarioBG-AllApps"
MD = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
MD.detail = True


class Mismatch(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Mismatch(msg)


# ---------------------------------------------------------------- NSO loading
def lz4_block(src, size):
    out, i, n = bytearray(), 0, len(src)
    while i < n:
        tok = src[i]; i += 1
        lit = tok >> 4
        if lit == 15:
            while True:
                b = src[i]; i += 1; lit += b
                if b != 255:
                    break
        out += src[i:i + lit]; i += lit
        if i >= n:
            break
        off = src[i] | src[i + 1] << 8; i += 2
        mlen = tok & 15
        if mlen == 15:
            while True:
                b = src[i]; i += 1; mlen += b
                if b != 255:
                    break
        mlen += 4
        start = len(out) - off
        need(off and start >= 0, "bad LZ4 data")
        while mlen > 0:                      # overlap-safe copy
            chunk = out[start:start + min(mlen, off)]
            out += chunk; mlen -= len(chunk); start += len(chunk)
    need(len(out) == size, "LZ4 size mismatch")
    return bytes(out)


def load_text(path):
    d = Path(path).read_bytes()
    need(d[:4] == b"NSO0", "not an NSO file")
    flags, = struct.unpack_from("<I", d, 0xC)
    foff, moff, size = struct.unpack_from("<III", d, 0x10)
    csize, = struct.unpack_from("<I", d, 0x60)
    need(moff == 0, "text does not start at 0")
    text = lz4_block(d[foff:foff + csize], size) if flags & 1 else d[foff:foff + size]
    return d[0x40:0x54].hex().upper(), text


# ---------------------------------------------------------------- helpers
def sx(v, bits):
    return v - (1 << bits) if v >> (bits - 1) else v


def bcond_target(w, pc):
    return pc + sx((w >> 5) & 0x7FFFF, 19) * 4


def b_target(w, pc):
    return pc + sx(w & 0x3FFFFFF, 26) * 4


def enc_bcond(cond, pc, target):
    d = (target - pc) // 4
    need(-(1 << 18) <= d < (1 << 18), "branch too far")
    return 0x54000000 | (d & 0x7FFFF) << 5 | cond


def enc_b(pc, target):
    return 0x14000000 | ((target - pc) // 4 & 0x3FFFFFF)


def is_bcond(w, cond):
    return w & 0xFF00001F == 0x54000000 | cond


EQ, NE, HS, LO, LS = 0, 1, 2, 3, 9


def dis(word, pc):
    i = next(MD.disasm(struct.pack("<I", word), pc))
    return f"{i.mnemonic} {i.op_str}"


# ---------------------------------------------------------------- interpreter
THIS, MGR, LIST, ENT, SLOTS, SLOT, SP = (0x10000000, 0x20000000, 0x30000000, 0x31000000,
                                         0x40000000, 0x41000000, 0x50000000)
HOLD, PANE, CTRL = 0x60000000, 0x61000000, 0x62000000
TITLE, STALE = 0x7100, 0x5741


def run(text, start, stops, mem, extern=None, follow=(), regs=()):
    """Run code from `start` until pc is in `stops`. Return the list of calls.
    `extern(target, x0, x1, w2)` gives the return value of a call; calls to an
    address in `follow` are stepped into."""
    reg = {f"x{i}": 0 for i in range(31)}
    reg.update(x19=THIS, sp=SP)
    reg.update(regs)
    fl = dict(n=0, z=0, c=0, v=0)
    calls = []

    def width(name):
        return 32 if name[0] == "w" else 64

    alias = {"fp": "x29", "lr": "x30"}

    def rd(name):
        name = alias.get(name, name)
        if name in ("xzr", "wzr"):
            return 0
        if name[0] == "w":
            return reg["x" + name[1:]] & 0xFFFFFFFF
        return reg[name]

    def wr(name, v):
        name = alias.get(name, name)
        if name in ("xzr", "wzr"):
            return
        if name[0] == "w":
            reg["x" + name[1:]] = v & 0xFFFFFFFF
        else:
            reg[name] = v & (1 << 64) - 1

    def flags_sub(a, b, bits):
        m = (1 << bits) - 1
        a &= m; b &= m; r = (a - b) & m
        fl.update(n=r >> (bits - 1), z=int(r == 0), c=int(a >= b),
                  v=int(((a ^ b) & (a ^ r)) >> (bits - 1)))

    def cond(cc):  # capstone numbering: EQ=1 ... LE=14
        n, z, c, v = fl["n"], fl["z"], fl["c"], fl["v"]
        return [None, z, not z, c, not c, n, not n, v, not v, c and not z, not c or z,
                n == v, n != v, not z and n == v, z or n != v][cc]

    pc = start
    for _ in range(20000):
        if pc in stops:
            return calls
        ins = next(MD.disasm(text[pc:pc + 4], pc))
        m, ops = ins.mnemonic, ins.operands
        nm = [ins.reg_name(o.reg) if o.type == ARM64_OP_REG else None for o in ops]

        def val(k):
            o = ops[k]
            if o.type == ARM64_OP_IMM:
                return o.imm << o.shift.value
            need(o.type == ARM64_OP_REG, f"operand kind at {pc:#x}")
            return rd(nm[k]) << o.shift.value

        def addr(k):
            o = ops[k]
            need(o.type == ARM64_OP_MEM and not ins.writeback, f"address mode at {pc:#x}")
            a = rd(ins.reg_name(o.mem.base)) + o.mem.disp
            if o.mem.index:
                a += rd(ins.reg_name(o.mem.index)) << o.shift.value
            return a

        nxt = pc + 4
        if m in ("ldr", "ldrsw", "ldrb", "ldrh"):
            bits = {"ldrb": 8, "ldrh": 16, "ldrsw": 32}.get(m, width(nm[0]))
            v = mem.get(addr(1), 0) & (1 << bits) - 1
            wr(nm[0], sx(v, 32) if m == "ldrsw" and v else v)
        elif m in ("str", "strb", "strh"):
            bits = {"strb": 8, "strh": 16}.get(m, width(nm[0]))
            mem[addr(1)] = rd(nm[0]) & (1 << bits) - 1
        elif m in ("stp", "ldp"):
            base = ins.reg_name(ops[2].mem.base)
            need(not ops[2].mem.index, f"address mode at {pc:#x}")
            post = len(ops) == 4
            a = rd(base) + (0 if post else ops[2].mem.disp)
            for k in (0, 1):
                if m == "stp":
                    mem[a + 8 * k] = rd(nm[k])
                else:
                    wr(nm[k], mem.get(a + 8 * k, 0))
            if ins.writeback:
                wr(base, a + ops[3].imm if post else a)
        elif m == "ret":
            nxt = reg["x30"]
        elif m in ("mov", "movz"):
            wr(nm[0], val(1))
        elif m in ("add", "sub", "orr", "and", "lsl"):
            a, b = rd(nm[1]), val(2)
            wr(nm[0], {"add": a + b, "sub": a - b, "orr": a | b, "and": a & b, "lsl": a << b}[m])
        elif m in ("cmp", "subs"):
            k = 0 if m == "cmp" else 1
            a, b = rd(nm[k]), val(k + 1)
            flags_sub(a, b, width(nm[k]))
            if m == "subs":
                wr(nm[0], a - b)
        elif m == "ccmp":
            if cond(ins.cc):
                flags_sub(rd(nm[0]), val(1), width(nm[0]))
            else:
                f = ops[2].imm
                fl.update(n=f >> 3 & 1, z=f >> 2 & 1, c=f >> 1 & 1, v=f & 1)
        elif m == "cset":
            wr(nm[0], int(bool(cond(ins.cc))))
        elif m == "b":
            nxt = ops[0].imm
        elif m.startswith("b."):
            if cond(ins.cc):
                nxt = ops[0].imm
        elif m in ("cbz", "cbnz"):
            if (rd(nm[0]) == 0) == (m == "cbz"):
                nxt = ops[1].imm
        elif m in ("tbz", "tbnz"):
            if (rd(nm[0]) >> ops[1].imm & 1 == 0) == (m == "tbz"):
                nxt = ops[2].imm
        elif m == "bl" and ops[0].imm in follow:
            reg["x30"] = pc + 4
            nxt = ops[0].imm
        elif m in ("bl", "blr"):
            call = (ops[0].imm if m == "bl" else None, reg["x0"], reg["x1"],
                    reg["x2"] & 0xFFFFFFFF)
            calls.append(call)
            for i in range(18):
                reg[f"x{i}"] = 0
            reg["x0"] = extern(*call) if extern else 0
        elif m != "nop":
            raise Mismatch(f"interpreter: unsupported '{m} {ins.op_str}' at {pc:#x}")
        pc = nxt
    raise Mismatch("interpreter: step limit reached")


def simulate(text, s, n, ctrl, launch=False):
    """Run the fill code and then the button-rule site with n titles.
    Return (what each slot holds, which slots are visible).
    ctrl=False: slots have no visibility controller (pane bit path).
    ctrl=True : slots have one (call path)."""
    mem = {THIS + s["cnt"]: n, THIS + s["cnt"] + 8: LIST, THIS + 0x48: MGR,
           MGR + s["slots"]: SLOTS, MGR + s["slots"] - 8: 12}
    for i in range(13):
        mem[LIST + 8 * i] = ENT + 0x100 * i
        mem[ENT + 0x100 * i] = TITLE + i
    for j in range(12):
        slot = SLOT + 0x10000 * j
        mem[SLOTS + 8 * j] = slot
        mem[slot + s["pane"]] = HOLD + 0x100 * j
        mem[HOLD + 0x100 * j + 0x18] = PANE + 0x100 * j
        if ctrl:
            mem[slot + s["ctrl"]] = CTRL + 0x100 * j
        if s["shape"] == "loop":
            mem[slot + s["title"]] = STALE
    shown = [False] * 12                           # set by the set-visible call

    def extern(target, x0, x1, w2):
        if target == s["setvis"]:
            j, r = divmod(x0 - SLOT, 0x10000)
            need(0 <= j < 12 and r == s["btn"], "set-visible call on an unknown object")
            shown[j] = bool(x1 & 1)
        elif s["shape"] == "unrolled" and target == s["setter"]:
            j = (x0 - SLOT) // 0x10000            # the stock setter shows the slot
            if 0 <= j < 12:
                shown[j] = True
                mem[PANE + 0x100 * j + 0x58] = mem.get(PANE + 0x100 * j + 0x58, 0) | 1
        return int(target in (s["showq"], s["hideq"]))

    calls = run(text, s["start"], {s["end"]}, mem, extern)
    run(text, s["thr"], {s["thr"] + 4}, mem, extern, {s["hide_r"]})
    if launch:      # launch path: an object with an icon sits in cell 12; run the index block
        shown[11] = True
        mem[PANE + 0x100 * 11 + 0x58] = 1
        mem[SP] = THIS
        b, e = s["blk"]
        run(text, b, {e}, mem, extern, {s["hide_r"] + 4}, {f"x{s['mgr']}": MGR})
        need(all(mem.get(SLOT + 0x10000 * j + s["idx"]) == j for j in range(12)),
             "launch path: slot index numbers are wrong")
    res =["untouched"] * 12
    if s["shape"] == "loop":                       # result = title field of the slot
        for j in range(12):
            v = mem[SLOT + 0x10000 * j + s["title"]]
            res[j] = "empty" if v == 0 else v - TITLE if TITLE <= v < TITLE + 13 else "untouched"
    else:                                          # result = last setter call per slot
        for target, x0, x1, w2 in calls:
            if target != s["setter"]:
                continue
            j, r = divmod(x0 - SLOT, 0x10000)
            need(0 <= j < 12 and r == 0, "setter call on an unknown slot")
            if w2 == 0:
                e, r = divmod(x1 - ENT, 0x100)
                need(0 <= e < 13 and r == 0, "setter call with an unknown entry")
                res[j] = e
            else:
                need(SP <= x1 < SP + 0x1000, "clear call without the stack argument")
                res[j] = "empty"
    vis = shown if ctrl else [bool(mem.get(PANE + 0x100 * j + 0x58, 0) & 1) for j in range(12)]
    return res, vis


def expected(n, patched):
    shown = min(n, 12)
    if patched and n >= 13:
        shown = 11
    return ([i if i < shown else "empty" for i in range(12)],
            [not (patched and n >= 13 and j == 11) for j in range(12)])


# ---------------------------------------------------------------- site finders
def find_threshold(w, frm, cnt):
    """`ldr w8,[x19,#cnt]; cmp w8,#0xd` after the fill code = the All-apps button rule."""
    load = 0xB9400268 | (cnt // 4) << 10
    hits = [i for i in range(frm, frm + 0x100) if w[i] == load and w[i + 1] == 0x7100351F]
    need(hits, "button threshold 'cmp w8,#0xd' not found after the fill code")
    return 4 * hits[0]


def find_fill_unrolled(w):
    hits = [i + 1 for i in range(len(w) - 4)
            if w[i] >> 26 == 0x25 and w[i + 1] & 0xFFFFFC1F == 0x71002C1F
            and is_bcond(w[i + 2], NE) and w[i + 3] == 0x52800174]
    if not hits:
        return None
    need(len(hits) == 1, f"unrolled fill site is not unique: {[hex(4 * h) for h in hits]}")
    i = hits[0]
    c_reg = w[i] >> 5 & 31
    setter = b_target(w[i - 1], 4 * (i - 1))
    # clear loop: starts right after `mov w20,#0xb`, ends with add/cmp #0xc/b.ne
    loop = i + 3
    end = next((k for k in range(loop, loop + 16)
                if w[k] == 0x91000694 and w[k + 1] == 0xF100329F and is_bcond(w[k + 2], NE)), None)
    need(end is not None and bcond_target(w[end + 2], 4 * (end + 2)) == 4 * loop,
         "clear loop 'cmp x20,#0xc' not found")
    after = end + 3
    need(w[loop] & 0xFFC0001F == 0xF9400008, "clear loop does not load the slot array")
    m_reg, slots = w[loop] >> 5 & 31, (w[loop] >> 10 & 0xFFF) * 8
    # fill-slot-11 block
    t = bcond_target(w[i + 1], 4 * (i + 1)) // 4
    need(w[t] == w[loop] and w[t + 1] == 0x2A1F03E2 and w[t + 2] == 0xF9402E81
         and w[t + 3] == 0xF9402D00 and w[t + 4] >> 26 == 0x25
         and b_target(w[t + 4], 4 * (t + 4)) == setter
         and w[t + 5] >> 26 == 5 and b_target(w[t + 5], 4 * (t + 5)) == 4 * after,
         "fill-slot-11 block does not match (offset 0x58, setter, branch past the clear loop)")
    # count register: `ldr xM,[x19,#0x48]; ldr wC,[x19,#cnt]`
    st = next((k for k in range(i, i - 0x400, -1)
               if w[k] & 0xFFC003FF == 0xB9400260 | c_reg), None)
    need(st is not None and w[st - 1] == 0xF9402660 | m_reg, "count load not found")
    cnt = (w[st] >> 10 & 0xFFF) * 4
    thr = find_threshold(w, after, cnt)
    patch = {4 * i: w[i] & ~(0xFFF << 10) | 0xC << 10,                # cmp wC,#0xc
             4 * (i + 1): enc_bcond(EQ, 4 * (i + 1), 4 * t)}          # b.eq fill11
    return dict(shape="unrolled", thr=thr, cnt=cnt, slots=slots, setter=setter,
                start=4 * (st - 1), end=4 * after, patch=patch)


def find_fill_loop(w):
    hits = []
    for i in range(len(w) - 7):
        a = w[i]
        if a & 0xFFFFFC1F != 0xF1002C1F:
            continue
        x = a >> 5 & 31
        if (is_bcond(w[i + 1], EQ) and w[i + 2] == 0x91000408 | x << 5
                and w[i + 3] & 0xFFFFFC00 == 0xF1002000 and (w[i + 3] >> 5 & 31) == (w[i + 3] & 31)
                and is_bcond(w[i + 4], NE) and w[i + 5] == 0xF100281F | x << 5
                and is_bcond(w[i + 6], LS)):
            hits.append(i)
    if not hits:
        return None
    need(len(hits) == 1, f"loop fill site is not unique: {[hex(4 * h) for h in hits]}")
    i = hits[0]
    x, r = w[i] >> 5 & 31, w[i + 3] & 31
    done = bcond_target(w[i + 1], 4 * (i + 1))
    head = bcond_target(w[i + 4], 4 * (i + 4))
    clear = bcond_target(w[i + 6], 4 * (i + 6)) // 4
    need(w[head // 4] == 0xAA0803E0 | x, "loop head is not 'mov xI,x8'")
    need(w[clear + 1] & 0xFFFFFFE0 == 0x2A0803E0 and w[clear + 2] >> 26 == 5,
         "clear path entry does not match")
    j = w[clear + 1] & 31
    xx = b_target(w[clear + 2], 4 * (clear + 2)) // 4
    need(w[xx] & 0xFFE0FC1F == 0xB8606808 and w[xx + 1] == 0xEB08001F | j << 5
         and is_bcond(w[xx + 2], HS), "clear loop bound check does not match")
    need(w[xx - 2] == 0xF100301F | j << 5 and is_bcond(w[xx - 1], EQ)
         and bcond_target(w[xx - 1], 4 * (xx - 1)) == done, "clear loop 'cmp xJ,#0xc' not found")
    need(w[xx + 3] & 0xFFC0001F == 0xF9400008, "clear loop does not load the slot array")
    m_reg, slots = w[xx + 3] >> 5 & 31, (w[xx + 3] >> 10 & 0xFFF) * 8
    st = next((k for k in range(head // 4, head // 4 - 0x40, -1)
               if w[k] & 0xFFC003FF == 0xB9800269), None)                 # ldrsw x9,[x19,#cnt]
    need(st is not None and w[st - 1] == 0xF9402660 | m_reg, "count load not found")
    cnt = (w[st] >> 10 & 0xFFF) * 4
    thr = find_threshold(w, done // 4, cnt)
    # capacity 13: `mov w1,#0xd` next to `add x0,x19,#array`
    arr = 0x91000260 | (cnt + 8) << 10
    need(any(w[k] == 0x528001A1 and arr in w[k - 6:k + 7] for k in range(6, len(w) - 7)),
         "list capacity 'mov w1,#0xd' not found")
    title = next(((w[k] >> 10 & 0xFFF) * 8 for k in range(head // 4, i)
                  if w[k] & 0xFFC003FF == 0xF9400288), None)              # ldr x8,[x20,#title]
    need(title is not None, "slot title field not found")
    p = 4 * i
    patch = {p: 0x91000408 | x << 5,                      # add x8,xI,#1
             p + 4: 0xF1002000 | r << 5 | r,              # subs xR,xR,#8
             p + 8: 0xFA4B1904,                           # ccmp x8,#0xb,#4,ne
             p + 12: enc_bcond(NE, p + 12, head),         # more titles and next != 11
             p + 16: 0xF100201F | r << 5,                 # cmp xR,#8
             p + 20: enc_bcond(EQ, p + 20, head),         # exactly 12 titles: fill slot 11
             p + 24: enc_b(p + 24, 4 * clear),            # else clear from x8
             4 * (xx + 2): enc_bcond(HS, 4 * (xx + 2), done)}
    return dict(shape="loop", thr=thr, cnt=cnt, slots=slots, title=title,
                start=4 * (st - 1), end=done, patch=patch)


def find_recycle(w, shape):
    """Launch of a title that has no slot: the code reuses slot 11. Make it reuse slot 10,
    so that the 12th cell stays empty when the list holds 13 titles."""
    hits = [i for i in range(len(w) - 3)
            if w[i] == 0x52800161 and w[i + 1] == 0x6B08003F and is_bcond(w[i + 2], HS)]
    need(len(hits) == 1, f"recycle site 'mov w1,#0xb; cmp w1,w8' count = {len(hits)}")
    i = hits[0]
    if shape == "unrolled":
        k = i - 5
        need(w[k] == 0xF9402D20 and w[k + 1] & 0xFFC003FF == 0x910003E1 and w[k + 2] == 0x2A1F03E2
             and w[k + 3] >> 26 == 0x25 and w[k + 4] & 0xFFE0FC1F == 0xB8606808,
             "recycle site: 'ldr x0,[x9,#0x58]' block does not match")
    else:
        ks = [k for k in range(i - 0x400, i)
              if w[k] == 0x7100311F and is_bcond(w[k + 1], LO) and w[k + 2] & 0xFFC0001F == 0xF9400009
              and w[k + 3] & 0xFFFFFFE0 == 0xF9402D20 and w[k + 4] >> 26 == 5]
        need(len(ks) == 1, "recycle site: 'ldr xS,[x9,#0x58]' block not found")
        k = ks[0] + 3
        p = b_target(w[k + 1], 4 * (k + 1)) // 4
        need(is_bcond(w[p + 2], EQ) and bcond_target(w[p + 2], 4 * (p + 2)) == 4 * i,
             "recycle site: path does not reach 'mov w1,#0xb'")
    return {4 * k: w[k] & ~(0xFFF << 10) | 10 << 10,      # slot 10 instead of slot 11
            4 * i: 0x52800141}                            # mov w1,#0xa


def ldr_x(rt, rn, off):
    return 0xF9400000 | (off // 8) << 10 | rn << 5 | rt


def ldr_w(rt, rn, off):
    return 0xB9400000 | (off // 4) << 10 | rn << 5 | rt


def enc_bl(pc, target):
    return 0x94000000 | ((target - pc) // 4 & 0x3FFFFFF)


def find_hide(w, s):
    """Hide slot 11 when the list holds 13 or more titles. Adds the constants that the
    simulation needs to `s` and returns the patch words."""
    n = len(w)
    # 1. how the firmware hides the All-apps button: two calls, or the pane visible bit
    pairs = set()
    for k in range(n - 8):
        if (w[k] & 0xFFC0001F == 0xF9400000 and w[k + 2] == 0x2A1F03E1
                and w[k + 1] & 0xFF00001F == 0xB4000000 and w[k + 3] >> 26 == 0x25):
            j = k + 4 + (w[k + 4] & 0xFFFFFFE0 == 0x2A1F03E0)    # a `mov wN,wzr` may sit here
            f = w[k] >> 5 & 31
            l = bcond_target(w[k + 1], 4 * (k + 1)) // 4
            if (w[j] & 0xFFF8001F == 0x36000000 and w[j + 1] == 0x91002000 | f << 5
                    and w[j + 2] == 0x2A1F03E1 and w[j + 3] >> 26 == 0x25
                    and 0 < l < n and w[l] == ldr_x(8, f, 0x28)):
                pairs.add((b_target(w[k + 3], 4 * (k + 3)), b_target(w[j + 3], 4 * (j + 3))))
    # 2. how the stock code shows a slot: gives the slot field offsets
    lo = s["start"] // 4 if s["shape"] == "loop" else s["setter"] // 4
    hi = s["end"] // 4 + 0x100 if s["shape"] == "loop" else lo + 0x80
    show = [k for k in range(lo, hi)
            if w[k] == 0x52800021 and w[k + 1] >> 26 == 0x25 and w[k + 2] & 0xFFF8001F == 0x36000000
            and w[k + 3] & 0xFFC0001F == 0x91000000 and w[k + 4] == 0x52800021
            and w[k + 5] >> 26 == 0x25]
    need(show, "stock slot show code not found")
    k = show[0]
    sreg, btn = w[k + 3] >> 5 & 31, w[k + 3] >> 10 & 0xFFF
    showq, setvis = b_target(w[k + 1], 4 * (k + 1)), b_target(w[k + 5], 4 * (k + 5))
    hides = {h for h, v in pairs if v == setvis}
    need(len(hides) == 1, f"firmware hide idiom: {len(hides)} candidates, need 1")
    hideq = hides.pop()
    ctrl = next(((w[q] >> 10 & 0xFFF) * 8 for q in range(k - 1, k - 5, -1)
                 if w[q] & 0xFFC003FF == 0xF9400000 | sreg << 5), None)
    need(ctrl is not None, "slot visibility controller field not found")
    pane = next(((w[q] >> 10 & 0xFFF) * 8 for q in range(lo, hi)
                 if w[q] & 0xFFC003FF == 0xF9400008 | sreg << 5
                 and tuple(w[q + 1:q + 5]) == (0xF9400D08, 0x39416109, 0x32000129, 0x39016109)), None)
    need(pane == btn + 0x20, "slot pane field does not match the button layout")
    # 3. room: the unrolled "slot[i].index = i" block of the launch function
    i = next(k for k in range(n - 3)
             if w[k] == 0x52800161 and w[k + 1] == 0x6B08003F and is_bcond(w[k + 2], HS))
    e = next((k + 4 for k in range(i, i + 0x200)
              if w[k] == 0x52800169 and w[k + 2] == 0xF9402D08 and w[k + 3] & 0xFFC003FF == 0xB9000109
              and w[k + 4] >> 26 == 0x25), None)
    need(e is not None, "index block of the launch function not found")
    b = e - 47
    m_reg, idx = w[b] >> 5 & 31, (w[e - 1] >> 10 & 0xFFF) * 4
    load = ldr_x(8, m_reg, s["slots"])
    blk = w[b:e]
    need(w[b] == load and w[b + 1] == 0x52800049 and w[b + 2] == 0xAA0003E0 | m_reg << 16
         and blk.count(load) == 12 and not any(x >> 26 == 0x25 for x in blk)
         and sum(x & 0xFFFFFFE0 == 0xB9000100 | (idx // 4) << 10 for x in blk) == 12,
         "index block of the launch function does not match")
    for k in range(n):                                # nothing may jump into the block
        x = w[k]
        t = (b_target(x, 4 * k) if x & 0x7C000000 == 0x14000000 else
             bcond_target(x, 4 * k) if x & 0xFF000010 == 0x54000000 or x & 0x7E000000 == 0x34000000
             else 4 * k + sx(x >> 5 & 0x3FFF, 14) * 4 if x & 0x7E000000 == 0x36000000 else -1)
        need(not 4 * b < t < 4 * e or b <= k < e, f"a branch at {4 * k:#x} enters the index block")
    # `this` in the launch function: x19, or a stack slot that the next code reloads
    cnt = s["cnt"]
    if w[e + 1] & ~31 == ldr_w(0, 19, cnt):
        this = 0xAA1303E0                                        # mov x0,x19
    else:
        t = w[e + 1] & 31
        need(w[e + 1] & 0xFFC003E0 == 0xF94003E0 and any(
            x in (ldr_x(r, t, cnt + 8), ldr_w(r, t, cnt), ldr_w(r, t, cnt) | 0x00800000)
            for x in w[e + 2:e + 40] for r in range(31)), "launch function: `this` not found")
        this = w[e + 1] & ~31                                    # ldr x0,[sp,#k]
    code = [load, 0xAA1F03E9, 0xF869790A, 0xB900014 << 4 | 9 | (idx // 4) << 10,   # loop:
            0x91000529, 0xF100313F, None,                        # slot[i].index = i, i < 12
            this, None, 0xAA0003E0 | m_reg << 16, None]          # bl hide; mov x0,xM; b end
    hide_r = len(code)
    slot11 = [ldr_x(8, 0, 0x48), ldr_x(8, 8, s["slots"]), 0xF9402D08]
    code += [0xAA1303E0,                                         # hide_r: mov x0,x19
             0xA9BF7BE0, ldr_w(8, 0, cnt), 0x7100351F, "lt"]     # hide: push; count >= 13 ?
    code += slot11 + [ldr_x(0, 8, ctrl), "cbz", 0x2A1F03E1, ("bl", hideq), "tbz",
                      0xF94003E0] + [ldr_x(8, 0, 0x48)] + slot11[1:]
    code += [0x91000100 | btn << 10, 0x2A1F03E1, ("bl", setvis), "out"]
    bit = len(code)
    code += [ldr_x(8, 8, pane), 0xF9400D08, 0x39416109, 0x121F1929, 0x39016109]
    out = len(code)
    code += [0xA8C17BE8, ldr_w(8, 8, cnt), 0xD65F03C0]           # pop; w8 = count; ret
    need(len(code) <= 47, "hide code does not fit")
    code[6] = enc_bcond(NE, 4 * (b + 6), 4 * (b + 2))
    code[8] = enc_bl(4 * (b + 8), 4 * (b + hide_r + 1))
    code[10] = enc_b(4 * (b + 10), 4 * e)
    patch = {}
    for k, x in enumerate(code):
        pc = 4 * (b + k)
        if x == "lt":
            x = enc_bcond(11, pc, 4 * (b + out))
        elif x == "cbz":
            x = 0xB4000000 | ((bit - k) & 0x7FFFF) << 5
        elif x == "tbz":
            x = 0x36000000 | ((out - k) & 0x3FFF) << 5
        elif x == "out":
            x = enc_b(pc, 4 * (b + out))
        elif isinstance(x, tuple):
            x = enc_bl(pc, x[1])
        patch[pc] = x
    need(w[s["thr"] // 4] == ldr_w(8, 19, cnt), "button rule site changed")
    patch[s["thr"]] = enc_bl(s["thr"], 4 * (b + hide_r))         # was: ldr w8,[x19,#cnt]
    s.update(hideq=hideq, showq=showq, setvis=setvis, btn=btn, ctrl=ctrl, pane=pane,
             hide_r=4 * (b + hide_r), blk=(4 * b, 4 * e), idx=idx, mgr=m_reg)
    return patch


# ---------------------------------------------------------------- main
def build(path, outdir):
    build_id, text = load_text(path)
    w = array("I", text[:len(text) & ~3])
    need(w.itemsize == 4 and sys.byteorder == "little", "need a little-endian host")
    found = [s for s in (find_fill_unrolled(w), find_fill_loop(w)) if s]
    need(len(found) == 1, f"fill code: {len(found)} known shapes match, need exactly 1")
    s = found[0]
    patch = dict(s["patch"])
    patch.update(find_recycle(w, s["shape"]))
    patch.update(find_hide(w, s))

    new = bytearray(text)
    for off, word in patch.items():
        struct.pack_into("<I", new, off, word)
    new = bytes(new)
    for n in range(14):
        for ctrl in (False, True):
            need(simulate(text, s, n, ctrl) == expected(n, False),
                 f"original code, {n} titles: unexpected result")
            for launch in (False, True):
                got = simulate(new, s, n, ctrl, launch)
                need(got == expected(n, True), f"patched code, {n} titles: {got}")

    print(f"{Path(path)}\n  build id {build_id}  shape {s['shape']}  count field {s['cnt']:#x}")
    ips = bytearray(b"PATCH")
    for off in sorted(patch):
        old, = struct.unpack_from("<I", text, off)
        print(f"  {off:06X}  {old:08X} {dis(old, off):<28} -> {patch[off]:08X} {dis(patch[off], off)}")
        need(off + 0x100 != 0x454F46, "IPS offset equals 'EOF'")
        ips += (off + 0x100).to_bytes(3, "big") + b"\x00\x04" + struct.pack("<I", patch[off])
    ips += b"EOF"
    for n in (11, 12, 13):
        slots, vis = simulate(new, s, n, True)
        print(f"  {n} titles -> slots {slots}  hidden {[j for j in range(12) if not vis[j]]}")
    dst = Path(outdir) / "atmosphere" / "exefs_patches" / NAME
    dst.mkdir(parents=True, exist_ok=True)
    (dst / f"{build_id}.ips").write_bytes(ips)
    print(f"  wrote {dst / (build_id + '.ips')}")


def main(argv):
    out = Path(__file__).resolve().parent
    if "-o" in argv:
        k = argv.index("-o"); out = Path(argv[k + 1]); del argv[k:k + 2]
    if not argv:
        sys.exit(__doc__)
    bad = 0
    for path in argv:
        try:
            build(path, out)
        except Mismatch as e:
            bad += 1
            print(f"{path}\n  FAILED, no patch written: {e}", file=sys.stderr)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main(sys.argv[1:])

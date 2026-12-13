# Mario theme BG Modern

This is a custom theme for the Nintendo Switch, compatible with firmware version 15 and above. It can be used with the [SwitchThemeInjector](https://github.com/exelix11/SwitchThemeInjector)

The theme features a modern take on the classic Mario theme, with a nice and contrast background. The settings menu has also been rearranged, with the Parental Controls and Tech Support entries removed.

Two versions of the theme are available:

* Emunand version, which does not include icons for the eShop, NSO, and News.
* Semistock version, which include all icons.

## Install

Unpack the release zip to the root of the SD card, then install the parts with NXThemes Installer and reboot.

The two-row home menu needs the qlaunch patch from `atmosphere/exefs_patches/MarioBG-AllApps` (included in the zip). It keeps 12 games on screen and puts the "All Software" button in the 12th cell when there are 13 or more titles.

* The patch supports firmware 22.0.0 - 23.6.0. It was tested on 23.6.0 only.
* After a newer firmware update the patch does nothing until it is rebuilt (`exefs/gen_allapps_ips.py`).
* If the home menu does not boot, delete the `MarioBG-AllApps` folder from the SD card.

## Screenshots

![homescreen](/screenshots/homescreen.jpg)
![allapps](/screenshots/allapps.jpg)
![settings](/screenshots/settings.jpg)
![user](/screenshots/user.jpg)

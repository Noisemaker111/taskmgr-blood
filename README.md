<h1 align="center">taskmgr-blood</h1>
<p align="center">A Windows 11 Task Manager that draws on the CPU only, written in <a href="https://github.com/anomalyco/blood">Blood</a>.</p>
<p align="center">
  <a href="https://github.com/Noisemaker111/taskmgr-blood/releases/latest"><img alt="Latest release" src="https://img.shields.io/github/v/release/Noisemaker111/taskmgr-blood?style=flat-square"></a>
  <a href="https://github.com/Noisemaker111/taskmgr-blood/actions/workflows/release.yml"><img alt="Release build" src="https://img.shields.io/github/actions/workflow/status/Noisemaker111/taskmgr-blood/release.yml?style=flat-square&label=release%20build"></a>
</p>

A software rasterizer presented through GDI, text from DirectWrite, no Direct3D. Forked from [Hona/taskmgr-blood](https://github.com/Hona/taskmgr-blood).

![Processes tab](docs/processes.png)

![Performance: CPU](docs/performance-cpu.png)

![Performance: GPU](docs/performance-gpu.png)

## Install

Download from the [latest release](https://github.com/Noisemaker111/taskmgr-blood/releases/latest) and run it. It is a single file for 64-bit Windows 11; there is nothing to install. The exe is not code-signed, so SmartScreen may ask you to confirm the first run.

From v0.1.1, releases carry `taskmgr-blood-windows-x64.exe`, the same app zipped, and `SHA256SUMS`. To check a download, compare the line for your file with:

```powershell
Get-FileHash taskmgr-blood-windows-x64.exe -Algorithm SHA256
```

## Use it instead of Windows Task Manager

Open **Settings** in the app and tick **Open instead of Windows Task Manager**, then allow the administrator prompt. Ctrl+Shift+Esc, Ctrl+Alt+Del and the taskbar menu then open this app. Untick it to go back.

The app is copied to `C:\Program Files\taskmgr-blood` and Windows is pointed at that copy, so only an administrator can change what runs. Tick the box again after downloading a newer version. If it ever fails to open, this puts Windows' own back (in an administrator terminal):

```powershell
reg delete "HKLM\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Image File Execution Options\taskmgr.exe" /v Debugger /f
```

## Command line

| Option | Effect |
|---|---|
| `--tab <name>` | Open on `processes`, `performance`, `app-history`, `startup`, `users`, `details`, `services` or `settings` |
| `--sub <n>` | Performance page: `0` CPU, `1` Memory, `2`+ disks, `18`+ networks, `34`+ GPUs |
| `--screenshot <file>` | Save a PNG of the chosen view without showing a window, then exit |
| `--delay <samples>` | One-second readings to collect before `--screenshot` (default 4) |
| `--admin` | Restart as administrator |
| `--replace-task-manager` | Open this instead of Windows Task Manager |
| `--restore-task-manager` | Go back to Windows Task Manager |
| `--version` | Print the version |
| `--help` | Print the options |

```powershell
.\taskmgr-blood.exe --tab performance --sub 34 --screenshot gpu.png --delay 20
```

A screenshot shows your own process names and, on network pages, your IP addresses. Look before sharing one.

## Live readings

CPU, memory, disk, network and GPU are read from Windows each second; the GPU engine graphs, per-process GPU and temperature come from the display driver's own counters.

Per-process **network** is the one reading Windows only gives administrators. Start the app as administrator (`--admin`, or right-click, Run as administrator) to fill that column; otherwise it shows a dash.

## CPU-only rendering

The running app loads no `d3d11`, `d3d12`, `dxgi`, `dcomp` or `wgpu` library. Windows' own `gdi32` loads `dxcore.dll` to list graphics cards for the GPU readings; it draws nothing.

The search box takes plain keyboard input only: input method editors are turned off, because Windows loads Direct3D to show their indicator.

## Build

Needs Blood 0.0.23 on Windows.

```powershell
./build.ps1    # writes taskmgr-blood.exe as a GUI program (no console window)
```

## Release

Set `TM_VERSION` in `apps/taskmgr/c/tm_win.c`, add `docs/releases/v<version>.md`, merge, then push the tag `v<version>`. [`release.yml`](.github/workflows/release.yml) builds, checks and publishes; on a pull request it builds and checks only.

## Layout

- `apps/taskmgr/*.blood`: UI, state and the tabs.
- `apps/taskmgr/c/`: Win32/NT telemetry and actions (`tm_*`).
- `pkg/`: Blood 0.0.19's `abi` and `ui` packages (see `pkg/LICENSE`), with `pkg/ui/win/sw_win.c`, the original author's software renderer ported to 0.0.19, in place of the Direct3D one.
- `tests/`, `*_blade.ps1`, `bench.json`: the original author's scripts and measurements, taken on Blood 0.0.12 on their machine (`tests/netflow_test.c` is this fork's).
- `DROPIN_GAPS.md`: the original author's notes on gaps against stock Task Manager.

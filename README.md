# taskmgr-blood

A Windows 11 Task Manager replica written in [Blood](https://github.com/anomalyco/blood) that draws with the CPU only: a software rasterizer presented through GDI, text from DirectWrite, no Direct3D.

Forked from [Hona/taskmgr-blood](https://github.com/Hona/taskmgr-blood).

![Processes tab](docs/processes.png)

![Performance: CPU](docs/performance-cpu.png)

![Performance: GPU](docs/performance-gpu.png)

## Install

Download `taskmgr-blood.exe` from [Releases](https://github.com/Noisemaker111/taskmgr-blood/releases) and run it. It is a single file for 64-bit Windows 11; there is nothing to install. The exe is not code-signed, so SmartScreen may ask you to confirm the first run.

It sits beside the built-in Task Manager and does not replace it: Ctrl+Shift+Esc still opens the Windows one.

## Command line

| Option | Effect |
|---|---|
| `--tab <name>` | Open on `processes`, `performance`, `app-history`, `startup`, `users`, `details`, `services` or `settings` |
| `--sub <n>` | Performance page: `0` CPU, `1` Memory, `2`+ disks, `18`+ networks, `34`+ GPUs |
| `--screenshot <file>` | Save a PNG of the chosen view without showing a window, then exit |
| `--delay <samples>` | One-second readings to collect before `--screenshot` (default 4) |
| `--admin` | Restart as administrator |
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

Needs Blood 0.0.19 on Windows.

```powershell
./build.ps1    # writes taskmgr-blood.exe as a GUI program (no console window)
```

## Layout

- `apps/taskmgr/*.blood`: UI, state and the tabs.
- `apps/taskmgr/c/`: Win32/NT telemetry and actions (`tm_*`).
- `pkg/`: Blood 0.0.19's `abi` and `ui` packages (see `pkg/LICENSE`), with `pkg/ui/win/sw_win.c`, the original author's software renderer ported to 0.0.19, in place of the Direct3D one.
- `tests/`, `*_blade.ps1`, `bench.json`: the original author's scripts and measurements, taken on Blood 0.0.12 on their machine (`tests/netflow_test.c` is this fork's).
- `DROPIN_GAPS.md`: the original author's notes on gaps against stock Task Manager.

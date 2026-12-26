# taskmgr-blood

A native Windows 11 Task Manager replica written in [Blood](https://github.com/anomalyco/blood) that draws with the CPU only: a software rasterizer presented through GDI, text from DirectWrite, no Direct3D.

Forked from [Hona/taskmgr-blood](https://github.com/Hona/taskmgr-blood).

## Build

Needs Blood 0.0.19 on Windows.

```powershell
./build.ps1    # writes taskmgr-blood.exe as a GUI program (no console window)
```

## CPU-only rendering

The running app loads no `d3d11`, `d3d12`, `dxgi`, `dcomp` or `wgpu` library. Windows' own `gdi32` loads `dxcore.dll` to list graphics cards for the GPU readings; it draws nothing.

The search box takes plain keyboard input only: input method editors are turned off, because Windows loads Direct3D to show their indicator.

## Live readings

CPU, memory, disk, network and GPU are read from Windows each second; the GPU engine graphs, per-process GPU and temperature come from the display driver's own counters.

Per-process **network** is the one reading Windows only gives administrators. Run the app as administrator to fill that column; otherwise it shows a dash.

## Layout

- `apps/taskmgr/*.blood` — UI, state and the tabs.
- `apps/taskmgr/c/` — Win32/NT telemetry and actions (`tm_*`).
- `pkg/` — Blood 0.0.19's `abi` and `ui` packages (see `pkg/LICENSE`), with `pkg/ui/win/sw_win.c`, the author's software renderer ported to 0.0.19, in place of the Direct3D one.
- `tests/`, `*_blade.ps1`, `bench.json` — the original author's scripts and measurements, taken on Blood 0.0.12 on their machine.
- `DROPIN_GAPS.md` — the original author's notes on gaps against stock Task Manager.

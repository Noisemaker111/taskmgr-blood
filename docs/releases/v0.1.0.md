# taskmgr-blood v0.1.0

A Windows 11 Task Manager replica that draws with the CPU only. One file, 64-bit Windows 11, nothing to install: download `taskmgr-blood.exe` and run it.

- No Direct3D: no `d3d11`, `d3d12`, `dxgi`, `dcomp` or `wgpu` library is loaded (Windows' own `dxcore.dll` lists graphics cards).
- Live CPU, memory, disk, network and GPU readings.
- `--tab`, `--screenshot`, `--help` and more.

Known limits: the exe is not code-signed, so SmartScreen may ask you to confirm it. Per-process network needs the app run as administrator (a dash otherwise). Input method editors are off in the search box. It does not replace the built-in Task Manager.

![Processes](https://raw.githubusercontent.com/Noisemaker111/taskmgr-blood/v0.1.0/docs/processes.png)
![CPU](https://raw.githubusercontent.com/Noisemaker111/taskmgr-blood/v0.1.0/docs/performance-cpu.png)
![GPU](https://raw.githubusercontent.com/Noisemaker111/taskmgr-blood/v0.1.0/docs/performance-gpu.png)

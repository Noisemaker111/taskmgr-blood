# Fails unless the built exe reports the expected version, renders a screenshot, and uses no GPU library:
# neither in its import table nor loaded into the running process (-Window opens the real window to check).
# -Replace also switches what Windows opens as Task Manager and back. It changes the machine: CI runners only.
param(
    [Parameter(Mandatory)][string]$Exe,
    [Parameter(Mandatory)][string]$Version,
    [switch]$Window,
    [switch]$Replace
)
$ErrorActionPreference = 'Stop'
$Exe = (Resolve-Path $Exe).Path
$banned = '^(d3d\d.*|dxgi|dcomp|wgpu.*|opengl32|vulkan-1|nvml)\.dll$'
$env:TASKMGR_NO_PERSIST = '1'
$work = Join-Path ([IO.Path]::GetTempPath()) "tm-check-$PID"
New-Item -ItemType Directory -Force $work | Out-Null

$out = Join-Path $work 'version.txt'
$p = Start-Process $Exe -ArgumentList '--version' -RedirectStandardOutput $out -Wait -PassThru
$said = (Get-Content $out -Raw).Trim()
if ($p.ExitCode -ne 0 -or $said -ne "taskmgr-blood $Version") { throw "--version said '$said' (exit $($p.ExitCode))" }

$imports = & llvm-readobj --coff-imports $Exe
if ($LASTEXITCODE -ne 0) { throw 'llvm-readobj failed' }
$names = $imports | ForEach-Object { if ($_ -match '^\s*Name: (\S+\.dll)\s*$') { $Matches[1] } }
if (-not $names) { throw 'no imports read from the exe' }
$bad = $names | Where-Object { $_ -match $banned }
if ($bad) { throw "exe imports GPU libraries: $($bad -join ', ')" }

$shot = Join-Path $work 'shot.png'
$p = Start-Process $Exe -ArgumentList '--tab', 'performance', '--delay', '1', '--screenshot', "`"$shot`"" -PassThru
if (-not $p.WaitForExit(60000)) { $p.Kill(); throw '--screenshot did not finish' }
if ($p.ExitCode -ne 0 -or (Get-Item $shot).Length -lt 10KB) { throw "--screenshot failed (exit $($p.ExitCode))" }

if ($Window) {
    # Processes, Performance and Users are the tabs that read the graphics cards.
    foreach ($tab in 'processes', 'performance', 'users') {
        $p = Start-Process $Exe -ArgumentList '--tab', $tab -PassThru
        try {
            $deadline = (Get-Date).AddSeconds(30)
            do { Start-Sleep -Milliseconds 200; $p.Refresh() }
            until ($p.HasExited -or $p.MainWindowHandle -ne 0 -or (Get-Date) -gt $deadline)
            # Two one-second readings, so the graphics card queries have run.
            Start-Sleep -Milliseconds 2500
            $p.Refresh()
            if ($p.HasExited) { throw "the app exited on the $tab tab (exit $($p.ExitCode))" }
            if ($p.MainWindowHandle -eq 0) { throw "no window on the $tab tab" }
            $loaded = $p.Modules.ModuleName
            $bad = $loaded | Where-Object { $_ -match $banned }
            if ($bad) { throw "running app loaded GPU libraries on ${tab}: $($bad -join ', ')" }
            Write-Output "$tab tab: window up, $($loaded.Count) libraries loaded, none for the GPU"
        } finally {
            if (-not $p.HasExited) { $p.Kill() }
        }
    }
}
if ($Replace) {
    $ifeo = 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Image File Execution Options\taskmgr.exe'
    $installed = "$env:ProgramFiles\taskmgr-blood\taskmgr-blood.exe"
    $p = Start-Process $Exe -ArgumentList '--replace-task-manager' -Wait -PassThru
    if ($p.ExitCode -ne 0) { throw "--replace-task-manager failed (exit $($p.ExitCode))" }
    if (-not (Test-Path $installed)) { throw 'no copy in Program Files' }
    try {
        # What Ctrl+Shift+Esc and the taskbar run.
        Start-Process "$env:SystemRoot\System32\taskmgr.exe"
        $deadline = (Get-Date).AddSeconds(30)
        do {
            Start-Sleep -Milliseconds 200
            $ours = Get-Process taskmgr-blood -ErrorAction SilentlyContinue | Where-Object { $_.Path -eq $installed -and $_.MainWindowHandle -ne 0 }
        } until ($ours -or (Get-Date) -gt $deadline)
        if (-not $ours) { throw 'starting taskmgr.exe did not open taskmgr-blood' }
        if (Get-Process Taskmgr -ErrorAction SilentlyContinue) { throw 'Windows Task Manager opened as well' }
        Write-Output 'replace: starting taskmgr.exe opened taskmgr-blood'
        $ours | Stop-Process -Force
        $ours | Wait-Process
    } finally {
        $p = Start-Process $Exe -ArgumentList '--restore-task-manager' -Wait -PassThru
    }
    if ($p.ExitCode -ne 0) { throw "--restore-task-manager failed (exit $($p.ExitCode))" }
    if ((Get-ItemProperty $ifeo -ErrorAction SilentlyContinue).Debugger) { throw 'the redirect is still set after restore' }
    if (Test-Path $installed) { throw 'the copy in Program Files is still there' }
    Write-Output 'restore: Windows Task Manager is back'
}
Remove-Item -Recurse -Force $work
Write-Output "ok: $Version, screenshot renders, no GPU libraries"

# Builds taskmgr-blood.exe (CPU-only renderer) with Blood 0.0.23 and marks it a GUI program.
param([string]$Out = (Join-Path $PSScriptRoot 'taskmgr-blood.exe'))
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    blood build taskmgr.main --release -o $Out
    if ($LASTEXITCODE -ne 0) { throw "blood build failed ($LASTEXITCODE)" }
    & (Join-Path $PSScriptRoot 'patch_subsystem.ps1') -ExePath $Out
} finally {
    Pop-Location
}

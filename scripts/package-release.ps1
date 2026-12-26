# Writes dist/: the exe, a zip of it with the readme and Blood's licence, and SHA256SUMS over both.
param([Parameter(Mandatory)][string]$Exe, [string]$Dist = 'dist')
$ErrorActionPreference = 'Stop'
Remove-Item -Recurse -Force $Dist -ErrorAction SilentlyContinue
$stage = New-Item -ItemType Directory -Force "$Dist/stage"
Copy-Item $Exe "$Dist/taskmgr-blood-windows-x64.exe"
Copy-Item $Exe "$stage/taskmgr-blood.exe"
Copy-Item README.md $stage
Copy-Item pkg/LICENSE "$stage/BLOOD-LICENSE.txt"
Compress-Archive "$stage/*" "$Dist/taskmgr-blood-windows-x64.zip"
Remove-Item -Recurse -Force $stage
$sums = Get-ChildItem $Dist -File | Sort-Object Name | ForEach-Object {
    "$((Get-FileHash $_.FullName -Algorithm SHA256).Hash.ToLower())  $($_.Name)"
}
# LF endings so `sha256sum -c` reads the file.
[IO.File]::WriteAllText((Join-Path (Resolve-Path $Dist) 'SHA256SUMS'), ($sums -join "`n") + "`n")
# The folder ignores itself, so it stays out of commits on branches whose .gitignore does not name it.
Set-Content "$Dist/.gitignore" '*'
$sums

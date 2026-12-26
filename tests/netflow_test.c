// Downloads a file in a child process and checks those bytes are attributed to its PID.
// Needs an administrator shell (CI runners are).
#include <windows.h>
#include <stdio.h>
#include "../apps/taskmgr/c/tm_netflow.h"

int main(void) {
    if (!tm_netflow_start()) {
        puts("FAIL: could not open the kernel network trace (not an administrator?)");
        return 2;
    }
    wchar_t cmd[] = L"curl.exe -fsS -o netflow_download.bin https://nodejs.org/dist/v22.11.0/node-v22.11.0.tar.xz";
    STARTUPINFOW si = { .cb = sizeof(si) };
    PROCESS_INFORMATION pi = { 0 };
    if (!CreateProcessW(NULL, cmd, NULL, NULL, FALSE, 0, NULL, NULL, &si, &pi)) {
        puts("FAIL: could not start curl");
        tm_netflow_stop();
        return 3;
    }
    extern uint32_t dbg_pid; extern void tm_netflow_dump(uint32_t);
    dbg_pid = pi.dwProcessId;
    DWORD curl_exit = 1;
    WaitForSingleObject(pi.hProcess, 60000);
    GetExitCodeProcess(pi.hProcess, &curl_exit);
    Sleep(2500); // watch-run: ok (the trace session flushes its buffers once a second)
    unsigned long long got = tm_netflow_bytes(pi.dwProcessId);
    unsigned long long other = tm_netflow_bytes(GetCurrentProcessId());
    tm_netflow_dump(pi.dwProcessId);
    tm_netflow_stop();
    WIN32_FILE_ATTRIBUTE_DATA file = { 0 };
    GetFileAttributesExW(L"netflow_download.bin", GetFileExInfoStandard, &file);
    unsigned long long size = ((unsigned long long)file.nFileSizeHigh << 32) | file.nFileSizeLow;
    DeleteFileW(L"netflow_download.bin");
    printf("curl exit %lu, downloaded %llu bytes\n", curl_exit, size);
    printf("curl pid %lu: %llu bytes; this process: %llu bytes\n", pi.dwProcessId, got, other);
    // Wire bytes are the file plus TLS and HTTP framing.
    if (curl_exit != 0 || size < 5000000ull || got < size || got > size + size / 4 || other != 0) {
        puts("FAIL");
        return 1;
    }
    puts("PASS");
    return 0;
}

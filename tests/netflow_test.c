// Downloads 5 MB in a child process and checks those bytes are attributed to its PID.
// Needs an administrator shell (CI runners are).
#include <windows.h>
#include <stdio.h>
#include "../apps/taskmgr/c/tm_netflow.h"

int main(void) {
    if (!tm_netflow_start()) {
        puts("FAIL: could not open the kernel network trace (not an administrator?)");
        return 2;
    }
    wchar_t cmd[] = L"curl.exe -sS -o NUL https://speed.cloudflare.com/__down?bytes=5000000";
    STARTUPINFOW si = { .cb = sizeof(si) };
    PROCESS_INFORMATION pi = { 0 };
    if (!CreateProcessW(NULL, cmd, NULL, NULL, FALSE, 0, NULL, NULL, &si, &pi)) {
        puts("FAIL: could not start curl");
        tm_netflow_stop();
        return 3;
    }
    DWORD curl_exit = 1;
    WaitForSingleObject(pi.hProcess, 60000);
    GetExitCodeProcess(pi.hProcess, &curl_exit);
    Sleep(2500); // watch-run: ok (the trace session flushes its buffers once a second)
    unsigned long long got = tm_netflow_bytes(pi.dwProcessId);
    unsigned long long other = tm_netflow_bytes(GetCurrentProcessId());
    tm_netflow_stop();
    printf("curl exit %lu\n", curl_exit);
    printf("curl pid %lu: %llu bytes; this process: %llu bytes\n", pi.dwProcessId, got, other);
    if (got < 5000000ull || got > 8000000ull || other != 0) {
        puts("FAIL");
        return 1;
    }
    puts("PASS");
    return 0;
}

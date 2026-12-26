#include "tm_netflow.h"

#include <windows.h>
#include <evntrace.h>
#include <evntcons.h>
#include <stddef.h>
#include <string.h>

#define SESSION_NAME L"taskmgr-blood-network"
#define PID_SLOTS 8192u  // power of two; far above any live process count

// Microsoft-Windows-Kernel-Network
static const GUID k_kernel_network = { 0x7dd42a49, 0x5329, 0x4832, { 0x8d, 0xfd, 0x43, 0xd9, 0x79, 0x15, 0x3a, 0x88 } };

static struct { uint32_t pid; uint64_t bytes; } g_slots[PID_SLOTS];
static SRWLOCK g_lock = SRWLOCK_INIT;
static TRACEHANDLE g_session;
static TRACEHANDLE g_consumer = INVALID_PROCESSTRACE_HANDLE;
static HANDLE g_thread;

typedef struct Props {
    EVENT_TRACE_PROPERTIES p;
    wchar_t name[64];
} Props;

static Props session_props(void) {
    Props s;
    memset(&s, 0, sizeof(s));
    s.p.Wnode.BufferSize = sizeof(s);
    s.p.Wnode.Flags = WNODE_FLAG_TRACED_GUID;
    s.p.Wnode.ClientContext = 1;
    s.p.LogFileMode = EVENT_TRACE_REAL_TIME_MODE;
    s.p.LoggerNameOffset = offsetof(Props, name);
    s.p.FlushTimer = 1;
    return s;
}

// Slot of `pid`, claiming a free one when `claim`; NULL when absent or full.
static uint64_t *slot_for(uint32_t pid, bool claim) {
    for (uint32_t i = 0; i < PID_SLOTS; i++) {
        uint32_t at = (pid / 4u + i) & (PID_SLOTS - 1u);
        if (g_slots[at].pid == pid) return &g_slots[at].bytes;
        if (!g_slots[at].pid) {
            if (!claim) return NULL;
            g_slots[at].pid = pid;
            return &g_slots[at].bytes;
        }
    }
    return NULL;
}

static void WINAPI on_event(PEVENT_RECORD ev) {
    // Send/receive events: TCP 10/11 (IPv4) 26/27 (IPv6), UDP 42/43 (IPv4) 58/59 (IPv6).
    USHORT id = ev->EventHeader.EventDescriptor.Id;
    if (id != 10 && id != 11 && id != 26 && id != 27 && id != 42 && id != 43 && id != 58 && id != 59) return;
    if (ev->UserDataLength < 8) return;
    uint32_t pid, size;
    memcpy(&pid, ev->UserData, 4);
    memcpy(&size, (const uint8_t *)ev->UserData + 4, 4);
    if (!pid) return;
    AcquireSRWLockExclusive(&g_lock);
    uint64_t *bytes = slot_for(pid, true);
    if (bytes) *bytes += size;
    ReleaseSRWLockExclusive(&g_lock);
}

static DWORD WINAPI consume(LPVOID arg) {
    (void)arg;
    (void)ProcessTrace(&g_consumer, 1, NULL, NULL);
    return 0;
}

bool tm_netflow_start(void) {
    if (g_thread) return true;
    Props s = session_props();
    ULONG rc = StartTraceW(&g_session, SESSION_NAME, &s.p);
    if (rc == ERROR_ALREADY_EXISTS) {
        // A killed instance leaves its session behind.
        s = session_props();
        (void)ControlTraceW(0, SESSION_NAME, &s.p, EVENT_TRACE_CONTROL_STOP);
        s = session_props();
        rc = StartTraceW(&g_session, SESSION_NAME, &s.p);
    }
    if (rc != ERROR_SUCCESS) return false;
    if (EnableTraceEx2(g_session, &k_kernel_network, EVENT_CONTROL_CODE_ENABLE_PROVIDER, TRACE_LEVEL_INFORMATION,
                       0, 0, 5000 /* wait until the kernel provider is on */, NULL) == ERROR_SUCCESS) {
        EVENT_TRACE_LOGFILEW log;
        memset(&log, 0, sizeof(log));
        log.LoggerName = (LPWSTR)SESSION_NAME;
        log.ProcessTraceMode = PROCESS_TRACE_MODE_REAL_TIME | PROCESS_TRACE_MODE_EVENT_RECORD;
        log.EventRecordCallback = on_event;
        g_consumer = OpenTraceW(&log);
        if (g_consumer != INVALID_PROCESSTRACE_HANDLE) g_thread = CreateThread(NULL, 0, consume, NULL, 0, NULL);
    }
    if (!g_thread) tm_netflow_stop();
    return g_thread != NULL;
}

void tm_netflow_stop(void) {
    if (g_session) {
        Props s = session_props();
        (void)ControlTraceW(g_session, NULL, &s.p, EVENT_TRACE_CONTROL_STOP);
        g_session = 0;
    }
    // Stopping the session lets the consumer deliver what is still buffered and return.
    if (g_thread) (void)WaitForSingleObject(g_thread, 3000);
    if (g_consumer != INVALID_PROCESSTRACE_HANDLE) {
        (void)CloseTrace(g_consumer);
        g_consumer = INVALID_PROCESSTRACE_HANDLE;
    }
    if (g_thread) {
        CloseHandle(g_thread);
        g_thread = NULL;
    }
}

bool tm_netflow_on(void) {
    return g_thread != NULL;
}

uint64_t tm_netflow_bytes(uint32_t pid) {
    AcquireSRWLockShared(&g_lock);
    uint64_t *bytes = slot_for(pid, false);
    uint64_t v = bytes ? *bytes : 0;
    ReleaseSRWLockShared(&g_lock);
    return v;
}

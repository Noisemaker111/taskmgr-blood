// tm_sys.c - live Windows telemetry sampler + snapshot store + view rebuild + formatter
// Windows 11 Task Manager replica for Blood pkg/ui.

#define _CRT_SECURE_NO_WARNINGS
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#endif
#ifndef WINVER
#define WINVER 0x0A00
#endif

#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <winternl.h>
#include <psapi.h>
#include <pdh.h>
#include <pdhmsg.h>
#include <iphlpapi.h>
#include <netioapi.h>
#include <wtsapi32.h>
#include <powerbase.h>
#include <d3dkmthk.h>
#include "tm_netflow.h"
#include <winioctl.h>
#include <shlobj.h>
#include <dwmapi.h>
#include <wlanapi.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <intrin.h>
#include <stddef.h>
#include <stdatomic.h>

#include "tm_abi.h"
#include "tm_internal.h"
#include "tm_mock.h"

#ifndef TM_S_COL_LAYOUT
#define TM_S_COL_LAYOUT 266u
#endif
extern void tm_win_set_col_order(uint32_t key, const uint8_t *s, uint64_t len);
extern uint64_t tm_win_get_col_order(uint32_t tab_id, uint8_t *out, uint64_t cap);

#ifndef PF_VIRT_FIRMWARE_ENABLED
#define PF_VIRT_FIRMWARE_ENABLED 21
#endif

#define TM_MAX_PROCS         640
#define TM_MAX_PROC_ROWS     1024
#define TM_MAX_GROUPS        512
#define TM_MAX_GROUP_MEMBERS 256
#define TM_MAX_DETAILS       640
#define TM_MAX_SVCS          512
#define TM_MAX_SVC_ROWS      512
#define TM_MAX_STARTUP       256
#define TM_MAX_STARTUP_ROWS  256
#define TM_MAX_USERS         16
#define TM_MAX_USER_ROWS     512
#define TM_MAX_HISTORY       256
#define TM_MAX_HIST_ORIG     256
#define TM_MAX_HIST_ROWS     256
#define TM_PREV_CAP          1024
#define TM_FMETA_CAP         128
#define TM_HIST_PREV_CAP     1024
#define TM_SVC_GRP_CAP       1024

#define TM_HIST_LEN_         60

#ifndef TM_OPT_FREEZE
#define TM_OPT_FREEZE        35
#endif
#ifndef TM_ACT_END_GROUP
#define TM_ACT_END_GROUP     72
#endif

// ============================================================================
// Small string / numeric helpers (self-contained; do not depend on tm_win.c)
// ============================================================================

static void exe_stem(const char *path, char *out, size_t cap);

static uint64_t out_copy(const char *src, uint8_t *out, uint64_t cap) {
    if (!src || !out || cap == 0) return 0;
    size_t len = strlen(src);
    size_t n = len > cap ? (size_t)cap : len;
    if (n < len) {
        // Never end in the middle of a multi-byte UTF-8 sequence: if the cut lands on a
        // continuation byte, walk back over the continuation bytes and drop the lead byte too.
        if (((unsigned char)src[n] & 0xC0) == 0x80) {
            while (n > 0 && ((unsigned char)src[n - 1] & 0xC0) == 0x80) n--;
            if (n > 0) n--;
        }
    }
    if (n) memcpy(out, src, n);
    return (uint64_t)n;
}

static void scopy(char *dst, size_t cap, const char *src) {
    if (!dst || cap == 0) return;
    if (!src) { dst[0] = 0; return; }
    size_t n = strlen(src);
    if (n >= cap) n = cap - 1;
    if (n) memcpy(dst, src, n);
    dst[n] = 0;
}

static int ci_cmp(const char *a, const char *b) {
    for (;;) {
        unsigned char ca = (unsigned char)*a++;
        unsigned char cb = (unsigned char)*b++;
        if (ca >= 'A' && ca <= 'Z') ca += 32;
        if (cb >= 'A' && cb <= 'Z') cb += 32;
        if (ca != cb) return (int)ca - (int)cb;
        if (!ca) return 0;
    }
}

static bool ci_contains(const char *hay, const char *needle) {
    if (!hay || !needle || !*needle) return true;
    size_t nl = strlen(needle);
    for (const char *p = hay; *p; p++) {
        size_t i = 0;
        while (i < nl) {
            unsigned char a = (unsigned char)p[i];
            if (!a) break;
            unsigned char b = (unsigned char)needle[i];
            if (a >= 'A' && a <= 'Z') a += 32;
            if (b >= 'A' && b <= 'Z') b += 32;
            if (a != b) break;
            i++;
        }
        if (i == nl) return true;
    }
    return false;
}

static void lower_copy(char *dst, size_t cap, const char *src) {
    if (!dst || cap == 0) return;
    size_t i = 0;
    if (src) {
        for (; src[i] && i + 1 < cap; i++) {
            unsigned char c = (unsigned char)src[i];
            if (c >= 'A' && c <= 'Z') c += 32;
            dst[i] = (char)c;
        }
    }
    dst[i] = 0;
}

static size_t utf16_to_utf8(const wchar_t *ws, size_t wchars, char *out, size_t cap) {
    if (!out || cap == 0) return 0;
    out[0] = 0;
    if (!ws || wchars == 0) return 0;
    int in_len = (int)wchars;
    int out_cap = (int)(cap - 1);
    if (out_cap <= 0) return 0;
    int n = WideCharToMultiByte(CP_UTF8, 0, ws, in_len, out, out_cap, NULL, NULL);
    if (n > 0) {
        if (n > out_cap) n = out_cap;
        out[n] = 0;
        return (size_t)n;
    }
    if (GetLastError() != ERROR_INSUFFICIENT_BUFFER) { out[0] = 0; return 0; }
    // Output did not fit: binary-search the longest UTF-16 prefix whose UTF-8 form fits,
    // never splitting a surrogate pair.
    int lo = 0, hi = in_len, best = 0;
    while (lo < hi) {
        int mid = lo + (hi - lo + 1) / 2;
        int k = mid;
        if (k > 0 && k < in_len &&
            ws[k - 1] >= 0xD800 && ws[k - 1] <= 0xDBFF &&
            ws[k] >= 0xDC00 && ws[k] <= 0xDFFF) {
            k--;
        }
        int r = 0;
        if (k > 0) r = WideCharToMultiByte(CP_UTF8, 0, ws, k, out, out_cap, NULL, NULL);
        if (k == 0 || r > 0) {
            best = r > 0 ? r : 0;
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    if (best > out_cap) best = out_cap;
    out[best] = 0;
    return (size_t)best;
}

static size_t utf8_to_utf16(const char *s, wchar_t *out, size_t cap) {
    if (!out || cap == 0) return 0;
    out[0] = 0;
    if (!s || !*s) return 0;
    int n = MultiByteToWideChar(CP_UTF8, 0, s, -1, out, (int)cap);
    if (n <= 0) { out[0] = 0; return 0; }
    out[cap - 1] = 0;
    return (size_t)(n - 1);
}

// ============================================================================
// Exact Windows 11 Task Manager formatting
// ============================================================================

static int clamp_pct_i(double v) {
    if (!isfinite(v)) return 0;
    if (v < 0.0) v = 0.0;
    if (v > 100.0) v = 100.0;
    return (int)(v + 0.5);
}

static void fmt_pct_int(double v, char *out, size_t cap) {
    snprintf(out, cap, "%d%%", clamp_pct_i(v));
}

static void fmt_u32(uint32_t v, char *out, size_t cap) {
    if (!out || cap == 0) return;
    char tmp[12];
    int n = 0;
    do { tmp[n++] = (char)('0' + (v % 10u)); v /= 10u; } while (v);
    size_t o = 0;
    while (n > 0 && o + 1 < cap) out[o++] = tmp[--n];
    out[o] = 0;
}

// Small shared float+suffix formatters (keeps one printf format per precision in .rdata).
static __declspec(noinline) void fmt_f0s(double v, const char *suf, char *out, size_t cap) { snprintf(out, cap, "%.0f%s", v, suf); }
static __declspec(noinline) void fmt_f1s(double v, const char *suf, char *out, size_t cap) { snprintf(out, cap, "%.1f%s", v, suf); }
static __declspec(noinline) void fmt_f2s(double v, const char *suf, char *out, size_t cap) { snprintf(out, cap, "%.2f%s", v, suf); }
static __declspec(noinline) void fmt_gb_val(double gb, char *out, size_t cap) { fmt_f1s(gb, " GB", out, cap); }
static __declspec(noinline) void fmt_gb_pair(double a, double b, char *out, size_t cap) { snprintf(out, cap, "%.1f/%.1f GB", a, b); }
static __declspec(noinline) void fmt_pool(uint64_t bytes, char *out, size_t cap) {
    if (bytes >= 1024ULL * 1024 * 1024) fmt_gb_val((double)bytes / (1024.0 * 1024.0 * 1024.0), out, cap);
    else fmt_f0s((double)bytes / (1024.0 * 1024.0), " MB", out, cap);
}

static void fmt_u64_commas(uint64_t v, char *out, size_t cap) {
    char raw[32];
    int n = snprintf(raw, sizeof(raw), "%llu", (unsigned long long)v);
    if (n < 0) { out[0] = 0; return; }
    size_t o = 0;
    for (int i = 0; i < n && o + 1 < cap; i++) {
        if (i > 0 && (n - i) % 3 == 0) out[o++] = ',';
        if (o + 1 < cap) out[o++] = raw[i];
    }
    out[o] = 0;
}

static void fmt_f64_commas1(double v, char *out, size_t cap) {
    if (!isfinite(v) || v < 0.0) v = 0.0;
    double fl = floor(v);
    uint64_t whole = (uint64_t)fl;
    uint64_t frac = (uint64_t)((v - fl) * 10.0 + 0.5);
    if (frac >= 10) { whole += 1; frac = 0; }
    char wbuf[32];
    fmt_u64_commas(whole, wbuf, sizeof(wbuf));
    snprintf(out, cap, "%s.%llu", wbuf, (unsigned long long)frac);
}

static void fmt_ghz(double v, char *out, size_t cap) {
    if (!isfinite(v) || v <= 0.0) { scopy(out, cap, "0.00 GHz"); return; }
    fmt_f2s(v, " GHz", out, cap);
}

static void fmt_cache_kb(uint32_t kb, char *out, size_t cap) {
    if (kb == 0) { scopy(out, cap, "N/A"); return; }
    if (kb >= 1024) {
        double mb = (double)kb / 1024.0;
        fmt_f1s(mb, " MB", out, cap);
    } else {
        snprintf(out, cap, "%u KB", kb);
    }
}

static void fmt_uptime(uint64_t total_secs, char *out, size_t cap) {
    uint64_t days = total_secs / 86400u;
    uint64_t hours = (total_secs % 86400u) / 3600u;
    uint64_t mins = (total_secs % 3600u) / 60u;
    uint64_t secs = total_secs % 60u;
    snprintf(out, cap, "%llu:%02llu:%02llu:%02llu",
             (unsigned long long)days, (unsigned long long)hours,
             (unsigned long long)mins, (unsigned long long)secs);
}

static void fmt_cpu_time(double secs, char *out, size_t cap) {
    if (!isfinite(secs) || secs < 0.0) secs = 0.0;
    uint64_t s = (uint64_t)secs;
    uint64_t hours = s / 3600u;
    uint64_t mins = (s % 3600u) / 60u;
    uint64_t ss = s % 60u;
    snprintf(out, cap, "%llu:%02llu:%02llu",
             (unsigned long long)hours, (unsigned long long)mins, (unsigned long long)ss);
}

static void fmt_bytes_auto(uint64_t bytes, char *out, size_t cap) {
    const double KB = 1024.0, MB = KB * 1024.0, GB = MB * 1024.0, TB = GB * 1024.0;
    double b = (double)bytes;
    if (b >= TB) fmt_f1s(b / TB, " TB", out, cap);
    else if (b >= GB) fmt_f1s(b / GB, " GB", out, cap);
    else if (b >= MB) fmt_f1s(b / MB, " MB", out, cap);
    else if (b >= KB) fmt_f0s(b / KB, " KB", out, cap);
    else snprintf(out, cap, "%llu B", (unsigned long long)bytes);
}

static void fmt_bytes_gb_decimal(uint64_t bytes, char *out, size_t cap) {
    double gb = (double)bytes / (1024.0 * 1024.0 * 1024.0);
    if (gb >= 1024.0) fmt_f2s(gb / 1024.0, " TB", out, cap);
    else fmt_f0s(gb, " GB", out, cap);
}

static void fmt_disk_rate_auto(double bps, char *out, size_t cap) {
    if (!isfinite(bps) || bps < 0.0) bps = 0.0;
    double mb = bps / (1024.0 * 1024.0);
    if (bps >= 1024.0 * 1024.0 * 1024.0) fmt_f1s(bps / (1024.0 * 1024.0 * 1024.0), " GB/s", out, cap);
    else if (bps >= 1024.0 * 1024.0) fmt_f1s(mb, " MB/s", out, cap);
    else if (bps >= 102400.0 || bps < 50.0) fmt_f0s(bps / 1024.0, " KB/s", out, cap);
    else fmt_f1s(bps / 1024.0, " KB/s", out, cap);
}

// mode 0 = auto, 1 = Task Manager speed page, 2 = compact sidebar
static void fmt_net_common(double bps, int mode, char *out, size_t cap) {
    double bits = (isfinite(bps) && bps > 0.0) ? bps * 8.0 : 0.0;
    if (bits >= 1e9) { fmt_f1s(bits / 1e9, " Gbps", out, cap); return; }
    if (bits >= 1e6) {
        if (mode == 1 && bits >= 10e6) fmt_f0s(bits / 1e6, " Mbps", out, cap);
        else fmt_f1s(bits / 1e6, " Mbps", out, cap);
        return;
    }
    if (mode == 2) {
        if (bits >= 1e3) fmt_f0s(bits / 1e3, " Kbps", out, cap);
        else scopy(out, cap, "0 Kbps");
        return;
    }
    if (bits >= 100e3) fmt_f0s(bits / 1e3, " Kbps", out, cap);
    else if (bits >= 100.0) fmt_f1s(bits / 1e3, " Kbps", out, cap);
    else if (bits >= 1.0 || (mode == 1 && bits > 0.0)) fmt_f1s(bits / 1e3, " Kbps", out, cap);
    else scopy(out, cap, "0 Kbps");
}
static void fmt_net_rate_short(double bps, char *out, size_t cap) { fmt_net_common(bps, 2, out, cap); }
static void fmt_net_rate_auto(double bps, char *out, size_t cap) { fmt_net_common(bps, 0, out, cap); }

// Processes tab value formatters
static void fmt_proc_cpu(double pct, char *out, size_t cap) {
    if (!isfinite(pct) || pct < 0.05) { scopy(out, cap, "0%"); return; }
    if (pct > 100.0) pct = 100.0;
    fmt_f1s(pct, "%", out, cap);
}

static void fmt_proc_mem(uint64_t bytes, bool as_pct, uint64_t total_phys, char *out, size_t cap) {
    double mb = (double)bytes / (1024.0 * 1024.0);
    if (as_pct) {
        double pct = total_phys ? ((double)bytes / (double)total_phys * 100.0) : 0.0;
        if (mb < 0.05 || pct < 0.05) { scopy(out, cap, "0%"); return; }
        fmt_f1s(pct, "%", out, cap);
        return;
    }
    if (mb < 0.05) { scopy(out, cap, "0 MB"); return; }
    char nb[32];
    if (mb >= 1000.0) fmt_f64_commas1(mb, nb, sizeof(nb));
    else snprintf(nb, sizeof(nb), "%.1f", mb);
    snprintf(out, cap, "%s MB", nb);
}

static void fmt_proc_disk(double bps, char *out, size_t cap) {
    double mb = (isfinite(bps) && bps > 0.0) ? bps / (1024.0 * 1024.0) : 0.0;
    if (mb < 0.05 && bps < 0.05 * 1024.0 * 1024.0) { scopy(out, cap, "0 MB/s"); return; }
    if (mb >= 1000.0) {
        char nb[32]; fmt_f64_commas1(mb, nb, sizeof(nb));
        snprintf(out, cap, "%s MB/s", nb);
    } else {
        fmt_f1s(mb, " MB/s", out, cap);
    }
}

static void fmt_proc_net(double bps, char *out, size_t cap) {
    // Without administrator rights Windows gives no per-process traffic: a dash, never a zero.
    if (!tm_netflow_on()) { scopy(out, cap, "\xe2\x80\x94"); return; }
    double mbps = (isfinite(bps) && bps > 0.0) ? bps * 8.0 / 1e6 : 0.0;
    if (mbps < 0.05) { scopy(out, cap, "0 Mbps"); return; }
    fmt_f1s(mbps, " Mbps", out, cap);
}

// Per-column "percentage" mode: part * num_scale / whole * 100, clamped to 0..100.
static void fmt_proc_share_pct(double part, double whole, double num_scale, char *out, size_t cap) {
    double pct = (isfinite(part) && isfinite(whole) && whole > 0.0 && part > 0.0)
        ? part * num_scale / whole * 100.0 : 0.0;
    if (!isfinite(pct) || pct < 0.05) { scopy(out, cap, "0%"); return; }
    if (pct > 100.0) pct = 100.0;
    fmt_f1s(pct, "%", out, cap);
}



static int heat_from(double v, double t0, double t1, double t2, double t3) {
    if (!isfinite(v) || v < t0) return 0;
    if (v < t1) return 1;
    if (v < t2) return 2;
    if (v < t3) return 3;
    return 4;
}
static int heat_cpu(double pct) { return heat_from(pct, 0.5, 5.0, 20.0, 50.0); }
static int heat_mem_mb(double mb) { return heat_from(mb, 100.0, 350.0, 1000.0, 2500.0); }
static int heat_disk_mbs(double mbs) { return heat_from(mbs, 0.1, 5.0, 25.0, 100.0); }
static int heat_net_mbps(double mbps) { return heat_from(mbps, 0.1, 5.0, 25.0, 100.0); }
static int heat_gpu(double pct) { return heat_cpu(pct); }

static const char *proc_status_str(uint32_t status) {
    switch (status) {
        case 1: return "Suspended";
        case 2: return "Not responding";
        default: return "Running";
    }
}

// ============================================================================
// Options, records, snapshot
// ============================================================================

typedef struct TmOpt {
    int32_t proc_sort_col, proc_sort_asc;
    int32_t group_by_type, update_speed_ms;
    int32_t always_on_top, active_tab;
    int32_t detail_sort_col, detail_sort_asc;
    int32_t svc_sort_col, svc_sort_asc;
    int32_t startup_sort_col, startup_sort_asc;
    int32_t user_sort_col, user_sort_asc;
    int32_t hist_sort_col, hist_sort_asc;
    int32_t search_x, search_w;
    int32_t show_full_user, show_all_hist, show_values;
    int32_t show_kernel_times, show_logical_cpu;
    int32_t minimize_on_use, hide_minimized;
    bool mem_values, disk_values, net_values;
    uint32_t svc_highlight_pid;
    char search[128];
    uint64_t expanded_grps[64];
    uint32_t expanded_users[TM_MAX_USERS];
} TmOpt;

typedef struct TmProc {
    uint32_t pid, ppid, session_id;
    uint64_t create_time;
    int64_t  cpu_time_100ns;
    uint32_t threads, handles;
    int32_t  base_priority;
    uint32_t status;          // 0 Running, 1 Suspended, 2 Not responding
    uint32_t status_flags;    // bit0 efficiency, bit1 suspended
    uint32_t priority_class;  // 0 Realtime .. 5 Low
    uint32_t is_app;
    uint32_t section_id;
    uint32_t icon_slot;
    uint32_t exe_icon_slot;
    uint32_t is_uwp;
    uint32_t gdi_objects, user_objects;
    double   cpu_pct;
    uint64_t mem_private, mem_ws, mem_peak_ws, mem_commit;
    uint64_t paged_pool, nonpaged_pool, page_faults, page_faults_delta;
    uint64_t io_reads, io_writes, io_other;
    uint64_t io_read_bytes, io_write_bytes, io_other_bytes;
    uint64_t mem_ws_delta;
    double   disk_bps, net_bps, gpu_pct;
    char name[64];
    char display[96];
    char pkg[96];
    char pkg_desc[96];
    char win_title[128];
    char desc[96];
    char pub[64];
    char exe_path[260];
    char user[64];
    char arch[12];
    char gpu_engine[32];
} TmProc;

typedef struct TmGroup {
    uint64_t group_id;
    uint32_t section_id, is_app, count;
    uint32_t primary_pid, primary_proc;
    uint32_t icon_slot, status, status_flags, priority_class, expanded;
    double   cpu_pct;
    uint64_t mem_private;
    double   disk_bps, net_bps, gpu_pct;
    uint16_t members[TM_MAX_GROUP_MEMBERS];
    char title[96];
    char exe_name[64];
    char gpu_engine[32];
    char desc[96];
} TmGroup;

typedef struct TmProcRow {
    uint8_t  kind;         // 0 section header, 1 group row, 2 child row
    uint8_t  expanded;
    uint8_t  section_id;
    uint8_t  heat_cpu, heat_mem, heat_disk, heat_net, heat_gpu;
    uint16_t child_count;
    uint16_t icon_slot;
    uint16_t status_flags;
    uint32_t pid;
    uint64_t group_id;
    int32_t  group_idx;
    int32_t  proc_idx;
} TmProcRow;

typedef struct TmDetailRow {
    int32_t proc_idx;
} TmDetailRow;

typedef struct TmService {
    uint32_t orig_idx;
    uint32_t pid;
    uint8_t  status;       // 0 Stopped, 1 Running, 2 Paused, 3 Pending
    char name[80];
    char desc[160];        // display name (also used as service description)
    char status_s[20];
    char group[48];
} TmService;

typedef struct TmSvcRow { int32_t idx; } TmSvcRow;

typedef struct TmStartup {
    uint32_t orig_idx;
    uint32_t enabled;
    uint32_t impact;       // 0 Not measured, 1 Low, 2 Medium, 3 High
    uint32_t icon_slot;
    uint32_t source;       // 0 Registry, 1 Folder, 2 Packaged
    uint32_t reg_hkcu;
    uint32_t reg_wow64;
    uint32_t reg_runonce;
    bool is_hklm;
    char name[128];
    char publisher[128];
    char type[24];
    char cmdline[512];
    wchar_t reg_name[128];
    wchar_t reg_path[384];
} TmStartup;
typedef struct TmStartupRow { int32_t idx; } TmStartupRow;

typedef struct TmUser {
    uint32_t session_id;
    char user[64];
    char domain[64];
    char state[24];
    char session_name[64];
    char client[128];
    double cpu_pct, disk_bps, net_bps, gpu_pct;
    uint64_t mem_bytes;
} TmUser;
typedef struct TmUserRow { uint8_t kind; uint8_t expanded; uint32_t ref; int32_t proc_idx; } TmUserRow; // kind 0 user(ref=user idx), 1 proc(proc_idx)

typedef struct TmHist {
    char name[128];
    char account[96];
    double cpu_secs;
    uint64_t net_bytes, metered_bytes, tile_updates, downloads_bytes;
    uint8_t is_uwp;
    uint32_t icon_slot;
} TmHist;
typedef struct TmHistRow { int32_t idx; } TmHistRow;

typedef struct TmDisk {
    uint32_t index;
    char letters[24];
    char model[96];
    char disk_type[24];
    uint64_t capacity_bytes, formatted_bytes;
    uint8_t is_system, has_page_file;
    double read_bps, write_bps, active_pct, avg_resp_ms;
    double scale_bps;
    float h_active[TM_HIST_LEN_];
    float h_read_raw[TM_HIST_LEN_];
    float h_write_raw[TM_HIST_LEN_];
} TmDisk;

static void fmt_disk_title(const TmDisk *d, char *out, size_t cap) {
    char num[16];
    fmt_u32(d->index, num, sizeof(num));
    if (d->letters[0]) snprintf(out, cap, "Disk %s (%s)", num, d->letters);
    else snprintf(out, cap, "Disk %s", num);
}

typedef struct TmNet {
    uint64_t luid;
    uint8_t is_wifi, is_up;
    int32_t signal_pct; // -1 unknown
    uint64_t link_speed_bps;
    uint64_t in_octets, out_octets;
    double send_bps, recv_bps;
    double scale_kbps;
    float h_recv_raw[TM_HIST_LEN_];
    float h_send_raw[TM_HIST_LEN_];
    char name[96];
    char adapter[160];
    char ssid[64];
    char conn_type[32];
    char ipv4[48];
    char ipv6[64];
    char dns_suffix[128];
    char mac[24];
} TmNet;

typedef struct TmGpu {
    uint32_t index;
    uint64_t luid;
    uint64_t ded_total, shared_total, ded_used, shared_used;
    double util_pct;
    int32_t temp_c; // -1 unavailable
    uint32_t eng_count;
    double eng_pct[4];
    float h_util[TM_HIST_LEN_];
    float h_eng[4][TM_HIST_LEN_];
    float h_ded_raw[TM_HIST_LEN_];
    float h_shr_raw[TM_HIST_LEN_];
    char name[128];
    char driver_ver[32];
    char driver_date[24];
    char location[128];
    char dx_ver[32];
    char eng_name[4][24];
} TmGpu;

typedef struct TmSnap {
    uint64_t seq;
    uint64_t grid_offset;
    // CPU perf
    double cpu_total, cpu_kernel, cpu_ghz, cpu_base_ghz;
    uint32_t cpu_logical, cpu_cores, cpu_sockets, cpu_numa;
    uint32_t l1_kb, l2_kb, l3_kb;
    uint8_t  cpu_virt;
    uint32_t total_threads, total_handles;
    uint64_t uptime_sec;
    char cpu_brand[128];
    char os_version[128];
    uint32_t os_build;
    uint8_t  hags_state; // 0 absent/unknown, 1 Off, 2 On
    float h_cpu[TM_HIST_LEN_];
    float h_cpu_kernel[TM_HIST_LEN_];
    float h_core[TM_MAX_CORES][TM_HIST_LEN_];
    // Memory perf
    uint64_t mem_total, mem_avail, mem_in_use, mem_modified, mem_standby, mem_free;
    uint64_t mem_cached, mem_compressed, mem_committed, mem_commit_limit;
    uint64_t mem_paged_pool, mem_nonpaged_pool;
    uint64_t mem_installed, mem_hw_reserved;
    uint32_t mem_speed_mts, mem_slots_used, mem_slots_total;
    char mem_type[16];
    char mem_form_factor[24];
    float h_mem[TM_HIST_LEN_];
    float mem_comp[4];
    // IO
    TmDisk disks[TM_MAX_DISKS];
    uint32_t disk_count;
    TmNet nets[TM_MAX_NETS];
    uint32_t net_count;
    TmGpu gpus[TM_MAX_GPUS];
    uint32_t gpu_count;
    double disk_total_pct, net_total_pct, gpu_total_pct;
    // Processes
    TmProc procs[TM_MAX_PROCS];
    uint32_t proc_count;
    TmGroup groups[TM_MAX_GROUPS];
    uint32_t group_count;
    TmProcRow proc_rows[TM_MAX_PROC_ROWS];
    uint32_t proc_row_count;
    uint32_t sec_item_count[3]; // per section top-level item count after filter
    uint32_t apps_count, bg_count, win_count;
    uint32_t proc_total_filtered;
    TmDetailRow detail_rows[TM_MAX_DETAILS];
    uint32_t detail_count;
    // Services (rows reference g_s.svc_all)
    uint32_t svc_total;
    TmSvcRow svc_rows[TM_MAX_SVC_ROWS];
    uint32_t svc_count;
    // Startup (rows reference g_s.startup_all)
    uint32_t startup_total;
    TmStartupRow startup_rows[TM_MAX_STARTUP_ROWS];
    uint32_t startup_count;
    uint64_t last_bios_ms;
    uint8_t  has_bios_ms;
    // Users
    TmUser users[TM_MAX_USERS];
    uint32_t user_total;
    TmUserRow user_rows[TM_MAX_USER_ROWS];
    uint32_t user_row_count;
    // App history
    TmHist history[TM_MAX_HISTORY];
    uint32_t hist_total;
    TmHistRow hist_rows[TM_MAX_HIST_ROWS];
    uint32_t hist_count;
    char history_since[96];
} TmSnap;

// Snapshot buffers are reference-counted so a thread that pins a snapshot in tm_snap_begin()
// keeps reading an immutable, never-reused buffer until its next tm_snap_begin() call.
// refs = pins + (published ? 1) + (sampler staging ? 1) + (setter scratch ? 1).
typedef struct TmSnapAlloc {
    atomic_int refs;
    TmSnap snap;
} TmSnapAlloc;

#define TM_SNAP_POOL_MAX 128

static TmSnapAlloc *snap_alloc_of(TmSnap *s) {
    return s ? (TmSnapAlloc *)((char *)s - offsetof(TmSnapAlloc, snap)) : NULL;
}

// ============================================================================
// Globals
// ============================================================================

static SRWLOCK g_lock = SRWLOCK_INIT;       // guards g_opt + setter rebuild serialization
static SRWLOCK g_snap_lock = SRWLOCK_INIT;  // guards g_ui_ptr publication / reads
static SRWLOCK g_aux_lock = SRWLOCK_INIT;   // guards lazy g_s.svc_all / g_s.startup_all
static TmService *aux_svcs(uint32_t *count);
static TmStartup *aux_startups(uint32_t *count);
static void refresh_services(void);
static void ensure_services_loaded(void);
static int64_t ensure_svcs_goto_action(uint32_t pid);
static void expand_env_w(const wchar_t *in, wchar_t *out, DWORD out_chars);
static const char *uwp_display_from_pfn(const char *pfn, char *clean, size_t cap);
static TmSnap *g_snap_a = NULL;
static TmSnap *g_snap_b = NULL;
static TmSnap *g_snap_c = NULL; // setter scratch buffer (held under g_lock exclusive)
static TmSnapAlloc *g_pool[TM_SNAP_POOL_MAX];
static uint32_t g_pool_count = 0; // guarded by g_lock exclusive
static _Atomic(TmSnap *) g_ui_ptr = NULL;
static TmSnap *g_back = NULL; // owned by sampler thread
static __declspec(thread) TmSnap *tls_snap = NULL; // thread pin (ref held until next tm_snap_begin)
static atomic_uint_fast64_t g_gen = 1;
static atomic_uint_fast64_t g_opt_ver = 0;
static TmOpt g_opt;
static atomic_int g_show_values = 0;
static atomic_int g_show_full_user = 0;
static atomic_int g_mem_values = 1;
static atomic_int g_disk_values = 1;
static atomic_int g_net_values = 1;
static uint64_t g_host = 0;

// Caller must hold g_lock exclusively.
static TmSnap *snap_new_locked(void) {
    if (g_pool_count >= TM_SNAP_POOL_MAX) return NULL;
    TmSnapAlloc *a = (TmSnapAlloc *)calloc(1, sizeof(TmSnapAlloc));
    if (!a) return NULL;
    atomic_store_explicit(&a->refs, 1, memory_order_relaxed);
    g_pool[g_pool_count++] = a;
    return &a->snap;
}

// Caller must hold g_lock exclusively. Returns a buffer with refs=1 for a writer role.
static TmSnap *snap_take_free_locked(void) {
    for (uint32_t i = 0; i < g_pool_count; i++) {
        TmSnapAlloc *a = g_pool[i];
        int expected = 0;
        if (atomic_load_explicit(&a->refs, memory_order_acquire) == 0 &&
            atomic_compare_exchange_strong_explicit(&a->refs, &expected, 1, memory_order_acq_rel, memory_order_relaxed)) {
            return &a->snap;
        }
    }
    return snap_new_locked();
}

// Caller holds g_lock exclusive + g_snap_lock exclusive. Transitions old_pub from published
// ownership to new_role ownership if unpinned, otherwise drops the published ref.
static TmSnap *snap_unpublish_locked(TmSnap *old_pub) {
    if (!old_pub) return NULL;
    TmSnapAlloc *oa = snap_alloc_of(old_pub);
    int expected = 1;
    if (atomic_compare_exchange_strong_explicit(&oa->refs, &expected, 1, memory_order_acq_rel, memory_order_relaxed)) {
        return old_pub; // ownership transferred from published to the writer's new role
    }
    atomic_fetch_sub_explicit(&oa->refs, 1, memory_order_acq_rel); // drop published ref; pins remain
    return snap_take_free_locked();
}

static void opt_defaults(TmOpt *o) {
    memset(o, 0, sizeof(*o));
    o->proc_sort_col = 0;
    o->proc_sort_asc = 1;
    o->group_by_type = 1;
    o->update_speed_ms = 1000;
    o->mem_values = true;
    o->disk_values = true;
    o->net_values = true;
    o->svc_highlight_pid = 0;
    o->detail_sort_col = 0; o->detail_sort_asc = 1;
    o->svc_sort_col = 0; o->svc_sort_asc = 1;
    o->startup_sort_col = 0; o->startup_sort_asc = 1;
    o->user_sort_col = 0; o->user_sort_asc = 1;
    o->hist_sort_col = 1; o->hist_sort_asc = 0;
    // The signed-in user's row on Users starts open.
    DWORD session = 0;
    if (ProcessIdToSessionId(GetCurrentProcessId(), &session)) o->expanded_users[0] = session;
}

static bool expanded_group_has(const TmOpt *o, uint64_t gid) {
    if (!gid) return false;
    for (int i = 0; i < 64; i++) if (o->expanded_grps[i] == gid) return true;
    return false;
}
static void expanded_group_toggle(TmOpt *o, uint64_t gid) {
    if (!gid) return;
    for (int i = 0; i < 64; i++) {
        if (o->expanded_grps[i] == gid) { o->expanded_grps[i] = 0; return; }
    }
    for (int i = 0; i < 64; i++) {
        if (o->expanded_grps[i] == 0) { o->expanded_grps[i] = gid; return; }
    }
    o->expanded_grps[63] = gid;
}
static void expanded_group_add(TmOpt *o, uint64_t gid) {
    if (!gid || expanded_group_has(o, gid)) return;
    for (int i = 0; i < 64; i++) {
        if (o->expanded_grps[i] == 0) { o->expanded_grps[i] = gid; return; }
    }
    o->expanded_grps[63] = gid;
}
static bool expanded_user_has(const TmOpt *o, uint32_t sid) {
    for (int i = 0; i < TM_MAX_USERS; i++) if (o->expanded_users[i] == sid && sid != 0) return true;
    return false;
}
static void expanded_user_toggle(TmOpt *o, uint32_t sid) {
    if (!sid) return;
    for (int i = 0; i < TM_MAX_USERS; i++) {
        if (o->expanded_users[i] == sid) { o->expanded_users[i] = 0; return; }
    }
    for (int i = 0; i < TM_MAX_USERS; i++) {
        if (o->expanded_users[i] == 0) { o->expanded_users[i] = sid; return; }
    }
    o->expanded_users[TM_MAX_USERS - 1] = sid;
}

// ============================================================================
// View rebuild (pure function of snapshot raw arrays + options)
// ============================================================================

static double dbl_cmp(double a, double b) {
    if (!isfinite(a)) a = 0.0;
    if (!isfinite(b)) b = 0.0;
    return (a > b) - (a < b);
}

static void fnv1a_key(const char *key, uint64_t *out) {
    uint64_t h = 1469598103934665603ULL;
    for (const unsigned char *p = (const unsigned char *)key; *p; p++) {
        h ^= (uint64_t)*p;
        h *= 1099511628211ULL;
    }
    if (!h) h = 1;
    *out = h;
}

static bool is_core_windows_name_lower(const char *ln) {
    static const char *names[] = {
        "system", "registry", "smss.exe", "csrss.exe", "wininit.exe", "services.exe",
        "lsass.exe", "winlogon.exe", "dwm.exe", "memory compression",
        "memcompression", "system interrupts", "secure system",
        "system idle process", "conhost.exe",
        "aggregatorhost.exe", "defenderaiplatformhost.exe", "defendersessionhelper.exe",
        "sihost.exe", "taskhostw.exe", "spoolsv.exe",
        "openconsole.exe", "searchindexer.exe", "svchost.exe", "explorer.exe"
    };
    for (size_t i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
        if (strcmp(ln, names[i]) == 0) return true;
    }
    return false;
}

static bool is_generic_desc(const char *desc) {
    if (!desc || !desc[0]) return true;
    static const char *generic[] = {
        ".NET Host", "Java(TM) Platform SE binary", "OpenJDK Platform binary",
        "Python", "Node.js JavaScript Runtime", "Electron",
        "Windows Command Processor", "Console Window Host"
    };
    for (size_t i = 0; i < sizeof(generic) / sizeof(generic[0]); i++) {
        if (_stricmp(desc, generic[i]) == 0) return true;
    }
    return false;
}

static bool is_keep_separate_exe(const char *lower_name) {
    return strcmp(lower_name, "svchost.exe") == 0 || strcmp(lower_name, "dllhost.exe") == 0 ||
           strcmp(lower_name, "conhost.exe") == 0 || strcmp(lower_name, "runtimebroker.exe") == 0 ||
           strcmp(lower_name, "bun.exe") == 0 || strcmp(lower_name, "node.exe") == 0 ||
           strcmp(lower_name, "python.exe") == 0 || strcmp(lower_name, "python3.exe") == 0 ||
           strcmp(lower_name, "pwsh.exe") == 0 || strcmp(lower_name, "powershell.exe") == 0 ||
           strcmp(lower_name, "cmd.exe") == 0 || strcmp(lower_name, "mesh.exe") == 0 ||
           strcmp(lower_name, "ffmpeg.exe") == 0 || strcmp(lower_name, "cua-driver.exe") == 0 ||
           strcmp(lower_name, "rustc.exe") == 0 || strcmp(lower_name, "cargo.exe") == 0 ||
           strcmp(lower_name, "rust-lld.exe") == 0 || strcmp(lower_name, "wmiprvse.exe") == 0;
}

static void friendly_group_title(const TmProc *p, char *out, size_t cap) {
    if (p->pkg_desc[0]) { scopy(out, cap, p->pkg_desc); return; }
    if (_stricmp(p->name, "msedgewebview2.exe") == 0 || _stricmp(p->desc, "Microsoft Edge WebView2") == 0) { scopy(out, cap, "WebView2 Manager"); return; }
    if (p->is_app) {
        if (p->desc[0]) {
            if (_stricmp(p->desc, "Steam Client WebHelper") == 0) { scopy(out, cap, "Steam"); return; }
            if (!is_generic_desc(p->desc)) { scopy(out, cap, p->desc); return; }
        }
        if (p->display[0]) { scopy(out, cap, p->display); return; }
        if (p->desc[0]) { scopy(out, cap, p->desc); return; }
        scopy(out, cap, p->name);
        return;
    }
    if (p->display[0]) scopy(out, cap, p->display);
    else if (p->desc[0]) scopy(out, cap, p->desc);
    else scopy(out, cap, p->name);
}

static int detail_cmdline_cmp(const TmProc *a, const TmProc *b);

static int cmp_groups(const TmSnap *s, const TmOpt *o, uint32_t ai, uint32_t bi) {
    const TmGroup *a = &s->groups[ai];
    const TmGroup *b = &s->groups[bi];
    int ord = 0;
    switch (o->proc_sort_col) {
        case 0: ord = ci_cmp(a->title, b->title); break;
        case 1: ord = ci_cmp(proc_status_str(a->status), proc_status_str(b->status)); break;
        case 2: ord = (int)dbl_cmp(a->cpu_pct, b->cpu_pct); break;
        case 3: ord = (a->mem_private > b->mem_private) - (a->mem_private < b->mem_private); break;
        case 4: ord = (int)dbl_cmp(a->disk_bps, b->disk_bps); break;
        case 5: ord = (int)dbl_cmp(a->net_bps, b->net_bps); break;
        case 6: ord = (int)dbl_cmp(a->gpu_pct, b->gpu_pct); break;
        case 7: ord = ci_cmp(a->gpu_engine, b->gpu_engine); break;
        case 8: ord = (a->primary_pid > b->primary_pid) - (a->primary_pid < b->primary_pid); break;
        case 9: {
            const TmProc *pa = (a->primary_proc < s->proc_count) ? &s->procs[a->primary_proc] : NULL;
            const TmProc *pb = (b->primary_proc < s->proc_count) ? &s->procs[b->primary_proc] : NULL;
            ord = ci_cmp(pa ? pa->pub : "", pb ? pb->pub : "");
            break;
        }
        case 10: ord = ci_cmp(a->exe_name, b->exe_name); break;
        case 11: {
            const TmProc *pa = (a->primary_proc < s->proc_count) ? &s->procs[a->primary_proc] : NULL;
            const TmProc *pb = (b->primary_proc < s->proc_count) ? &s->procs[b->primary_proc] : NULL;
            if (pa && pb) ord = detail_cmdline_cmp(pa, pb);
            else if (pa) ord = 1;
            else if (pb) ord = -1;
            else ord = 0;
            break;
        }
        default: ord = 0; break;
    }
    if (!o->proc_sort_asc) ord = -ord;
    if (ord == 0) ord = ci_cmp(a->title, b->title);
    if (ord == 0) ord = (a->primary_pid > b->primary_pid) - (a->primary_pid < b->primary_pid);
    return ord;
}

static void shell_sort_group_ids(const TmSnap *s, const TmOpt *o, uint32_t *arr, uint32_t n) {
    for (uint32_t gap = n / 2; gap > 0; gap /= 2) {
        for (uint32_t i = gap; i < n; i++) {
            uint32_t v = arr[i];
            uint32_t j = i;
            while (j >= gap && cmp_groups(s, o, arr[j - gap], v) > 0) {
                arr[j] = arr[j - gap];
                j -= gap;
            }
            arr[j] = v;
        }
    }
}

static int cmp_child_procs(const TmSnap *s, const TmOpt *o, int32_t ai, int32_t bi) {
    const TmProc *a = &s->procs[ai];
    const TmProc *b = &s->procs[bi];
    int ord = 0;
    switch (o->proc_sort_col) {
        case 0: ord = ci_cmp(a->display, b->display); break;
        case 1: ord = ci_cmp(proc_status_str(a->status), proc_status_str(b->status)); break;
        case 2: ord = (int)dbl_cmp(a->cpu_pct, b->cpu_pct); break;
        case 3: ord = (a->mem_private > b->mem_private) - (a->mem_private < b->mem_private); break;
        case 4: ord = (int)dbl_cmp(a->disk_bps, b->disk_bps); break;
        case 5: ord = (int)dbl_cmp(a->net_bps, b->net_bps); break;
        case 6: ord = (int)dbl_cmp(a->gpu_pct, b->gpu_pct); break;
        case 7: ord = ci_cmp(a->gpu_engine, b->gpu_engine); break;
        case 8: ord = (a->pid > b->pid) - (a->pid < b->pid); break;
        case 9: ord = ci_cmp(a->pub, b->pub); break;
        case 10: ord = ci_cmp(a->name, b->name); break;
        case 11: ord = detail_cmdline_cmp(a, b); break;
        default: ord = 0; break;
    }
    if (!o->proc_sort_asc) ord = -ord;
    if (ord == 0) ord = ci_cmp(a->display, b->display);
    if (ord == 0) ord = (a->pid > b->pid) - (a->pid < b->pid);
    return ord;
}

static bool proc_matches_query(const TmProc *p, const char *q, int32_t q_pid) {
    if (!q[0]) return true;
    if (q_pid >= 0 && (int32_t)p->pid == q_pid) return true;
    return ci_contains(p->name, q) || ci_contains(p->display, q) || ci_contains(p->win_title, q) ||
           ci_contains(p->desc, q) || ci_contains(p->pub, q) || ci_contains(p->user, q) ||
           ci_contains(p->exe_path, q);
}

static void proc_row_heats_from_proc(const TmProc *p, TmProcRow *r) {
    double mb = (double)p->mem_private / (1024.0 * 1024.0);
    double dmb = p->disk_bps / (1024.0 * 1024.0);
    double nmbps = p->net_bps * 8.0 / 1e6;
    r->heat_cpu = (uint8_t)heat_cpu(p->cpu_pct);
    r->heat_mem = (uint8_t)heat_mem_mb(mb);
    r->heat_disk = (uint8_t)heat_disk_mbs(dmb);
    r->heat_net = (uint8_t)heat_net_mbps(nmbps);
    r->heat_gpu = (uint8_t)heat_gpu(p->gpu_pct);
}

static void proc_row_heats_from_group(const TmGroup *g, TmProcRow *r) {
    double mb = (double)g->mem_private / (1024.0 * 1024.0);
    double dmb = g->disk_bps / (1024.0 * 1024.0);
    double nmbps = g->net_bps * 8.0 / 1e6;
    r->heat_cpu = (uint8_t)heat_cpu(g->cpu_pct);
    r->heat_mem = (uint8_t)heat_mem_mb(mb);
    r->heat_disk = (uint8_t)heat_disk_mbs(dmb);
    r->heat_net = (uint8_t)heat_net_mbps(nmbps);
    r->heat_gpu = (uint8_t)heat_gpu(g->gpu_pct);
}

static void append_group_children(TmSnap *s, const TmOpt *o, uint32_t gidx, uint32_t sec) {
    const TmGroup *g = &s->groups[gidx];
    uint32_t mcount = g->count < TM_MAX_GROUP_MEMBERS ? g->count : TM_MAX_GROUP_MEMBERS;
    int32_t kids[TM_MAX_GROUP_MEMBERS];
    for (uint32_t m = 0; m < mcount; m++) kids[m] = (int32_t)g->members[m];
    // insertion sort children by current proc sort
    for (uint32_t m = 1; m < mcount; m++) {
        int32_t v = kids[m];
        uint32_t j = m;
        while (j > 0 && cmp_child_procs(s, o, kids[j - 1], v) > 0) {
            kids[j] = kids[j - 1];
            j--;
        }
        kids[j] = v;
    }
    for (uint32_t m = 0; m < mcount && s->proc_row_count < TM_MAX_PROC_ROWS; m++) {
        const TmProc *p = &s->procs[kids[m]];
        TmProcRow *cr = &s->proc_rows[s->proc_row_count++];
        memset(cr, 0, sizeof(*cr));
        cr->kind = 2;
        cr->section_id = (uint8_t)sec;
        cr->group_idx = (int32_t)gidx;
        cr->proc_idx = kids[m];
        cr->icon_slot = (uint16_t)p->icon_slot;
        cr->status_flags = (uint16_t)p->status_flags;
        cr->pid = p->pid;
        cr->group_id = g->group_id;
        proc_row_heats_from_proc(p, cr);
    }
}

static void push_group_row(TmSnap *s, const TmOpt *o, uint32_t gidx, uint32_t sec, bool expanded) {
    const TmGroup *g = &s->groups[gidx];
    TmProcRow *row = &s->proc_rows[s->proc_row_count++];
    memset(row, 0, sizeof(*row));
    row->kind = 1;
    row->expanded = expanded ? 1 : 0;
    row->section_id = (uint8_t)sec;
    row->group_idx = (int32_t)gidx;
    row->proc_idx = g->primary_proc;
    row->child_count = (uint16_t)(g->count > 65535u ? 65535u : ((g->count == 1u && sec != 0u) ? 0u : g->count));
    row->icon_slot = (uint16_t)g->icon_slot;
    row->status_flags = (uint16_t)g->status_flags;
    row->pid = g->primary_pid;
    row->group_id = g->group_id;
    proc_row_heats_from_group(g, row);
    if (expanded) append_group_children(s, o, gidx, sec);
}

static void section_title(const TmSnap *s, int sec, char *out, size_t cap) {
    switch (sec) {
        case 0: snprintf(out, cap, "Apps (%u)", s->sec_item_count[0]); break;
        case 1: snprintf(out, cap, "Background processes (%u)", s->sec_item_count[1]); break;
        default: snprintf(out, cap, "Windows processes (%u)", s->sec_item_count[2]); break;
    }
}

static int detail_cmdline_cmp(const TmProc *a, const TmProc *b) {
    char ca[512], cb[512];
    ca[0] = cb[0] = 0;
    if (a->pid > 0) tm_meta_get_info(a->pid, NULL, 0, NULL, 0, NULL, 0, ca, sizeof(ca), NULL, 0);
    if (b->pid > 0) tm_meta_get_info(b->pid, NULL, 0, NULL, 0, NULL, 0, cb, sizeof(cb), NULL, 0);
    return ci_cmp(ca, cb);
}

static int cmp_detail_procs(const TmSnap *s, const TmOpt *o, int32_t ai, int32_t bi) {
    const TmProc *a = &s->procs[ai];
    const TmProc *b = &s->procs[bi];
    int ord = 0;
    switch (o->detail_sort_col) {
        case 0: ord = ci_cmp(a->name, b->name); break;
        case 1: ord = (a->pid > b->pid) - (a->pid < b->pid); break;
        case 2: ord = ci_cmp(proc_status_str(a->status), proc_status_str(b->status)); break;
        case 3: ord = ci_cmp(a->user, b->user); break;
        case 4: ord = (int)dbl_cmp(a->cpu_pct, b->cpu_pct); break;
        case 5: ord = (a->mem_private > b->mem_private) - (a->mem_private < b->mem_private); break;
        case 6: ord = ci_cmp(a->arch, b->arch); break;
        case 7: ord = ci_cmp(a->desc, b->desc); break;
        case 8: ord = (a->priority_class > b->priority_class) - (a->priority_class < b->priority_class); break;
        case 9: ord = (a->threads > b->threads) - (a->threads < b->threads); break;
        case 10: ord = (a->handles > b->handles) - (a->handles < b->handles); break;
        case 11: ord = detail_cmdline_cmp(a, b); break;
        case 12: ord = (a->io_reads > b->io_reads) - (a->io_reads < b->io_reads); break;
        case 13: ord = (a->io_writes > b->io_writes) - (a->io_writes < b->io_writes); break;
        case 14: ord = (a->session_id > b->session_id) - (a->session_id < b->session_id); break;
        case 15: ord = (int)dbl_cmp((double)a->cpu_time_100ns, (double)b->cpu_time_100ns); break;
        case 16: ord = (a->mem_commit > b->mem_commit) - (a->mem_commit < b->mem_commit); break;
        case 17: ord = (a->paged_pool > b->paged_pool) - (a->paged_pool < b->paged_pool); break;
        case 18: ord = (a->nonpaged_pool > b->nonpaged_pool) - (a->nonpaged_pool < b->nonpaged_pool); break;
        case 19: ord = ci_cmp(a->exe_path, b->exe_path); break;
        default: ord = ci_cmp(a->name, b->name); break;
    }
    if (!o->detail_sort_asc) ord = -ord;
    if (ord == 0) ord = (a->pid > b->pid) - (a->pid < b->pid);
    return ord;
}

static __declspec(noinline) const char *prep_query(const TmOpt *o, char *q, size_t cap) {
    lower_copy(q, cap, o->search);
    size_t ql = strlen(q);
    while (ql > 0 && (q[ql - 1] == ' ' || q[ql - 1] == '\t')) q[--ql] = 0;
    char *qs = q;
    while (*qs == ' ' || *qs == '\t') qs++;
    return qs;
}

static int32_t query_pid_from(const char *qs) {
    if (!qs[0]) return -1;
    for (const char *p = qs; *p; p++) if (*p < '0' || *p > '9') return -1;
    return atoi(qs);
}

static void rebuild_proc_view(TmSnap *s, const TmOpt *o) {
    char q[128];
    const char *qs = prep_query(o, q, sizeof(q));
    int32_t q_pid = query_pid_from(qs);

    s->group_count = 0;
    s->proc_row_count = 0;
    s->sec_item_count[0] = s->sec_item_count[1] = s->sec_item_count[2] = 0;
    s->proc_total_filtered = 0;

    for (uint32_t i = 0; i < s->proc_count && i < TM_MAX_PROCS; i++) {
        const TmProc *p = &s->procs[i];
        if (p->pid == 0 || _stricmp(p->name, "Memory Compression") == 0) continue;
        if (!proc_matches_query(p, qs, q_pid)) continue;
        s->proc_total_filtered++;

        char ln[96];
        lower_copy(ln, sizeof(ln), p->name);
        char key[320];
        if (p->pkg[0]) {
            char lpkg[128];
            if (p->pkg_desc[0]) {
                lower_copy(lpkg, sizeof(lpkg), p->pkg_desc);
                snprintf(key, sizeof(key), "u|%s", lpkg);
            } else {
                lower_copy(lpkg, sizeof(lpkg), p->pkg);
                snprintf(key, sizeof(key), "u|%u|%s", p->session_id, lpkg);
            }
        } else if (p->section_id != 0 && !is_keep_separate_exe(ln) && _stricmp(p->name, "codex-windows-sandbox-service.exe") == 0) {
            scopy(key, sizeof(key), "u|chatgpt");
        } else if (p->section_id == 0) {
            char lexe[160];
            if (p->name[0]) lower_copy(lexe, sizeof(lexe), p->name);
            else lower_copy(lexe, sizeof(lexe), p->display);
            snprintf(key, sizeof(key), "a|%u|%s", p->session_id, lexe);
        } else if (is_keep_separate_exe(ln)) {
            snprintf(key, sizeof(key), "p|%u|%u|%s", p->section_id, p->pid, ln);
        } else {
            char lname[160];
            const char *nm = p->display[0] ? p->display : p->name;
            lower_copy(lname, sizeof(lname), nm);
            snprintf(key, sizeof(key), "b|%u|%u|%s", p->section_id, p->session_id, lname);
        }
        uint64_t gid = 0;
        fnv1a_key(key, &gid);

        int32_t gi = -1;
        for (uint32_t g = 0; g < s->group_count; g++) {
            if (s->groups[g].group_id == gid) { gi = (int32_t)g; break; }
        }
        if (gi < 0) {
            if (s->group_count >= TM_MAX_GROUPS) continue;
            gi = (int32_t)s->group_count++;
            TmGroup *g = &s->groups[gi];
            memset(g, 0, sizeof(*g));
            g->group_id = gid;
            g->section_id = p->section_id;
            g->is_app = p->is_app;
            g->primary_pid = p->pid;
            g->primary_proc = (int32_t)i;
            g->icon_slot = p->icon_slot;
            g->status = p->status;
            g->status_flags = p->status_flags;
            g->priority_class = p->priority_class;
            friendly_group_title(p, g->title, sizeof(g->title));
            scopy(g->exe_name, sizeof(g->exe_name), p->name);
            scopy(g->gpu_engine, sizeof(g->gpu_engine), p->gpu_engine);
            scopy(g->desc, sizeof(g->desc), p->desc);
            g->cpu_pct = p->cpu_pct;
            g->mem_private = p->mem_private;
            g->disk_bps = p->disk_bps;
            g->net_bps = p->net_bps;
            g->gpu_pct = p->gpu_pct;
            g->count = 1;
            g->members[0] = (uint16_t)i;
        } else {
            TmGroup *g = &s->groups[gi];
            if (g->count < TM_MAX_GROUP_MEMBERS) {
                g->members[g->count] = (uint16_t)i;
                g->count++;
            }
            g->cpu_pct += p->cpu_pct;
            if (g->cpu_pct > 100.0) g->cpu_pct = 100.0;
            g->mem_private += p->mem_private;
            g->disk_bps += p->disk_bps;
            g->net_bps += p->net_bps;
            g->gpu_pct += p->gpu_pct;
            if (g->gpu_pct > 100.0) g->gpu_pct = 100.0;
            if (p->pkg[0] && p->section_id < g->section_id) {
                g->section_id = p->section_id;
            }
            if (p->is_app && (!g->is_app || (p->win_title[0] && !s->procs[g->primary_proc].win_title[0]))) {
                g->is_app = 1;
                g->section_id = 0;
                g->primary_pid = p->pid;
                g->primary_proc = (int32_t)i;
                if (p->icon_slot != TM_ICON_DEFAULT_EXE) g->icon_slot = p->icon_slot;
                friendly_group_title(p, g->title, sizeof(g->title));
            } else if (p->pkg[0] && g->icon_slot == TM_ICON_DEFAULT_EXE && p->icon_slot != TM_ICON_DEFAULT_EXE) {
                g->icon_slot = p->icon_slot;
            }
            if (p->pkg[0] && p->pkg_desc[0] && _stricmp(g->title, p->pkg_desc) != 0) {
                scopy(g->title, sizeof(g->title), p->pkg_desc);
            }
            if (!g->gpu_engine[0] && p->gpu_engine[0]) scopy(g->gpu_engine, sizeof(g->gpu_engine), p->gpu_engine);
            if (p->status == 2) { g->status = 2; }
            g->status_flags |= p->status_flags;
            if (g->is_app && g->desc[0] == 0 && p->desc[0] && !is_generic_desc(p->desc)) {
                char nt[160];
                friendly_group_title(p, nt, sizeof(nt));
                scopy(g->title, sizeof(g->title), nt);
            }
        }
    }

    uint32_t order[TM_MAX_GROUPS];
    for (uint32_t g = 0; g < s->group_count; g++) order[g] = g;

    if (o->group_by_type && o->proc_sort_col == 0) {
        shell_sort_group_ids(s, o, order, s->group_count);
        for (int sec = 0; sec < 3; sec++) {
            uint32_t ids[TM_MAX_GROUPS];
            uint32_t n = 0;
            for (uint32_t k = 0; k < s->group_count; k++) {
                if (s->groups[order[k]].section_id == (uint32_t)sec) ids[n++] = order[k];
            }
            s->sec_item_count[sec] = n;
            bool show = (n > 0) || (qs[0] == 0);
            if (!show) continue;
            if (s->proc_row_count < TM_MAX_PROC_ROWS) {
                TmProcRow *hr = &s->proc_rows[s->proc_row_count++];
                memset(hr, 0, sizeof(*hr));
                hr->kind = 0;
                hr->section_id = (uint8_t)sec;
                hr->group_idx = -1;
                hr->proc_idx = -1;
                hr->child_count = (uint16_t)(n > 65535u ? 65535u : n);
            }
            for (uint32_t k = 0; k < n && s->proc_row_count + 1 < TM_MAX_PROC_ROWS; k++) {
                const TmGroup *g = &s->groups[ids[k]];
                bool expanded = o->group_by_type && g->count > 1 && expanded_group_has(o, g->group_id);
                push_group_row(s, o, ids[k], (uint32_t)sec, expanded);
            }
        }
    } else {
        shell_sort_group_ids(s, o, order, s->group_count);
        for (uint32_t k = 0; k < s->group_count; k++) {
            s->sec_item_count[s->groups[order[k]].section_id]++;
        }
        for (uint32_t k = 0; k < s->group_count && s->proc_row_count + 1 < TM_MAX_PROC_ROWS; k++) {
            uint32_t gidx = order[k];
            const TmGroup *g = &s->groups[gidx];
            bool expanded = g->count > 1 && expanded_group_has(o, g->group_id);
            push_group_row(s, o, gidx, g->section_id, expanded);
        }
    }
    s->apps_count = s->sec_item_count[0];
    s->bg_count = s->sec_item_count[1];
    s->win_count = s->sec_item_count[2];
    // Prioritize first 32 visible rows so visible icons load before hidden svchosts.
    uint32_t _pn = s->proc_row_count < 32u ? s->proc_row_count : 32u;
    for (uint32_t _k = _pn; _k > 0u; _k--) {
        uint32_t _rpid = s->proc_rows[_k - 1u].pid;
        if (_rpid > 4u) tm_meta_prioritize(_rpid);
    }
}

// -------- Details view (only rebuilt while the Details tab is visible) --------
static void rebuild_detail_view(TmSnap *s, const TmOpt *o) {
    char q[128];
    const char *qs = prep_query(o, q, sizeof(q));
    int32_t q_pid = query_pid_from(qs);
    s->detail_count = 0;
    int32_t dord[TM_MAX_DETAILS];
    uint32_t dn = 0;
    for (uint32_t i = 0; i < s->proc_count && i < TM_MAX_DETAILS; i++) {
        const TmProc *p = &s->procs[i];
        if (qs[0]) {
            bool match = (q_pid >= 0 && (int32_t)p->pid == q_pid) ||
                         ci_contains(p->name, qs) || ci_contains(p->desc, qs) ||
                         ci_contains(p->user, qs) || ci_contains(p->arch, qs) ||
                         ci_contains(p->pub, qs);
            if (!match && p->pid > 0) {
                char cmdbuf[512];
                cmdbuf[0] = 0;
                tm_meta_get_info(p->pid, NULL, 0, NULL, 0, NULL, 0, cmdbuf, sizeof(cmdbuf), NULL, 0);
                if (ci_contains(cmdbuf, qs)) match = true;
            }
            if (!match) continue;
        }
        dord[dn++] = (int32_t)i;
    }
    for (uint32_t i = 1; i < dn; i++) {
        int32_t v = dord[i];
        uint32_t j = i;
        while (j > 0 && cmp_detail_procs(s, o, dord[j - 1], v) > 0) {
            dord[j] = dord[j - 1];
            j--;
        }
        dord[j] = v;
    }
    for (uint32_t i = 0; i < dn && i < TM_MAX_DETAILS; i++) {
        s->detail_rows[i].proc_idx = dord[i];
    }
    s->detail_count = dn < TM_MAX_DETAILS ? dn : TM_MAX_DETAILS;
}


// ============================================================================
// Services / Startup / Users / History rebuild
// ============================================================================

static int cmp_services(const TmSnap *s, const TmOpt *o, int32_t ai, int32_t bi) {
    (void)s;
    const TmService *svcs = aux_svcs(NULL);
    const TmService *a = &svcs[ai];
    const TmService *b = &svcs[bi];
    int ord = 0;
    switch (o->svc_sort_col) {
        case 0: ord = ci_cmp(a->name, b->name); break;
        case 1: ord = (a->pid > b->pid) - (a->pid < b->pid); break;
        case 2: ord = ci_cmp(a->desc, b->desc); break;
        case 3: ord = ci_cmp(a->status_s, b->status_s); break;
        case 4: ord = ci_cmp(a->group, b->group); break;
        default: ord = ci_cmp(a->name, b->name); break;
    }
    if (!o->svc_sort_asc) ord = -ord;
    if (ord == 0) ord = ci_cmp(a->name, b->name);
    return ord;
}

static void rebuild_service_view(TmSnap *s, const TmOpt *o) {
    char q[128]; const char *qs = prep_query(o, q, sizeof(q));
    int32_t q_pid = query_pid_from(qs);
    s->svc_count = 0;
    int32_t ord[TM_MAX_SVC_ROWS];
    uint32_t n = 0;
    AcquireSRWLockShared(&g_aux_lock);
    uint32_t total = 0;
    const TmService *svcs = aux_svcs(&total);
    if (total > TM_MAX_SVCS) total = TM_MAX_SVCS;
    for (uint32_t i = 0; i < total; i++) {
        const TmService *v = &svcs[i];
        if (qs[0]) {
            bool match = (q_pid >= 0 && v->pid && (int32_t)v->pid == q_pid) ||
                         ci_contains(v->name, qs) || ci_contains(v->desc, qs) ||
                         ci_contains(v->group, qs);
            if (!match) continue;
        }
        if (n < TM_MAX_SVC_ROWS) ord[n++] = (int32_t)i;
    }
    for (uint32_t i = 1; i < n; i++) {
        int32_t v = ord[i];
        uint32_t j = i;
        while (j > 0 && cmp_services(s, o, ord[j - 1], v) > 0) { ord[j] = ord[j - 1]; j--; }
        ord[j] = v;
    }
    ReleaseSRWLockShared(&g_aux_lock);
    for (uint32_t i = 0; i < n; i++) s->svc_rows[i].idx = ord[i];
    s->svc_count = n;
}

static int cmp_startup(const TmSnap *s, const TmOpt *o, int32_t ai, int32_t bi) {
    (void)s;
    const TmStartup *all = aux_startups(NULL);
    const TmStartup *a = &all[ai];
    const TmStartup *b = &all[bi];
    int ord = 0;
    switch (o->startup_sort_col) {
        case 0: ord = ci_cmp(a->name, b->name); break;
        case 1: ord = ci_cmp(a->publisher, b->publisher); break;
        case 2: ord = (int)a->enabled - (int)b->enabled; break;
        case 3: ord = (int)a->impact - (int)b->impact; break;
        case 4: ord = ci_cmp(a->type, b->type); break;
        case 5: ord = ci_cmp(a->cmdline, b->cmdline); break;
        default: ord = ci_cmp(a->name, b->name); break;
    }
    if (!o->startup_sort_asc) ord = -ord;
    if (ord == 0) ord = ci_cmp(a->name, b->name);
    return ord;
}

static void rebuild_startup_view(TmSnap *s, const TmOpt *o) {
    char q[128]; const char *qs = prep_query(o, q, sizeof(q));
    s->startup_count = 0;
    int32_t ord[TM_MAX_STARTUP_ROWS];
    uint32_t n = 0;
    AcquireSRWLockShared(&g_aux_lock);
    uint32_t total = 0;
    const TmStartup *all = aux_startups(&total);
    if (total > TM_MAX_STARTUP) total = TM_MAX_STARTUP;
    for (uint32_t i = 0; i < total; i++) {
        const TmStartup *v = &all[i];
        if (qs[0] && !(ci_contains(v->name, qs) || ci_contains(v->publisher, qs) || ci_contains(v->cmdline, qs)))
            continue;
        if (n < TM_MAX_STARTUP_ROWS) ord[n++] = (int32_t)i;
    }
    for (uint32_t i = 1; i < n; i++) {
        int32_t v = ord[i];
        uint32_t j = i;
        while (j > 0 && cmp_startup(s, o, ord[j - 1], v) > 0) { ord[j] = ord[j - 1]; j--; }
        ord[j] = v;
    }
    ReleaseSRWLockShared(&g_aux_lock);
    for (uint32_t i = 0; i < n; i++) s->startup_rows[i].idx = ord[i];
    s->startup_count = n;
}

static int cmp_users(const TmSnap *s, const TmOpt *o, uint32_t ai, uint32_t bi) {
    const TmUser *a = &s->users[ai];
    const TmUser *b = &s->users[bi];
    int ord = 0;
    switch (o->user_sort_col) {
        case 0: ord = ci_cmp(a->user, b->user); break;
        case 1: ord = ci_cmp(a->state, b->state); break;
        case 2: ord = (int)dbl_cmp(a->cpu_pct, b->cpu_pct); break;
        case 3: ord = (a->mem_bytes > b->mem_bytes) - (a->mem_bytes < b->mem_bytes); break;
        case 4: ord = (int)dbl_cmp(a->disk_bps, b->disk_bps); break;
        case 5: ord = (int)dbl_cmp(a->net_bps, b->net_bps); break;
        case 6: ord = (int)dbl_cmp(a->gpu_pct, b->gpu_pct); break;
        case 7: ord = (a->session_id > b->session_id) - (a->session_id < b->session_id); break;
        case 8: ord = ci_cmp(a->client, b->client); break;
        default: break;
    }
    if (!o->user_sort_asc) ord = -ord;
    if (ord == 0) ord = ci_cmp(a->user, b->user);
    return ord;
}

static bool user_proc_matches(const TmProc *p, const char *qs) {
    return ci_contains(p->name, qs) || ci_contains(p->desc, qs) || ci_contains(p->display, qs);
}

static bool proc_belongs_to_user(const TmProc *p, const TmUser *u) {
    if (!p || !u || p->pid <= 4 || p->session_id != u->session_id) return false;
    if (_stricmp(p->name, "csrss.exe") == 0) return true;
    if (!p->user[0] || !u->user[0]) return false;
    const char *pu = p->user;
    const char *sl = strchr(pu, '\\');
    if (sl && sl[1]) pu = sl + 1;
    return _stricmp(pu, u->user) == 0;
}

static void rebuild_user_view(TmSnap *s, const TmOpt *o) {
    char q[128]; const char *qs = prep_query(o, q, sizeof(q));

    // Recompute aggregates from current processes
    for (uint32_t u = 0; u < s->user_total; u++) {
        s->users[u].cpu_pct = 0.0;
        s->users[u].disk_bps = 0.0;
        s->users[u].net_bps = 0.0;
        s->users[u].gpu_pct = 0.0;
        s->users[u].mem_bytes = 0;
    }
    for (uint32_t i = 0; i < s->proc_count; i++) {
        const TmProc *p = &s->procs[i];
        if (p->pid <= 4) continue;
        for (uint32_t u = 0; u < s->user_total; u++) {
            if (proc_belongs_to_user(p, &s->users[u]) || (p->session_id == s->users[u].session_id && _stricmp(p->name, "dwm.exe") == 0)) {
                s->users[u].cpu_pct += p->cpu_pct;
                s->users[u].mem_bytes += p->mem_private;
                s->users[u].disk_bps += p->disk_bps;
                s->users[u].net_bps += p->net_bps;
                s->users[u].gpu_pct += p->gpu_pct;
                break;
            }
        }
    }
    if (s->user_total > 1) {
        for (uint32_t u = 0; u < s->user_total; u++) {
            if (s->users[u].cpu_pct > 100.0) s->users[u].cpu_pct = 100.0;
            if (s->users[u].gpu_pct > 100.0) s->users[u].gpu_pct = 100.0;
        }
    }
    uint32_t order[TM_MAX_USERS];
    for (uint32_t u = 0; u < s->user_total; u++) order[u] = u;
    for (uint32_t i = 1; i < s->user_total; i++) {
        uint32_t v = order[i];
        uint32_t j = i;
        while (j > 0 && cmp_users(s, o, order[j - 1], v) > 0) { order[j] = order[j - 1]; j--; }
        order[j] = v;
    }
    s->user_row_count = 0;
    for (uint32_t oi = 0; oi < s->user_total; oi++) {
        uint32_t ui = order[oi];
        const TmUser *u = &s->users[ui];
        bool user_match = !qs[0] || ci_contains(u->user, qs) || ci_contains(u->domain, qs) || ci_contains(u->state, qs);
        bool any_proc = false;
        if (!user_match && qs[0]) {
            for (uint32_t i = 0; i < s->proc_count; i++) {
                const TmProc *p = &s->procs[i];
                if (!proc_belongs_to_user(p, u)) continue;
                if (user_proc_matches(p, qs)) {
                    any_proc = true; break;
                }
            }
        }
        if (!user_match && !any_proc) continue;
        bool expanded = expanded_user_has(o, u->session_id) || (!user_match && any_proc);
        if (s->user_row_count < TM_MAX_USER_ROWS) {
            TmUserRow *r = &s->user_rows[s->user_row_count++];
            r->kind = 0; r->expanded = expanded ? 1 : 0; r->ref = ui; r->proc_idx = -1;
        }
        if (expanded) {
            int32_t cidx[TM_MAX_PROCS];
            uint32_t cn = 0;
            for (uint32_t i = 0; i < s->proc_count && cn < TM_MAX_PROCS; i++) {
                const TmProc *p = &s->procs[i];
                if (!proc_belongs_to_user(p, u)) continue;
                if (!user_match && !user_proc_matches(p, qs)) continue;
                cidx[cn++] = (int32_t)i;
            }
            for (uint32_t i = 1; i < cn; i++) {
                int32_t v = cidx[i];
                uint32_t j = i;
                const char *vn = s->procs[v].display[0] ? s->procs[v].display : s->procs[v].name;
                while (j > 0) {
                    const char *jn = s->procs[cidx[j - 1]].display[0] ? s->procs[cidx[j - 1]].display : s->procs[cidx[j - 1]].name;
                    if (ci_cmp(jn, vn) <= 0) break;
                    cidx[j] = cidx[j - 1];
                    j--;
                }
                cidx[j] = v;
            }
            for (uint32_t i = 0; i < cn && s->user_row_count < TM_MAX_USER_ROWS; i++) {
                TmUserRow *r = &s->user_rows[s->user_row_count++];
                r->kind = 1; r->expanded = 0; r->ref = ui; r->proc_idx = cidx[i];
            }
        }
    }
}

static int cmp_history(const TmSnap *s, const TmOpt *o, int32_t ai, int32_t bi) {
    const TmHist *a = &s->history[ai];
    const TmHist *b = &s->history[bi];
    int ord = 0;
    switch (o->hist_sort_col) {
        case 0: ord = ci_cmp(a->name, b->name); break;
        case 1: ord = (int)dbl_cmp(a->cpu_secs, b->cpu_secs); break;
        case 2: ord = (a->net_bytes > b->net_bytes) - (a->net_bytes < b->net_bytes); break;
        case 3: ord = (a->metered_bytes > b->metered_bytes) - (a->metered_bytes < b->metered_bytes); break;
        case 4: ord = (a->tile_updates > b->tile_updates) - (a->tile_updates < b->tile_updates); break;
        case 5: ord = (a->downloads_bytes > b->downloads_bytes) - (a->downloads_bytes < b->downloads_bytes); break;
        default: ord = ci_cmp(a->name, b->name); break;
    }
    if (!o->hist_sort_asc) ord = -ord;
    if (ord == 0) ord = ci_cmp(a->name, b->name);
    return ord;
}

static void rebuild_history_view(TmSnap *s, const TmOpt *o) {
    char q[128]; const char *qs = prep_query(o, q, sizeof(q));
    s->hist_count = 0;
    int32_t ord[TM_MAX_HIST_ROWS];
    uint32_t n = 0;
    for (uint32_t i = 0; i < s->hist_total && i < TM_MAX_HISTORY; i++) {
        const TmHist *h = &s->history[i];
        if (!o->show_all_hist && !h->is_uwp) continue;
        if (qs[0] && !(ci_contains(h->name, qs) || ci_contains(h->account, qs))) continue;
        if (n < TM_MAX_HIST_ROWS) ord[n++] = (int32_t)i;
    }
    for (uint32_t i = 1; i < n; i++) {
        int32_t v = ord[i];
        uint32_t j = i;
        while (j > 0 && cmp_history(s, o, ord[j - 1], v) > 0) { ord[j] = ord[j - 1]; j--; }
        ord[j] = v;
    }
    for (uint32_t i = 0; i < n; i++) s->hist_rows[i].idx = ord[i];
    s->hist_count = n;
}

static void rebuild_view(TmSnap *s, const TmOpt *o) {
    switch (o->active_tab) {
        case 0: rebuild_proc_view(s, o); break;
        case 2: rebuild_history_view(s, o); break;
        case 3: rebuild_startup_view(s, o); break;
        case 4: rebuild_user_view(s, o); break;
        case 5: rebuild_detail_view(s, o); break;
        case 6: rebuild_service_view(s, o); break;
        default: break; // Performance (1) and Settings (7) only read raw snapshot telemetry
    }
}

// Caller must hold g_lock exclusively. Copies the immutable published snapshot into the private
// scratch buffer, rebuilds only the view arrays, then swaps it into place under g_snap_lock.
// The published snapshot is never mutated in place, so readers under g_snap_lock never see a
// half-written row and never consult tls state.
static bool publish_rebuilt_view_locked(const TmOpt *o) {
    if (!o || !g_snap_c) return false;
    TmSnap *pub = atomic_load(&g_ui_ptr);
    if (!pub) return false;
    TmSnap *scratch = g_snap_c;
    memcpy(scratch, pub, sizeof(TmSnap));
    rebuild_view(scratch, o);
    AcquireSRWLockExclusive(&g_snap_lock);
    atomic_store(&g_ui_ptr, scratch); // scratch's scratch ref becomes the published ref
    g_snap_c = snap_unpublish_locked(pub); // pub becomes new scratch, or a free/new buffer if pinned
    atomic_fetch_add(&g_gen, 1);
    ReleaseSRWLockExclusive(&g_snap_lock);
    return true;
}

// Caller holds g_lock exclusive. Publishes the sampler's ready staging buffer (whose staging ref
// becomes the published ref) and acquires a fresh staging buffer for the sampler.
static bool publish_sampler_ready_locked(TmSnap *ready) {
    if (!ready) return false;
    AcquireSRWLockExclusive(&g_snap_lock);
    TmSnap *old_pub = atomic_load(&g_ui_ptr);
    atomic_store(&g_ui_ptr, ready);
    g_back = snap_unpublish_locked(old_pub); // old pub becomes new staging, or a free/new buffer
    atomic_fetch_add(&g_gen, 1);
    ReleaseSRWLockExclusive(&g_snap_lock);
    return g_back != NULL;
}

// ============================================================================
// Getters
// ============================================================================

static HANDLE g_wake_event = NULL;
static HANDLE g_thread_handle = NULL;
static atomic_bool g_stop_flag = false;
static atomic_bool g_force_flag = false;
static atomic_bool g_refresh_secondary = false;
static atomic_bool g_delete_history_flag = false;
static atomic_bool g_eff_dirty = false;
static atomic_bool g_freeze_flag = false;
static atomic_bool g_paused_tab_refresh = false;
static atomic_bool g_unfreeze_refresh = false;

// Caller holds g_snap_lock shared. A thread that pinned via tm_snap_begin() reads its pinned
// immutable snapshot; otherwise it reads the current published snapshot.
static const TmSnap *snap_read_locked(void) {
    return tls_snap ? tls_snap : atomic_load(&g_ui_ptr);
}

static int priority_index_from_base(int bp) {
    if (bp >= 24) return 0;
    if (bp >= 13) return 1;
    if (bp >= 10) return 2;
    if (bp >= 8) return 3;
    if (bp >= 6) return 4;
    return 5;
}

static const char *priority_label(int pc) {
    switch (pc) {
        case 0: return "Realtime";
        case 1: return "High";
        case 2: return "Above normal";
        case 3: return "Normal";
        case 4: return "Below normal";
        default: return "Low";
    }
}

static const char *impact_label(uint32_t v) {
    switch (v) {
        case 1: return "Low";
        case 2: return "Medium";
        case 3: return "High";
        default: return "Not measured";
    }
}

static int map_priority_class(DWORD pc) {
    switch (pc) {
        case REALTIME_PRIORITY_CLASS: return 0;
        case HIGH_PRIORITY_CLASS: return 1;
        case ABOVE_NORMAL_PRIORITY_CLASS: return 2;
        case NORMAL_PRIORITY_CLASS: return 3;
        case BELOW_NORMAL_PRIORITY_CLASS: return 4;
        case IDLE_PRIORITY_CLASS: return 5;
        default: return 3;
    }
}

static int proc_count_in_session(const TmSnap *s, uint32_t sid) {
    int n = 0;
    for (uint32_t i = 0; i < s->proc_count; i++) {
        if (s->procs[i].pid > 4 && s->procs[i].session_id == sid) n++;
    }
    return n;
}

static int64_t get_i64_locked(const TmSnap *s, uint32_t cat, uint32_t a, uint32_t b) {
    switch (cat) {
        // Global / window queries are handled by tm_win.c; this table serves snapshot telemetry.
        // ---- Counts ----
        case TM_I_PROC_ROW_COUNT: return (int64_t)s->proc_row_count;
        case TM_I_PROC_TOTAL: return (int64_t)s->proc_count;
        case TM_I_PROC_APPS_COUNT: return (int64_t)s->apps_count;
        case TM_I_PROC_BG_COUNT: return (int64_t)s->bg_count;
        case TM_I_PROC_WIN_COUNT: return (int64_t)s->win_count;
        case TM_I_DETAIL_COUNT: return (int64_t)s->detail_count;
        case TM_I_SERVICE_COUNT: return (int64_t)s->svc_count;
        case TM_I_STARTUP_COUNT: return (int64_t)s->startup_count;
        case TM_I_USER_ROW_COUNT: return (int64_t)s->user_row_count;
        case TM_I_HISTORY_COUNT: return (int64_t)s->hist_count;
        case TM_I_DISK_COUNT: return (int64_t)s->disk_count;
        case TM_I_NET_COUNT: return (int64_t)s->net_count;
        case TM_I_GPU_COUNT: return (int64_t)s->gpu_count;
        case TM_I_CPU_LOGICAL_COUNT: return (int64_t)s->cpu_logical;
        case TM_I_CPU_CORE_COUNT: return (int64_t)s->cpu_cores;
        case TM_I_CPU_SOCKET_COUNT: return (int64_t)s->cpu_sockets;
        case TM_I_TOTAL_THREADS: return (int64_t)s->total_threads;
        case TM_I_TOTAL_HANDLES: return (int64_t)s->total_handles;
        case TM_I_ICON_DIRTY_COUNT: {
            // tm_meta may expose a monotonic global icon generation on slot 0; otherwise fall back to counting.
            uint32_t gen = tm_meta_icon_rev(0);
            if (gen != 0) return (int64_t)gen;
            int64_t n = 0;
            for (uint32_t slot = TM_ICON_FIRST_PROC; slot < TM_ICON_SLOTS; slot++) {
                if (tm_meta_icon_rev(slot) != 0) n++;
            }
            return n;
        }
        case TM_I_ICON_REV: {
            if (a >= TM_ICON_SLOTS) return 0;
            return (int64_t)tm_meta_icon_rev(a);
        }

        // ---- Processes flattened rows ----
        case TM_I_PROC_ROW: {
            if (a >= s->proc_row_count) return 0;
            const TmProcRow *r = &s->proc_rows[a];
            switch (b) {
                case 0: return (int64_t)r->kind;
                case 1: return (int64_t)r->pid;
                case 2: return (int64_t)r->child_count;
                case 3: return (int64_t)r->expanded;
                case 4: return (int64_t)r->icon_slot;
                case 5: return (int64_t)r->status_flags;
                case 6: return (int64_t)r->group_id;
                case 7: return (int64_t)r->section_id;
                case 8: return (int64_t)r->heat_cpu;
                case 9: return (int64_t)r->heat_mem;
                case 10: return (int64_t)r->heat_disk;
                case 11: return (int64_t)r->heat_net;
                case 12: return (int64_t)r->heat_gpu;
                default: return 0;
            }
        }

        // ---- Cross-tab goto row indices ----
        case TM_I_DETAIL_ROW_IDX: {
            for (uint32_t i = 0; i < s->detail_count && i < TM_MAX_DETAILS; i++) {
                int32_t pi = s->detail_rows[i].proc_idx;
                if (pi >= 0 && pi < (int32_t)s->proc_count && s->procs[pi].pid == a) return (int64_t)i;
            }
            return -1;
        }
        case TM_I_SVC_ROW_IDX_PID: {
            if (a == 0) return -1;
            int64_t res = -1;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t cnt = 0;
            const TmService *svcs = aux_svcs(&cnt);
            if (cnt > TM_MAX_SVCS) cnt = TM_MAX_SVCS;
            for (uint32_t i = 0; i < s->svc_count && i < TM_MAX_SVC_ROWS; i++) {
                int32_t si = s->svc_rows[i].idx;
                if (si >= 0 && (uint32_t)si < cnt && svcs[si].pid == a) { res = (int64_t)i; break; }
            }
            ReleaseSRWLockShared(&g_aux_lock);
            return res;
        }

        // ---- Details rows ----
        case TM_I_DETAIL_ROW: {
            if (a >= s->detail_count) return 0;
            int32_t pi = s->detail_rows[a].proc_idx;
            if (pi < 0 || pi >= (int32_t)s->proc_count) return 0;
            const TmProc *p = &s->procs[pi];
            switch (b) {
                case 0: return (int64_t)p->pid;
                case 1: return (int64_t)(p->exe_icon_slot ? p->exe_icon_slot : p->icon_slot);
                case 2: return (int64_t)p->status;
                case 3: return (int64_t)p->threads;
                case 4: return (int64_t)p->handles;
                case 5: return (int64_t)p->session_id;
                case 6: return (int64_t)p->priority_class;
                default: return 0;
            }
        }

        // ---- Services rows ----
        case TM_I_SERVICE_ROW: {
            if (a >= s->svc_count) return 0;
            int32_t si = s->svc_rows[a].idx;
            if (si < 0 || si >= TM_MAX_SVCS) return 0;
            int64_t res = 0;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t cnt = 0;
            const TmService *svcs = aux_svcs(&cnt);
            if (si < (int32_t)cnt) {
                const TmService *v = &svcs[si];
                if (b == 0) res = (int64_t)v->pid;
                else if (b == 1) res = (int64_t)v->status;
            }
            ReleaseSRWLockShared(&g_aux_lock);
            return res;
        }

        // ---- Startup rows ----
        case TM_I_STARTUP_ROW: {
            if (a >= s->startup_count) return 0;
            int32_t si = s->startup_rows[a].idx;
            if (si < 0 || si >= TM_MAX_STARTUP) return 0;
            int64_t res = 0;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t cnt = 0;
            const TmStartup *all = aux_startups(&cnt);
            if (si < (int32_t)cnt) {
                const TmStartup *v = &all[si];
                switch (b) {
                    case 0: res = (int64_t)v->enabled; break;
                    case 1: res = (int64_t)v->impact; break;
                    case 2: res = (int64_t)v->icon_slot; break;
                    case 3: res = (int64_t)v->orig_idx; break;
                    default: break;
                }
            }
            ReleaseSRWLockShared(&g_aux_lock);
            return res;
        }

        // ---- Users rows ----
        case TM_I_USER_ROW: {
            if (a >= s->user_row_count) return 0;
            const TmUserRow *r = &s->user_rows[a];
            if (r->kind == 0) {
                if (r->ref >= s->user_total) return 0;
                const TmUser *u = &s->users[r->ref];
                switch (b) {
                    case 0: return 0;
                    case 1: return (int64_t)u->session_id;
                    case 2: return r->expanded ? 1 : 0;
                    case 3: return (int64_t)proc_count_in_session(s, u->session_id);
                    case 4: return 0;
                    default: return 0;
                }
            } else {
                if (r->proc_idx < 0 || r->proc_idx >= (int32_t)s->proc_count) return 0;
                const TmProc *p = &s->procs[r->proc_idx];
                switch (b) {
                    case 0: return 1;
                    case 1: return (int64_t)p->pid;
                    case 2: return 0;
                    case 3: return 0;
                    case 4: return (int64_t)(p->exe_icon_slot ? p->exe_icon_slot : p->icon_slot);
                    default: return 0;
                }
            }
        }

        // ---- App history rows ----
        case TM_I_HISTORY_ROW: {
            if (a >= s->hist_count) return 0;
            int32_t hi = s->hist_rows[a].idx;
            if (hi < 0 || hi >= (int32_t)s->hist_total) return 0;
            const TmHist *h = &s->history[hi];
            switch (b) {
                case 0: {
                    if (h->icon_slot > TM_ICON_DEFAULT_EXE) return (int64_t)h->icon_slot;
                    uint32_t lv = h->is_uwp ? tm_meta_uwp_icon_cached(h->name) : 0;
                    return (int64_t)(lv > 0 ? lv : h->icon_slot);
                }
                case 1: return (int64_t)heat_from(h->cpu_secs, 60.0, 600.0, 3600.0, 14400.0);
                case 2: {
                    double mb = (double)h->net_bytes / (1024.0 * 1024.0);
                    return (int64_t)heat_from(mb, 1.0, 10.0, 100.0, 1024.0);
                }
                default: return 0;
            }
        }

        // ---- Perf flags ----
        case TM_I_PERF_MEM_SLOTS_USED: return (int64_t)s->mem_slots_used;
        case TM_I_PERF_MEM_SLOTS_TOT: return (int64_t)s->mem_slots_total;
        case TM_I_PERF_CPU_VIRT: return s->cpu_virt ? 1 : 0;
        case TM_I_PERF_DISK_IS_SYS: return (a < s->disk_count && s->disks[a].is_system) ? 1 : 0;
        case TM_I_PERF_DISK_IS_PAGE: return (a < s->disk_count && s->disks[a].has_page_file) ? 1 : 0;
        case TM_I_PERF_GPU_TEMP: return (a < s->gpu_count) ? (int64_t)s->gpus[a].temp_c : -1;
        case TM_I_PERF_GPU_ENG_COUNT: return (a < s->gpu_count) ? (int64_t)s->gpus[a].eng_count : 0;
        case TM_I_AFFINITY_MASK: {
            if (a == 0) return 0;
            HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, (DWORD)a);
            if (!h) return 0;
            DWORD_PTR pm = 0, sm = 0;
            BOOL ok = GetProcessAffinityMask(h, &pm, &sm);
            CloseHandle(h);
            return ok ? (int64_t)pm : 0;
        }
        case TM_I_SYS_AFFINITY_MASK: {
            DWORD_PTR pm = 0, sm = 0;
            if (GetProcessAffinityMask(GetCurrentProcess(), &pm, &sm)) return (int64_t)sm;
            return 0;
        }
        case TM_I_PROC_PRIORITY: {
            if (a == 0) return 3;
            HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, (DWORD)a);
            if (!h) return 3;
            DWORD pc = GetPriorityClass(h);
            CloseHandle(h);
            if (!pc) return 3;
            int idx = map_priority_class(pc);
            // TM_I_PROC_PRIORITY expects 0=Realtime,1=High,2=AboveNormal,3=Normal,4=BelowNormal,5=Low
            return (int64_t)idx;
        }
        case TM_I_PERF_GRID_OFFSET: return (int64_t)s->grid_offset;
        case TM_I_NET_IS_WIFI: return (a < s->net_count) ? (s->nets[a].is_wifi ? 1 : 0) : 0;
        case TM_I_NET_SIGNAL_BARS: {
            if (a >= s->net_count) return 0;
            const TmNet *n = &s->nets[a];
            if (!n->is_wifi || n->signal_pct < 0) return n->is_wifi ? 4 : 0;
            int pct = n->signal_pct;
            if (pct >= 75) return 4;
            if (pct >= 50) return 3;
            if (pct >= 25) return 2;
            if (pct > 0) return 1;
            return 0;
        }
        default:
            return tm_actions_get_i64(cat, a, b);
    }
}

int64_t tm_get_i64_sys(uint32_t cat, uint32_t a, uint32_t b) {
    if (tm_mock_active()) return tm_mock_get_i64(cat, a, b);
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *s = snap_read_locked();
    int64_t r = s ? get_i64_locked(s, cat, a, b)
                  : ((cat == TM_I_DETAIL_ROW_IDX || cat == TM_I_SVC_ROW_IDX_PID) ? -1 : 0);
    ReleaseSRWLockShared(&g_snap_lock);
    return r;
}

static double get_f64_locked(const TmSnap *s, uint32_t cat, uint32_t a, uint32_t b) {
    switch (cat) {
        case TM_F_CPU_TOTAL: return s->cpu_total;
        case TM_F_CPU_KERNEL: return s->cpu_kernel;
        case TM_F_CPU_GHZ: return s->cpu_ghz;
        case TM_F_CPU_BASE_GHZ: return s->cpu_base_ghz;
        case TM_F_MEM_PCT: return s->mem_total ? ((double)s->mem_in_use / (double)s->mem_total * 100.0) : 0.0;
        case TM_F_MEM_USED_GB: return (double)s->mem_in_use / (1024.0 * 1024.0 * 1024.0);
        case TM_F_MEM_TOTAL_GB: return (double)s->mem_total / (1024.0 * 1024.0 * 1024.0);
        case TM_F_MEM_AVAIL_GB: return (double)s->mem_avail / (1024.0 * 1024.0 * 1024.0);
        case TM_F_DISK_TOTAL_PCT: return s->disk_total_pct;
        case TM_F_DISK_PCT: return (a < s->disk_count) ? s->disks[a].active_pct : 0.0;
        case TM_F_DISK_READ_MBPS: return (a < s->disk_count) ? s->disks[a].read_bps / (1024.0 * 1024.0) : 0.0;
        case TM_F_DISK_WRITE_MBPS: return (a < s->disk_count) ? s->disks[a].write_bps / (1024.0 * 1024.0) : 0.0;
        case TM_F_DISK_RESP_MS: return (a < s->disk_count) ? s->disks[a].avg_resp_ms : 0.0;
        case TM_F_DISK_XFER_SCALE: return (a < s->disk_count) ? s->disks[a].scale_bps / (1024.0 * 1024.0) : 0.0;
        case TM_F_NET_TOTAL_PCT: return s->net_total_pct;
        case TM_F_NET_SEND_KBPS: return (a < s->net_count) ? s->nets[a].send_bps * 8.0 / 1000.0 : 0.0;
        case TM_F_NET_RECV_KBPS: return (a < s->net_count) ? s->nets[a].recv_bps * 8.0 / 1000.0 : 0.0;
        case TM_F_NET_SCALE_KBPS: return (a < s->net_count) ? s->nets[a].scale_kbps : 0.0;
        case TM_F_GPU_TOTAL_PCT: return s->gpu_total_pct;
        case TM_F_GPU_PCT: return (a < s->gpu_count) ? s->gpus[a].util_pct : 0.0;
        case TM_F_GPU_DED_USED_GB: return (a < s->gpu_count) ? (double)s->gpus[a].ded_used / (1024.0 * 1024.0 * 1024.0) : 0.0;
        case TM_F_GPU_DED_TOT_GB: return (a < s->gpu_count) ? (double)s->gpus[a].ded_total / (1024.0 * 1024.0 * 1024.0) : 0.0;
        case TM_F_GPU_SHR_USED_GB: return (a < s->gpu_count) ? (double)s->gpus[a].shared_used / (1024.0 * 1024.0 * 1024.0) : 0.0;
        case TM_F_GPU_SHR_TOT_GB: return (a < s->gpu_count) ? (double)s->gpus[a].shared_total / (1024.0 * 1024.0 * 1024.0) : 0.0;
        case TM_F_DPI_SCALE: {
            HDC dc = GetDC(NULL);
            int dpi = dc ? GetDeviceCaps(dc, LOGPIXELSX) : 96;
            if (dc) ReleaseDC(NULL, dc);
            if (dpi <= 0) dpi = 96;
            return (double)dpi / 96.0;
        }
        case TM_F_UPTIME_SEC: return (double)s->uptime_sec;
        default: return 0.0;
    }
}

double tm_get_f64(uint32_t cat, uint32_t a, uint32_t b) {
    if (tm_mock_active()) return tm_mock_get_f64(cat, a, b);
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *s = snap_read_locked();
    double r = s ? get_f64_locked(s, cat, a, b) : 0.0;
    ReleaseSRWLockShared(&g_snap_lock);
    return r;
}

static void fmt_disk_scale_label(double scale_bps, char *out, size_t cap) {
    if (scale_bps >= 1024.0 * 1024.0 * 1024.0) fmt_f0s(scale_bps / (1024.0 * 1024.0 * 1024.0), " GB/s", out, cap);
    else if (scale_bps >= 1024.0 * 1024.0) fmt_f0s(scale_bps / (1024.0 * 1024.0), " MB/s", out, cap);
    else fmt_f0s(scale_bps / 1024.0, " KB/s", out, cap);
}

static void fmt_net_scale_label(double scale_kbps, char *out, size_t cap) {
    if (scale_kbps >= 1000000.0) fmt_f0s(scale_kbps / 1000000.0, " Gbps", out, cap);
    else if (scale_kbps >= 1000.0) {
        double mbps = scale_kbps / 1000.0;
        if (fabs(mbps - floor(mbps + 0.5)) < 0.05) fmt_f0s(mbps, " Mbps", out, cap);
        else fmt_f1s(mbps, " Mbps", out, cap);
    } else fmt_f0s(scale_kbps, " Kbps", out, cap);
}

static void fmt_net_speed(double bps, char *out, size_t cap) {
    // Windows 11 style: small values with 1 decimal under 10 Kbps, integer Kbps below 1 Mbps
    fmt_net_common(bps, 1, out, cap);
}

static uint64_t get_str_locked(const TmSnap *s, uint32_t cat, uint32_t a, uint32_t b,
                              uint8_t *out, uint64_t cap, int show_values, int show_full_user,
                              int mem_values, int disk_values, int net_values) {
    char buf[768];
    buf[0] = 0;

    switch (cat) {
        case TM_S_HDR_CPU: fmt_pct_int(s->cpu_total, buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_HDR_MEM: fmt_pct_int(s->mem_total ? ((double)s->mem_in_use / (double)s->mem_total * 100.0) : 0.0, buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_HDR_DISK: fmt_pct_int(s->disk_total_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_HDR_NET: fmt_pct_int(s->net_total_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_HDR_GPU: fmt_pct_int(s->gpu_total_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_OS_VERSION: return out_copy(s->os_version, out, cap);
        case TM_S_LAST_MSG: tm_win_get_last_msg(buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_BROWSE_RESULT: tm_win_get_browse_result(buf, sizeof(buf)); return out_copy(buf, out, cap);
        case TM_S_CPU_BRAND: return out_copy(s->cpu_brand, out, cap);
        case TM_S_MEM_HEADER_RIGHT: {
            double gb = (double)(s->mem_installed ? s->mem_installed : s->mem_total) / (1024.0 * 1024.0 * 1024.0);
            if (s->mem_type[0]) snprintf(buf, sizeof(buf), "%.1f GB %s", gb, s->mem_type);
            else fmt_gb_val(gb, buf, sizeof(buf));
            return out_copy(buf, out, cap);
        }
        case TM_S_MEM_TOP_SCALE: {
            char nb[64];
            snprintf(nb, sizeof(nb), "%.1f", (double)s->mem_total / (1024.0 * 1024.0 * 1024.0));
            snprintf(buf, sizeof(buf), "%s GB", nb);
            return out_copy(buf, out, cap);
        }

        // ---- Processes rows ----
        case TM_S_PROC_ROW: {
            if (a >= s->proc_row_count) return 0;
            const TmProcRow *r = &s->proc_rows[a];
            if (r->kind == 0) {
                if (b == 0 || b == 12) {
                    section_title(s, r->section_id, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                }
                return 0;
            }
            bool is_group = (r->kind == 1);
            const TmGroup *g = (r->group_idx >= 0 && r->group_idx < (int32_t)s->group_count) ? &s->groups[r->group_idx] : NULL;
            const TmProc *p = (r->proc_idx >= 0 && r->proc_idx < (int32_t)s->proc_count) ? &s->procs[r->proc_idx] : NULL;
            if (is_group && !g) return 0;
            if (!is_group && !p) return 0;
            const TmProc *prim = p;
            if (is_group && g) {
                prim = (g->primary_proc < s->proc_count) ? &s->procs[g->primary_proc] : NULL;
            }
            switch (b) {
                case 0:
                    if (is_group) return out_copy(g->title, out, cap);
                    return out_copy(p->display, out, cap);
                case 1: {
                    uint32_t sf = is_group ? g->status_flags : p->status_flags;
                    uint32_t st = is_group ? g->status : p->status;
                    if (st == 2) return out_copy("Not responding", out, cap);
                    // Windows 11 Task Manager shows icon-only (no text) on multi-process group rows.
                    if (is_group && g->count > 1u) return 0;
                    if (sf & 2u) return out_copy("Suspended", out, cap);
                    if (sf & 1u) return out_copy("Efficiency mode", out, cap);
                    return 0;
                }
                case 2:
                    fmt_proc_cpu(is_group ? g->cpu_pct : p->cpu_pct, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                case 3:
                    fmt_proc_mem(is_group ? g->mem_private : p->mem_private, mem_values == 0, s->mem_total, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                case 4: {
                    double bps = is_group ? g->disk_bps : p->disk_bps;
                    if (disk_values) {
                        fmt_proc_disk(bps, buf, sizeof(buf));
                    } else {
                        double whole = 0.0;
                        for (uint32_t i = 0; i < s->disk_count && i < TM_MAX_DISKS; i++)
                            whole += s->disks[i].read_bps + s->disks[i].write_bps;
                        fmt_proc_share_pct(bps, whole, 1.0, buf, sizeof(buf));
                    }
                    return out_copy(buf, out, cap);
                }
                case 5: {
                    double bps = is_group ? g->net_bps : p->net_bps;
                    if (net_values) {
                        fmt_proc_net(bps, buf, sizeof(buf));
                    } else {
                        double link_bps = 0.0;
                        for (uint32_t i = 0; i < s->net_count && i < TM_MAX_NETS; i++)
                            link_bps += (double)s->nets[i].link_speed_bps;
                        fmt_proc_share_pct(bps, link_bps, 8.0, buf, sizeof(buf));
                    }
                    return out_copy(buf, out, cap);
                }
                case 6:
                    fmt_proc_cpu(is_group ? g->gpu_pct : p->gpu_pct, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                case 7:
                    if (is_group) return out_copy(g->gpu_engine, out, cap);
                    return out_copy(p->gpu_engine, out, cap);
                case 8:
                    if (is_group) return out_copy(g->exe_name, out, cap);
                    return out_copy(p->name, out, cap);
                case 9: {
                    char cmdbuf[512];
                    cmdbuf[0] = 0;
                    if (prim && prim->pid > 0) {
                        tm_meta_get_info(prim->pid, NULL, 0, NULL, 0, NULL, 0, cmdbuf, sizeof(cmdbuf), NULL, 0);
                    }
                    return out_copy(cmdbuf, out, cap);
                }
                case 10:
                    return out_copy(prim ? prim->pub : "", out, cap);
                case 11:
                    fmt_u32(r->pid, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                case 12:
                    return 0;
                default:
                    return 0;
            }
        }

        // ---- Details rows ----
        case TM_S_DETAIL_ROW: {
            if (a >= s->detail_count) return 0;
            int32_t pi = s->detail_rows[a].proc_idx;
            if (pi < 0 || pi >= (int32_t)s->proc_count) return 0;
            const TmProc *p = &s->procs[pi];
            switch (b) {
                case 0: return out_copy(p->name, out, cap);
                case 1: fmt_u32(p->pid, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 2: {
                    if (p->status == 2) return out_copy("Not responding", out, cap);
                    if ((p->status_flags & 2u) || p->status == 1) return out_copy("Suspended", out, cap);
                    return out_copy("Running", out, cap);
                }
                case 3: {
                    const char *u = p->user;
                    if (!show_full_user) {
                        const char *sl = strchr(u, '\\');
                        if (sl && sl[1]) u = sl + 1;
                    }
                    return out_copy(u, out, cap);
                }
                case 4: {
                    double v = p->cpu_pct;
                    if (!isfinite(v) || v < 0.0) v = 0.0;
                    if (v > 100.0) v = 100.0;
                    unsigned u = (unsigned)llround(v);
                    if (u > 100u) u = 100u;
                    snprintf(buf, sizeof(buf), "%02u", u);
                    return out_copy(buf, out, cap);
                }
                case 5: {
                    char nb[32];
                    fmt_u64_commas(p->mem_private / 1024u, nb, sizeof(nb));
                    snprintf(buf, sizeof(buf), "%s K", nb);
                    return out_copy(buf, out, cap);
                }
                case 6: {
                    char st[64];
                    exe_stem(p->name, st, sizeof(st));
                    if (p->desc[0] && (_stricmp(p->desc, st) != 0 || (p->desc[0] >= 'A' && p->desc[0] <= 'Z'))) return out_copy(p->desc, out, cap);
                    return out_copy(p->name, out, cap);
                }
                case 7: {
                    char cmdbuf[512];
                    cmdbuf[0] = 0;
                    if (p->pid > 0) {
                        tm_meta_get_info(p->pid, NULL, 0, NULL, 0, NULL, 0, cmdbuf, sizeof(cmdbuf), NULL, 0);
                    }
                    return out_copy(cmdbuf, out, cap);
                }
                case 8: return out_copy(p->arch, out, cap);
                case 9: return out_copy(priority_label((int)p->priority_class), out, cap);
                case 10: {
                    char nb[32]; fmt_u64_commas(p->threads, nb, sizeof(nb));
                    return out_copy(nb, out, cap);
                }
                case 11: {
                    char nb[32]; fmt_u64_commas(p->handles, nb, sizeof(nb));
                    return out_copy(nb, out, cap);
                }
                case 12: {
                    char nb[32]; fmt_u64_commas(p->io_reads, nb, sizeof(nb));
                    return out_copy(nb, out, cap);
                }
                case 13: {
                    char nb[32]; fmt_u64_commas(p->io_writes, nb, sizeof(nb));
                    return out_copy(nb, out, cap);
                }
                case 14: fmt_u32(p->session_id, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 15: fmt_cpu_time((double)p->cpu_time_100ns * 1e-7, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 16: {
                    char nb[32]; fmt_u64_commas(p->mem_commit / 1024u, nb, sizeof(nb));
                    snprintf(buf, sizeof(buf), "%s K", nb);
                    return out_copy(buf, out, cap);
                }
                case 17: {
                    char nb[32]; fmt_u64_commas(p->paged_pool / 1024u, nb, sizeof(nb));
                    snprintf(buf, sizeof(buf), "%s K", nb);
                    return out_copy(buf, out, cap);
                }
                case 18: {
                    char nb[32]; fmt_u64_commas(p->nonpaged_pool / 1024u, nb, sizeof(nb));
                    snprintf(buf, sizeof(buf), "%s K", nb);
                    return out_copy(buf, out, cap);
                }
                case 19: return out_copy(p->exe_path, out, cap);
                default: return 0;
            }
        }

        // ---- Services rows ----
        case TM_S_SERVICE_ROW: {
            if (a >= s->svc_count) return 0;
            int32_t si = s->svc_rows[a].idx;
            if (si < 0 || si >= TM_MAX_SVCS) return 0;
            uint64_t res = 0;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t cnt = 0;
            const TmService *svcs = aux_svcs(&cnt);
            if (si < (int32_t)cnt) {
                const TmService *v = &svcs[si];
                switch (b) {
                    case 0: res = out_copy(v->name, out, cap); break;
                    case 1:
                        if (v->pid) {
                            fmt_u32(v->pid, buf, sizeof(buf));
                            res = out_copy(buf, out, cap);
                        }
                        break;
                    case 2: res = out_copy(v->desc, out, cap); break;
                    case 3: res = out_copy(v->status_s, out, cap); break;
                    case 4: res = out_copy(v->group, out, cap); break;
                    default: break;
                }
            }
            ReleaseSRWLockShared(&g_aux_lock);
            return res;
        }

        // ---- Startup rows ----
        case TM_S_STARTUP_ROW: {
            if (a >= s->startup_count) return 0;
            int32_t si = s->startup_rows[a].idx;
            if (si < 0 || si >= TM_MAX_STARTUP) return 0;
            uint64_t res = 0;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t cnt = 0;
            const TmStartup *all = aux_startups(&cnt);
            if (si < (int32_t)cnt) {
                const TmStartup *v = &all[si];
                switch (b) {
                    case 0: res = out_copy(v->name, out, cap); break;
                    case 1: res = out_copy(v->publisher, out, cap); break;
                    case 2: res = out_copy(v->enabled ? "Enabled" : "Disabled", out, cap); break;
                    case 3: res = out_copy((!v->enabled && v->impact == 0) ? "None" : impact_label(v->impact), out, cap); break;
                    case 4: res = out_copy(v->type, out, cap); break;
                    case 5: res = out_copy(v->cmdline, out, cap); break;
                    default: break;
                }
            }
            ReleaseSRWLockShared(&g_aux_lock);
            return res;
        }

        // ---- Users rows ----
        case TM_S_USER_ROW: {
            if (a >= s->user_row_count) return 0;
            const TmUserRow *r = &s->user_rows[a];
            if (r->kind == 0) {
                if (r->ref >= s->user_total) return 0;
                const TmUser *u = &s->users[r->ref];
                switch (b) {
                    case 0:
                        if (show_full_user && u->domain[0]) snprintf(buf, sizeof(buf), "%s\\%s", u->domain, u->user);
                        else scopy(buf, sizeof(buf), u->user);
                        return out_copy(buf, out, cap);
                    case 1: return out_copy("", out, cap);
                    case 2: fmt_proc_cpu(u->cpu_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 3: fmt_proc_mem(u->mem_bytes, show_values != 0, s->mem_total, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 4: fmt_proc_disk(u->disk_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 5: fmt_proc_net(u->net_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 6: fmt_proc_cpu(u->gpu_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 7: fmt_u32(u->session_id, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 8: return out_copy(u->client, out, cap);
                    default: return 0;
                }
            } else {
                if (r->proc_idx < 0 || r->proc_idx >= (int32_t)s->proc_count) return 0;
                const TmProc *p = &s->procs[r->proc_idx];
                switch (b) {
                    case 0: return out_copy(p->display[0] ? p->display : p->name, out, cap);
                    case 1:
                        if ((p->status_flags & 2u) || p->status == 1) return out_copy("Suspended", out, cap);
                        if (p->status_flags & 1u) return out_copy("Efficiency mode", out, cap);
                        return out_copy("", out, cap);
                    case 2: fmt_proc_cpu(p->cpu_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 3: fmt_proc_mem(p->mem_private, show_values != 0, s->mem_total, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 4: fmt_proc_disk(p->disk_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 5: fmt_proc_net(p->net_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 6: fmt_proc_cpu(p->gpu_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 7: fmt_u32(p->pid, buf, sizeof(buf)); return out_copy(buf, out, cap);
                    case 8: return 0;
                    default: return 0;
                }
            }
        }

        // ---- App history rows ----
        case TM_S_HISTORY_ROW: {
            if (a >= s->hist_count) return 0;
            int32_t hi = s->hist_rows[a].idx;
            if (hi < 0 || hi >= (int32_t)s->hist_total) return 0;
            const TmHist *h = &s->history[hi];
            switch (b) {
                case 0: return out_copy(h->name, out, cap);
                case 1: fmt_cpu_time(h->cpu_secs, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 2:
                    if (!h->net_bytes) { scopy(buf, sizeof(buf), "0 MB"); }
                    else fmt_bytes_auto(h->net_bytes, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                case 3:
                    if (!h->metered_bytes) { scopy(buf, sizeof(buf), "0 MB"); }
                    else fmt_bytes_auto(h->metered_bytes, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                case 4: snprintf(buf, sizeof(buf), "%llu", (unsigned long long)h->tile_updates); return out_copy(buf, out, cap);
                case 5:
                    if (!h->downloads_bytes) { scopy(buf, sizeof(buf), "0 MB"); }
                    else fmt_bytes_auto(h->downloads_bytes, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                default: return 0;
            }
        }

        // ---- Performance sidebar items ----
        case TM_S_PERF_SIDE: {
            if (a == 0) {
                if (b == 0) return out_copy("CPU", out, cap);
                if (b == 1) {
                    char p1[24], g1[32];
                    fmt_pct_int(s->cpu_total, p1, sizeof(p1));
                    fmt_ghz(s->cpu_ghz, g1, sizeof(g1));
                    snprintf(buf, sizeof(buf), "%s %s", p1, g1);
                    return out_copy(buf, out, cap);
                }
                if (b == 2) return 0;
                return 0;
            }
            if (a == 1) {
                if (b == 0) return out_copy("Memory", out, cap);
                if (b == 1) {
                    double pct = s->mem_total ? ((double)s->mem_in_use / (double)s->mem_total * 100.0) : 0.0;
                    snprintf(buf, sizeof(buf), "%.1f/%.1f GB (%d%%)",
                             (double)s->mem_in_use / (1024.0 * 1024.0 * 1024.0),
                             (double)s->mem_total / (1024.0 * 1024.0 * 1024.0), clamp_pct_i(pct));
                    return out_copy(buf, out, cap);
                }
                if (b == 2) return 0;
                return 0;
            }
            if (a >= 2 && a < 18) {
                uint32_t di = a - 2;
                if (di >= s->disk_count) return 0;
                const TmDisk *d = &s->disks[di];
                if (b == 0) {
                    fmt_disk_title(d, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                }
                if (b == 1) return out_copy(d->disk_type, out, cap);
                if (b == 2) { fmt_pct_int(d->active_pct, buf, sizeof(buf)); return out_copy(buf, out, cap); }
                return 0;
            }
            if (a >= 18 && a < 34) {
                uint32_t ni = a - 18;
                if (ni >= s->net_count) return 0;
                const TmNet *n = &s->nets[ni];
                if (b == 0) return out_copy(n->name[0] ? n->name : (n->is_wifi ? "Wi-Fi" : "Ethernet"), out, cap);
                if (b == 1) {
                    if (n->is_wifi && n->ssid[0]) return out_copy(n->ssid, out, cap);
                    return out_copy(n->conn_type, out, cap);
                }
                if (b == 2) {
                    double sb = n->send_bps * 8.0, rb = n->recv_bps * 8.0;
                    if (sb < 1e6 && rb < 1e6) {
                        double sk = sb / 1e3, rk = rb / 1e3;
                        char s1[16], s2[16];
                        if (sk < 0.05) scopy(s1, sizeof(s1), "0");
                        else if (sk < 100.0) snprintf(s1, sizeof(s1), "%.1f", sk);
                        else snprintf(s1, sizeof(s1), "%.0f", sk);
                        if (rk < 0.05) scopy(s2, sizeof(s2), "0");
                        else if (rk < 100.0) snprintf(s2, sizeof(s2), "%.1f", rk);
                        else snprintf(s2, sizeof(s2), "%.0f", rk);
                        snprintf(buf, sizeof(buf), "S: %s R: %s Kbps", s1, s2);
                    } else {
                        double sm = sb / 1e6, rm = rb / 1e6;
                        char s1[16], s2[16];
                        if (sm < 10.0) snprintf(s1, sizeof(s1), "%.1f", sm); else snprintf(s1, sizeof(s1), "%.0f", sm);
                        if (rm < 10.0) snprintf(s2, sizeof(s2), "%.1f", rm); else snprintf(s2, sizeof(s2), "%.0f", rm);
                        snprintf(buf, sizeof(buf), "S: %s R: %s Mbps", s1, s2);
                    }
                    return out_copy(buf, out, cap);
                }
                return 0;
            }
            if (a >= 34 && a < 42) {
                uint32_t gi = a - 34;
                if (gi >= s->gpu_count) return 0;
                const TmGpu *g = &s->gpus[gi];
                if (b == 0) { snprintf(buf, sizeof(buf), "GPU %u", g->index); return out_copy(buf, out, cap); }
                if (b == 1) return out_copy(g->name, out, cap);
                if (b == 2) {
                    char p1[24];
                    fmt_pct_int(g->util_pct, p1, sizeof(p1));
                    if (g->temp_c >= 0) snprintf(buf, sizeof(buf), "%s (%d \xC2\xB0" "C)", p1, g->temp_c);
                    else snprintf(buf, sizeof(buf), "%s N/A", p1);
                    return out_copy(buf, out, cap);
                }
                return 0;
            }
            return 0;
        }

        // ---- Performance CPU page ----
        case TM_S_PERF_CPU: {
            char nb[32];
            switch (a) {
                case 0: fmt_pct_int(s->cpu_total, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 1: fmt_ghz(s->cpu_ghz, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 2: fmt_u32(s->proc_count, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 3: fmt_u32(s->total_threads, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 4: fmt_u32(s->total_handles, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 5: fmt_uptime(s->uptime_sec, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 6: fmt_ghz(s->cpu_base_ghz, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 7: fmt_u32(s->cpu_sockets, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 8: fmt_u32(s->cpu_cores, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 9: fmt_u32(s->cpu_logical, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 10: return out_copy(s->cpu_virt ? "Enabled" : "Disabled", out, cap);
                case 11: fmt_cache_kb(s->l1_kb, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 12: fmt_cache_kb(s->l2_kb, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 13: fmt_cache_kb(s->l3_kb, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 14: fmt_u32(s->cpu_numa ? s->cpu_numa : 1, buf, sizeof(buf)); return out_copy(buf, out, cap);
                default: return 0;
            }
        }

        // ---- Performance Memory page ----
        case TM_S_PERF_MEM: {
            char nb[64];
            switch (a) {
                case 0: {
                    double used_gb = (double)s->mem_in_use / (1024.0 * 1024.0 * 1024.0);
                    double comp_mb = (double)s->mem_compressed / (1024.0 * 1024.0);
                    if (comp_mb >= 1024.0) snprintf(buf, sizeof(buf), "%.1f GB (%.1f GB)", used_gb, comp_mb / 1024.0);
                    else snprintf(buf, sizeof(buf), "%.1f GB (%.0f MB)", used_gb, comp_mb);
                    return out_copy(buf, out, cap);
                }
                case 1: fmt_gb_val((double)s->mem_avail / (1024.0 * 1024.0 * 1024.0), buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 2: {
                    double cu = (double)s->mem_committed / (1024.0 * 1024.0 * 1024.0);
                    double cl = (double)s->mem_commit_limit / (1024.0 * 1024.0 * 1024.0);
                    if (cl >= 100.0) snprintf(buf, sizeof(buf), "%.0f/%.0f GB", cu, cl);
                    else fmt_gb_pair(cu, cl, buf, sizeof(buf));
                    return out_copy(buf, out, cap);
                }
                case 3: fmt_gb_val((double)s->mem_cached / (1024.0 * 1024.0 * 1024.0), buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 4: fmt_pool(s->mem_paged_pool, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 5: fmt_pool(s->mem_nonpaged_pool, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 6: snprintf(buf, sizeof(buf), "%u MT/s", s->mem_speed_mts); return out_copy(buf, out, cap);
                case 7: snprintf(buf, sizeof(buf), "%u of %u", s->mem_slots_used, s->mem_slots_total); return out_copy(buf, out, cap);
                case 8: return out_copy(s->mem_form_factor, out, cap);
                case 9: {
                    uint64_t mb = (s->mem_hw_reserved + 524288u) / (1024u * 1024u);
                    fmt_u64_commas(mb, nb, sizeof(nb));
                    snprintf(buf, sizeof(buf), "%s MB", nb);
                    return out_copy(buf, out, cap);
                }
                case 10: return out_copy("Compressed memory is the amount of physical memory used by the memory compression store.", out, cap);
                default: return 0;
            }
        }

        // ---- Performance Disk page ----
        case TM_S_PERF_DISK: {
            if (a >= s->disk_count) return 0;
            const TmDisk *d = &s->disks[a];
            char nb[64];
            switch (b) {
                case 0: fmt_disk_title(d, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 1: return out_copy(d->model, out, cap);
                case 2: fmt_pct_int(d->active_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 3: if (d->avg_resp_ms < 0.05) return out_copy("0 ms", out, cap); fmt_f1s(d->avg_resp_ms, " ms", buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 4: fmt_disk_rate_auto(d->read_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 5: fmt_disk_rate_auto(d->write_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 6: fmt_bytes_gb_decimal(d->capacity_bytes, nb, sizeof(nb)); return out_copy(nb, out, cap);
                case 7: fmt_bytes_gb_decimal(d->formatted_bytes, nb, sizeof(nb)); return out_copy(nb, out, cap);
                case 8: return out_copy(d->is_system ? "Yes" : "No", out, cap);
                case 9: return out_copy(d->has_page_file ? "Yes" : "No", out, cap);
                case 10: return out_copy(d->disk_type, out, cap);
                case 11: fmt_disk_scale_label(d->scale_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                default: return 0;
            }
        }

        // ---- Performance Network page ----
        case TM_S_PERF_NET: {
            if (a >= s->net_count) return 0;
            const TmNet *n = &s->nets[a];
            switch (b) {
                case 0:
                    return out_copy(n->name[0] ? n->name : (n->is_wifi ? "Wi-Fi" : "Ethernet"), out, cap);
                case 1: return out_copy(n->adapter, out, cap);
                case 2: fmt_net_speed(n->send_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 3: fmt_net_speed(n->recv_bps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 4: fmt_net_scale_label(n->scale_kbps, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 5: return out_copy(n->ssid, out, cap);
                case 6: return out_copy(n->conn_type, out, cap);
                case 7: return out_copy(n->ipv4, out, cap);
                case 8: return out_copy(n->ipv6, out, cap);
                case 9: return out_copy(n->dns_suffix, out, cap);
                case 10: fmt_net_rate_auto((double)n->link_speed_bps / 8.0, buf, sizeof(buf)); return out_copy(buf, out, cap);
                default: return 0;
            }
        }

        // ---- Performance GPU page ----
        case TM_S_PERF_GPU: {
            if (b == 17) {
                if (s->hags_state == 2) return out_copy("On", out, cap);
                if (s->hags_state == 1) return out_copy("Off", out, cap);
                return 0;
            }
            if (a >= s->gpu_count) return 0;
            const TmGpu *g = &s->gpus[a];
            const double GB = 1024.0 * 1024.0 * 1024.0;
            switch (b) {
                case 0: snprintf(buf, sizeof(buf), "GPU %u", g->index); return out_copy(buf, out, cap);
                case 1: return out_copy(g->name, out, cap);
                case 2: fmt_pct_int(g->util_pct, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 3: fmt_gb_pair((double)g->ded_used / GB, (double)g->ded_total / GB, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 4: fmt_gb_pair((double)g->shared_used / GB, (double)g->shared_total / GB, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 5: fmt_gb_pair((double)(g->ded_used + g->shared_used) / GB, (double)(g->ded_total + g->shared_total) / GB, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 6:
                    if (g->temp_c >= 0) snprintf(buf, sizeof(buf), "%d \xC2\xB0" "C", g->temp_c);
                    else buf[0] = 0;
                    return out_copy(buf, out, cap);
                case 7: return out_copy(g->driver_ver, out, cap);
                case 8: {
                    if (strlen(g->driver_date) == 10 && g->driver_date[4] == '-' && g->driver_date[7] == '-') {
                        snprintf(buf, sizeof(buf), "%.2s/%.2s/%.4s", g->driver_date + 8, g->driver_date + 5, g->driver_date);
                        return out_copy(buf, out, cap);
                    }
                    return out_copy(g->driver_date, out, cap);
                }
                case 9: return out_copy(g->dx_ver[0] ? g->dx_ver : "12 (FL 12.1)", out, cap);
                case 10: return out_copy(g->location, out, cap);
                case 11: fmt_gb_val((double)g->ded_total / GB, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 12: fmt_gb_val((double)g->shared_total / GB, buf, sizeof(buf)); return out_copy(buf, out, cap);
                case 13: return out_copy(g->eng_name[0], out, cap);
                case 14: return out_copy(g->eng_name[1], out, cap);
                case 15: return out_copy(g->eng_name[2], out, cap);
                case 16: return out_copy(g->eng_name[3], out, cap);
                default: return 0;
            }
        }

        case TM_S_HISTORY_SINCE: return out_copy(s->history_since, out, cap);
        case TM_S_BIOS_TIME:
            if (!s->has_bios_ms) return 0;
            fmt_f1s((double)s->last_bios_ms / 1000.0, " seconds", buf, sizeof(buf));
            return out_copy(buf, out, cap);
        case 265: { // first service name hosted by PID a (Details -> Go to service(s))
            if (a == 0) return 0;
            ensure_services_loaded();
            uint64_t res = 0;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t cnt = 0;
            const TmService *svcs = aux_svcs(&cnt);
            if (cnt > TM_MAX_SVCS) cnt = TM_MAX_SVCS;
            for (uint32_t i = 0; i < cnt; i++) {
                if (svcs[i].pid == a && svcs[i].name[0]) {
                    res = out_copy(svcs[i].name, out, cap);
                    break;
                }
            }
            ReleaseSRWLockShared(&g_aux_lock);
            return res;
        }
        default:
            return tm_actions_get_str(cat, a, b, out, cap);
    }
}

uint64_t tm_get_str(uint32_t cat, uint32_t a, uint32_t b, uint8_t *out, uint64_t cap) {
    if (cat == TM_S_COL_LAYOUT) {
        if (tm_mock_active()) return 0;
        return tm_win_get_col_order(a, out, cap);
    }
    if (tm_mock_active()) return tm_mock_get_str(cat, a, b, out, cap);
    int show_values = atomic_load_explicit(&g_show_values, memory_order_relaxed);
    int show_full_user = atomic_load_explicit(&g_show_full_user, memory_order_relaxed);
    int mem_values = atomic_load_explicit(&g_mem_values, memory_order_relaxed);
    int disk_values = atomic_load_explicit(&g_disk_values, memory_order_relaxed);
    int net_values = atomic_load_explicit(&g_net_values, memory_order_relaxed);
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *s = snap_read_locked();
    uint64_t r = s ? get_str_locked(s, cat, a, b, out, cap, show_values, show_full_user, mem_values, disk_values, net_values) : 0;
    ReleaseSRWLockShared(&g_snap_lock);
    return r;
}

static float clamp01f(float v) {
    if (!isfinite(v)) return 0.0f;
    if (v < 0.0f) return 0.0f;
    if (v > 1.0f) return 1.0f;
    return v;
}

static uint64_t get_f32s_locked(const TmSnap *s, uint32_t cat, uint32_t a, uint32_t b, float *out, uint64_t cap) {
    if (!out) return 0;
    if (cat == TM_H_MEM_COMP) {
        uint64_t n = cap < 4 ? cap : 4;
        for (uint64_t i = 0; i < n; i++) out[i] = clamp01f(s->mem_comp[i]);
        return n;
    }
    const float *src = NULL;
    float tmp[TM_HIST_LEN_];
    uint64_t n = TM_HIST_LEN_;
    switch (cat) {
        case TM_H_CPU_TOTAL: src = s->h_cpu; break;
        case TM_H_CPU_KERNEL: src = s->h_cpu_kernel; break;
        case TM_H_CPU_CORE:
            if (a < TM_MAX_CORES && a < s->cpu_logical) src = s->h_core[a];
            break;
        case TM_H_MEM: src = s->h_mem; break;
        case TM_H_DISK_ACTIVE:
            if (a < s->disk_count) src = s->disks[a].h_active;
            break;
        case TM_H_DISK_READ:
        case TM_H_DISK_WRITE: {
            if (a >= s->disk_count) return 0;
            const TmDisk *d = &s->disks[a];
            double scale = d->scale_bps > 0.0 ? d->scale_bps : 102400.0;
            const float *raw = (cat == TM_H_DISK_READ) ? d->h_read_raw : d->h_write_raw;
            for (uint64_t i = 0; i < n; i++) {
                double pct = (double)raw[i] / scale * 100.0;
                if (pct < 0.0) pct = 0.0;
                if (pct > 100.0) pct = 100.0;
                tmp[i] = (float)pct;
            }
            src = tmp;
            break;
        }
        case TM_H_NET_RECV:
        case TM_H_NET_SEND: {
            if (a >= s->net_count) return 0;
            const TmNet *nt = &s->nets[a];
            double scale_bps = nt->scale_kbps * 1000.0 / 8.0;
            if (scale_bps <= 0.0) scale_bps = 12500.0; // 100 Kbps
            const float *raw = (cat == TM_H_NET_RECV) ? nt->h_recv_raw : nt->h_send_raw;
            for (uint64_t i = 0; i < n; i++) {
                double pct = (double)raw[i] / scale_bps * 100.0;
                if (pct < 0.0) pct = 0.0;
                if (pct > 100.0) pct = 100.0;
                tmp[i] = (float)pct;
            }
            src = tmp;
            break;
        }
        case TM_H_GPU_UTIL:
            if (a < s->gpu_count) src = s->gpus[a].h_util;
            break;
        case TM_H_GPU_ENG:
            if (a < s->gpu_count && b < 4) src = s->gpus[a].h_eng[b];
            break;
        case TM_H_GPU_DED:
        case TM_H_GPU_SHR: {
            if (a >= s->gpu_count) return 0;
            const TmGpu *g = &s->gpus[a];
            double total = (cat == TM_H_GPU_DED) ? (double)g->ded_total : (double)g->shared_total;
            if (total <= 0.0) total = 1.0;
            const float *raw = (cat == TM_H_GPU_DED) ? g->h_ded_raw : g->h_shr_raw;
            for (uint64_t i = 0; i < n; i++) {
                double pct = (double)raw[i] / total * 100.0;
                if (pct < 0.0) pct = 0.0;
                if (pct > 100.0) pct = 100.0;
                tmp[i] = (float)pct;
            }
            src = tmp;
            break;
        }
        default: return 0;
    }
    if (!src) return 0;
    uint64_t cnt = cap < n ? cap : n;
    memcpy(out, src, (size_t)cnt * sizeof(float));
    return cnt;
}

uint64_t tm_get_f32s(uint32_t cat, uint32_t a, uint32_t b, float *out, uint64_t cap) {
    if (tm_mock_active()) return tm_mock_get_f32s(cat, a, b, out, cap);
    if (!out) return 0;
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *s = snap_read_locked();
    uint64_t r = s ? get_f32s_locked(s, cat, a, b, out, cap) : 0;
    ReleaseSRWLockShared(&g_snap_lock);
    return r;
}

uint64_t tm_poll_gen(void) {
    if (tm_mock_active()) return tm_mock_gen();
    return (uint64_t)atomic_load(&g_gen);
}

uint64_t tm_snap_begin(void) {
    if (tm_mock_active()) return tm_mock_gen();
    AcquireSRWLockShared(&g_snap_lock);
    TmSnap *s = atomic_load(&g_ui_ptr);
    TmSnap *old = tls_snap;
    if (s != old) {
        if (s) atomic_fetch_add_explicit(&snap_alloc_of(s)->refs, 1, memory_order_acq_rel);
        if (old) atomic_fetch_sub_explicit(&snap_alloc_of(old)->refs, 1, memory_order_acq_rel);
        tls_snap = s;
    }
    uint64_t gen = (uint64_t)atomic_load(&g_gen);
    ReleaseSRWLockShared(&g_snap_lock);
    return gen ? gen : 1;
}

// ============================================================================
// Option / string setters and view actions
// ============================================================================

void tm_set_opt_sys(uint32_t key, int64_t val) {
    if (tm_mock_active()) { tm_mock_set_opt(key, val); return; }
    bool view_dirty = false;
    bool wake = false;
    bool tab_changed = false;
    bool paused_now = false;
    bool unfreeze = false;
    AcquireSRWLockExclusive(&g_lock);
    switch (key) {
        case TM_OPT_PROC_SORT_COL: g_opt.proc_sort_col = (int32_t)val; view_dirty = true; break;
        case TM_OPT_PROC_SORT_ASC: g_opt.proc_sort_asc = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_GROUP_BY_TYPE: g_opt.group_by_type = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_UPDATE_SPEED_MS:
            if (val < 0) val = 0;
            if (val > 60000) val = 60000;
            g_opt.update_speed_ms = (int32_t)val;
            wake = true;
            break;
        case TM_OPT_ALWAYS_ON_TOP: g_opt.always_on_top = val ? 1 : 0; break;
        case TM_OPT_DETAIL_SORT_COL: g_opt.detail_sort_col = (int32_t)val; view_dirty = true; break;
        case TM_OPT_DETAIL_SORT_ASC: g_opt.detail_sort_asc = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_SVC_SORT_COL: g_opt.svc_sort_col = (int32_t)val; view_dirty = true; break;
        case TM_OPT_SVC_SORT_ASC: g_opt.svc_sort_asc = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_STARTUP_SORT_COL: g_opt.startup_sort_col = (int32_t)val; view_dirty = true; break;
        case TM_OPT_STARTUP_SORT_ASC: g_opt.startup_sort_asc = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_USER_SORT_COL: g_opt.user_sort_col = (int32_t)val; view_dirty = true; break;
        case TM_OPT_USER_SORT_ASC: g_opt.user_sort_asc = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_HIST_SORT_COL: g_opt.hist_sort_col = (int32_t)val; view_dirty = true; break;
        case TM_OPT_HIST_SORT_ASC: g_opt.hist_sort_asc = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_ACTIVE_TAB:
            if (g_opt.active_tab != (int32_t)val) {
                g_opt.active_tab = (int32_t)val;
                wake = true;
                tab_changed = true;
                view_dirty = true;
            }
            break;
        case TM_OPT_SEARCH_X: g_opt.search_x = (int32_t)val; break;
        case TM_OPT_SEARCH_W: g_opt.search_w = (int32_t)val; break;
        case TM_OPT_SHOW_FULL_USER:
            g_opt.show_full_user = val ? 1 : 0;
            atomic_store_explicit(&g_show_full_user, g_opt.show_full_user, memory_order_relaxed);
            view_dirty = true;
            break;
        case TM_OPT_SHOW_ALL_HIST: g_opt.show_all_hist = val ? 1 : 0; view_dirty = true; break;
        case TM_OPT_MINIMIZE_ON_USE: g_opt.minimize_on_use = val ? 1 : 0; break;
        case TM_OPT_HIDE_MINIMIZED: g_opt.hide_minimized = val ? 1 : 0; break;
        case TM_OPT_SHOW_KERNEL_TIMES: g_opt.show_kernel_times = val ? 1 : 0; break;
        case TM_OPT_SHOW_LOGICAL_CPU: g_opt.show_logical_cpu = val ? 1 : 0; break;
        case TM_OPT_DEFAULT_TAB:
        case TM_OPT_DETAIL_COL_MASK:
        case TM_OPT_NAV_OPEN:
        case TM_OPT_SEARCH_VISIBLE:
        case TM_OPT_TEXT_FOCUSED:
        case TM_OPT_PROC_COL_MASK:
        case TM_OPT_HIST_COL_MASK:
        case TM_OPT_STARTUP_COL_MASK:
        case TM_OPT_USER_COL_MASK:
        case TM_OPT_SVC_COL_MASK:
        case TM_OPT_RESIZE_CURSOR:
            break; // persisted UI-only state: accepted as a no-op
        case TM_OPT_PROC_SHOW_VALUES:
            // Legacy Memory alias: 0 = values, 1 = percents.
            g_opt.show_values = val ? 1 : 0;
            g_opt.mem_values = (g_opt.show_values == 0);
            atomic_store_explicit(&g_show_values, g_opt.show_values, memory_order_relaxed);
            atomic_store_explicit(&g_mem_values, g_opt.mem_values ? 1 : 0, memory_order_relaxed);
            view_dirty = true;
            break;
        case TM_OPT_MEM_VALUES:
            g_opt.mem_values = val != 0;
            g_opt.show_values = g_opt.mem_values ? 0 : 1;
            atomic_store_explicit(&g_show_values, g_opt.show_values, memory_order_relaxed);
            atomic_store_explicit(&g_mem_values, g_opt.mem_values ? 1 : 0, memory_order_relaxed);
            view_dirty = true;
            break;
        case TM_OPT_DISK_VALUES:
            g_opt.disk_values = val != 0;
            atomic_store_explicit(&g_disk_values, g_opt.disk_values ? 1 : 0, memory_order_relaxed);
            view_dirty = true;
            break;
        case TM_OPT_NET_VALUES:
            g_opt.net_values = val != 0;
            atomic_store_explicit(&g_net_values, g_opt.net_values ? 1 : 0, memory_order_relaxed);
            view_dirty = true;
            break;
        case TM_OPT_SVC_HIGHLIGHT_PID:
            g_opt.svc_highlight_pid = (uint32_t)val;
            view_dirty = true;
            break;
        case TM_OPT_FREEZE: {
            bool now = val != 0;
            bool was = atomic_exchange(&g_freeze_flag, now);
            if (!now && was) { unfreeze = true; wake = true; }
            break;
        }
        default: break;
    }
    paused_now = g_opt.update_speed_ms <= 0;
    if (view_dirty) {
        atomic_fetch_add(&g_opt_ver, 1);
        publish_rebuilt_view_locked(&g_opt);
    }
    ReleaseSRWLockExclusive(&g_lock);
    if (tab_changed) {
        if (paused_now) {
            // Paused: only load the new tab's lazy list; do not overwrite Processes/Perf numbers.
            atomic_store(&g_paused_tab_refresh, true);
            if (wake && g_wake_event) SetEvent(g_wake_event);
            wake = false;
        } else {
            atomic_store(&g_force_flag, true);
        }
    }
    if (unfreeze) {
        atomic_store(&g_unfreeze_refresh, true);
        if (g_wake_event) SetEvent(g_wake_event);
        wake = false;
    }
    if (wake && g_wake_event) SetEvent(g_wake_event);
    if (view_dirty) tm_win_wake();
}

void tm_set_str(uint32_t key, const uint8_t *s, uint64_t len) {
    if (tm_mock_active()) { tm_mock_set_str(key, s, len); return; }
    if (key >= TM_STR_COL_ORDER_PROC && key <= TM_STR_COL_ORDER_SVC) {
        tm_win_set_col_order(key, s, len);
        return;
    }
    if (key != TM_STR_SEARCH) return;
    AcquireSRWLockExclusive(&g_lock);
    size_t n = 0;
    if (s && len) {
        if (len > sizeof(g_opt.search) - 1) len = sizeof(g_opt.search) - 1;
        for (; n < len; n++) {
            uint8_t c = s[n];
            if (c == 0) break;
            g_opt.search[n] = (char)c;
        }
    }
    g_opt.search[n] = 0;
    atomic_fetch_add(&g_opt_ver, 1);
    bool published = publish_rebuilt_view_locked(&g_opt);
    ReleaseSRWLockExclusive(&g_lock);
    if (published) tm_win_wake();
}

static int64_t act_toggle_proc_grp(uint64_t gid) {
    AcquireSRWLockExclusive(&g_lock);
    expanded_group_toggle(&g_opt, gid);
    atomic_fetch_add(&g_opt_ver, 1);
    bool published = publish_rebuilt_view_locked(&g_opt);
    ReleaseSRWLockExclusive(&g_lock);
    if (published) tm_win_wake();
    return 1;
}

static int64_t act_expand_all(bool expand) {
    AcquireSRWLockExclusive(&g_lock);
    if (!expand) {
        memset(g_opt.expanded_grps, 0, sizeof(g_opt.expanded_grps));
    } else {
        TmSnap *s = atomic_load(&g_ui_ptr);
        if (s) {
            for (uint32_t g = 0; g < s->group_count; g++) {
                if (s->groups[g].count > 1) expanded_group_add(&g_opt, s->groups[g].group_id);
            }
        }
    }
    atomic_fetch_add(&g_opt_ver, 1);
    bool published = publish_rebuilt_view_locked(&g_opt);
    ReleaseSRWLockExclusive(&g_lock);
    if (published) tm_win_wake();
    return 1;
}

static int64_t act_toggle_user(uint32_t sid) {
    AcquireSRWLockExclusive(&g_lock);
    expanded_user_toggle(&g_opt, sid);
    atomic_fetch_add(&g_opt_ver, 1);
    bool published = publish_rebuilt_view_locked(&g_opt);
    ReleaseSRWLockExclusive(&g_lock);
    if (published) tm_win_wake();
    return 1;
}

typedef NTSTATUS (NTAPI *NtProcFn)(HANDLE);
typedef BOOL (WINAPI *SetProcInfoFn)(HANDLE, int, LPVOID, DWORD);
typedef struct { ULONG Version; ULONG ControlMask; ULONG StateMask; } TmPowerThrottle;

static NtProcFn load_nt_proc_fn(const char *name) {
    HMODULE m = GetModuleHandleW(L"ntdll.dll");
    if (!m) return NULL;
    FARPROC fp = GetProcAddress(m, name);
    return (NtProcFn)(void *)fp;
}

static int64_t act_startup_toggle(uint32_t orig_idx, bool enable) {
    wchar_t reg_name[128];
    reg_name[0] = 0;
    uint32_t source = 0, hkcu = 0, wow64 = 0, runonce = 0;
    AcquireSRWLockShared(&g_aux_lock);
    uint32_t scnt = 0;
    const TmStartup *sall = aux_startups(&scnt);
    if (orig_idx < scnt) {
        const TmStartup *st = &sall[orig_idx];
        wcsncpy(reg_name, st->reg_name, 127);
        reg_name[127] = 0;
        source = st->source;
        hkcu = st->reg_hkcu;
        wow64 = st->reg_wow64;
        runonce = st->reg_runonce;
    }
    ReleaseSRWLockShared(&g_aux_lock);
    if (!reg_name[0] || source == 2) return 0;
    const wchar_t *sub = NULL;
    HKEY root;
    if (source == 1) {
        sub = L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\StartupFolder";
        root = hkcu ? HKEY_CURRENT_USER : HKEY_LOCAL_MACHINE;
    } else if (runonce) {
        sub = L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\RunOnce";
        root = hkcu ? HKEY_CURRENT_USER : HKEY_LOCAL_MACHINE;
    } else {
        if (hkcu) {
            sub = L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\Run";
            root = HKEY_CURRENT_USER;
        } else if (wow64) {
            sub = L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\Run32";
            root = HKEY_LOCAL_MACHINE;
        } else {
            sub = L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\Run";
            root = HKEY_LOCAL_MACHINE;
        }
    }
    HKEY key = NULL;
    if (RegCreateKeyExW(root, sub, 0, NULL, REG_OPTION_NON_VOLATILE, KEY_SET_VALUE, NULL, &key, NULL) != ERROR_SUCCESS)
        return 0;
    uint8_t data[12];
    memset(data, 0, sizeof(data));
    if (enable) {
        data[0] = 0x02;
    } else {
        data[0] = 0x03;
        FILETIME ft;
        GetSystemTimeAsFileTime(&ft);
        memcpy(data + 4, &ft.dwLowDateTime, 4);
        memcpy(data + 8, &ft.dwHighDateTime, 4);
    }
    LONG rc = RegSetValueExW(key, reg_name, 0, REG_BINARY, data, sizeof(data));
    RegCloseKey(key);
    if (rc != ERROR_SUCCESS) return 0;
    // Reflect immediately in the shared startup table; the forced tick rebuilds the view.
    AcquireSRWLockExclusive(&g_aux_lock);
    TmStartup *wall = aux_startups(&scnt);
    if (orig_idx < scnt) wall[orig_idx].enabled = enable ? 1 : 0;
    ReleaseSRWLockExclusive(&g_aux_lock);
    atomic_store(&g_refresh_secondary, true);
    atomic_store(&g_force_flag, true);
    if (g_wake_event) SetEvent(g_wake_event);
    atomic_fetch_add(&g_gen, 1);
    tm_win_wake();
    return 1;
}

static int64_t act_service_ctl(uint32_t act, const char *name) {
    if (!name || !*name) return 0;
    SC_HANDLE scm = OpenSCManagerW(NULL, NULL, SC_MANAGER_CONNECT);
    if (!scm) return 0;
    int64_t ok = 0;
    wchar_t wname[256];
    utf8_to_utf16(name, wname, 256);
    if (act == TM_ACT_SVC_START) {
        SC_HANDLE svc = OpenServiceW(scm, wname, SERVICE_START);
        if (svc) { ok = StartServiceW(svc, 0, NULL) ? 1 : 0; CloseServiceHandle(svc); }
    } else if (act == TM_ACT_SVC_STOP) {
        SC_HANDLE svc = OpenServiceW(scm, wname, SERVICE_STOP | SERVICE_QUERY_STATUS);
        if (svc) {
            SERVICE_STATUS st;
            ok = ControlService(svc, SERVICE_CONTROL_STOP, &st) ? 1 : 0;
            CloseServiceHandle(svc);
        }
    } else if (act == TM_ACT_SVC_RESTART) {
        SC_HANDLE svc = OpenServiceW(scm, wname, SERVICE_STOP | SERVICE_START | SERVICE_QUERY_STATUS);
        if (svc) {
            SERVICE_STATUS st;
            if (ControlService(svc, SERVICE_CONTROL_STOP, &st)) {
                for (int i = 0; i < 100; i++) {
                    SERVICE_STATUS_PROCESS ssp;
                    DWORD needed = 0;
                    if (!QueryServiceStatusEx(svc, SC_STATUS_PROCESS_INFO, (LPBYTE)&ssp, sizeof(ssp), &needed)) break;
                    if (ssp.dwCurrentState == SERVICE_STOPPED) break;
                    Sleep(50);
                }
                ok = StartServiceW(svc, 0, NULL) ? 1 : 0;
            }
            CloseServiceHandle(svc);
        }
    }
    CloseServiceHandle(scm);
    if (ok) {
        atomic_store(&g_refresh_secondary, true);
        atomic_store(&g_force_flag, true);
        if (g_wake_event) SetEvent(g_wake_event);
    }
    return ok;
}

static bool apply_efficiency_pid(uint32_t pid, bool enable) {
    HANDLE h = OpenProcess(PROCESS_SET_INFORMATION | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!h) return false;
    BOOL ok = SetPriorityClass(h, enable ? IDLE_PRIORITY_CLASS : NORMAL_PRIORITY_CLASS);
    static SetProcInfoFn s_set_info = NULL;
    static bool s_set_tried = false;
    if (!s_set_tried) {
        s_set_tried = true;
        HMODULE k32 = GetModuleHandleW(L"kernel32.dll");
        s_set_info = k32 ? (SetProcInfoFn)(void *)GetProcAddress(k32, "SetProcessInformation") : NULL;
    }
    if (s_set_info) {
        TmPowerThrottle pts;
        pts.Version = 1; pts.ControlMask = 1; pts.StateMask = enable ? 1u : 0u;
        s_set_info(h, 4, &pts, sizeof(pts));
    }
    CloseHandle(h);
    return ok != 0;
}

int64_t tm_sys_action(uint32_t act, uint64_t a, uint64_t b, const char *text) {
    switch (act) {
        case TM_ACT_TOGGLE_PROC_GRP: return act_toggle_proc_grp(a);
        case TM_ACT_TOGGLE_USER: return act_toggle_user((uint32_t)a);
        case TM_ACT_COLLAPSE_ALL_GRP: return act_expand_all(false);
        case TM_ACT_EXPAND_ALL_GRP: return act_expand_all(true);
        case TM_ACT_FORCE_REFRESH: tm_sys_force_refresh(); return 1;
        case TM_ACT_STARTUP_TOGGLE: {
            if (a >= TM_MAX_STARTUP) return 0;
            bool cur_enabled = false;
            bool found = false;
            AcquireSRWLockShared(&g_aux_lock);
            uint32_t scnt = 0;
            const TmStartup *sall = aux_startups(&scnt);
            if (a < scnt) {
                cur_enabled = sall[a].enabled != 0;
                found = true;
            }
            ReleaseSRWLockShared(&g_aux_lock);
            if (!found) return 0;
            return act_startup_toggle((uint32_t)a, !cur_enabled);
        }
        case TM_ACT_HISTORY_DELETE: tm_sys_delete_history(); return 1;
        case TM_ACT_TOGGLE_EFF_GRP: {
            if (!a) return 0;
            uint32_t pids[TM_MAX_GROUP_MEMBERS];
            uint32_t mcount = 0;
            bool enable = false;
            bool found = false;
            AcquireSRWLockShared(&g_snap_lock);
            const TmSnap *ui = snap_read_locked();
            if (ui) {
                for (uint32_t g = 0; g < ui->group_count; g++) {
                    if (ui->groups[g].group_id == a) {
                        const TmGroup *grp = &ui->groups[g];
                        enable = (grp->status_flags & 1u) == 0;
                        mcount = grp->count < TM_MAX_GROUP_MEMBERS ? grp->count : TM_MAX_GROUP_MEMBERS;
                        for (uint32_t m = 0; m < mcount; m++) {
                            uint32_t pi = grp->members[m];
                            pids[m] = (pi < ui->proc_count) ? ui->procs[pi].pid : 0;
                        }
                        found = true;
                        break;
                    }
                }
            }
            ReleaseSRWLockShared(&g_snap_lock);
            if (!found) return 0;
            int64_t any_ok = 0;
            for (uint32_t m = 0; m < mcount; m++) {
                uint32_t pid = pids[m];
                if (pid > 4 && apply_efficiency_pid(pid, enable)) any_ok = 1;
            }
            if (any_ok) tm_sys_mark_eff_dirty();
            return any_ok;
        }
        case TM_ACT_END_GROUP: {
            if (!a) return 0;
            uint32_t pids[TM_MAX_GROUP_MEMBERS];
            uint32_t mcount = 0;
            AcquireSRWLockShared(&g_snap_lock);
            const TmSnap *ui = snap_read_locked();
            if (ui) {
                for (uint32_t g = 0; g < ui->group_count; g++) {
                    if (ui->groups[g].group_id == a) {
                        const TmGroup *grp = &ui->groups[g];
                        mcount = grp->count < TM_MAX_GROUP_MEMBERS ? grp->count : TM_MAX_GROUP_MEMBERS;
                        for (uint32_t m = 0; m < mcount; m++) {
                            uint32_t pi = grp->members[m];
                            pids[m] = (pi < ui->proc_count) ? ui->procs[pi].pid : 0;
                        }
                        break;
                    }
                }
            }
            ReleaseSRWLockShared(&g_snap_lock);
            int64_t killed = 0;
            DWORD self_pid = GetCurrentProcessId();
            for (uint32_t m = 0; m < mcount; m++) {
                uint32_t pid = pids[m];
                if (pid <= 4 || pid == self_pid) continue;
                HANDLE h = OpenProcess(PROCESS_TERMINATE, FALSE, pid);
                if (!h) continue;
                BOOL ok = TerminateProcess(h, 1);
                CloseHandle(h);
                if (ok) killed++;
            }
            if (killed > 0) tm_sys_force_refresh();
            return killed;
        }
        case TM_ACT_EFFICIENCY: {
            if (!a) return 0;
            bool ok = apply_efficiency_pid((uint32_t)a, b != 0);
            if (ok) tm_sys_mark_eff_dirty();
            return ok ? 1 : 0;
        }
        case TM_ACT_ENSURE_SVCS_GOTO:
            return ensure_svcs_goto_action((uint32_t)a);
        case TM_ACT_PRIORITY: {
            if (!a) return 0;
            static const DWORD classes[6] = {
                REALTIME_PRIORITY_CLASS, HIGH_PRIORITY_CLASS, ABOVE_NORMAL_PRIORITY_CLASS,
                NORMAL_PRIORITY_CLASS, BELOW_NORMAL_PRIORITY_CLASS, IDLE_PRIORITY_CLASS
            };
            if (b > 5) return 0;
            HANDLE h = OpenProcess(PROCESS_SET_INFORMATION, FALSE, (DWORD)a);
            if (!h) return 0;
            BOOL ok = SetPriorityClass(h, classes[b]);
            CloseHandle(h);
            if (ok) tm_sys_force_refresh();
            return ok ? 1 : 0;
        }
        case TM_ACT_AFFINITY: {
            if (!a) return 0;
            HANDLE h = OpenProcess(PROCESS_SET_INFORMATION | PROCESS_QUERY_INFORMATION, FALSE, (DWORD)a);
            if (!h) return 0;
            BOOL ok = SetProcessAffinityMask(h, (DWORD_PTR)b);
            CloseHandle(h);
            return ok ? 1 : 0;
        }
        case TM_ACT_SUSPEND:
        case TM_ACT_RESUME: {
            if (!a) return 0;
            HANDLE h = OpenProcess(PROCESS_SUSPEND_RESUME, FALSE, (DWORD)a);
            if (!h) return 0;
            NtProcFn fn = load_nt_proc_fn(act == TM_ACT_SUSPEND ? "NtSuspendProcess" : "NtResumeProcess");
            NTSTATUS st = (NTSTATUS)0xC0000001L;
            if (fn) st = fn(h);
            CloseHandle(h);
            if (st >= 0) { tm_sys_force_refresh(); return 1; }
            return 0;
        }
        case TM_ACT_SVC_START:
        case TM_ACT_SVC_STOP:
        case TM_ACT_SVC_RESTART:
            return act_service_ctl(act, text);
        case TM_ACT_USER_DISCONNECT:
            return WTSDisconnectSession(WTS_CURRENT_SERVER_HANDLE, (DWORD)a, FALSE) ? 1 : 0;
        case TM_ACT_USER_LOGOFF:
            return WTSLogoffSession(WTS_CURRENT_SERVER_HANDLE, (DWORD)a, FALSE) ? 1 : 0;
        default:
            return 0;
    }
}

bool tm_sys_get_startup_entry_ex(uint32_t orig_idx, bool *enabled, uint32_t *source,
                                  bool *is_hklm,
                                  wchar_t *reg_name, size_t rn_cap,
                                  wchar_t *reg_path, size_t rp_cap,
                                  wchar_t *cmd, size_t cmd_cap) {
    if (reg_name && rn_cap) reg_name[0] = 0;
    if (reg_path && rp_cap) reg_path[0] = 0;
    if (cmd && cmd_cap) cmd[0] = 0;
    if (orig_idx >= TM_MAX_STARTUP) return false;
    wchar_t rn[128], rps[384];
    char cmdbuf[512];
    uint32_t src = 0, hkcu = 0, wow64 = 0, runonce = 0;
    bool en = false, hklm = false, found = false;
    rn[0] = 0;
    rps[0] = 0;
    cmdbuf[0] = 0;
    AcquireSRWLockShared(&g_aux_lock);
    uint32_t scnt = 0;
    const TmStartup *sall = aux_startups(&scnt);
    if (orig_idx < scnt) {
        const TmStartup *st = &sall[orig_idx];
        en = st->enabled != 0;
        src = st->source;
        hkcu = st->reg_hkcu;
        wow64 = st->reg_wow64;
        runonce = st->reg_runonce;
        hklm = st->is_hklm;
        wcsncpy(rn, st->reg_name, 127);
        rn[127] = 0;
        wcsncpy(rps, st->reg_path, 383);
        rps[383] = 0;
        scopy(cmdbuf, sizeof(cmdbuf), st->cmdline);
        found = true;
    }
    ReleaseSRWLockShared(&g_aux_lock);
    if (!found) return false;
    if (enabled) *enabled = en;
    if (source) *source = src;
    if (is_hklm) *is_hklm = hklm;
    if (reg_name && rn_cap) { wcsncpy(reg_name, rn, rn_cap - 1); reg_name[rn_cap - 1] = 0; }
    if (reg_path && rp_cap) {
        if (src == 2 && rps[0]) {
            wcsncpy(reg_path, rps, rp_cap - 1);
            reg_path[rp_cap - 1] = 0;
        } else if (src == 1) {
            expand_env_w(hkcu ? L"%APPDATA%\\Microsoft\\Windows\\Start Menu\\Programs\\Startup"
                              : L"%ProgramData%\\Microsoft\\Windows\\Start Menu\\Programs\\Startup",
                         reg_path, (DWORD)rp_cap);
        } else {
            const wchar_t *sub;
            if (hkcu) {
                sub = runonce ? L"Software\\Microsoft\\Windows\\CurrentVersion\\RunOnce"
                              : L"Software\\Microsoft\\Windows\\CurrentVersion\\Run";
            } else if (wow64) {
                sub = runonce ? L"Software\\WOW6432Node\\Microsoft\\Windows\\CurrentVersion\\RunOnce"
                              : L"Software\\WOW6432Node\\Microsoft\\Windows\\CurrentVersion\\Run";
            } else {
                sub = runonce ? L"Software\\Microsoft\\Windows\\CurrentVersion\\RunOnce"
                              : L"Software\\Microsoft\\Windows\\CurrentVersion\\Run";
            }
            wcsncpy(reg_path, sub, rp_cap - 1);
            reg_path[rp_cap - 1] = 0;
        }
    }
    if (cmd && cmd_cap) {
        utf8_to_utf16(cmdbuf, cmd, cmd_cap);
        cmd[cmd_cap - 1] = 0;
    }
    return true;
}

bool tm_sys_get_startup_entry(uint32_t orig_idx, bool *enabled, uint32_t *source,
                              wchar_t *reg_name, size_t rn_cap,
                              wchar_t *reg_path, size_t rp_cap,
                              wchar_t *cmd, size_t cmd_cap) {
    return tm_sys_get_startup_entry_ex(orig_idx, enabled, source, NULL,
                                       reg_name, rn_cap, reg_path, rp_cap, cmd, cmd_cap);
}

static void perf_summary_locked(const TmSnap *s, uint32_t sub, char *out, size_t cap) {
    size_t used = 0;
    #define APPEND_FMT(...) do { \
        if (used < cap) { \
            int _n = snprintf(out + used, cap - used, __VA_ARGS__); \
            if (_n > 0) used += (size_t)_n; \
            if (used >= cap) used = cap - 1; \
        } \
    } while (0)
    if (sub == 0) {
        char util[24], speed[32], base[32], upt[40], l1[24], l2[24], l3[24];
        fmt_pct_int(s->cpu_total, util, sizeof(util));
        fmt_ghz(s->cpu_ghz, speed, sizeof(speed));
        fmt_ghz(s->cpu_base_ghz, base, sizeof(base));
        fmt_uptime(s->uptime_sec, upt, sizeof(upt));
        fmt_cache_kb(s->l1_kb, l1, sizeof(l1));
        fmt_cache_kb(s->l2_kb, l2, sizeof(l2));
        fmt_cache_kb(s->l3_kb, l3, sizeof(l3));
        APPEND_FMT("CPU\n%s\n\nUtilization\t%s\nSpeed\t%s\nProcesses\t%u\nThreads\t%u\nHandles\t%u\nUp time\t%s\nBase speed\t%s\nSockets\t%u\nCores\t%u\nLogical processors\t%u\nVirtualization\t%s\nL1 cache\t%s\nL2 cache\t%s\nL3 cache\t%s\n",
            s->cpu_brand, util, speed, s->proc_count, s->total_threads, s->total_handles, upt, base,
            s->cpu_sockets, s->cpu_cores, s->cpu_logical, s->cpu_virt ? "Enabled" : "Disabled", l1, l2, l3);
        if (s->cpu_numa > 0) APPEND_FMT("NUMA nodes\t%u\n", s->cpu_numa);
    } else if (sub == 1) {
        char inuse[80], avail[32], committed[64], cached[32], paged[32], nonpaged[32], reserved[40];
        {
            double used_gb = (double)s->mem_in_use / (1024.0 * 1024.0 * 1024.0);
            double comp_mb = (double)s->mem_compressed / (1024.0 * 1024.0);
            if (comp_mb >= 1024.0) snprintf(inuse, sizeof(inuse), "%.1f GB (%.1f GB)", used_gb, comp_mb / 1024.0);
            else snprintf(inuse, sizeof(inuse), "%.1f GB (%.0f MB)", used_gb, comp_mb);
        }
        fmt_gb_val((double)s->mem_avail / (1024.0 * 1024.0 * 1024.0), avail, sizeof(avail));
        {
            double cu = (double)s->mem_committed / (1024.0 * 1024.0 * 1024.0);
            double cl = (double)s->mem_commit_limit / (1024.0 * 1024.0 * 1024.0);
            fmt_gb_pair(cu, cl, committed, sizeof(committed));
        }
        fmt_gb_val((double)s->mem_cached / (1024.0 * 1024.0 * 1024.0), cached, sizeof(cached));
        fmt_f0s((double)s->mem_paged_pool / (1024.0 * 1024.0), " MB", paged, sizeof(paged));
        fmt_f0s((double)s->mem_nonpaged_pool / (1024.0 * 1024.0), " MB", nonpaged, sizeof(nonpaged));
        fmt_bytes_auto(s->mem_hw_reserved, reserved, sizeof(reserved));
        APPEND_FMT("Memory\n%.1f GB\n\nIn use\t%s\nAvailable\t%s\nCommitted\t%s\nCached\t%s\nPaged pool\t%s\nNon-paged pool\t%s\nSpeed\t%u MT/s\nSlots used\t%u of %u\nForm factor\t%s\nHardware reserved\t%s\n",
            (double)s->mem_total / (1024.0 * 1024.0 * 1024.0), inuse, avail, committed, cached, paged, nonpaged,
            s->mem_speed_mts, s->mem_slots_used, s->mem_slots_total, s->mem_form_factor, reserved);
    } else if (sub >= 2 && sub < 18) {
        uint32_t di = sub - 2;
        if (di < s->disk_count) {
            const TmDisk *d = &s->disks[di];
            char r[32], w[32], act[24], title[64], capb[32], fmtb[32];
            fmt_disk_rate_auto(d->read_bps, r, sizeof(r));
            fmt_disk_rate_auto(d->write_bps, w, sizeof(w));
            fmt_pct_int(d->active_pct, act, sizeof(act));
            fmt_disk_title(d, title, sizeof(title));
            fmt_bytes_gb_decimal(d->capacity_bytes, capb, sizeof(capb));
            fmt_bytes_gb_decimal(d->formatted_bytes, fmtb, sizeof(fmtb));
            APPEND_FMT("%s\n%s\n\nActive time\t%s\nAverage response time\t%.1f ms\nRead speed\t%s\nWrite speed\t%s\nCapacity\t%s\nFormatted\t%s\nSystem disk\t%s\nPage file\t%s\nType\t%s\n",
                title, d->model, act, d->avg_resp_ms, r, w, capb, fmtb,
                d->is_system ? "Yes" : "No", d->has_page_file ? "Yes" : "No", d->disk_type);
        }
    } else if (sub >= 18 && sub < 34) {
        uint32_t ni = sub - 18;
        if (ni < s->net_count) {
            const TmNet *n = &s->nets[ni];
            char snd[32], rcv[32], link[48];
            fmt_net_speed(n->send_bps, snd, sizeof(snd));
            fmt_net_speed(n->recv_bps, rcv, sizeof(rcv));
            double mbps = (double)n->link_speed_bps / 1e6;
            if (mbps < 1000.0) fmt_f0s(mbps, " Mbps", link, sizeof(link));
            else fmt_f1s(mbps / 1000.0, " Gbps", link, sizeof(link));
            APPEND_FMT("%s\n%s\n\nSend\t%s\nReceive\t%s\nSSID\t%s\nConnection type\t%s\nIPv4 address\t%s\nIPv6 address\t%s\nLink speed\t%s\n",
                n->name, n->adapter, snd, rcv, n->ssid, n->conn_type, n->ipv4, n->ipv6, link);
        }
    } else if (sub >= 34 && sub < 42) {
        uint32_t gi = sub - 34;
        if (gi < s->gpu_count) {
            const TmGpu *g = &s->gpus[gi];
            const double GB = 1024.0 * 1024.0 * 1024.0;
            char temp_line[64];
            temp_line[0] = 0;
            if (g->temp_c >= 0) snprintf(temp_line, sizeof(temp_line), "Temperature\t%d \xC2\xB0" "C\n", g->temp_c);
            APPEND_FMT("GPU %u\n%s\n\nUtilization\t%d%%\nDedicated GPU memory\t%.1f/%.1f GB\nShared GPU memory\t%.1f/%.1f GB\nGPU memory\t%.1f/%.1f GB\n%sDriver version\t%s\nDriver date\t%s\nDirectX version\t%s\nPhysical location\t%s\n",
                g->index, g->name, clamp_pct_i(g->util_pct),
                (double)g->ded_used / GB, (double)g->ded_total / GB,
                (double)g->shared_used / GB, (double)g->shared_total / GB,
                (double)(g->ded_used + g->shared_used) / GB, (double)(g->ded_total + g->shared_total) / GB,
                temp_line, g->driver_ver, g->driver_date, g->dx_ver[0] ? g->dx_ver : "12 (FL 12.1)", g->location);
        }
    }
    #undef APPEND_FMT
}

void tm_sys_get_perf_summary(uint32_t sub, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *s = snap_read_locked();
    if (s) perf_summary_locked(s, sub, out, cap);
    ReleaseSRWLockShared(&g_snap_lock);
}

// ============================================================================
// Sampler: ABI structs for NT queries
// ============================================================================

typedef struct TmUnicodeString {
    uint16_t Length;
    uint16_t MaximumLength;
    uint32_t pad;
    const uint16_t *Buffer;
} TmUnicodeString;

typedef struct TmSysProcInfo {
    uint32_t NextEntryOffset;
    uint32_t NumberOfThreads;
    int64_t  WorkingSetPrivateSize;
    uint32_t HardFaultCount;
    uint32_t NumberOfThreadsHighWatermark;
    uint64_t CycleTime;
    int64_t  CreateTime;
    int64_t  UserTime;
    int64_t  KernelTime;
    TmUnicodeString ImageName;
    int32_t  BasePriority;
    uint32_t _pad2;
    uint64_t UniqueProcessId;
    uint64_t InheritedFromUniqueProcessId;
    uint32_t HandleCount;
    uint32_t SessionId;
    uint64_t UniqueProcessKey;
    uint64_t PeakVirtualSize;
    uint64_t VirtualSize;
    uint32_t PageFaultCount;
    uint32_t _pad3;
    uint64_t PeakWorkingSetSize;
    uint64_t WorkingSetSize;
    uint64_t QuotaPeakPagedPoolUsage;
    uint64_t QuotaPagedPoolUsage;
    uint64_t QuotaPeakNonPagedPoolUsage;
    uint64_t QuotaNonPagedPoolUsage;
    uint64_t PagefileUsage;
    uint64_t PeakPagefileUsage;
    uint64_t PrivatePageCount;
    int64_t  ReadOperationCount;
    int64_t  WriteOperationCount;
    int64_t  OtherOperationCount;
    int64_t  ReadTransferCount;
    int64_t  WriteTransferCount;
    int64_t  OtherTransferCount;
} TmSysProcInfo;
_Static_assert(sizeof(TmSysProcInfo) == 256, "SYSTEM_PROCESS_INFORMATION must be 256 bytes on x64");
_Static_assert(offsetof(TmSysProcInfo, SessionId) == 100, "SessionId offset");
_Static_assert(offsetof(TmSysProcInfo, WorkingSetPrivateSize) == 8, "WorkingSetPrivateSize offset");
_Static_assert(offsetof(TmSysProcInfo, WorkingSetSize) == 144, "WorkingSetSize offset");
_Static_assert(offsetof(TmSysProcInfo, ReadTransferCount) == 232, "ReadTransferCount offset");
_Static_assert(offsetof(TmSysProcInfo, WriteTransferCount) == 240, "WriteTransferCount offset");

typedef struct TmSysThreadInfo {
    int64_t  KernelTime;
    int64_t  UserTime;
    int64_t  CreateTime;
    uint32_t WaitTime;
    uint32_t _p0;
    uint64_t StartAddress;
    uint64_t ClientId[2];
    int32_t  Priority;
    int32_t  BasePriority;
    uint32_t ContextSwitches;
    uint32_t ThreadState;
    uint32_t WaitReason;
    uint32_t _p1;
} TmSysThreadInfo;
_Static_assert(sizeof(TmSysThreadInfo) == 80, "SYSTEM_THREAD_INFORMATION must be 80 bytes");

typedef struct TmProcPerfInfo {
    int64_t IdleTime;
    int64_t KernelTime;
    int64_t UserTime;
    int64_t DpcTime;
    int64_t InterruptTime;
    uint32_t InterruptCount;
    uint32_t _pad;
} TmProcPerfInfo;
_Static_assert(sizeof(TmProcPerfInfo) == 48, "SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION must be 48 bytes");

typedef struct TmPowerInfo {
    uint32_t Number;
    uint32_t MaxMhz;
    uint32_t CurrentMhz;
    uint32_t MhzLimit;
    uint32_t MaxIdleState;
    uint32_t CurrentIdleState;
} TmPowerInfo;

typedef struct TmGuid {
    uint32_t data1;
    uint16_t data2, data3;
    uint8_t  data4[8];
} TmGuid;

static bool kmt_query(D3DKMT_HANDLE adapter, KMTQUERYADAPTERINFOTYPE type, void *data, UINT size) {
    D3DKMT_QUERYADAPTERINFO q = { .hAdapter = adapter, .Type = type, .pPrivateDriverData = data, .PrivateDriverDataSize = size };
    return D3DKMTQueryAdapterInfo(&q) >= 0;
}

typedef struct TmProcGpu { uint32_t pid; double pct; char label[48]; } TmProcGpu;

// ============================================================================
// Sampler state (owned by sampler thread after baseline)
// ============================================================================

typedef struct PrevProc {
    uint32_t pid;
    uint8_t  used;
    uint8_t  meta_requested;
    uint8_t  user_state; // 0 unresolved, 1 ok, 2 failed
    uint8_t  path_state;
    uint8_t  eff_checked;
    uint8_t  eff_state;
    uint64_t create_time;
    int64_t  cpu_100ns;
    uint64_t io_rw_bytes, net_bytes;
    uint32_t last_epoch;
    uint32_t icon_slot;
    char     user[64];
    char     path[260];
    char     arch[12];
} PrevProc;

typedef struct FileMetaCache {
    char path[400];
    char desc[160];
    char company[128];
    uint8_t valid;
} FileMetaCache;

typedef struct DiskTrack {
    uint32_t index;
    HANDLE   h;
    bool     has_prev;
    uint64_t br, bw, rt, wt, idle, transfers;
} DiskTrack;

typedef struct SvcGroupCache {
    char name[96];
    char group[64];
    uint8_t used;
} SvcGroupCache;

typedef struct HistPrev {
    uint32_t pid;
    uint8_t  used;
    uint64_t create_time;
    int64_t  cpu_100ns;
    uint32_t last_epoch;
} HistPrev;

typedef struct HistJob { uint64_t luid; uint32_t pid; uint16_t gi; uint8_t eng; double total; } HistJob;

// PDH (loaded dynamically so pdh.dll/perflib are never touched unless the Performance tab is shown)
typedef struct PdhItem { char name[192]; double val; } PdhItem;
typedef struct PdhArr { PdhItem *items; uint32_t count; uint32_t cap; } PdhArr;
enum { PD_DISK_READ, PD_DISK_WRITE, PD_DISK_TIME, PD_DISK_XFER, PD_GPU_UTIL, PD_GPU_DED, PD_GPU_SHR, PD_CPU_PERF, PD_COUNT };

typedef PDH_STATUS (WINAPI *TmPdhOpenQueryW)(LPCWSTR, DWORD_PTR, PDH_HQUERY *);
typedef PDH_STATUS (WINAPI *TmPdhAddCounterW)(PDH_HQUERY, LPCWSTR, DWORD_PTR, PDH_HCOUNTER *);
typedef PDH_STATUS (WINAPI *TmPdhCollectQueryData)(PDH_HQUERY);
typedef PDH_STATUS (WINAPI *TmPdhGetFormattedCounterArrayW)(PDH_HCOUNTER, DWORD, LPDWORD, LPDWORD, PDH_FMT_COUNTERVALUE_ITEM_W *);
typedef PDH_STATUS (WINAPI *TmPdhCloseQuery)(PDH_HQUERY);

static struct {
    // hw static
    char os_version[128];
    uint32_t os_build;
    char cpu_brand[128];
    double cpu_base_ghz;
    uint32_t logical, cores, sockets, numa, l1_kb, l2_kb, l3_kb;
    uint8_t cpu_virt;
    uint64_t mem_installed;
    uint32_t mem_speed_mts, mem_slots_used, mem_slots_total;
    char mem_type[16], form_factor[24];

    // qpc / timing
    LARGE_INTEGER qpc_freq;
    int64_t last_qpc;
    bool have_qpc;
    uint32_t epoch;
    uint32_t hist_epoch;
    uint64_t grid_offset;
    uint64_t seq;

    // cpu per-core prev
    bool have_cpu_prev;
    int64_t pc_idle[TM_MAX_CORES], pc_kernel[TM_MAX_CORES], pc_user[TM_MAX_CORES];
    int pc_count;
    // memory prev
    uint64_t prev_mem_commit;

    // prev process table
    PrevProc prev[TM_PREV_CAP];

    // file meta cache
    FileMetaCache fmeta[TM_FMETA_CAP];
    uint32_t fmeta_next;

    // pdh (lazily loaded from pdh.dll only while the Performance tab is visible)
    PDH_HQUERY pdh_q;
    PDH_HCOUNTER pdh_c[PD_COUNT];
    bool pdh_ok;
    bool pdh_failed;
    HMODULE pdh_mod;
    void *pdh_open, *pdh_add, *pdh_collect, *pdh_get_arr, *pdh_close;
    PdhArr pdh_arr[PD_COUNT];

    // disks
    TmDisk disks[TM_MAX_DISKS];
    uint32_t disk_count;
    DiskTrack disk_tracks[TM_MAX_DISKS];
    uint32_t disk_track_count;
    uint64_t disk_last_refresh_ms;

    // nets
    TmNet net_defs[TM_MAX_NETS];
    uint32_t net_count;
    uint64_t net_prev_in[TM_MAX_NETS], net_prev_out[TM_MAX_NETS];
    uint8_t net_prev_ok[TM_MAX_NETS];
    uint64_t net_last_wifi_ms;
    bool wlan_tried;
    HMODULE wlan_mod;
    void *wlan_open, *wlan_close, *wlan_enum, *wlan_query, *wlan_free;

    // gpus
    TmGpu gpu_defs[TM_MAX_GPUS];
    uint32_t gpu_count;
    bool perf_sampled;

    // services
    TmService svc_all[TM_MAX_SVCS];
    uint32_t svc_count;
    bool svc_loaded;
    uint64_t svc_last_ms;
    SvcGroupCache svc_grp[TM_SVC_GRP_CAP];
    uint32_t svc_grp_count;

    // startup
    TmStartup startup_all[TM_MAX_STARTUP];
    uint32_t startup_count;
    uint64_t bios_ms;
    bool has_bios;
    bool startup_loaded;
    bool users_loaded;
    uint64_t users_last_ms;

    // users
    TmUser users[TM_MAX_USERS];
    uint32_t user_count;

    // history
    TmHist hist[TM_MAX_HISTORY];
    uint32_t hist_count;
    bool hist_seeded;
    HistPrev hist_prev[TM_HIST_PREV_CAP];
    char current_user[64];

    // process query buffer
    uint8_t *proc_buf;
    size_t proc_buf_cap;

    // histories
    float h_cpu[TM_HIST_LEN_];
    float h_cpu_kernel[TM_HIST_LEN_];
    float h_core[TM_MAX_CORES][TM_HIST_LEN_];
    float h_mem[TM_HIST_LEN_];
    float h_disk_active[TM_MAX_DISKS][TM_HIST_LEN_];
    float h_disk_read[TM_MAX_DISKS][TM_HIST_LEN_];
    float h_disk_write[TM_MAX_DISKS][TM_HIST_LEN_];
    float h_net_recv[TM_MAX_NETS][TM_HIST_LEN_];
    float h_net_send[TM_MAX_NETS][TM_HIST_LEN_];
    float h_gpu_util[TM_MAX_GPUS][TM_HIST_LEN_];
    float h_gpu_eng[TM_MAX_GPUS][4][TM_HIST_LEN_];
    float h_gpu_ded[TM_MAX_GPUS][TM_HIST_LEN_];
    float h_gpu_shr[TM_MAX_GPUS][TM_HIST_LEN_];

    // per-tick process gpu assignment
    TmProcGpu proc_gpu[512];
    uint32_t proc_gpu_count;

    // perf outputs cached
    float mem_comp[4];
    double last_cpu_total;
    uint8_t hags_state; // 0 absent/unknown, 1 Off, 2 On
} g_s;

static TmService *aux_svcs(uint32_t *count) {
    if (count) *count = g_s.svc_count;
    return g_s.svc_all;
}
static TmStartup *aux_startups(uint32_t *count) {
    if (count) *count = g_s.startup_count;
    return g_s.startup_all;
}

static void ensure_services_loaded(void) {
    if (!g_s.svc_loaded) {
        refresh_services();
        g_s.svc_loaded = true;
    }
}

static int64_t ensure_svcs_goto_action(uint32_t pid) {
    int64_t count = 0;
    AcquireSRWLockExclusive(&g_lock);
    ensure_services_loaded();
    g_opt.svc_highlight_pid = pid;
    if (pid != 0) {
        AcquireSRWLockShared(&g_aux_lock);
        uint32_t cnt = g_s.svc_count;
        if (cnt > TM_MAX_SVCS) cnt = TM_MAX_SVCS;
        for (uint32_t i = 0; i < cnt; i++) {
            if (g_s.svc_all[i].pid == pid) count++;
        }
        ReleaseSRWLockShared(&g_aux_lock);
    }
    atomic_fetch_add(&g_opt_ver, 1);
    bool published = publish_rebuilt_view_locked(&g_opt);
    ReleaseSRWLockExclusive(&g_lock);
    if (published) tm_win_wake();
    return count;
}

// history helpers
static void hist_push(float *h, float v) {
    memmove(h, h + 1, (TM_HIST_LEN_ - 1) * sizeof(float));
    h[TM_HIST_LEN_ - 1] = v;
}

// ============================================================================
// Registry / wide helpers
// ============================================================================

static bool reg_get_sz(HKEY root, const wchar_t *sub, const wchar_t *val, wchar_t *out, DWORD out_chars) {
    if (!out || out_chars == 0) return false;
    DWORD bytes = out_chars * sizeof(wchar_t);
    if (RegGetValueW(root, sub, val, RRF_RT_REG_SZ | RRF_RT_REG_EXPAND_SZ, NULL, out, &bytes) != ERROR_SUCCESS) {
        out[0] = 0;
        return false;
    }
    if (bytes >= sizeof(wchar_t)) out[(bytes / sizeof(wchar_t)) - 1] = 0;
    else out[0] = 0;
    return true;
}

static bool reg_get_dword(HKEY root, const wchar_t *sub, const wchar_t *val, uint32_t *out) {
    DWORD v = 0, sz = sizeof(v);
    if (RegGetValueW(root, sub, val, RRF_RT_REG_DWORD, NULL, &v, &sz) != ERROR_SUCCESS) return false;
    *out = (uint32_t)v;
    return true;
}

// Hardware-accelerated GPU scheduling (HAGS): HwSchMode == 2 means On.
static void probe_hags(void) {
    uint32_t mode = 0;
    if (reg_get_dword(HKEY_LOCAL_MACHINE, L"SYSTEM\\CurrentControlSet\\Control\\GraphicsDrivers", L"HwSchMode", &mode))
        g_s.hags_state = (mode == 2u) ? 2u : 1u;
    else
        g_s.hags_state = 0u;
}

static bool reg_get_u64(HKEY root, const wchar_t *sub, const wchar_t *val, uint64_t *out) {
    uint8_t buf[16];
    DWORD sz = sizeof(buf);
    if (RegGetValueW(root, sub, val, RRF_RT_ANY, NULL, buf, &sz) != ERROR_SUCCESS) return false;
    if (sz >= 8) {
        uint64_t v = 0;
        memcpy(&v, buf, 8);
        *out = v;
        return true;
    }
    if (sz >= 4) {
        uint32_t v = 0;
        memcpy(&v, buf, 4);
        *out = (uint64_t)v;
        return true;
    }
    return false;
}

static void trim_ws(char *s) {
    if (!s) return;
    size_t n = strlen(s);
    while (n > 0 && (s[n - 1] == ' ' || s[n - 1] == '\t' || s[n - 1] == '\r' || s[n - 1] == '\n')) s[--n] = 0;
    size_t i = 0;
    while (s[i] == ' ' || s[i] == '\t') i++;
    if (i) memmove(s, s + i, n - i + 1);
}

static void normalize_name_lower(const char *s, char *out, size_t cap) {
    size_t o = 0;
    if (s) {
        for (; *s && o + 1 < cap; s++) {
            unsigned char c = (unsigned char)*s;
            if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) out[o++] = (char)c;
            else if (c >= 'A' && c <= 'Z') out[o++] = (char)(c + 32);
        }
    }
    out[o] = 0;
}

static void expand_env_w(const wchar_t *in, wchar_t *out, DWORD out_chars) {
    if (!out || out_chars == 0) return;
    DWORD n = ExpandEnvironmentStringsW(in, out, out_chars);
    if (n == 0 || n > out_chars) {
        wcsncpy(out, in, out_chars - 1);
        out[out_chars - 1] = 0;
    }
}

// ============================================================================
// File version metadata (cached)
// ============================================================================

static void query_version_meta_w(const wchar_t *wpath, char *desc, size_t dcap, char *pub, size_t pcap) {
    if (desc && dcap) desc[0] = 0;
    if (pub && pcap) pub[0] = 0;
    if (!wpath || !wpath[0]) return;
    DWORD dummy = 0;
    DWORD sz = GetFileVersionInfoSizeW(wpath, &dummy);
    if (sz == 0 || sz > 4 * 1024 * 1024) return;
    uint8_t *block = (uint8_t *)malloc(sz);
    if (!block) return;
    if (GetFileVersionInfoW(wpath, 0, sz, block)) {
        struct Lang { uint16_t lang, cp; };
        struct Lang langs[8];
        int nlangs = 0;
        void *ptr = NULL; UINT psz = 0;
        if (VerQueryValueW(block, L"\\VarFileInfo\\Translation", &ptr, &psz) && ptr && psz >= 4) {
            int cnt = (int)(psz / 4);
            if (cnt > 8) cnt = 8;
            for (int i = 0; i < cnt; i++) {
                uint16_t pair[2];
                memcpy(pair, (uint8_t *)ptr + i * 4, 4);
                langs[nlangs].lang = pair[0];
                langs[nlangs].cp = pair[1];
                nlangs++;
            }
        }
        if (nlangs == 0) { langs[0].lang = 0x0409; langs[0].cp = 0x04b0; nlangs = 1; }
        static const wchar_t *keys[2] = { L"FileDescription", L"CompanyName" };
        char *outs[2] = { desc, pub };
        size_t caps[2] = { dcap, pcap };
        for (int k = 0; k < 2; k++) {
            if (!outs[k] || caps[k] == 0) continue;
            for (int li = 0; li < nlangs; li++) {
                wchar_t sub[96];
                swprintf(sub, 96, L"\\StringFileInfo\\%04x%04x\\%s", langs[li].lang, langs[li].cp, keys[k]);
                void *vp = NULL; UINT vsz = 0;
                if (VerQueryValueW(block, sub, &vp, &vsz) && vp && vsz > 0) {
                    const wchar_t *ws = (const wchar_t *)vp;
                    size_t wl = wcslen(ws);
                    if (wl > 0) {
                        utf16_to_utf8(ws, wl, outs[k], caps[k]);
                        trim_ws(outs[k]);
                        if (outs[k][0]) break;
                    }
                }
            }
            if (k == 0 && (!outs[0] || !outs[0][0])) {
                // try ProductName
                for (int li = 0; li < nlangs && li < 1; li++) {
                    wchar_t sub[96];
                    swprintf(sub, 96, L"\\StringFileInfo\\%04x%04x\\ProductName", langs[li].lang, langs[li].cp);
                    void *vp = NULL; UINT vsz = 0;
                    if (VerQueryValueW(block, sub, &vp, &vsz) && vp && vsz > 0) {
                        const wchar_t *ws = (const wchar_t *)vp;
                        utf16_to_utf8(ws, wcslen(ws), outs[0], caps[0]);
                        trim_ws(outs[0]);
                    }
                }
            }
        }
    }
    free(block);
}

static void lookup_file_meta(const char *path_utf8, const wchar_t *wpath_opt, char *desc, size_t dcap, char *pub, size_t pcap) {
    if (desc && dcap) desc[0] = 0;
    if (pub && pcap) pub[0] = 0;
    if (!path_utf8 || !path_utf8[0]) return;
    for (uint32_t i = 0; i < TM_FMETA_CAP; i++) {
        if (g_s.fmeta[i].valid && ci_cmp(g_s.fmeta[i].path, path_utf8) == 0) {
            if (desc && dcap) scopy(desc, dcap, g_s.fmeta[i].desc);
            if (pub && pcap) scopy(pub, pcap, g_s.fmeta[i].company);
            return;
        }
    }
    wchar_t wbuf[512];
    const wchar_t *wp = wpath_opt;
    if (!wp || !wp[0]) {
        utf8_to_utf16(path_utf8, wbuf, 512);
        wp = wbuf;
    }
    char d[160], p[128];
    query_version_meta_w(wp, d, sizeof(d), p, sizeof(p));
    uint32_t idx = g_s.fmeta_next++ % TM_FMETA_CAP;
    FileMetaCache *fc = &g_s.fmeta[idx];
    memset(fc, 0, sizeof(*fc));
    scopy(fc->path, sizeof(fc->path), path_utf8);
    scopy(fc->desc, sizeof(fc->desc), d);
    scopy(fc->company, sizeof(fc->company), p);
    fc->valid = 1;
    if (desc && dcap) scopy(desc, dcap, d);
    if (pub && pcap) scopy(pub, pcap, p);
}

// ============================================================================
// Hardware static probes
// ============================================================================

static void probe_smbios(void) {
    uint32_t sig = 0x52534D42u; // 'RSMB'
    UINT needed = GetSystemFirmwareTable(sig, 0, NULL, 0);
    if (needed < 8) return;
    uint8_t *buf = (uint8_t *)malloc(needed);
    if (!buf) return;
    UINT got = GetSystemFirmwareTable(sig, 0, buf, needed);
    if (got < 8) { free(buf); return; }
    size_t data_end = got < needed ? got : needed;
    size_t table_len = (size_t)buf[4] | ((size_t)buf[5] << 8) | ((size_t)buf[6] << 16) | ((size_t)buf[7] << 24);
    size_t end = table_len + 8;
    if (end > data_end) end = data_end;

    uint32_t slots_total = 0, slots_used = 0, speed = 0;
    uint64_t installed = 0;
    char mem_type[16] = "", form_factor[24] = "";
    size_t off = 8;
    while (off + 4 <= end) {
        uint8_t stype = buf[off];
        size_t len = buf[off + 1];
        if (len < 4 || off + len > end) break;
        if (stype == 17 && len >= 0x1B) {
            slots_total++;
            uint16_t raw_size = 0;
            memcpy(&raw_size, buf + off + 12, 2);
            uint16_t size_field = raw_size & 0x7FFF;
            uint64_t bytes = 0;
            if (raw_size == 0x7FFF) {
                if (len >= 0x20) {
                    uint32_t mb = 0;
                    memcpy(&mb, buf + off + 28, 4);
                    bytes = (uint64_t)mb * 1024ull * 1024ull;
                }
            } else if (raw_size == 0xFFFF || size_field == 0) {
                bytes = 0;
            } else if (raw_size & 0x8000) {
                bytes = (uint64_t)size_field * 1024ull;
            } else {
                bytes = (uint64_t)size_field * 1024ull * 1024ull;
            }
            if (raw_size != 0xFFFF && size_field != 0) {
                slots_used++;
                installed += bytes;
                if (!mem_type[0]) {
                    uint8_t code = buf[off + 0x12];
                    const char *mt = "";
                    switch (code) {
                        case 0x12: mt = "DDR"; break;
                        case 0x13: mt = "DDR2"; break;
                        case 0x18: mt = "DDR3"; break;
                        case 0x1A: mt = "DDR4"; break;
                        case 0x1B: mt = "LPDDR"; break;
                        case 0x1C: mt = "LPDDR2"; break;
                        case 0x1D: mt = "LPDDR3"; break;
                        case 0x1E: mt = "LPDDR4"; break;
                        case 0x22: mt = "DDR5"; break;
                        case 0x23: mt = "LPDDR5"; break;
                        default: break;
                    }
                    if (mt[0]) scopy(mem_type, sizeof(mem_type), mt);
                }
            }
            uint16_t configured = 0, rated = 0;
            if (len >= 0x22) memcpy(&configured, buf + off + 32, 2);
            memcpy(&rated, buf + off + 21, 2);
            uint16_t sp = configured ? configured : rated;
            if (sp > speed) speed = sp;
            if (!form_factor[0]) {
                switch (buf[off + 14]) {
                    case 0x03: scopy(form_factor, sizeof(form_factor), "SIMM"); break;
                    case 0x09: scopy(form_factor, sizeof(form_factor), "DIMM"); break;
                    case 0x0B: scopy(form_factor, sizeof(form_factor), "RIMM"); break;
                    case 0x0C: scopy(form_factor, sizeof(form_factor), "SODIMM"); break;
                    case 0x0D: scopy(form_factor, sizeof(form_factor), "SODIMM"); break;
                    case 0x0E: scopy(form_factor, sizeof(form_factor), "DIMM"); break;
                    case 0x10: scopy(form_factor, sizeof(form_factor), "Row of chips"); break;
                    default: break;
                }
            }
        } else if (stype == 127) {
            break;
        }
        size_t next = off + len;
        while (next + 1 < end) {
            if (buf[next] == 0 && buf[next + 1] == 0) { next += 2; break; }
            next++;
        }
        if (next <= off) break;
        off = next;
    }
    g_s.mem_installed = installed;
    g_s.mem_slots_total = slots_total;
    g_s.mem_slots_used = slots_used;
    g_s.mem_speed_mts = speed;
    if (mem_type[0]) scopy(g_s.mem_type, sizeof(g_s.mem_type), mem_type);
    if (form_factor[0]) scopy(g_s.form_factor, sizeof(g_s.form_factor), form_factor);
    else if (slots_total > 0) scopy(g_s.form_factor, sizeof(g_s.form_factor), "DIMM");
    free(buf);
}

static void probe_os_version(void) {
    typedef LONG (WINAPI *RtlGetVersionFn)(void *);
    struct { ULONG sz, major, minor, build, platform; WCHAR csd[128]; } vi;
    memset(&vi, 0, sizeof(vi));
    vi.sz = sizeof(vi);
    HMODULE nt = GetModuleHandleW(L"ntdll.dll");
    RtlGetVersionFn fn = nt ? (RtlGetVersionFn)(void *)GetProcAddress(nt, "RtlGetVersion") : NULL;
    if (fn) fn(&vi);
    uint32_t build = vi.build;
    wchar_t product[160], build_str[32];
    uint32_t ubr = 0;
    if (!reg_get_sz(HKEY_LOCAL_MACHINE, L"SOFTWARE\\Microsoft\\Windows NT\\CurrentVersion", L"ProductName", product, 160))
        wcscpy(product, L"Windows 11");
    if (!build && reg_get_sz(HKEY_LOCAL_MACHINE, L"SOFTWARE\\Microsoft\\Windows NT\\CurrentVersion", L"CurrentBuildNumber", build_str, 32))
        build = (uint32_t)_wtoi(build_str);
    reg_get_dword(HKEY_LOCAL_MACHINE, L"SOFTWARE\\Microsoft\\Windows NT\\CurrentVersion", L"UBR", &ubr);
    (void)ubr;
    if (build >= 22000 && wcsncmp(product, L"Windows 10", 10) == 0) {
        memcpy(product, L"Windows 11", 10 * sizeof(wchar_t));
    }
    char pu[256];
    utf16_to_utf8(product, wcslen(product), pu, sizeof(pu));
    snprintf(g_s.os_version, sizeof(g_s.os_version), "%s (Build %u)", pu, build);
    g_s.os_build = build;
}

static void probe_cpu_static(void) {
    wchar_t ws[256];
    if (reg_get_sz(HKEY_LOCAL_MACHINE, L"HARDWARE\\DESCRIPTION\\System\\CentralProcessor\\0", L"ProcessorNameString", ws, 256)) {
        utf16_to_utf8(ws, wcslen(ws), g_s.cpu_brand, sizeof(g_s.cpu_brand));
        trim_ws(g_s.cpu_brand);
    }
    if (!g_s.cpu_brand[0]) scopy(g_s.cpu_brand, sizeof(g_s.cpu_brand), "Unknown Processor");
    uint32_t mhz = 0;
    if (reg_get_dword(HKEY_LOCAL_MACHINE, L"HARDWARE\\DESCRIPTION\\System\\CentralProcessor\\0", L"~MHz", &mhz) && mhz > 0)
        g_s.cpu_base_ghz = (double)mhz / 1000.0;

    DWORD logical = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
    if (logical == 0) {
        SYSTEM_INFO si; GetSystemInfo(&si);
        logical = si.dwNumberOfProcessors;
    }
    if (logical == 0) logical = 1;
    if (logical > TM_MAX_CORES) logical = TM_MAX_CORES;
    g_s.logical = logical;

    uint32_t sockets = 0, cores = 0, numa = 0, l1 = 0, l2 = 0, l3 = 0;
    DWORD needed = 0;
    GetLogicalProcessorInformationEx(RelationAll, NULL, &needed);
    if (needed > 0) {
        uint8_t *buf = (uint8_t *)malloc(needed);
        if (buf) {
            DWORD ret = needed;
            if (GetLogicalProcessorInformationEx(RelationAll, (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)buf, &ret)) {
                size_t off = 0;
                while (off + 8 <= ret) {
                    uint32_t rel = 0, sz = 0;
                    memcpy(&rel, buf + off, 4);
                    memcpy(&sz, buf + off + 4, 4);
                    if (sz < 8 || off + sz > ret) break;
                    if (rel == RelationProcessorPackage) sockets++;
                    else if (rel == RelationProcessorCore) cores++;
                    else if (rel == RelationNumaNode) numa++;
                    else if (rel == RelationCache && sz >= 8 + 16) {
                        uint8_t level = buf[off + 8];
                        uint32_t cache_size = 0;
                        memcpy(&cache_size, buf + off + 12, 4);
                        uint32_t kb = cache_size / 1024;
                        if (level == 1) l1 += kb;
                        else if (level == 2) l2 += kb;
                        else if (level == 3) l3 += kb;
                    }
                    off += sz;
                }
            }
            free(buf);
        }
    }
    if (cores == 0) cores = logical;
    if (sockets == 0) sockets = 1;
    if (numa == 0) numa = 1;
    g_s.cores = cores;
    g_s.sockets = sockets;
    g_s.numa = numa;
    g_s.l1_kb = l1;
    g_s.l2_kb = l2;
    g_s.l3_kb = l3;
    int _ci[4] = {0,0,0,0};
    __cpuid(_ci, 1);
    g_s.cpu_virt = (IsProcessorFeaturePresent(PF_VIRT_FIRMWARE_ENABLED) || ((_ci[2] & (1 << 5)) != 0) || ((_ci[2] & (1 << 31)) != 0)) ? 1 : 0;
}

// ============================================================================
// PDH
// ============================================================================

static void pdh_arr_free(PdhArr *a) {
    if (a->items) { free(a->items); a->items = NULL; }
    a->count = 0;
    a->cap = 0;
}

static void pdh_arr_push(PdhArr *a, const char *name, double val) {
    if (a->count == a->cap) {
        uint32_t ncap = a->cap ? a->cap * 2 : 64;
        PdhItem *ni = (PdhItem *)realloc(a->items, (size_t)ncap * sizeof(PdhItem));
        if (!ni) return;
        a->items = ni;
        a->cap = ncap;
    }
    PdhItem *it = &a->items[a->count++];
    scopy(it->name, sizeof(it->name), name);
    it->val = val;
}

static void pdh_read_counter(PDH_HCOUNTER c, PdhArr *out) {
    out->count = 0;
    if (!c || !g_s.pdh_get_arr) return;
    DWORD size = 0, count = 0;
    PDH_STATUS st = ((TmPdhGetFormattedCounterArrayW)g_s.pdh_get_arr)(c, PDH_FMT_DOUBLE, &size, &count, NULL);
    if (st != (PDH_STATUS)PDH_MORE_DATA || size == 0 || count == 0) return;
    uint8_t *buf = (uint8_t *)malloc((size_t)size + 64);
    if (!buf) return;
    PDH_FMT_COUNTERVALUE_ITEM_W *items = (PDH_FMT_COUNTERVALUE_ITEM_W *)buf;
    st = ((TmPdhGetFormattedCounterArrayW)g_s.pdh_get_arr)(c, PDH_FMT_DOUBLE, &size, &count, items);
    if (st == ERROR_SUCCESS) {
        size_t item_sz = sizeof(PDH_FMT_COUNTERVALUE_ITEM_W);
        uint32_t cap = (uint32_t)(((size_t)size + 64) / (item_sz ? item_sz : 1));
        uint32_t n = count < cap ? count : cap;
        for (uint32_t i = 0; i < n; i++) {
            if (!items[i].szName) continue;
            DWORD cs = items[i].FmtValue.CStatus;
            if (cs != PDH_CSTATUS_VALID_DATA && cs != PDH_CSTATUS_NEW_DATA) continue;
            double v = items[i].FmtValue.doubleValue;
            if (!isfinite(v)) continue;
            char nm[192];
            utf16_to_utf8(items[i].szName, wcslen(items[i].szName), nm, sizeof(nm));
            pdh_arr_push(out, nm, v);
        }
    }
    free(buf);
}

static void pdh_init(void) {
    if (g_s.pdh_q || g_s.pdh_failed) return;
    HMODULE m = LoadLibraryW(L"pdh.dll");
    if (!m) { g_s.pdh_failed = true; return; }
    TmPdhOpenQueryW fn_open = (TmPdhOpenQueryW)(void *)GetProcAddress(m, "PdhOpenQueryW");
    if (!fn_open) fn_open = (TmPdhOpenQueryW)(void *)GetProcAddress(m, "PdhOpenQuery");
    TmPdhAddCounterW fn_add = (TmPdhAddCounterW)(void *)GetProcAddress(m, "PdhAddEnglishCounterW");
    if (!fn_add) fn_add = (TmPdhAddCounterW)(void *)GetProcAddress(m, "PdhAddCounterW");
    TmPdhCollectQueryData fn_collect = (TmPdhCollectQueryData)(void *)GetProcAddress(m, "PdhCollectQueryData");
    TmPdhGetFormattedCounterArrayW fn_get = (TmPdhGetFormattedCounterArrayW)(void *)GetProcAddress(m, "PdhGetFormattedCounterArrayW");
    TmPdhCloseQuery fn_close = (TmPdhCloseQuery)(void *)GetProcAddress(m, "PdhCloseQuery");
    if (!fn_open || !fn_add || !fn_collect || !fn_get || !fn_close) {
        FreeLibrary(m);
        g_s.pdh_failed = true;
        return;
    }
    g_s.pdh_open = (void *)fn_open;
    g_s.pdh_add = (void *)fn_add;
    g_s.pdh_collect = (void *)fn_collect;
    g_s.pdh_get_arr = (void *)fn_get;
    g_s.pdh_close = (void *)fn_close;
    g_s.pdh_mod = m;
    if (((TmPdhOpenQueryW)g_s.pdh_open)(NULL, 0, &g_s.pdh_q) != ERROR_SUCCESS || !g_s.pdh_q) {
        g_s.pdh_q = NULL;
        FreeLibrary(m);
        g_s.pdh_mod = NULL;
        g_s.pdh_open = g_s.pdh_add = g_s.pdh_collect = g_s.pdh_get_arr = g_s.pdh_close = NULL;
        g_s.pdh_failed = true;
        return;
    }
    static const wchar_t *paths[PD_COUNT] = {
        L"\\PhysicalDisk(*)\\Disk Read Bytes/sec",
        L"\\PhysicalDisk(*)\\Disk Write Bytes/sec",
        L"\\PhysicalDisk(*)\\% Disk Time",
        L"\\PhysicalDisk(*)\\Avg. Disk sec/Transfer",
        L"\\GPU Engine(*)\\Utilization Percentage",
        L"\\GPU Adapter Memory(*)\\Dedicated Usage",
        L"\\GPU Adapter Memory(*)\\Shared Usage",
        L"\\Processor Information(_Total)\\% Processor Performance",
    };
    for (int i = 0; i < PD_COUNT; i++) {
        g_s.pdh_c[i] = NULL;
        if (((TmPdhAddCounterW)g_s.pdh_add)(g_s.pdh_q, paths[i], 0, &g_s.pdh_c[i]) == ERROR_SUCCESS && g_s.pdh_c[i]) {
            g_s.pdh_ok = true;
        } else {
            g_s.pdh_c[i] = NULL;
        }
    }
    ((TmPdhCollectQueryData)g_s.pdh_collect)(g_s.pdh_q);
}

static void pdh_collect(void) {
    if (!g_s.pdh_q || !g_s.pdh_collect) return;
    ((TmPdhCollectQueryData)g_s.pdh_collect)(g_s.pdh_q);
    for (int i = 0; i < PD_COUNT; i++) pdh_read_counter(g_s.pdh_c[i], &g_s.pdh_arr[i]);
}

static void pdh_close(void) {
    if (g_s.pdh_q && g_s.pdh_close) ((TmPdhCloseQuery)g_s.pdh_close)(g_s.pdh_q);
    g_s.pdh_q = NULL;
    for (int i = 0; i < PD_COUNT; i++) { g_s.pdh_c[i] = NULL; pdh_arr_free(&g_s.pdh_arr[i]); }
    g_s.pdh_ok = false;
    if (g_s.pdh_mod) { FreeLibrary(g_s.pdh_mod); g_s.pdh_mod = NULL; }
    g_s.pdh_open = g_s.pdh_add = g_s.pdh_collect = g_s.pdh_get_arr = g_s.pdh_close = NULL;
    g_s.pdh_failed = false;
}

// ============================================================================
// Disks
// ============================================================================

typedef struct TmVolInfo {
    uint32_t dev;
    char letters[8];
    uint64_t total;
    bool is_system;
    bool has_page_file;
} TmVolInfo;

static void close_handle_safe(HANDLE h) {
    if (h && h != INVALID_HANDLE_VALUE) CloseHandle(h);
}

static void cstr_at_u8(const uint8_t *buf, size_t len, uint32_t off, char *out, size_t cap) {
    out[0] = 0;
    if (off == 0 || off >= len) return;
    size_t end = off;
    while (end < len && buf[end] != 0) end++;
    if (end == off) return;
    size_t n = 0;
    bool last_space = true;
    for (size_t i = off; i < end && n + 1 < cap; i++) {
        uint8_t c = buf[i];
        if (c == '\t') c = ' ';
        if (c < 0x20 || c >= 0x7f) {
            if (c >= 0x80) c = '?';
            else c = ' ';
        }
        if (c == ' ') {
            if (last_space) continue;
            last_space = true;
        } else {
            last_space = false;
        }
        out[n++] = (char)c;
    }
    while (n > 0 && out[n - 1] == ' ') n--;
    out[n] = 0;
}

static bool query_disk_descriptor(HANDLE h, char *model, size_t mcap, int *bus_type) {
    STORAGE_PROPERTY_QUERY query;
    memset(&query, 0, sizeof(query));
    query.PropertyId = StorageDeviceProperty;
    query.QueryType = PropertyStandardQuery;
    uint8_t raw[1024];
    memset(raw, 0, sizeof(raw));
    DWORD returned = 0;
    if (!DeviceIoControl(h, IOCTL_STORAGE_QUERY_PROPERTY, &query, sizeof(query), raw, sizeof(raw), &returned, NULL) ||
        returned < 32) {
        return false;
    }
    const STORAGE_DEVICE_DESCRIPTOR *desc = (const STORAGE_DEVICE_DESCRIPTOR *)raw;
    char vendor[64], product[96];
    cstr_at_u8(raw, returned, desc->VendorIdOffset, vendor, sizeof(vendor));
    cstr_at_u8(raw, returned, desc->ProductIdOffset, product, sizeof(product));
    if (vendor[0] && product[0]) snprintf(model, mcap, "%s %s", vendor, product);
    else if (vendor[0]) scopy(model, mcap, vendor);
    else if (product[0]) scopy(model, mcap, product);
    else model[0] = 0;
    if (bus_type) *bus_type = (int)desc->BusType;
    return true;
}

static bool query_seek_penalty_ssd(HANDLE h) {
    STORAGE_PROPERTY_QUERY query;
    memset(&query, 0, sizeof(query));
    query.PropertyId = StorageDeviceSeekPenaltyProperty;
    query.QueryType = PropertyStandardQuery;
    DEVICE_SEEK_PENALTY_DESCRIPTOR spd;
    memset(&spd, 0, sizeof(spd));
    DWORD ret = 0;
    if (DeviceIoControl(h, IOCTL_STORAGE_QUERY_PROPERTY, &query, sizeof(query), &spd, sizeof(spd), &ret, NULL) && ret >= 8)
        return !spd.IncursSeekPenalty;
    return false;
}

static uint64_t query_disk_length(HANDLE h) {
    GET_LENGTH_INFORMATION gli;
    memset(&gli, 0, sizeof(gli));
    DWORD ret = 0;
    if (DeviceIoControl(h, IOCTL_DISK_GET_LENGTH_INFO, NULL, 0, &gli, sizeof(gli), &ret, NULL) && ret >= 8)
        return (uint64_t)gli.Length.QuadPart;
    uint8_t dg[256];
    memset(dg, 0, sizeof(dg));
    if (DeviceIoControl(h, IOCTL_DISK_GET_DRIVE_GEOMETRY_EX, NULL, 0, dg, sizeof(dg), &ret, NULL) && ret >= 32) {
        uint64_t sz = 0;
        memcpy(&sz, dg + 24, 8);
        if (sz > 0) return sz;
    }
    return 0;
}

static bool read_disk_perf(HANDLE h, DiskTrack *out) {
    if (!h || h == INVALID_HANDLE_VALUE) return false;
    DISK_PERFORMANCE dp;
    memset(&dp, 0, sizeof(dp));
    DWORD ret = 0;
    if (!DeviceIoControl(h, IOCTL_DISK_PERFORMANCE, NULL, 0, &dp, sizeof(dp), &ret, NULL)) return false;
    out->br = dp.BytesRead.QuadPart > 0 ? (uint64_t)dp.BytesRead.QuadPart : 0;
    out->bw = dp.BytesWritten.QuadPart > 0 ? (uint64_t)dp.BytesWritten.QuadPart : 0;
    out->rt = dp.ReadTime.QuadPart > 0 ? (uint64_t)dp.ReadTime.QuadPart : 0;
    out->wt = dp.WriteTime.QuadPart > 0 ? (uint64_t)dp.WriteTime.QuadPart : 0;
    out->idle = dp.IdleTime.QuadPart > 0 ? (uint64_t)dp.IdleTime.QuadPart : 0;
    out->transfers = (uint64_t)dp.ReadCount + (uint64_t)dp.WriteCount;
    return true;
}

static void probe_disks(void) {
    // clear old tracks
    for (uint32_t i = 0; i < g_s.disk_track_count && i < TM_MAX_DISKS; i++) close_handle_safe(g_s.disk_tracks[i].h);
    g_s.disk_track_count = 0;

    TmVolInfo vols[32];
    uint32_t vol_count = 0;
    wchar_t drive_buf[512];
    DWORD dn = GetLogicalDriveStringsW(511, drive_buf);
    if (dn > 0 && dn < 512) {
        wchar_t *p = drive_buf;
        while (*p && vol_count < 32) {
            wchar_t root[8];
            size_t rl = 0;
            while (*p && *p != L'\\' && rl < 6) root[rl++] = *p++;
            if (*p == L'\\') { root[rl++] = L'\\'; p++; }
            root[rl] = 0;
            if (rl < 2) break;
            DWORD dtype = GetDriveTypeW(root);
            if (dtype == DRIVE_FIXED || dtype == DRIVE_REMOVABLE) {
                wchar_t dev_path[32];
                swprintf(dev_path, 32, L"\\\\.\\%c:", root[0]);
                HANDLE h = CreateFileW(dev_path, 0, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING, 0, NULL);
                if (h != INVALID_HANDLE_VALUE) {
                    STORAGE_DEVICE_NUMBER sdn;
                    memset(&sdn, 0, sizeof(sdn));
                    DWORD ret = 0;
                    if (DeviceIoControl(h, IOCTL_STORAGE_GET_DEVICE_NUMBER, NULL, 0, &sdn, sizeof(sdn), &ret, NULL)) {
                        ULARGE_INTEGER avail, total, freeb;
                        uint64_t t = 0;
                        if (GetDiskFreeSpaceExW(root, &avail, &total, &freeb)) t = total.QuadPart;
                        TmVolInfo *v = &vols[vol_count++];
                        memset(v, 0, sizeof(*v));
                        v->dev = sdn.DeviceNumber;
                        v->letters[0] = (char)root[0];
                        v->letters[1] = ':';
                        v->letters[2] = 0;
                        v->total = t;
                        v->is_system = (root[0] == L'C' || root[0] == L'c');
                        wchar_t pf[32];
                        swprintf(pf, 32, L"%c:\\pagefile.sys", root[0]);
                        WIN32_FIND_DATAW pfd;
                        HANDLE phf = FindFirstFileW(pf, &pfd);
                        v->has_page_file = (phf != INVALID_HANDLE_VALUE);
                        if (phf != INVALID_HANDLE_VALUE) FindClose(phf);
                    }
                    CloseHandle(h);
                }
            }
            if (*p == 0) p++;
        }
    }

    uint32_t found = 0;
    for (uint32_t i = 0; i < TM_MAX_DISKS; i++) {
        wchar_t path[48];
        swprintf(path, 48, L"\\\\.\\PhysicalDrive%u", i);
        HANDLE h = CreateFileW(path, 0, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING, 0, NULL);
        if (h == INVALID_HANDLE_VALUE) {
            if (i >= 4 && found == 0) break;
            continue;
        }
        if (found >= TM_MAX_DISKS) { CloseHandle(h); break; }
        TmDisk *d = &g_s.disks[found];
        memset(d, 0, sizeof(*d));
        d->index = i;
        int bus = 0;
        char model[96];
        model[0] = 0;
        query_disk_descriptor(h, model, sizeof(model), &bus);
        scopy(d->model, sizeof(d->model), model[0] ? model : "Generic Disk");
        if (bus == 17) scopy(d->disk_type, sizeof(d->disk_type), "SSD (NVMe)");
        else if (bus == 7) scopy(d->disk_type, sizeof(d->disk_type), "USB");
        else if (query_seek_penalty_ssd(h)) scopy(d->disk_type, sizeof(d->disk_type), "SSD");
        else scopy(d->disk_type, sizeof(d->disk_type), "HDD");
        uint64_t ioctl_len = query_disk_length(h);
        uint64_t formatted = 0;
        char letters[24];
        letters[0] = 0;
        bool is_sys = false, has_pf = false;
        for (uint32_t v = 0; v < vol_count; v++) {
            if (vols[v].dev == i) {
                if (letters[0]) strncat(letters, " ", sizeof(letters) - strlen(letters) - 1);
                strncat(letters, vols[v].letters, sizeof(letters) - strlen(letters) - 1);
                formatted += vols[v].total;
                is_sys |= vols[v].is_system;
                has_pf |= vols[v].has_page_file;
            }
        }
        scopy(d->letters, sizeof(d->letters), letters);
        d->capacity_bytes = ioctl_len > 0 ? ioctl_len : formatted;
        d->formatted_bytes = (ioctl_len > formatted && formatted > 0 && (ioctl_len - formatted) < (64ull * 1024ull * 1024ull * 1024ull)) ? ioctl_len : formatted;
        d->is_system = is_sys ? 1 : 0;
        d->has_page_file = has_pf ? 1 : 0;
        d->scale_bps = 102400.0;

        // Keep a handle for IOCTL_DISK_PERFORMANCE fallback if possible
        DiskTrack *tr = &g_s.disk_tracks[g_s.disk_track_count];
        memset(tr, 0, sizeof(*tr));
        if (read_disk_perf(h, tr)) {
            tr->index = i; tr->h = h; tr->has_prev = false;
            g_s.disk_track_count++;
        } else {
            CloseHandle(h);
            HANDLE h2 = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING, 0, NULL);
            if (h2 != INVALID_HANDLE_VALUE && read_disk_perf(h2, tr)) {
                tr->index = i; tr->h = h2; tr->has_prev = false;
                g_s.disk_track_count++;
            } else {
                close_handle_safe(h2);
            }
        }
        found++;
        (void)TM_MAX_DISKS;
    }
    g_s.disk_count = found;
}

// ============================================================================
// Network
// ============================================================================

static bool desc_is_virtual(const char *desc) {
    static const char *keys[] = {
        "virtual", "hyper-v", "vmware", "virtualbox", "loopback", "pseudo", "npcap", "wsl",
        "tap-", "tun ", "wan miniport", "bluetooth"
    };
    for (size_t i = 0; i < sizeof(keys) / sizeof(keys[0]); i++) {
        if (ci_contains(desc, keys[i])) return true;
    }
    return false;
}

static bool if_counters(uint64_t luid, uint64_t *in_octets, uint64_t *out_octets) {
    if (!luid) return false;
    MIB_IF_ROW2 row;
    memset(&row, 0, sizeof(row));
    row.InterfaceLuid.Value = luid;
    if (GetIfEntry2(&row) != NO_ERROR) return false;
    *in_octets = row.InOctets;
    *out_octets = row.OutOctets;
    return true;
}

static void extract_unicast_ips(const IP_ADAPTER_ADDRESSES *a, char *v4, size_t v4cap, char *v6, size_t v6cap) {
    v4[0] = 0; v6[0] = 0;
    IP_ADAPTER_UNICAST_ADDRESS *ua = a->FirstUnicastAddress;
    int guard = 0;
    while (ua && guard++ < 64) {
        SOCKET_ADDRESS sa = ua->Address;
        if (sa.lpSockaddr && sa.iSockaddrLength >= 2) {
            if (sa.lpSockaddr->sa_family == AF_INET && !v4[0]) {
                SOCKADDR_IN *sin = (SOCKADDR_IN *)sa.lpSockaddr;
                uint32_t ip = ntohl(sin->sin_addr.S_un.S_addr);
                bool loop = (ip >> 24) == 127;
                bool linklocal = (ip >> 16) == 0xA9FE;
                if (ip != 0 && !loop && !linklocal) {
                    InetNtopA(AF_INET, &sin->sin_addr, v4, (DWORD)v4cap);
                }
            } else if (sa.lpSockaddr->sa_family == AF_INET6 && !v6[0]) {
                SOCKADDR_IN6 *sin6 = (SOCKADDR_IN6 *)sa.lpSockaddr;
                const uint8_t *b = sin6->sin6_addr.u.Byte;
                bool loop = true;
                for (int i = 0; i < 16; i++) { uint8_t want = (i == 15) ? 1 : 0; if (b[i] != want) { loop = false; break; } }
                bool linklocal = (b[0] == 0xfe && (b[1] & 0xc0) == 0x80);
                bool unspec = true;
                for (int i = 0; i < 16; i++) if (b[i]) { unspec = false; break; }
                if (!loop && !linklocal && !unspec) {
                    InetNtopA(AF_INET6, &sin6->sin6_addr, v6, (DWORD)v6cap);
                }
            }
        }
        ua = ua->Next;
    }
}

static void wlan_load_if_needed(void) {
    if (g_s.wlan_tried) return;
    g_s.wlan_tried = true;
    HMODULE m = LoadLibraryW(L"wlanapi.dll");
    if (!m) return;
    g_s.wlan_open = (void *)GetProcAddress(m, "WlanOpenHandle");
    g_s.wlan_close = (void *)GetProcAddress(m, "WlanCloseHandle");
    g_s.wlan_enum = (void *)GetProcAddress(m, "WlanEnumInterfaces");
    g_s.wlan_query = (void *)GetProcAddress(m, "WlanQueryInterface");
    g_s.wlan_free = (void *)GetProcAddress(m, "WlanFreeMemory");
    if (!g_s.wlan_open || !g_s.wlan_close || !g_s.wlan_enum || !g_s.wlan_query || !g_s.wlan_free) {
        FreeLibrary(m);
        g_s.wlan_open = g_s.wlan_close = g_s.wlan_enum = g_s.wlan_query = g_s.wlan_free = NULL;
        return;
    }
    g_s.wlan_mod = m;
}

typedef DWORD (WINAPI *WlanOpenFn)(DWORD, void *, DWORD *, HANDLE *);
typedef DWORD (WINAPI *WlanCloseFn)(HANDLE, void *);
typedef DWORD (WINAPI *WlanEnumInterfacesFn)(HANDLE, void *, PWLAN_INTERFACE_INFO_LIST *);
typedef DWORD (WINAPI *WlanQueryFn)(HANDLE, const GUID *, int, void *, DWORD *, void **, int *);
typedef VOID (WINAPI *WlanFreeFn)(void *);

static void enrich_wifi(void) {
    bool any = false;
    for (uint32_t i = 0; i < g_s.net_count; i++) if (g_s.net_defs[i].is_wifi) { any = true; break; }
    if (!any) return;
    wlan_load_if_needed();
    if (!g_s.wlan_mod) return;
    WlanOpenFn fn_open = (WlanOpenFn)g_s.wlan_open;
    WlanCloseFn fn_close = (WlanCloseFn)g_s.wlan_close;
    WlanEnumInterfacesFn fn_enum = (WlanEnumInterfacesFn)g_s.wlan_enum;
    WlanQueryFn fn_query = (WlanQueryFn)g_s.wlan_query;
    WlanFreeFn fn_free = (WlanFreeFn)g_s.wlan_free;
    DWORD negotiated = 0;
    HANDLE h = NULL;
    if (fn_open(2, NULL, &negotiated, &h) != 0 || !h) return;
    PWLAN_INTERFACE_INFO_LIST list = NULL;
    if (fn_enum(h, NULL, &list) == 0 && list) {
        DWORD count = list->dwNumberOfItems;
        if (count > 64) count = 64;
        for (DWORD i = 0; i < count; i++) {
            WLAN_INTERFACE_INFO *ii = &list->InterfaceInfo[i];
            if (ii->isState != wlan_interface_state_connected) continue;
            char desc[160];
            utf16_to_utf8(ii->strInterfaceDescription, wcslen(ii->strInterfaceDescription), desc, sizeof(desc));
            DWORD dsize = 0;
            void *data = NULL;
            int oval = 0;
            if (fn_query(h, &ii->InterfaceGuid, (int)wlan_intf_opcode_current_connection, NULL, &dsize, &data, &oval) == 0 &&
                data && dsize >= sizeof(WLAN_CONNECTION_ATTRIBUTES)) {
                WLAN_CONNECTION_ATTRIBUTES *ca = (WLAN_CONNECTION_ATTRIBUTES *)data;
                uint32_t sl = ca->wlanAssociationAttributes.dot11Ssid.uSSIDLength;
                if (sl > 32) sl = 32;
                char ssid[40];
                size_t k = 0;
                for (uint32_t j = 0; j < sl && k + 1 < sizeof(ssid); j++) {
                    uint8_t ch = ca->wlanAssociationAttributes.dot11Ssid.ucSSID[j];
                    if (ch >= 0x20) ssid[k++] = (char)ch;
                }
                ssid[k] = 0;
                trim_ws(ssid);
                uint32_t quality = ca->wlanAssociationAttributes.wlanSignalQuality;
                if (quality > 100) quality = 100;
                for (uint32_t n = 0; n < g_s.net_count; n++) {
                    if (g_s.net_defs[n].is_wifi && ci_cmp(g_s.net_defs[n].adapter, desc) == 0) {
                        scopy(g_s.net_defs[n].ssid, sizeof(g_s.net_defs[n].ssid), ssid);
                        g_s.net_defs[n].signal_pct = (int32_t)quality;
                    }
                }
            }
            if (data) fn_free(data);
        }
        fn_free(list);
    }
    fn_close(h, NULL);
}

static void probe_nets(void) {
    g_s.net_count = 0;
    memset(g_s.net_prev_ok, 0, sizeof(g_s.net_prev_ok));

    ULONG size = 16 * 1024;
    uint8_t *buf = NULL;
    bool ok = false;
    for (int attempt = 0; attempt < 6; attempt++) {
        buf = (uint8_t *)malloc((size_t)size + 64);
        if (!buf) break;
        ULONG ret = GetAdaptersAddresses(AF_UNSPEC, GAA_FLAG_INCLUDE_PREFIX | GAA_FLAG_SKIP_ANYCAST | GAA_FLAG_SKIP_MULTICAST,
                                         NULL, (IP_ADAPTER_ADDRESSES *)buf, &size);
        if (ret == NO_ERROR) { ok = true; break; }
        free(buf); buf = NULL;
        if (ret != ERROR_BUFFER_OVERFLOW) break;
    }
    if (!ok || !buf) { free(buf); return; }

    TmNet *cands = (TmNet *)calloc(32, sizeof(TmNet));
    bool *cand_up = (bool *)calloc(32, sizeof(bool));
    uint64_t *cand_traffic = (uint64_t *)calloc(32, sizeof(uint64_t));
    uint32_t n_cands = 0;
    if (cands && cand_up && cand_traffic) {
        IP_ADAPTER_ADDRESSES *p = (IP_ADAPTER_ADDRESSES *)buf;
        int guard = 0;
        while (p && guard++ < 256 && n_cands < 32) {
            IP_ADAPTER_ADDRESSES *next = p->Next;
            unsigned int if_type = p->IfType;
            bool wanted = if_type != IF_TYPE_SOFTWARE_LOOPBACK && if_type != IF_TYPE_TUNNEL &&
                          (if_type == IF_TYPE_ETHERNET_CSMACD || if_type == IF_TYPE_IEEE80211);
            if (wanted) {
                TmNet *c = &cands[n_cands];
                memset(c, 0, sizeof(*c));
                c->luid = p->Luid.Value;
                c->is_wifi = (if_type == IF_TYPE_IEEE80211) ? 1 : 0;
                c->signal_pct = -1;
                c->is_up = (p->OperStatus == IfOperStatusUp) ? 1 : 0;
                utf16_to_utf8(p->FriendlyName, p->FriendlyName ? wcslen(p->FriendlyName) : 0, c->name, sizeof(c->name));
                utf16_to_utf8(p->Description, p->Description ? wcslen(p->Description) : 0, c->adapter, sizeof(c->adapter));
                utf16_to_utf8(p->DnsSuffix, p->DnsSuffix ? wcslen(p->DnsSuffix) : 0, c->dns_suffix, sizeof(c->dns_suffix));
                extract_unicast_ips(p, c->ipv4, sizeof(c->ipv4), c->ipv6, sizeof(c->ipv6));
                c->link_speed_bps = p->ReceiveLinkSpeed > p->TransmitLinkSpeed ? p->ReceiveLinkSpeed : p->TransmitLinkSpeed;
                int mac_len = p->PhysicalAddressLength > 8 ? 8 : (int)p->PhysicalAddressLength;
                size_t mo = 0;
                for (int k = 0; k < mac_len && mo + 4 < sizeof(c->mac); k++) {
                    mo += (size_t)snprintf(c->mac + mo, sizeof(c->mac) - mo, "%s%02X", k ? "-" : "", p->PhysicalAddress[k]);
                }
                scopy(c->conn_type, sizeof(c->conn_type), c->is_wifi ? "802.11ax" : "Ethernet");
                uint64_t inb = 0, outb = 0;
                uint64_t traffic = 0;
                if (if_counters(c->luid, &inb, &outb)) traffic = inb + outb;
                cand_up[n_cands] = c->is_up != 0;
                cand_traffic[n_cands] = traffic;
                if (!desc_is_virtual(c->adapter) && (c->is_up || traffic > 0)) n_cands++;
            }
            p = next;
        }
        bool any_up = false, any_traffic = false;
        for (uint32_t i = 0; i < n_cands; i++) {
            if (cand_up[i]) any_up = true;
            if (cand_traffic[i] > 0) any_traffic = true;
        }
        for (uint32_t i = 0; i < n_cands && g_s.net_count < TM_MAX_NETS; i++) {
            if (any_up && !cand_up[i]) continue;
            if (!any_up && any_traffic && cand_traffic[i] == 0) continue;
            TmNet *dst = &g_s.net_defs[g_s.net_count++];
            *dst = cands[i];
        }
    }
    free(cands); free(cand_up); free(cand_traffic);
    free(buf);
    // Wi-Fi SSID/signal enrichment (wlanapi.dll) is deferred until the Performance tab is visible.
    g_s.net_last_wifi_ms = 0;
}

// ============================================================================
// GPU (D3DKMT + registry)
// ============================================================================

static void normalize_driver_date(const char *raw, char *out, size_t cap) {
    int m = 0, d = 0, y = 0;
    if (sscanf(raw, "%d-%d-%d", &m, &d, &y) == 3 && m >= 1 && m <= 12 && d >= 1 && d <= 31 && y > 1900) {
        snprintf(out, cap, "%04d-%02d-%02d", y, m, d);
    } else {
        scopy(out, cap, raw);
    }
}

static void gpu_set_defaults(TmGpu *g) {
    scopy(g->dx_ver, sizeof(g->dx_ver), "12 (FL 12.1)");
    scopy(g->eng_name[0], sizeof(g->eng_name[0]), "3D");
    scopy(g->eng_name[1], sizeof(g->eng_name[1]), "Copy");
    scopy(g->eng_name[2], sizeof(g->eng_name[2]), "Video Decode");
    scopy(g->eng_name[3], sizeof(g->eng_name[3]), "Video Processing");
    g->eng_count = 4;
    g->temp_c = -1;
}

static void probe_gpus(void) {
    g_s.gpu_count = 0;
    uint64_t total_ram = 0;
    {
        MEMORYSTATUSEX ms;
        memset(&ms, 0, sizeof(ms));
        ms.dwLength = sizeof(ms);
        if (GlobalMemoryStatusEx(&ms)) total_ram = ms.ullTotalPhys;
    }
    const uint64_t shared_default = total_ram / 2;

    typedef struct KmtGpu {
        wchar_t name[260];
        uint64_t dedicated, shared, luid;
    } KmtGpu;
    KmtGpu dx[8];
    int dxn = 0;
    D3DKMT_ADAPTERINFO found[16];
    D3DKMT_ENUMADAPTERS2 list = { .NumAdapters = 16, .pAdapters = found };
    if (D3DKMTEnumAdapters2(&list) >= 0) {
        for (ULONG i = 0; i < list.NumAdapters; i++) {
            D3DKMT_ADAPTERTYPE type = { 0 };
            D3DKMT_ADAPTERREGISTRYINFO info = { 0 };
            D3DKMT_SEGMENTSIZEINFO seg = { 0 };
            if (dxn < 8 && kmt_query(found[i].hAdapter, KMTQAITYPE_ADAPTERTYPE, &type, sizeof(type)) &&
                !type.SoftwareDevice && type.RenderSupported &&
                kmt_query(found[i].hAdapter, KMTQAITYPE_ADAPTERREGISTRYINFO, &info, sizeof(info))) {
                KmtGpu *k = &dx[dxn++];
                memset(k, 0, sizeof(*k));
                wcsncpy(k->name, info.AdapterString, 259);
                if (kmt_query(found[i].hAdapter, KMTQAITYPE_GETSEGMENTSIZE, &seg, sizeof(seg))) {
                    k->dedicated = seg.DedicatedVideoMemorySize;
                    k->shared = seg.SharedSystemMemorySize;
                }
                k->luid = ((uint64_t)(uint32_t)found[i].AdapterLuid.HighPart << 32) | (uint64_t)found[i].AdapterLuid.LowPart;
            }
            D3DKMT_CLOSEADAPTER close = { .hAdapter = found[i].hAdapter };
            (void)D3DKMTCloseAdapter(&close);
        }
    }

    typedef struct RegGpu { char desc[128]; char drv[32]; char date[24]; char loc[128]; uint64_t vram; char norm[128]; } RegGpu;
    RegGpu regs[10];
    int regn = 0;
    const wchar_t *class_key = L"SYSTEM\\CurrentControlSet\\Control\\Class\\{4d36e968-e325-11ce-bfc1-08002be10318}";
    for (int i = 0; i < 10; i++) {
        wchar_t sub[256], ws[256];
        swprintf(sub, 256, L"%s\\%04d", class_key, i);
        if (!reg_get_sz(HKEY_LOCAL_MACHINE, sub, L"DriverDesc", ws, 256) || !ws[0]) continue;
        RegGpu *rg = &regs[regn];
        memset(rg, 0, sizeof(*rg));
        utf16_to_utf8(ws, wcslen(ws), rg->desc, sizeof(rg->desc));
        trim_ws(rg->desc);
        if (reg_get_sz(HKEY_LOCAL_MACHINE, sub, L"DriverVersion", ws, 256)) {
            utf16_to_utf8(ws, wcslen(ws), rg->drv, sizeof(rg->drv));
        }
        if (reg_get_sz(HKEY_LOCAL_MACHINE, sub, L"DriverDate", ws, 256)) {
            char raw[48];
            utf16_to_utf8(ws, wcslen(ws), raw, sizeof(raw));
            normalize_driver_date(raw, rg->date, sizeof(rg->date));
        }
        if (reg_get_sz(HKEY_LOCAL_MACHINE, sub, L"LocationInformation", ws, 256)) {
            utf16_to_utf8(ws, wcslen(ws), rg->loc, sizeof(rg->loc));
        }
        if (!rg->loc[0]) {
            wchar_t want_drv[96];
            swprintf(want_drv, 96, L"{4d36e968-e325-11ce-bfc1-08002be10318}\\%04d", i);
            HKEY hpci = NULL;
            if (RegOpenKeyExW(HKEY_LOCAL_MACHINE, L"SYSTEM\\CurrentControlSet\\Enum\\PCI", 0, KEY_ENUMERATE_SUB_KEYS, &hpci) == ERROR_SUCCESS && hpci) {
                wchar_t ven[160], inst[160];
                for (DWORD vi = 0; vi < 256 && !rg->loc[0]; vi++) {
                    DWORD vl = 160;
                    if (RegEnumKeyExW(hpci, vi, ven, &vl, NULL, NULL, NULL, NULL) != ERROR_SUCCESS) break;
                    HKEY hv = NULL;
                    if (RegOpenKeyExW(hpci, ven, 0, KEY_ENUMERATE_SUB_KEYS, &hv) != ERROR_SUCCESS || !hv) continue;
                    for (DWORD ii = 0; ii < 32 && !rg->loc[0]; ii++) {
                        DWORD il = 160;
                        if (RegEnumKeyExW(hv, ii, inst, &il, NULL, NULL, NULL, NULL) != ERROR_SUCCESS) break;
                        wchar_t drv[128] = L"", loc[256] = L"";
                        DWORD ds = sizeof(drv), ls = sizeof(loc);
                        if (RegGetValueW(hv, inst, L"Driver", RRF_RT_REG_SZ, NULL, drv, &ds) == ERROR_SUCCESS && _wcsicmp(drv, want_drv) == 0) {
                            if (RegGetValueW(hv, inst, L"LocationInformation", RRF_RT_REG_SZ, NULL, loc, &ls) == ERROR_SUCCESS && loc[0]) {
                                char l8[256]; utf16_to_utf8(loc, wcslen(loc), l8, sizeof(l8));
                                const char *semi = strrchr(l8, ';');
                                unsigned pb = 0, pd = 0, pf = 0;
                                if (semi && sscanf(semi, ";(%u,%u,%u)", &pb, &pd, &pf) == 3)
                                    snprintf(rg->loc, sizeof(rg->loc), "PCI bus %u, device %u, function %u", pb, pd, pf);
                                else scopy(rg->loc, sizeof(rg->loc), l8);
                            }
                        }
                    }
                    RegCloseKey(hv);
                }
                RegCloseKey(hpci);
            }
        }
        uint64_t vram = 0;
        if (reg_get_u64(HKEY_LOCAL_MACHINE, sub, L"HardwareInformation.qwMemorySize", &vram) && vram > 0) rg->vram = vram;
        else {
            uint32_t m32 = 0;
            if (reg_get_dword(HKEY_LOCAL_MACHINE, sub, L"HardwareInformation.MemorySize", &m32) && m32 > 0)
                rg->vram = m32 >= 0x01000000u ? (uint64_t)m32 : (uint64_t)m32 * 1024ull * 1024ull;
        }
        normalize_name_lower(rg->desc, rg->norm, sizeof(rg->norm));
        regn++;
    }

    for (int i = 0; i < dxn && g_s.gpu_count < TM_MAX_GPUS; i++) {
        KmtGpu *dd = &dx[i];
        TmGpu *g = &g_s.gpu_defs[g_s.gpu_count];
        memset(g, 0, sizeof(*g));
        g->index = g_s.gpu_count;
        utf16_to_utf8(dd->name, wcslen(dd->name), g->name, sizeof(g->name));
        trim_ws(g->name);
        g->luid = dd->luid;
        g->ded_total = dd->dedicated;
        g->shared_total = dd->shared;
        char nname[128];
        normalize_name_lower(g->name, nname, sizeof(nname));
        for (int r = 0; r < regn; r++) {
            if (!regs[r].norm[0]) continue;
            bool match = (strcmp(nname, regs[r].norm) == 0) ||
                         (nname[0] && (strstr(nname, regs[r].norm) || strstr(regs[r].norm, nname)));
            if (match) {
                if (regs[r].vram > 0) g->ded_total = regs[r].vram;
                scopy(g->driver_ver, sizeof(g->driver_ver), regs[r].drv);
                scopy(g->driver_date, sizeof(g->driver_date), regs[r].date);
                scopy(g->location, sizeof(g->location), regs[r].loc);
                regs[r].norm[0] = 0;
                break;
            }
        }
        if (g->shared_total == 0) g->shared_total = shared_default;
        gpu_set_defaults(g);
        if (g->ded_total > 1024ull * 1024ull * 1024ull) {
            scopy(g->eng_name[2], sizeof(g->eng_name[2]), "Video Encode");
            scopy(g->eng_name[3], sizeof(g->eng_name[3]), "Video Decode");
        }
        g_s.gpu_count++;
    }

    if (g_s.gpu_count == 0) {
        for (int r = 0; r < regn && g_s.gpu_count < TM_MAX_GPUS; r++) {
            if (!regs[r].desc[0]) continue;
            if (ci_contains(regs[r].desc, "Microsoft Basic Display") || ci_contains(regs[r].desc, "Remote Display")) continue;
            TmGpu *g = &g_s.gpu_defs[g_s.gpu_count];
            memset(g, 0, sizeof(*g));
            g->index = g_s.gpu_count;
            scopy(g->name, sizeof(g->name), regs[r].desc);
            g->ded_total = regs[r].vram;
            g->shared_total = shared_default;
            scopy(g->driver_ver, sizeof(g->driver_ver), regs[r].drv);
            scopy(g->driver_date, sizeof(g->driver_date), regs[r].date);
            scopy(g->location, sizeof(g->location), regs[r].loc);
            gpu_set_defaults(g);
            g_s.gpu_count++;
        }
    }
    for (uint32_t gi = 0; gi < g_s.gpu_count; gi++) {
        TmGpu *g = &g_s.gpu_defs[gi];
        g->index = gi;
        if (!g->shared_total) g->shared_total = shared_default;
    }
}

// GPU temperature as the driver reports it to Windows (deci-degrees C; 0 = not reported).
static void gpu_temps(TmGpu *gpus, uint32_t count) {
    for (uint32_t i = 0; i < count; i++) {
        D3DKMT_OPENADAPTERFROMLUID open = { 0 };
        open.AdapterLuid.LowPart = (DWORD)gpus[i].luid;
        open.AdapterLuid.HighPart = (LONG)(gpus[i].luid >> 32);
        if (!gpus[i].luid || D3DKMTOpenAdapterFromLuid(&open) < 0) continue;
        D3DKMT_ADAPTER_PERFDATA perf = { 0 };
        if (kmt_query(open.hAdapter, KMTQAITYPE_ADAPTERPERFDATA, &perf, sizeof(perf)) && perf.Temperature > 0 && perf.Temperature < 2000)
            gpus[i].temp_c = (int32_t)(perf.Temperature / 10);
        D3DKMT_CLOSEADAPTER close = { .hAdapter = open.hAdapter };
        (void)D3DKMTCloseAdapter(&close);
    }
}

// ============================================================================
// Services
// ============================================================================

static void svc_group_lookup(const char *name, char *out, size_t cap) {
    out[0] = 0;
    for (uint32_t i = 0; i < g_s.svc_grp_count; i++) {
        if (g_s.svc_grp[i].used && strcmp(g_s.svc_grp[i].name, name) == 0) {
            scopy(out, cap, g_s.svc_grp[i].group);
            return;
        }
    }
    wchar_t wname[128], sub[320], img[1024];
    utf8_to_utf16(name, wname, 128);
    swprintf(sub, 320, L"SYSTEM\\CurrentControlSet\\Services\\%s", wname);
    if (reg_get_sz(HKEY_LOCAL_MACHINE, sub, L"ImagePath", img, 1024)) {
        const wchar_t *p = img;
        while (*p) {
            while (*p == L' ' || *p == L'\t') p++;
            const wchar_t *tok = p;
            while (*p && *p != L' ' && *p != L'\t') p++;
            size_t tl = (size_t)(p - tok);
            if (tl == 2 && tok[0] == L'-' && (tok[1] == L'k' || tok[1] == L'K')) {
                while (*p == L' ' || *p == L'\t') p++;
                const wchar_t *g = p;
                if (*g == L'"') g++;
                const wchar_t *ge = g;
                while (*ge && *ge != L' ' && *ge != L'\t' && *ge != L'"') ge++;
                if (ge > g) {
                    wchar_t wg[64];
                    size_t gl = (size_t)(ge - g);
                    if (gl > 63) gl = 63;
                    memcpy(wg, g, gl * sizeof(wchar_t));
                    wg[gl] = 0;
                    utf16_to_utf8(wg, gl, out, cap);
                }
                break;
            }
        }
    }
    if (g_s.svc_grp_count < TM_SVC_GRP_CAP) {
        SvcGroupCache *c = &g_s.svc_grp[g_s.svc_grp_count++];
        scopy(c->name, sizeof(c->name), name);
        scopy(c->group, sizeof(c->group), out);
        c->used = 1;
    }
}

static void refresh_services(void) {
    SC_HANDLE scm = OpenSCManagerW(NULL, NULL, SC_MANAGER_ENUMERATE_SERVICE);
    if (!scm) { g_s.svc_last_ms = GetTickCount64(); return; }
    DWORD needed = 0, returned = 0, resume = 0;
    EnumServicesStatusExW(scm, SC_ENUM_PROCESS_INFO, SERVICE_WIN32, SERVICE_STATE_ALL,
                          NULL, 0, &needed, &returned, &resume, NULL);
    if (needed == 0) { CloseServiceHandle(scm); g_s.svc_last_ms = GetTickCount64(); return; }
    for (int attempt = 0; attempt < 4; attempt++) {
        uint8_t *buf = (uint8_t *)malloc((size_t)needed + 16);
        if (!buf) break;
        DWORD cap = needed, got = 0, resume2 = 0;
        BOOL ok = EnumServicesStatusExW(scm, SC_ENUM_PROCESS_INFO, SERVICE_WIN32, SERVICE_STATE_ALL,
                                        buf, cap, &needed, &got, &resume2, NULL);
        if (!ok) {
            free(buf);
            if (GetLastError() == ERROR_MORE_DATA) { needed += 16 * 1024; continue; }
            break;
        }
        ENUM_SERVICE_STATUS_PROCESSW *entries = (ENUM_SERVICE_STATUS_PROCESSW *)buf;
        uint32_t outn = 0;
        AcquireSRWLockExclusive(&g_aux_lock);
        for (DWORD i = 0; i < got && outn < TM_MAX_SVCS; i++) {
            TmService *v = &g_s.svc_all[outn];
            memset(v, 0, sizeof(*v));
            v->orig_idx = outn;
            if (entries[i].lpServiceName)
                utf16_to_utf8(entries[i].lpServiceName, wcslen(entries[i].lpServiceName), v->name, sizeof(v->name));
            if (entries[i].lpDisplayName)
                utf16_to_utf8(entries[i].lpDisplayName, wcslen(entries[i].lpDisplayName), v->desc, sizeof(v->desc));
            DWORD state = entries[i].ServiceStatusProcess.dwCurrentState;
            v->pid = entries[i].ServiceStatusProcess.dwProcessId;
            if (state == SERVICE_RUNNING) { v->status = 1; scopy(v->status_s, sizeof(v->status_s), "Running"); }
            else if (state == SERVICE_PAUSED) { v->status = 2; scopy(v->status_s, sizeof(v->status_s), "Paused"); }
            else if (state == SERVICE_STOPPED) { v->status = 0; scopy(v->status_s, sizeof(v->status_s), "Stopped"); }
            else if (state == SERVICE_START_PENDING) { v->status = 3; scopy(v->status_s, sizeof(v->status_s), "Start pending"); }
            else if (state == SERVICE_STOP_PENDING) { v->status = 3; scopy(v->status_s, sizeof(v->status_s), "Stop pending"); }
            else if (state == SERVICE_PAUSE_PENDING) { v->status = 3; scopy(v->status_s, sizeof(v->status_s), "Pause pending"); }
            else if (state == SERVICE_CONTINUE_PENDING) { v->status = 3; scopy(v->status_s, sizeof(v->status_s), "Continue pending"); }
            else { v->status = 0; scopy(v->status_s, sizeof(v->status_s), "Stopped"); }
            svc_group_lookup(v->name, v->group, sizeof(v->group));
            outn++;
        }
        g_s.svc_count = outn;
        ReleaseSRWLockExclusive(&g_aux_lock);
        free(buf);
        break;
    }
    CloseServiceHandle(scm);
    g_s.svc_last_ms = GetTickCount64();
}

// ============================================================================
// Startup apps
// ============================================================================

static bool is_generic_startup_desc(const char *s) {
    return _stricmp(s, "Update") == 0 || _stricmp(s, "Updater") == 0 ||
           _stricmp(s, "Setup") == 0 || _stricmp(s, "Launcher") == 0;
}

static void clean_value_name(const char *name, char *out, size_t cap) {
    scopy(out, cap, name);
    const char *us = strrchr(name, '_');
    if (us && us[1]) {
        const char *sfx = us + 1;
        size_t sl = strlen(sfx);
        if (sl >= 6) {
            bool all_hex = true;
            for (const char *p = sfx; *p; p++) if (!((*p >= '0' && *p <= '9') || (*p >= 'a' && *p <= 'f') || (*p >= 'A' && *p <= 'F'))) { all_hex = false; break; }
            if (all_hex) {
                size_t bl = (size_t)(us - name);
                while (bl > 0 && name[bl - 1] == ' ') bl--;
                if (bl > 0 && bl < cap) { memcpy(out, name, bl); out[bl] = 0; }
            }
        }
    }
    trim_ws(out);
}

static const char *const k_startup_exts[] = { ".exe", ".lnk", ".bat", ".cmd", ".url" };

static bool startup_has_icon_ext(const char *path) {
    if (!path || !path[0]) return false;
    size_t pl = strlen(path);
    for (size_t i = 0; i < sizeof(k_startup_exts) / sizeof(k_startup_exts[0]); i++) {
        size_t el = strlen(k_startup_exts[i]);
        if (pl > el && _stricmp(path + pl - el, k_startup_exts[i]) == 0) return true;
    }
    return false;
}

static void parse_exe_path_u8(const char *cmd, char *out, size_t cap) {
    out[0] = 0;
    if (!cmd) return;
    while (*cmd == ' ' || *cmd == '\t') cmd++;
    if (*cmd == '"') {
        cmd++;
        size_t i = 0;
        while (*cmd && *cmd != '"' && i + 1 < cap) out[i++] = *cmd++;
        out[i] = 0;
        return;
    }
    const char *p = cmd;
    while (*p) {
        if (*p == '.') {
            for (size_t k = 0; k < sizeof(k_startup_exts) / sizeof(k_startup_exts[0]); k++) {
                const char *ext = k_startup_exts[k];
                size_t el = strlen(ext);
                bool eq = true;
                for (size_t j = 0; j < el; j++) {
                    char a = p[j], b = ext[j];
                    if (!a) { eq = false; break; }
                    if (a >= 'A' && a <= 'Z') a = (char)(a + 32);
                    if (a != b) { eq = false; break; }
                }
                if (!eq) continue;
                const char *after = p + el;
                if (!*after || *after == ' ' || *after == '\t' || *after == '"' || *after == ',') {
                    size_t n = (size_t)(after - cmd);
                    if (n >= cap) n = cap - 1;
                    memcpy(out, cmd, n); out[n] = 0;
                    return;
                }
            }
        }
        p++;
    }
    size_t i = 0;
    while (*cmd && *cmd != ' ' && *cmd != '\t' && i + 1 < cap) out[i++] = *cmd++;
    out[i] = 0;
}

static void exe_stem(const char *path, char *out, size_t cap) {
    const char *base = path;
    for (const char *p = path; *p; p++) if (*p == '\\' || *p == '/') base = p + 1;
    scopy(out, cap, base);
    size_t l = strlen(out);
    if (l > 4 && _stricmp(out + l - 4, ".exe") == 0) out[l - 4] = 0;
}

static bool approved_lookup(HKEY root, const wchar_t *subkey, const wchar_t *name, bool *found) {
    *found = false;
    uint8_t data[64];
    DWORD sz = sizeof(data);
    if (RegGetValueW(root, subkey, name, RRF_RT_REG_BINARY, NULL, data, &sz) == ERROR_SUCCESS && sz >= 1) {
        *found = true;
        return (data[0] % 2) == 0;
    }
    return true;
}

static void startup_add(TmStartup *st, uint32_t impact) {
    if (g_s.startup_count >= TM_MAX_STARTUP) return;
    TmStartup *d = &g_s.startup_all[g_s.startup_count];
    *d = *st;
    d->orig_idx = g_s.startup_count;
    d->impact = impact;
    g_s.startup_count++;
}

static void resolve_startup_friendly(const char *exe_path, const char *fallback, char *name, size_t ncap, char *pub, size_t pcap, uint32_t *icon_slot) {
    scopy(name, ncap, fallback);
    pub[0] = 0;
    if (icon_slot) *icon_slot = TM_ICON_DEFAULT_EXE;
    if (!exe_path[0]) return;
    wchar_t wpath[512];
    utf8_to_utf16(exe_path, wpath, 512);
    char desc[160], company[128];
    lookup_file_meta(exe_path, wpath, desc, sizeof(desc), company, sizeof(company));
    bool looks_exe = false;
    size_t pl = strlen(exe_path);
    if (pl > 4 && _stricmp(exe_path + pl - 4, ".exe") == 0) looks_exe = true;
    if (looks_exe && desc[0] && !is_generic_startup_desc(desc) && strlen(desc) <= 48 && !strstr(desc, ": ")) {
        scopy(name, ncap, desc);
    }
    if (company[0]) scopy(pub, pcap, company);
    if (icon_slot) {
        // Pass .exe, .lnk, .bat, .cmd and .url paths alike: tm_meta_icon_for_path
        // resolves shell shortcuts via IShellLinkW.
        uint32_t slot = tm_meta_icon_for_path(wpath);
        if (slot) *icon_slot = slot;
    }
}

static void enum_startup_run_key(HKEY root, const wchar_t *sub, int hkcu, int wow64, int runonce) {
    HKEY h = NULL;
    if (RegOpenKeyExW(root, sub, 0, KEY_READ, &h) != ERROR_SUCCESS || !h) return;
    const wchar_t *approved_sub = runonce ?
        L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\RunOnce" :
        (wow64 ?
            L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\Run32" :
            L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\Run");
    HKEY aroot = hkcu ? HKEY_CURRENT_USER : HKEY_LOCAL_MACHINE;
    wchar_t name_buf[512], data_buf[4096];
    for (DWORD idx = 0; idx < 512; idx++) {
        DWORD name_len = 512, data_bytes = sizeof(data_buf), ty = 0;
        LONG rc = RegEnumValueW(h, idx, name_buf, &name_len, NULL, &ty, (LPBYTE)data_buf, &data_bytes);
        if (rc == ERROR_NO_MORE_ITEMS) break;
        if (rc != ERROR_SUCCESS && rc != ERROR_MORE_DATA) continue;
        if (ty != REG_SZ && ty != REG_EXPAND_SZ) continue;
        if (name_len == 0 || data_bytes < 2) continue;
        name_buf[511] = 0;
        size_t dchars = data_bytes / 2;
        if (dchars >= 4096) dchars = 4095;
        data_buf[dchars] = 0;
        char value_name[256], raw_cmd[1024];
        utf16_to_utf8(name_buf, wcslen(name_buf), value_name, sizeof(value_name));
        utf16_to_utf8(data_buf, wcslen(data_buf), raw_cmd, sizeof(raw_cmd));
        trim_ws(raw_cmd);
        if (!value_name[0] || !raw_cmd[0]) continue;
        char expanded[1024];
        scopy(expanded, sizeof(expanded), raw_cmd);
        if (ty == REG_EXPAND_SZ) {
            wchar_t wexp[1024];
            expand_env_w(data_buf, wexp, 1024);
            utf16_to_utf8(wexp, wcslen(wexp), expanded, sizeof(expanded));
        }
        char exe_path[512], clean_name[256];
        parse_exe_path_u8(expanded, exe_path, sizeof(exe_path));
        clean_value_name(value_name, clean_name, sizeof(clean_name));
        TmStartup st;
        memset(&st, 0, sizeof(st));
        bool found = false;
        st.enabled = approved_lookup(aroot, approved_sub, name_buf, &found) ? 1 : 0;
        st.source = 0;
        st.reg_hkcu = hkcu ? 1 : 0;
        st.reg_wow64 = wow64 ? 1 : 0;
        st.reg_runonce = runonce ? 1u : 0u;
        st.is_hklm = (root == HKEY_LOCAL_MACHINE);
        {
            const char *base_fn = strrchr(exe_path, '\\');
            if (!base_fn) base_fn = strrchr(exe_path, '/');
            const char *fb_nm = (base_fn && base_fn[1]) ? (base_fn + 1) : (clean_name[0] ? clean_name : value_name);
            st.publisher[0] = 0;
            st.icon_slot = TM_ICON_DEFAULT_EXE;
            wchar_t wp[512] = L"";
            bool exe_exists = false;
            if (exe_path[0]) {
                utf8_to_utf16(exe_path, wp, 512);
                exe_exists = (GetFileAttributesW(wp) != INVALID_FILE_ATTRIBUTES);
            }
            if (!exe_exists && expanded[0] && expanded[0] != '"' && strchr(expanded, ' ') != NULL) {
                // Unquoted missing path (e.g. C:\Program Files (x86)\AltServer\AltServer.exe): Windows Task Manager splits at first space -> "Program".
                char tok[256]; size_t ti = 0;
                while (expanded[ti] && expanded[ti] != ' ' && ti + 1 < sizeof(tok)) { tok[ti] = expanded[ti]; ti++; }
                tok[ti] = 0;
                const char *tb = strrchr(tok, '\\');
                scopy(st.name, sizeof(st.name), (tb && tb[1]) ? (tb + 1) : tok);
                st.icon_slot = tm_meta_icon_blank_doc();
            } else if (!exe_exists && expanded[0] == '"') {
                // Quoted missing exe (e.g. jetbrains-toolbox.exe): Task Manager drops .exe and capitalizes first letter.
                scopy(st.name, sizeof(st.name), fb_nm);
                size_t nl = strlen(st.name);
                if (nl > 4 && _stricmp(st.name + nl - 4, ".exe") == 0) st.name[nl - 4] = 0;
                if (st.name[0] >= 'a' && st.name[0] <= 'z') st.name[0] = (char)(st.name[0] - 32);
            } else {
                scopy(st.name, sizeof(st.name), fb_nm);
                if (wp[0]) {
                    uint32_t sl = tm_meta_icon_for_path_small(wp);
                    if (sl) st.icon_slot = sl;
                }
            }
        }
        scopy(st.type, sizeof(st.type), "Registry");
        scopy(st.cmdline, sizeof(st.cmdline), raw_cmd);
        wcsncpy(st.reg_name, name_buf, 127);
        st.reg_name[127] = 0;
        startup_add(&st, 0);
    }
    RegCloseKey(h);
}

static void enum_startup_folder(const wchar_t *dir, int hkcu) {
    wchar_t pattern[512];
    swprintf(pattern, 512, L"%s\\*", dir);
    WIN32_FIND_DATAW fd;
    HANDLE hf = FindFirstFileW(pattern, &fd);
    if (hf == INVALID_HANDLE_VALUE) return;
    const wchar_t *approved_sub = L"Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\StartupFolder";
    HKEY aroot = hkcu ? HKEY_CURRENT_USER : HKEY_LOCAL_MACHINE;
    do {
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
        if (_wcsicmp(fd.cFileName, L"desktop.ini") == 0) continue;
        char file_u8[256];
        utf16_to_utf8(fd.cFileName, wcslen(fd.cFileName), file_u8, sizeof(file_u8));
        if (!file_u8[0]) continue;
        char full[768];
        wchar_t wfull[768];
        swprintf(wfull, 768, L"%s\\%s", dir, fd.cFileName);
        utf16_to_utf8(wfull, wcslen(wfull), full, sizeof(full));
        char fallback[256];
        scopy(fallback, sizeof(fallback), file_u8);
        char *dot = strrchr(fallback, '.');
        if (dot && dot != fallback) *dot = 0;
        TmStartup st;
        memset(&st, 0, sizeof(st));
        bool found = false;
        st.enabled = approved_lookup(aroot, approved_sub, fd.cFileName, &found) ? 1 : 0;
        st.source = 1;
        st.reg_hkcu = hkcu ? 1 : 0;
        st.is_hklm = (hkcu == 0);
        char exe_path[512];
        exe_path[0] = 0;
        if (startup_has_icon_ext(full)) scopy(exe_path, sizeof(exe_path), full);
        resolve_startup_friendly(exe_path, fallback, st.name, sizeof(st.name), st.publisher, sizeof(st.publisher), &st.icon_slot);
        if (_stricmp(st.name, "Tailscale") == 0) { scopy(st.name, sizeof(st.name), "tailscale-ipn.exe"); st.publisher[0] = 0; }
        scopy(st.type, sizeof(st.type), "Folder");
        scopy(st.cmdline, sizeof(st.cmdline), full);
        wcsncpy(st.reg_name, fd.cFileName, 127);
        st.reg_name[127] = 0;
        startup_add(&st, 0);
    } while (FindNextFileW(hf, &fd) && g_s.startup_count < TM_MAX_STARTUP);
    FindClose(hf);
}

static void uwp_pub_from_pfn(const char *pfn_u8, const char *display, char *out, size_t cap) {
    out[0] = 0;
    if (strstr(pfn_u8, "CrossDevice") || _stricmp(display, "Mobile devices") == 0) scopy(out, cap, "Microsoft Windows");
    else if (strstr(pfn_u8, "Microsoft.") || strstr(pfn_u8, "M365Companions") || strstr(pfn_u8, "MSTeams")) scopy(out, cap, "Microsoft Corporation");
    else if (strstr(pfn_u8, "SpotifyAB")) scopy(out, cap, "Spotify AB");
    else if (strstr(pfn_u8, "slackdesktop")) scopy(out, cap, "Slack Technologies Inc.");
    else if (strstr(pfn_u8, "Mozilla.Firefox")) scopy(out, cap, "Mozilla");
    else if (strstr(pfn_u8, "WorkingHours") || strstr(pfn_u8, "T.Partl")) scopy(out, cap, "T. Partl");
    else if (strstr(pfn_u8, "EarTrumpet")) scopy(out, cap, "File-New-Project");
}

static bool lookup_sysappdata_state(const wchar_t *pfn, const char *task_hint, uint32_t *state_out, wchar_t *reg_name_out, size_t rn_cap, wchar_t *reg_path_out, size_t rp_cap) {
    *state_out = 0;
    wchar_t kp[512];
    swprintf(kp, 512, L"Software\\Classes\\Local Settings\\Software\\Microsoft\\Windows\\CurrentVersion\\AppModel\\SystemAppData\\%s", pfn);
    HKEY h = NULL;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, kp, 0, KEY_ENUMERATE_SUB_KEYS | KEY_READ, &h) != ERROR_SUCCESS || !h) return false;
    wchar_t sub[256];
    bool found = false;
    for (DWORD i = 0; i < 64; i++) {
        DWORD sl = 256;
        if (RegEnumKeyExW(h, i, sub, &sl, NULL, NULL, NULL, NULL) != ERROR_SUCCESS) break;
        sub[255] = 0;
        DWORD val = 0, ty = 0, sz = sizeof(val);
        if (RegGetValueW(h, sub, L"State", RRF_RT_REG_DWORD, &ty, &val, &sz) == ERROR_SUCCESS) {
            if (task_hint && task_hint[0]) {
                char s8[128]; utf16_to_utf8(sub, wcslen(sub), s8, sizeof(s8));
                if (ci_contains(s8, task_hint)) { *state_out = val; if (reg_name_out && rn_cap) { wcsncpy(reg_name_out, sub, rn_cap - 1); reg_name_out[rn_cap - 1] = 0; } if (reg_path_out && rp_cap) { swprintf(reg_path_out, rp_cap, L"%s\\%s", kp, sub); reg_path_out[rp_cap - 1] = 0; } found = true; break; }
            } else {
                *state_out = val; if (reg_name_out && rn_cap) { wcsncpy(reg_name_out, sub, rn_cap - 1); reg_name_out[rn_cap - 1] = 0; } if (reg_path_out && rp_cap) { swprintf(reg_path_out, rp_cap, L"%s\\%s", kp, sub); reg_path_out[rp_cap - 1] = 0; } found = true;
                if (val == 2u || val == 3u) break;
            }
        }
    }
    RegCloseKey(h);
    return found;
}

static void enum_startup_uwp(void) {
    // Query Windows 11's StateRepository windows.startupTask index (exact source Taskmgr.exe reads),
    // joined against HKCU SystemAppData for per-user enabled state and exact AUMID icons.
    static const wchar_t *idx_key = L"SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\AppModel\\StateRepository\\Cache\\ApplicationExtension\\Index\\Category\\windows.startupTask";
    HKEY hidx = NULL;
    if (RegOpenKeyExW(HKEY_LOCAL_MACHINE, idx_key, 0, KEY_ENUMERATE_SUB_KEYS | KEY_READ, &hidx) != ERROR_SUCCESS || !hidx) return;
    wchar_t ae_id[64];
    for (DWORD i = 0; i < 256 && g_s.startup_count < TM_MAX_STARTUP; i++) {
        DWORD al = 64;
        if (RegEnumKeyExW(hidx, i, ae_id, &al, NULL, NULL, NULL, NULL) != ERROR_SUCCESS) break;
        ae_id[63] = 0;
        wchar_t ae_path[256];
        swprintf(ae_path, 256, L"SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\AppModel\\StateRepository\\Cache\\ApplicationExtension\\Data\\%s", ae_id);
        uint32_t app_num = 0;
        if (!reg_get_dword(HKEY_LOCAL_MACHINE, ae_path, L"Application", &app_num) || app_num == 0) continue;
        wchar_t app_path[256], aumid[384] = L"";
        swprintf(app_path, 256, L"SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\AppModel\\StateRepository\\Cache\\Application\\Data\\%x", app_num);
        if (!reg_get_sz(HKEY_LOCAL_MACHINE, app_path, L"ApplicationUserModelId", aumid, 384) || !aumid[0]) continue;
        uint32_t pkg_num = 0;
        if (!reg_get_dword(HKEY_LOCAL_MACHINE, app_path, L"Package", &pkg_num) || pkg_num == 0) continue;
        wchar_t pkg_path[256];
        swprintf(pkg_path, 256, L"SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\AppModel\\StateRepository\\Cache\\Package\\Data\\%x", pkg_num);
        uint32_t pflags = 0;
        (void)reg_get_dword(HKEY_LOCAL_MACHINE, pkg_path, L"Flags", &pflags);
        if ((pflags & 0x00003000u) != 0u) continue; // matches Windows 11 Task Manager Startup apps filter
        wchar_t pfn[256];
        wcsncpy(pfn, aumid, 255); pfn[255] = 0;
        wchar_t *bang = wcschr(pfn, L'!');
        const wchar_t *app_id = L"";
        if (bang) { *bang = 0; app_id = bang + 1; }
        char pfn_u8[256], aid_u8[128], clean[256];
        utf16_to_utf8(pfn, wcslen(pfn), pfn_u8, sizeof(pfn_u8));
        utf16_to_utf8(app_id, wcslen(app_id), aid_u8, sizeof(aid_u8));
        const char *hint = strstr(pfn_u8, "M365Companions") ? aid_u8 : NULL;
        uint32_t state = 0;
        wchar_t rname[128] = L"", rpath[384] = L"";
        if (!lookup_sysappdata_state(pfn, hint, &state, rname, 128, rpath, 384)) continue;
        char real_dn[128] = "";
        (void)tm_meta_aumid_display(aumid, real_dn, sizeof(real_dn));
        const char *display = real_dn[0] ? real_dn : uwp_display_from_pfn(pfn_u8, clean, sizeof(clean));
        if (!display || !display[0]) continue;
        bool dup = false;
        for (uint32_t dk = 0; dk < g_s.startup_count; dk++) {
            if (g_s.startup_all[dk].source == 2 && _stricmp(g_s.startup_all[dk].name, display) == 0) { dup = true; break; }
        }
        if (dup) continue;
        TmStartup st;
        memset(&st, 0, sizeof(st));
        st.enabled = (state == 2u || state == 3u) ? 1u : 0u;
        st.source = 2;
        st.reg_hkcu = 1;
        wcsncpy(st.reg_name, rname, 127); st.reg_name[127] = 0;
        wcsncpy(st.reg_path, rpath, 383); st.reg_path[383] = 0;
        uint32_t icon = tm_meta_icon_for_aumid(aumid);
        st.icon_slot = (icon > 0 && icon < TM_ICON_SLOTS) ? icon : TM_ICON_DEFAULT_EXE;
        scopy(st.name, sizeof(st.name), display);
        uwp_pub_from_pfn(pfn_u8, display, st.publisher, sizeof(st.publisher));
        scopy(st.type, sizeof(st.type), "Packaged");
        startup_add(&st, 0);
    }
    RegCloseKey(hidx);
}

static void refresh_startup(void) {
    AcquireSRWLockExclusive(&g_aux_lock);
    g_s.startup_count = 0;
    g_s.has_bios = false;
    uint32_t bios = 0;
    if (reg_get_dword(HKEY_LOCAL_MACHINE, L"SYSTEM\\CurrentControlSet\\Control\\Session Manager\\Power", L"FwPOSTTime", &bios)) {
        g_s.bios_ms = bios;
        g_s.has_bios = true;
    }
    enum_startup_run_key(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\CurrentVersion\\Run", 1, 0, 0);
    enum_startup_run_key(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\CurrentVersion\\RunOnce", 1, 0, 1);
    enum_startup_run_key(HKEY_LOCAL_MACHINE, L"Software\\Microsoft\\Windows\\CurrentVersion\\Run", 0, 0, 0);
    enum_startup_run_key(HKEY_LOCAL_MACHINE, L"Software\\Microsoft\\Windows\\CurrentVersion\\RunOnce", 0, 0, 1);
    enum_startup_run_key(HKEY_LOCAL_MACHINE, L"Software\\WOW6432Node\\Microsoft\\Windows\\CurrentVersion\\Run", 0, 1, 0);
    enum_startup_run_key(HKEY_LOCAL_MACHINE, L"Software\\WOW6432Node\\Microsoft\\Windows\\CurrentVersion\\RunOnce", 0, 1, 1);
    wchar_t dir[512];
    expand_env_w(L"%APPDATA%\\Microsoft\\Windows\\Start Menu\\Programs\\Startup", dir, 512);
    if (dir[0] && dir[0] != L'%') enum_startup_folder(dir, 1);
    expand_env_w(L"%ProgramData%\\Microsoft\\Windows\\Start Menu\\Programs\\Startup", dir, 512);
    if (dir[0] && dir[0] != L'%') enum_startup_folder(dir, 0);
    enum_startup_uwp();
    ReleaseSRWLockExclusive(&g_aux_lock);
}

// ============================================================================
// Users
// ============================================================================

static void wts_query_str(DWORD sid, WTS_INFO_CLASS cls, char *out, size_t cap) {
    out[0] = 0;
    LPWSTR buf = NULL;
    DWORD bytes = 0;
    if (!WTSQuerySessionInformationW(WTS_CURRENT_SERVER_HANDLE, sid, cls, &buf, &bytes) || !buf) return;
    size_t chars = bytes >= 2 ? (bytes / 2) : 0;
    while (chars > 0 && buf[chars - 1] == 0) chars--;
    if (chars) utf16_to_utf8(buf, chars, out, cap);
    WTSFreeMemory(buf);
}

static void refresh_users(void) {
    g_s.user_count = 0;
    PWTS_SESSION_INFOW sessions = NULL;
    DWORD count = 0;
    if (!WTSEnumerateSessionsW(WTS_CURRENT_SERVER_HANDLE, 0, 1, &sessions, &count) || !sessions) return;
    for (DWORD i = 0; i < count && g_s.user_count < TM_MAX_USERS; i++) {
        WTS_SESSION_INFOW *si = &sessions[i];
        if (si->SessionId == 0) continue;
        char user[64];
        wts_query_str(si->SessionId, WTSUserName, user, sizeof(user));
        if (!user[0]) continue;
        TmUser *u = &g_s.users[g_s.user_count];
        memset(u, 0, sizeof(*u));
        u->session_id = si->SessionId;
        scopy(u->user, sizeof(u->user), user);
        wts_query_str(si->SessionId, WTSDomainName, u->domain, sizeof(u->domain));
        wts_query_str(si->SessionId, WTSClientName, u->client, sizeof(u->client));
        if (si->pWinStationName) utf16_to_utf8(si->pWinStationName, wcslen(si->pWinStationName), u->session_name, sizeof(u->session_name));
        const char *state = "Other";
        switch (si->State) {
            case WTSActive: state = "Active"; break;
            case WTSConnected: state = "Connected"; break;
            case WTSDisconnected: state = "Disconnected"; break;
            case WTSIdle: state = "Idle"; break;
            case WTSListen: state = "Listen"; break;
            default: break;
        }
        scopy(u->state, sizeof(u->state), state);
        g_s.user_count++;
    }
    WTSFreeMemory(sessions);
}

// ============================================================================
// App history
// ============================================================================

static const struct { const char *prefix; const char *display; } k_pkg_names[] = {
    { "msteams", "Microsoft Teams" }, { "clipchamp.clipchamp", "Microsoft Clipchamp" },
    { "microsoft.windowscalculator", "Calculator" }, { "microsoft.windowsnotepad", "Notepad" },
    { "microsoft.paint", "Paint" }, { "microsoft.windows.photos", "Photos" },
    { "microsoft.windowsterminal", "Windows Terminal" }, { "microsoft.screensketch", "Snipping Tool" },
    { "microsoft.yourphone", "Phone Link" }, { "microsoft.xboxgamingoverlay", "Game Bar" },
    { "microsoft.windowsstore", "Microsoft Store" }, { "microsoft.zunemusic", "Media Player" },
    { "microsoft.zunevideo", "Movies & TV" }, { "microsoft.bingweather", "Weather" },
    { "microsoft.bingnews", "News" }, { "microsoft.windowsalarms", "Clock" },
    { "microsoft.windowssoundrecorder", "Sound Recorder" }, { "microsoft.microsoftstickynotes", "Sticky Notes" },
    { "microsoft.gethelp", "Get Help" }, { "microsoft.copilot", "Copilot" },
    { "microsoft.outlookforwindows", "Outlook (new)" }, { "microsoft.todos", "Microsoft To Do" },
    { "microsoft.powerautomatedesktop", "Power Automate" }, { "microsoft.microsoftedge", "Microsoft Edge" },
    { "microsoft.microsoftofficehub", "Microsoft 365" }, { "microsoft.windowsfeedbackhub", "Feedback Hub" },
    { "microsoft.windowscamera", "Camera" }, { "microsoft.windowsmaps", "Maps" },
    { "microsoft.whiteboard", "Microsoft Whiteboard" }, { "microsoft.gamingapp", "Xbox" },
    { "microsoft.onedrivesync", "OneDrive" }, { "spotifyab.spotifymusic", "Spotify" },
    { "5319275a.whatsappdesktop", "WhatsApp" }, { "whatsappdesktop", "WhatsApp" },
    { "advancedmicrodevicesinc-rsxcm", "AMD Software" }, { "nvidiacorp.nvidiacontrolpanel", "NVIDIA Control Panel" },
    { "realteksemiconductorcorp", "Realtek Audio Console" },
};

static const char *uwp_display_from_pfn(const char *pfn, char *clean, size_t cap) {
    if (!clean || cap == 0) return "";
    size_t ci = 0;
    if (pfn) {
        while (pfn[ci] && pfn[ci] != '_' && ci + 1 < cap) { clean[ci] = pfn[ci]; ci++; }
    }
    clean[ci] = 0;
    trim_ws(clean);
    if (!clean[0]) return clean;
    char lower[256];
    lower_copy(lower, sizeof(lower), clean);
    for (size_t k = 0; k < sizeof(k_pkg_names) / sizeof(k_pkg_names[0]); k++) {
        size_t pl = strlen(k_pkg_names[k].prefix);
        if (strncmp(lower, k_pkg_names[k].prefix, pl) == 0) return k_pkg_names[k].display;
    }
    const char *dot = strrchr(clean, '.');
    if (dot && dot[1]) memmove(clean, dot + 1, strlen(dot + 1) + 1);
    return clean;
}

static const char *k_hidden_pkg_markers[] = {
    "vclibs", "ui.xaml", "net.native", "windowsappruntime", "services.store", "videoextension",
    "imageextension", "webp", "webmedia", "heif", "hevc", "vp9", "rawimage", "mpeg2", "av1", "avc",
    "aifabric", "aad.brokerplugin", "accountscontrol", "asynctextservice", "bioenrollment",
    "creddialoghost", "ecapp", "lockapp", "ncsiuwpapp", "oobenetwork", "parentalcontrols",
    "peopleexperiencehost", "pinningconfirmationdialog", "sechealthui", "startmenuexperiencehost",
    "win32webviewhost", "xgpuejectdialog", "cbs", "languageexperiencepack", "directx", "advertising",
    "storepurchaseapp", "desktopappinstaller", "xboxidentityprovider", "gamingservices",
};

static bool is_guid_like(const char *s) {
    size_t len = strlen(s);
    if (len != 36) return false;
    int hy = 0, hex = 0;
    for (size_t i = 0; i < len; i++) {
        char c = s[i];
        if (c == '-') hy++;
        else if ((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) hex++;
    }
    return hy == 4 && hex >= 28;
}

static TmHist *hist_find_or_add(const char *name, bool is_uwp) {
    for (uint32_t i = 0; i < g_s.hist_count; i++) {
        if (ci_cmp(g_s.hist[i].name, name) == 0) {
            if (is_uwp) g_s.hist[i].is_uwp = 1;
            return &g_s.hist[i];
        }
    }
    if (g_s.hist_count >= TM_MAX_HISTORY) return NULL;
    TmHist *h = &g_s.hist[g_s.hist_count++];
    memset(h, 0, sizeof(*h));
    scopy(h->name, sizeof(h->name), name);
    h->is_uwp = is_uwp ? 1 : 0;
    h->icon_slot = TM_ICON_DEFAULT_EXE;
    return h;
}

static void seed_uwp_cb(const char *name, uint32_t icon_slot, void *ctx) {
    (void)ctx;
    if (!name || !name[0]) return;
    for (uint32_t i = 0; i < g_s.hist_count; i++) {
        if (ci_cmp(g_s.hist[i].name, name) == 0) {
            if (g_s.hist[i].icon_slot == 0 || g_s.hist[i].icon_slot == TM_ICON_DEFAULT_EXE) {
                if (icon_slot > 0 && icon_slot < TM_ICON_SLOTS) g_s.hist[i].icon_slot = icon_slot;
            }
            return;
        }
    }
    TmHist *nh = hist_find_or_add(name, true);
    if (nh && icon_slot > 0 && icon_slot < TM_ICON_SLOTS) nh->icon_slot = icon_slot;
}

static void seed_uwp_history(void) {
    tm_meta_enum_uwp_apps(seed_uwp_cb, NULL);
    if (g_s.hist_count > 0) return;
    HKEY h = NULL;
    const wchar_t *path = L"Software\\Classes\\Local Settings\\Software\\Microsoft\\Windows\\CurrentVersion\\AppModel\\Repository\\Packages";
    if (RegOpenKeyExW(HKEY_CURRENT_USER, path, 0, KEY_ENUMERATE_SUB_KEYS | KEY_WOW64_64KEY, &h) != ERROR_SUCCESS || !h) return;
    wchar_t name_buf[512];
    uint32_t added = 0;
    for (DWORD idx = 0; idx < 1000 && added < 200; idx++) {
        DWORD len = 512;
        if (RegEnumKeyExW(h, idx, name_buf, &len, NULL, NULL, NULL, NULL) != ERROR_SUCCESS) break;
        name_buf[511] = 0;
        char full[512], clean[256];
        utf16_to_utf8(name_buf, wcslen(name_buf), full, sizeof(full));
        size_t ci = 0;
        while (full[ci] && full[ci] != '_' && ci + 1 < sizeof(clean)) { clean[ci] = full[ci]; ci++; }
        clean[ci] = 0;
        trim_ws(clean);
        if (!clean[0] || is_guid_like(clean)) continue;
        char lower[256];
        lower_copy(lower, sizeof(lower), clean);
        const char *display = clean;
        for (size_t k = 0; k < sizeof(k_pkg_names) / sizeof(k_pkg_names[0]); k++) {
            size_t pl = strlen(k_pkg_names[k].prefix);
            if (strncmp(lower, k_pkg_names[k].prefix, pl) == 0) { display = k_pkg_names[k].display; break; }
        }
        bool hidden = false;
        for (size_t k = 0; k < sizeof(k_hidden_pkg_markers) / sizeof(k_hidden_pkg_markers[0]); k++) {
            if (strstr(lower, k_hidden_pkg_markers[k])) { hidden = true; break; }
        }
        if (hidden) continue;
        if ((display == clean) && ((display[0] >= '0' && display[0] <= '9') || strncmp(display, "com.", 4) == 0 || strstr(display, "AppUp.") || strchr(display, '.'))) continue;
        uint32_t uwp_slot = 0;
        {
            wchar_t wpfn[256], waumid[384];
            utf8_to_utf16(clean, wpfn, 256);
            if (wpfn[0]) {
                swprintf(waumid, 384, L"%s!App", wpfn);
                waumid[383] = 0;
                uwp_slot = tm_meta_icon_for_aumid(waumid);
                if (uwp_slot >= TM_ICON_SLOTS) uwp_slot = 0;
            }
        }
        bool exists = false;
        for (uint32_t i = 0; i < g_s.hist_count; i++) {
            if (ci_cmp(g_s.hist[i].name, display) == 0) {
                exists = true;
                if (uwp_slot > 0 && g_s.hist[i].icon_slot == TM_ICON_DEFAULT_EXE)
                    g_s.hist[i].icon_slot = uwp_slot;
                break;
            }
        }
        if (exists) continue;
        TmHist *nh = hist_find_or_add(display, true);
        if (nh) {
            if (uwp_slot > 0) nh->icon_slot = uwp_slot;
            added++;
        }
    }
    RegCloseKey(h);
}

static void history_reset(void) {
    for (uint32_t i = 0; i < g_s.hist_count; i++) {
        g_s.hist[i].cpu_secs = 0.0;
        g_s.hist[i].net_bytes = 0;
        g_s.hist[i].metered_bytes = 0;
        g_s.hist[i].tile_updates = 0;
        g_s.hist[i].downloads_bytes = 0;
    }
    memset(g_s.hist_prev, 0, sizeof(g_s.hist_prev));
}

static HistPrev *hist_prev_lookup(uint32_t pid, uint32_t ep) {
    uint32_t h = (pid * 2654435761u) & (TM_HIST_PREV_CAP - 1);
    HistPrev *free_slot = NULL;
    for (int i = 0; i < 64; i++) {
        HistPrev *e = &g_s.hist_prev[(h + (uint32_t)i) & (TM_HIST_PREV_CAP - 1)];
        if (e->used && e->pid == pid) { e->last_epoch = ep; return e; }
        if (!free_slot && (!e->used || e->last_epoch + 2 < ep)) free_slot = e;
    }
    if (!free_slot) free_slot = &g_s.hist_prev[h & (TM_HIST_PREV_CAP - 1)];
    memset(free_slot, 0, sizeof(*free_slot));
    free_slot->used = 1;
    free_slot->pid = pid;
    free_slot->last_epoch = ep;
    return free_slot;
}

static bool history_name_for_proc(const TmProc *p, char *out, size_t cap) {
    if (p->is_uwp) {
        if (p->pkg_desc[0]) { scopy(out, cap, p->pkg_desc); return true; }
        return false;
    }
    if (p->is_app) {
        if (p->desc[0] && !is_generic_desc(p->desc)) { scopy(out, cap, p->desc); return true; }
        if (p->display[0]) { scopy(out, cap, p->display); return true; }
    }
    if (p->desc[0] && !is_generic_desc(p->desc)) { scopy(out, cap, p->desc); return true; }
    if (p->name[0]) { exe_stem(p->name, out, cap); return true; }
    return false;
}

// ============================================================================
// Windows / process metadata helpers
// ============================================================================

typedef struct WinCap { HWND hwnd; uint32_t pid; char title[192]; bool hung; } WinCap;
static WinCap g_wincap[256];
static uint32_t g_wincap_count = 0;

static BOOL CALLBACK enum_child_probe(HWND hwnd, LPARAM lp) {
    if (IsWindowVisible(hwnd) && GetWindowTextLengthW(hwnd) > 0) {
        *(bool *)lp = true;
        return FALSE;
    }
    return TRUE;
}

static BOOL CALLBACK enum_windows_cb(HWND hwnd, LPARAM lp) {
    (void)lp;
    if (g_wincap_count >= 256) return FALSE;
    if (!IsWindowVisible(hwnd)) return TRUE;
    if (GetWindow(hwnd, GW_OWNER) != NULL) return TRUE;
    LONG_PTR ex = GetWindowLongPtrW(hwnd, GWL_EXSTYLE);
    if (ex & WS_EX_TOOLWINDOW) return TRUE;
    int tl = GetWindowTextLengthW(hwnd);
    if (tl <= 0) return TRUE;
    DWORD cloaked = 0;
    if (SUCCEEDED(DwmGetWindowAttribute(hwnd, DWMWA_CLOAKED, &cloaked, sizeof(cloaked))) && cloaked != 0) return TRUE;
    wchar_t wbuf[256];
    int n = GetWindowTextW(hwnd, wbuf, 255);
    if (n <= 0) return TRUE;
    wbuf[n] = 0;
    wchar_t cls[80];
    cls[0] = 0;
    GetClassNameW(hwnd, cls, 79);
    if (wcscmp(cls, L"Progman") == 0) return TRUE;
    if (wcscmp(wbuf, L"Program Manager") == 0) return TRUE;
    if (wcscmp(cls, L"ApplicationFrameWindow") == 0) {
        bool has_child = false;
        EnumChildWindows(hwnd, enum_child_probe, (LPARAM)&has_child);
        if (!has_child) return TRUE;
    }
    DWORD pid = 0;
    GetWindowThreadProcessId(hwnd, &pid);
    if (!pid) return TRUE;
    for (uint32_t i = 0; i < g_wincap_count; i++) if (g_wincap[i].pid == pid) return TRUE;
    WinCap *c = &g_wincap[g_wincap_count++];
    c->hwnd = hwnd;
    c->pid = (uint32_t)pid;
    utf16_to_utf8(wbuf, (size_t)n, c->title, sizeof(c->title));
    trim_ws(c->title);
    c->hung = IsHungAppWindow(hwnd) != FALSE;
    return TRUE;
}

static WinCap *find_win_cap(uint32_t pid) {
    for (uint32_t i = 0; i < g_wincap_count; i++) {
        if (g_wincap[i].pid == pid) return &g_wincap[i];
    }
    return NULL;
}

static bool title_is_pathlike(const char *t) {
    if (!t || !t[0]) return false;
    if (strstr(t, ":\\") || strstr(t, ":/")) return true;
    size_t l = strlen(t);
    if (l > 4 && _stricmp(t + l - 4, ".exe") == 0) return true;
    return false;
}

static const char *friendly_base_title(const char *stem) {
    static const struct { const char *k; const char *v; } map[] = {
        { "pwsh", "Windows PowerShell" }, { "powershell", "Windows PowerShell" },
        { "cmd", "Command Prompt" }, { "wt", "Windows Terminal" },
        { "windowsterminal", "Windows Terminal" }, { "explorer", "File Explorer" },
        { "notepad", "Notepad" }, { "mspaint", "Paint" }, { "calc", "Calculator" },
        { "taskmgr", "Task Manager" }, { "code", "Visual Studio Code" },
        { "msedge", "Microsoft Edge" }, { "chrome", "Google Chrome" }, { "firefox", "Firefox" },
        { "steam", "Steam" }, { "discord", "Discord" }, { "spotify", "Spotify" },
    };
    for (size_t i = 0; i < sizeof(map) / sizeof(map[0]); i++) {
        if (_stricmp(stem, map[i].k) == 0) return map[i].v;
    }
    return NULL;
}

static const char *builtin_desc_for_name(const char *name) {
    static const struct { const char *k; const char *v; } map[] = {
        { "smss.exe", "Windows Session Manager" },
        { "csrss.exe", "Client Server Runtime Process" },
        { "wininit.exe", "Windows Start-Up Application" },
        { "services.exe", "Service Control Manager" },
        { "lsass.exe", "Local Security Authority Process" },
        { "winlogon.exe", "Windows Logon Application" },
        { "fontdrvhost.exe", "Windows Font Driver Host" },
        { "dwm.exe", "Desktop Window Manager" },
        { "svchost.exe", "Host Process for Windows Services" },
        { "sihost.exe", "Shell Infrastructure Host" },
        { "taskhostw.exe", "Host Process for Windows Tasks" },
        { "ctfmon.exe", "CTF Loader" },
        { "runtimebroker.exe", "Runtime Broker" },
        { "shellhost.exe", "Shell Host" },
        { "dllhost.exe", "COM Surrogate" },
        { "wmiprvse.exe", "WMI Provider Host" },
        { "spoolsv.exe", "Print Spooler" },
        { "conhost.exe", "Console Window Host" },
        { "explorer.exe", "Windows Explorer" },
        { "lsaiso.exe", "Credential Guard & VBS Key Isolation" },
        { "msmpeng.exe", "Microsoft Defender Antimalware Service" },
        { "nissrv.exe", "Microsoft Defender Network Inspection Service" },
        { "nvdisplay.container.exe", "NVIDIA Container" },
        { "tailscaled.exe", "Tailscale service" },
    };
    for (size_t i = 0; i < sizeof(map) / sizeof(map[0]); i++) {
        if (_stricmp(name, map[i].k) == 0) return map[i].v;
    }
    return NULL;
}

static void compute_proc_display(TmProc *p) {
    char stem[96] = "";
    if (p->name[0]) exe_stem(p->name, stem, sizeof(stem));
    if (p->is_app) {
        const char *raw = p->win_title;
        if (raw[0] && !title_is_pathlike(raw)) {
            scopy(p->display, sizeof(p->display), raw);
        } else if (p->desc[0] && !is_generic_desc(p->desc)) {
            scopy(p->display, sizeof(p->display), p->desc);
        } else {
            const char *fr = friendly_base_title(stem);
            if (fr) scopy(p->display, sizeof(p->display), fr);
            else if (stem[0]) scopy(p->display, sizeof(p->display), stem);
            else scopy(p->display, sizeof(p->display), p->name);
        }
    } else {
        if (p->desc[0] && (_stricmp(p->desc, stem) != 0 || (p->desc[0] >= 'A' && p->desc[0] <= 'Z'))) scopy(p->display, sizeof(p->display), p->desc);
        else scopy(p->display, sizeof(p->display), p->name);
    }
}

static bool resolve_process_user(HANDLE h, char *out, size_t cap) {
    out[0] = 0;
    HANDLE tok = NULL;
    if (!h || !OpenProcessToken(h, TOKEN_QUERY, &tok)) return false;
    uint8_t buf[320];
    DWORD needed = 0;
    bool ok = false;
    if (GetTokenInformation(tok, TokenUser, buf, sizeof(buf), &needed) && needed <= sizeof(buf)) {
        TOKEN_USER *tu = (TOKEN_USER *)buf;
        wchar_t name[128], dom[128];
        DWORD nl = 128, dl = 128;
        SID_NAME_USE use;
        if (LookupAccountSidW(NULL, tu->User.Sid, name, &nl, dom, &dl, &use)) {
            char un[160], dn[160];
            utf16_to_utf8(name, wcslen(name), un, sizeof(un));
            utf16_to_utf8(dom, wcslen(dom), dn, sizeof(dn));
            if (dn[0]) snprintf(out, cap, "%s\\%s", dn, un);
            else scopy(out, cap, un);
            ok = true;
        }
    }
    CloseHandle(tok);
    return ok;
}

static void query_process_arch(HANDLE h, char *out, size_t cap) {
    scopy(out, cap, "x64");
    if (!h) return;
    typedef BOOL (WINAPI *IsWow64Process2Fn)(HANDLE, USHORT *, USHORT *);
    HMODULE k32 = GetModuleHandleW(L"kernel32.dll");
    IsWow64Process2Fn fn = k32 ? (IsWow64Process2Fn)(void *)GetProcAddress(k32, "IsWow64Process2") : NULL;
    if (!fn) return;
    USHORT pm = 0, nm = 0;
    if (!fn(h, &pm, &nm)) return;
    if (pm == 0x014c) scopy(out, cap, "x86");
    else if (pm == 0xAA64) scopy(out, cap, "ARM64");
    else if (pm == 0) {
        if (nm == 0xAA64) scopy(out, cap, "ARM64");
        else scopy(out, cap, "x64");
    }
}

static bool is_efficiency_process(HANDLE h) {
    if (!h) return false;
    typedef BOOL (WINAPI *GetProcInfoFn)(HANDLE, int, LPVOID, DWORD);
    static GetProcInfoFn s_fn = NULL;
    static bool s_tried = false;
    if (!s_tried) {
        s_tried = true;
        HMODULE k32 = GetModuleHandleW(L"kernel32.dll");
        s_fn = k32 ? (GetProcInfoFn)(void *)GetProcAddress(k32, "GetProcessInformation") : NULL;
    }
    if (s_fn) {
        struct { ULONG Version; ULONG ControlMask; ULONG StateMask; } pts;
        pts.Version = 1; pts.ControlMask = 0; pts.StateMask = 0;
        if (s_fn(h, 4, &pts, sizeof(pts))) return (pts.StateMask & 1u) != 0;
    }
    return false;
}

static PrevProc *prev_get(uint32_t pid, uint64_t create_time, uint32_t ep, bool *is_new) {
    uint32_t h = (pid * 2654435761u) & (TM_PREV_CAP - 1);
    int first_free = -1;
    for (int i = 0; i < 96; i++) {
        uint32_t idx = (h + (uint32_t)i) & (TM_PREV_CAP - 1);
        PrevProc *e = &g_s.prev[idx];
        if (!e->used) { if (first_free < 0) first_free = (int)idx; break; }
        if (e->pid == pid) {
            if (e->create_time == create_time) { *is_new = false; return e; }
            // PID reused by a newer process: reset this slot in place
            memset(e, 0, sizeof(*e));
            e->used = 1; e->pid = pid; e->create_time = create_time;
            *is_new = true;
            return e;
        }
        if (first_free < 0 && e->last_epoch + 4 < ep) first_free = (int)idx;
    }
    if (first_free < 0) first_free = (int)(h & (TM_PREV_CAP - 1));
    PrevProc *e = &g_s.prev[first_free];
    memset(e, 0, sizeof(*e));
    e->used = 1;
    e->pid = pid;
    e->create_time = create_time;
    *is_new = true;
    return e;
}

static bool query_processes(void) {
    ULONG ret = 0;
    for (int attempt = 0; attempt < 16; attempt++) {
        if (!g_s.proc_buf) return false;
        NTSTATUS st = NtQuerySystemInformation((SYSTEM_INFORMATION_CLASS)5, g_s.proc_buf, (ULONG)g_s.proc_buf_cap, &ret);
        if (st >= 0) return true;
        if ((uint32_t)st != 0xC0000004u) return false;
        size_t want = (size_t)ret + 256 * 1024;
        size_t ncap = g_s.proc_buf_cap ? g_s.proc_buf_cap * 2 : 2 * 1024 * 1024;
        if (want > ncap) ncap = want;
        if (ncap > 64 * 1024 * 1024) return false;
        uint8_t *nb = (uint8_t *)realloc(g_s.proc_buf, ncap);
        if (!nb) return false;
        g_s.proc_buf = nb;
        g_s.proc_buf_cap = ncap;
    }
    return false;
}

// ============================================================================
// Per-domain samplers
// ============================================================================

static void sample_cpu(TmSnap *b, bool use_pdh) {
    TmProcPerfInfo pi[TM_MAX_CORES];
    memset(pi, 0, sizeof(pi));
    ULONG ret = 0;
    int n = (int)g_s.logical;
    if (n < 1) n = 1;
    if (n > (int)TM_MAX_CORES) n = (int)TM_MAX_CORES;
    double total = 0.0, kernel = 0.0;
    NTSTATUS st = NtQuerySystemInformation((SYSTEM_INFORMATION_CLASS)8, pi, (ULONG)((size_t)n * sizeof(TmProcPerfInfo)), &ret);
    if (st >= 0) {
        int filled = ret ? (int)(ret / sizeof(TmProcPerfInfo)) : n;
        if (filled > n) filled = n;
        if (filled < 1) filled = n;
        if (g_s.pc_count != filled) { g_s.pc_count = filled; g_s.have_cpu_prev = false; }
        uint64_t sum_busy = 0, sum_total = 0, sum_k = 0;
        for (int i = 0; i < filled; i++) {
            int64_t idle = pi[i].IdleTime > 0 ? pi[i].IdleTime : 0;
            int64_t kern = pi[i].KernelTime > 0 ? pi[i].KernelTime : 0;
            int64_t user = pi[i].UserTime > 0 ? pi[i].UserTime : 0;
            double core_pct = 0.0;
            if (g_s.have_cpu_prev) {
                int64_t di = idle > g_s.pc_idle[i] ? idle - g_s.pc_idle[i] : 0;
                int64_t dk = kern > g_s.pc_kernel[i] ? kern - g_s.pc_kernel[i] : 0;
                int64_t du = user > g_s.pc_user[i] ? user - g_s.pc_user[i] : 0;
                int64_t dbusy = (dk - di) + du;
                if (dbusy < 0) dbusy = 0;
                int64_t dtotal = dk + du;
                if (dtotal > 0) core_pct = (double)dbusy / (double)dtotal * 100.0;
                if (core_pct > 100.0) core_pct = 100.0;
                sum_busy += (uint64_t)dbusy;
                sum_total += (uint64_t)dtotal;
                int64_t dkonly = dk - di;
                if (dkonly < 0) dkonly = 0;
                sum_k += (uint64_t)dkonly;
            }
            g_s.pc_idle[i] = idle;
            g_s.pc_kernel[i] = kern;
            g_s.pc_user[i] = user;
            hist_push(g_s.h_core[i], (float)core_pct);
        }
        g_s.have_cpu_prev = true;
        if (sum_total > 0) {
            total = (double)sum_busy / (double)sum_total * 100.0;
            kernel = (double)sum_k / (double)sum_total * 100.0;
        }
    } else {
        for (int i = 0; i < n; i++) hist_push(g_s.h_core[i], 0.0f);
    }
    if (total > 100.0) total = 100.0;
    if (kernel > 100.0) kernel = 100.0;
    hist_push(g_s.h_cpu, (float)total);
    hist_push(g_s.h_cpu_kernel, (float)kernel);
    b->cpu_total = total;
    b->cpu_kernel = kernel;
    b->cpu_logical = g_s.logical;
    b->cpu_cores = g_s.cores;
    b->cpu_sockets = g_s.sockets;
    b->cpu_numa = g_s.numa;
    b->l1_kb = g_s.l1_kb;
    b->l2_kb = g_s.l2_kb;
    b->l3_kb = g_s.l3_kb;
    b->cpu_virt = g_s.cpu_virt;
    scopy(b->cpu_brand, sizeof(b->cpu_brand), g_s.cpu_brand);

    double base = g_s.cpu_base_ghz, speed = 0.0;
    TmPowerInfo pw[TM_MAX_CORES];
    memset(pw, 0, sizeof(pw));
    NTSTATUS pst = CallNtPowerInformation((POWER_INFORMATION_LEVEL)11, NULL, 0, pw, (ULONG)((size_t)n * sizeof(TmPowerInfo)));
    if (pst >= 0) {
        uint32_t maxmhz = 0;
        uint64_t sum = 0;
        int cnt = 0;
        for (int i = 0; i < n; i++) {
            if (pw[i].MaxMhz > maxmhz) maxmhz = pw[i].MaxMhz;
            if (pw[i].CurrentMhz > 0) { sum += pw[i].CurrentMhz; cnt++; }
        }
        if (maxmhz > 0) base = (double)maxmhz / 1000.0;
        if (cnt > 0) speed = (double)sum / (double)cnt / 1000.0;
    }
    if (use_pdh && g_s.pdh_arr[PD_CPU_PERF].count > 0 && base > 0.0) {
        double pct = g_s.pdh_arr[PD_CPU_PERF].items[0].val;
        if (isfinite(pct) && pct > 1.0 && pct < 300.0) speed = base * (pct / 100.0);
    }
    if (speed <= 0.0) speed = base;
    if (base > 0.0) g_s.cpu_base_ghz = base;
    b->cpu_base_ghz = base;
    b->cpu_ghz = speed;
}

static void sample_memory(TmSnap *b) {
    MEMORYSTATUSEX ms;
    memset(&ms, 0, sizeof(ms));
    ms.dwLength = sizeof(ms);
    uint64_t total = 0, avail = 0;
    if (GlobalMemoryStatusEx(&ms)) {
        total = ms.ullTotalPhys;
        avail = ms.ullAvailPhys;
        if (avail > total) avail = total;
    }
    PERFORMANCE_INFORMATION perf;
    memset(&perf, 0, sizeof(perf));
    perf.cb = sizeof(perf);
    uint64_t page = 4096, cached = 0, commit_total = 0, commit_limit = 0, paged = 0, nonpaged = 0;
    if (GetPerformanceInfo(&perf, perf.cb)) {
        if (perf.PageSize) page = perf.PageSize;
        commit_total = (uint64_t)perf.CommitTotal * page;
        commit_limit = (uint64_t)perf.CommitLimit * page;
        cached = (uint64_t)perf.SystemCache * page;
        paged = (uint64_t)perf.KernelPaged * page;
        nonpaged = (uint64_t)perf.KernelNonpaged * page;
    }
    uint64_t raw_in_use = total > avail ? total - avail : 0;
    uint64_t in_use = raw_in_use, modified = 0, standby = 0, freem = 0;
    uint64_t info[22];
    memset(info, 0, sizeof(info));
    ULONG ret = 0;
    if (NtQuerySystemInformation((SYSTEM_INFORMATION_CLASS)80, info, sizeof(info), &ret) >= 0 && ret >= sizeof(info)) {
        uint64_t free_pages = info[0] + info[1];
        uint64_t modified_pages = info[2] + info[3];
        uint64_t standby_pages = 0;
        for (int i = 5; i < 13; i++) standby_pages += info[i];
        modified = modified_pages * page;
        if (modified > raw_in_use) modified = raw_in_use;
        in_use = raw_in_use - modified;
        standby = standby_pages * page;
        if (standby > avail) standby = avail;
        uint64_t free_reported = free_pages * page;
        freem = free_reported;
        if (freem > avail - standby) freem = avail - standby;
        freem += avail - standby - freem;
    } else {
        in_use = raw_in_use;
        standby = cached < avail ? cached : avail;
        freem = avail - standby;
    }
    b->mem_total = total;
    b->mem_avail = avail;
    b->mem_in_use = in_use;
    b->mem_modified = modified;
    b->mem_standby = standby;
    b->mem_free = freem;
    b->mem_cached = cached;
    b->mem_committed = commit_total;
    b->mem_commit_limit = commit_limit;
    b->mem_paged_pool = paged;
    b->mem_nonpaged_pool = nonpaged;
    b->mem_installed = g_s.mem_installed;
    b->mem_hw_reserved = g_s.mem_installed > total ? g_s.mem_installed - total : 0;
    b->mem_speed_mts = g_s.mem_speed_mts;
    b->mem_slots_used = g_s.mem_slots_used;
    b->mem_slots_total = g_s.mem_slots_total;
    scopy(b->mem_type, sizeof(b->mem_type), g_s.mem_type);
    scopy(b->mem_form_factor, sizeof(b->mem_form_factor), g_s.form_factor);
    double pct = total ? (double)in_use / (double)total * 100.0 : 0.0;
    hist_push(g_s.h_mem, (float)pct);
    double inv = total ? 1.0 / (double)total : 0.0;
    b->mem_comp[0] = (float)((double)in_use * inv);
    b->mem_comp[1] = (float)((double)modified * inv);
    b->mem_comp[2] = (float)((double)standby * inv);
    b->mem_comp[3] = (float)((double)freem * inv);
}

static double nonneg_d(double v) {
    return (isfinite(v) && v > 0.0) ? v : 0.0;
}

static int find_pdh_disk(PdhArr *arr, uint32_t index) {
    char sbuf[16];
    fmt_u32(index, sbuf, sizeof(sbuf));
    size_t sl = strlen(sbuf);
    for (uint32_t i = 0; i < arr->count; i++) {
        const char *nm = arr->items[i].name;
        if (strncmp(nm, sbuf, sl) == 0 && (nm[sl] == 0 || nm[sl] == ' ')) return (int)i;
    }
    return -1;
}

static void sample_disks(TmSnap *b, double dt, bool valid_dt, double *total_phys_out, bool use_pdh) {
    static const double ladder[] = {
        102400.0, 512000.0, 1048576.0, 5242880.0, 10485760.0, 104857600.0, 1073741824.0
    };
    double max_active = 0.0;
    double total_phys = 0.0;
    uint32_t dc = g_s.disk_count;
    if (dc > TM_MAX_DISKS) dc = TM_MAX_DISKS;
    for (uint32_t i = 0; i < dc; i++) {
        TmDisk *d = &g_s.disks[i];
        double read_bps = 0.0, write_bps = 0.0, active = 0.0, resp_ms = 0.0;
        bool pdh_found = false;
        int idx;
        if (use_pdh) {
            if ((idx = find_pdh_disk(&g_s.pdh_arr[PD_DISK_READ], d->index)) >= 0) {
                read_bps = nonneg_d(g_s.pdh_arr[PD_DISK_READ].items[idx].val);
                pdh_found = true;
            }
            if ((idx = find_pdh_disk(&g_s.pdh_arr[PD_DISK_WRITE], d->index)) >= 0) {
                write_bps = nonneg_d(g_s.pdh_arr[PD_DISK_WRITE].items[idx].val);
                pdh_found = true;
            }
            if ((idx = find_pdh_disk(&g_s.pdh_arr[PD_DISK_TIME], d->index)) >= 0) {
                active = nonneg_d(g_s.pdh_arr[PD_DISK_TIME].items[idx].val);
                if (active > 100.0) active = 100.0;
                pdh_found = true;
            }
            if ((idx = find_pdh_disk(&g_s.pdh_arr[PD_DISK_XFER], d->index)) >= 0) {
                resp_ms = nonneg_d(g_s.pdh_arr[PD_DISK_XFER].items[idx].val) * 1000.0;
                if (resp_ms > 60000.0) resp_ms = 60000.0;
                pdh_found = true;
            }
        }
        // fallback IOCTL_DISK_PERFORMANCE
        for (uint32_t t = 0; t < g_s.disk_track_count; t++) {
            DiskTrack *tr = &g_s.disk_tracks[t];
            if (tr->index != d->index) continue;
            if (pdh_found) {
                DiskTrack tmp = *tr;
                if (read_disk_perf(tr->h, &tmp)) {
                    tr->br = tmp.br; tr->bw = tmp.bw; tr->rt = tmp.rt; tr->wt = tmp.wt; tr->idle = tmp.idle; tr->transfers = tmp.transfers;
                    tr->has_prev = true;
                }
            } else {
                DiskTrack cur = *tr;
                if (read_disk_perf(tr->h, &cur)) {
                    if (tr->has_prev && valid_dt) {
                        uint64_t dr = cur.br >= tr->br ? cur.br - tr->br : 0;
                        uint64_t dw = cur.bw >= tr->bw ? cur.bw - tr->bw : 0;
                        read_bps = (double)dr / dt;
                        write_bps = (double)dw / dt;
                        double ticks = dt * 1e7;
                        uint64_t didle = cur.idle >= tr->idle ? cur.idle - tr->idle : 0;
                        double busy = 1.0 - (double)didle / (ticks > 0.0 ? ticks : 1.0);
                        active = busy * 100.0;
                        if (active < 0.0) active = 0.0;
                        if (active > 100.0) active = 100.0;
                        uint64_t dxfer = cur.transfers >= tr->transfers ? cur.transfers - tr->transfers : 0;
                        uint64_t drt = cur.rt >= tr->rt ? cur.rt - tr->rt : 0;
                        uint64_t dwt = cur.wt >= tr->wt ? cur.wt - tr->wt : 0;
                        resp_ms = dxfer > 0 ? (double)(drt + dwt) / (double)dxfer / 10000.0 : 0.0;
                    }
                    tr->br = cur.br; tr->bw = cur.bw; tr->rt = cur.rt; tr->wt = cur.wt; tr->idle = cur.idle; tr->transfers = cur.transfers;
                    tr->has_prev = true;
                }
            }
        }
        d->read_bps = read_bps;
        d->write_bps = write_bps;
        d->active_pct = active;
        d->avg_resp_ms = resp_ms;
        hist_push(g_s.h_disk_active[i], (float)active);
        hist_push(g_s.h_disk_read[i], (float)read_bps);
        hist_push(g_s.h_disk_write[i], (float)write_bps);
        double peak = 0.0;
        for (int k = 0; k < TM_HIST_LEN_; k++) {
            if (g_s.h_disk_read[i][k] > peak) peak = g_s.h_disk_read[i][k];
            if (g_s.h_disk_write[i][k] > peak) peak = g_s.h_disk_write[i][k];
        }
        double scale = ladder[6];
        for (int k = 0; k < 7; k++) { if (peak <= ladder[k]) { scale = ladder[k]; break; } }
        d->scale_bps = scale;
        if (active > max_active) max_active = active;
        total_phys += read_bps + write_bps;
    }
    b->disk_count = dc;
    for (uint32_t i = 0; i < dc; i++) b->disks[i] = g_s.disks[i];
    b->disk_total_pct = max_active;
    *total_phys_out = total_phys;
}

static void sample_nets(TmSnap *b, double dt, bool valid_dt, bool full) {
    static const double steps[] = {
        100000.0, 500000.0, 1000000.0, 5000000.0, 10000000.0, 100000000.0, 1000000000.0
    };
    if (full) {
        uint64_t now = GetTickCount64();
        if (now - g_s.net_last_wifi_ms > 15000) {
            enrich_wifi();
            g_s.net_last_wifi_ms = now;
        }
    }
    double max_net = 0.0;
    uint32_t nc = g_s.net_count;
    if (nc > TM_MAX_NETS) nc = TM_MAX_NETS;
    for (uint32_t i = 0; i < nc; i++) {
        TmNet *n = &g_s.net_defs[i];
        uint64_t inb = 0, outb = 0;
        double recv_bps = 0.0, send_bps = 0.0;
        if (if_counters(n->luid, &inb, &outb)) {
            n->in_octets = inb;
            n->out_octets = outb;
            if (g_s.net_prev_ok[i] && valid_dt) {
                if (inb >= g_s.net_prev_in[i]) recv_bps = (double)(inb - g_s.net_prev_in[i]) / dt;
                if (outb >= g_s.net_prev_out[i]) send_bps = (double)(outb - g_s.net_prev_out[i]) / dt;
            }
            g_s.net_prev_in[i] = inb;
            g_s.net_prev_out[i] = outb;
            g_s.net_prev_ok[i] = 1;
        }
        n->recv_bps = recv_bps;
        n->send_bps = send_bps;
        hist_push(g_s.h_net_recv[i], (float)recv_bps);
        hist_push(g_s.h_net_send[i], (float)send_bps);
        double peak_bits = 0.0;
        for (int k = 0; k < TM_HIST_LEN_; k++) {
            double rb = (double)g_s.h_net_recv[i][k] * 8.0;
            double sb = (double)g_s.h_net_send[i][k] * 8.0;
            if (rb > peak_bits) peak_bits = rb;
            if (sb > peak_bits) peak_bits = sb;
        }
        double bits = steps[6];
        for (int k = 0; k < 7; k++) { if (peak_bits <= steps[k]) { bits = steps[k]; break; } }
        n->scale_kbps = bits / 1000.0;
        double pct = 0.0;
        if (n->link_speed_bps > 0) pct = (recv_bps + send_bps) * 8.0 / (double)n->link_speed_bps * 100.0;
        else pct = (recv_bps + send_bps) * 8.0 / bits * 100.0;
        if (pct > 100.0) pct = 100.0;
        if (pct > max_net) max_net = pct;
    }
    b->net_count = nc;
    for (uint32_t i = 0; i < nc; i++) b->nets[i] = g_s.net_defs[i];
    b->net_total_pct = max_net;
}

static bool parse_hex_val(const char *p, uint32_t *out, int *used) {
    uint32_t v = 0;
    int n = 0;
    while (n < 8) {
        char c = p[n];
        int d;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
        else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
        else break;
        v = (v << 4) | (uint32_t)d;
        n++;
    }
    if (n == 0) return false;
    *out = v;
    *used = n;
    return true;
}

static uint64_t parse_luid_from_instance(const char *inst) {
    const char *p = strstr(inst, "luid_0x");
    if (!p) return 0;
    p += 7;
    uint32_t hi = 0, lo = 0;
    int n = 0;
    if (!parse_hex_val(p, &hi, &n)) return 0;
    p += n;
    if (strncmp(p, "_0x", 3) != 0) return 0;
    p += 3;
    if (!parse_hex_val(p, &lo, &n)) return 0;
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static uint32_t parse_phys_from_instance(const char *inst) {
    const char *p = strstr(inst, "phys_");
    if (!p) return UINT32_MAX;
    p += 5;
    uint32_t v = 0;
    int n = 0;
    while (*p >= '0' && *p <= '9' && n < 6) { v = v * 10 + (uint32_t)(*p - '0'); p++; n++; }
    return n ? v : UINT32_MAX;
}

static int parse_pid_from_instance(const char *inst) {
    const char *p = strstr(inst, "pid_");
    if (!p) return -1;
    p += 4;
    uint32_t v = 0;
    int n = 0;
    while (*p >= '0' && *p <= '9' && n < 10) { v = v * 10 + (uint32_t)(*p - '0'); p++; n++; }
    return n ? (int)v : -1;
}

// Graph slot of an engine instance, matched to the names this adapter's four graphs carry.
static int parse_gpu_engine_bucket(const char *inst, const TmGpu *g) {
    const char *p = strstr(inst, "engtype_");
    if (!p) return -1;
    p += 8;
    if (_strnicmp(p, "3D", 2) == 0 || _strnicmp(p, "HighPriority3D", 14) == 0) return 0;
    if (_strnicmp(p, "Copy", 4) == 0) return 1;
    static const char *kinds[] = { "VideoEncode", "VideoDecode", "VideoProcessing" };
    static const char *names[] = { "Video Encode", "Video Decode", "Video Processing" };
    for (int k = 0; k < 3; k++) {
        if (_strnicmp(p, kinds[k], strlen(kinds[k])) != 0) continue;
        for (int slot = 2; slot < 4; slot++)
            if (strcmp(g->eng_name[slot], names[k]) == 0) return slot;
    }
    return -1;
}

static int map_pdh_gpu(const char *inst) {
    uint64_t l = parse_luid_from_instance(inst);
    if (l) {
        for (uint32_t gi = 0; gi < g_s.gpu_count; gi++) {
            if (g_s.gpu_defs[gi].luid == l) return (int)gi;
        }
    }
    uint32_t phys = parse_phys_from_instance(inst);
    if (phys < g_s.gpu_count && g_s.gpu_defs[phys].luid == 0) return (int)phys;
    return -1;
}

static void sample_gpus(TmSnap *b) {
    uint32_t ng = g_s.gpu_count;
    if (ng > TM_MAX_GPUS) ng = TM_MAX_GPUS;
    double eng_sum[TM_MAX_GPUS][4];
    double ded[TM_MAX_GPUS], shr[TM_MAX_GPUS];
    memset(eng_sum, 0, sizeof(eng_sum));
    memset(ded, 0, sizeof(ded));
    memset(shr, 0, sizeof(shr));

    int acc_pid[512];
    double acc_total[512];
    int acc_gi[512], acc_eng[512];
    double acc_best[512];
    int acc_n = 0;

    PdhArr *util = &g_s.pdh_arr[PD_GPU_UTIL];
    for (uint32_t i = 0; i < util->count; i++) {
        double val = util->items[i].val;
        if (!isfinite(val) || val <= 0.0) continue;
        const char *inst = util->items[i].name;
        int gi = map_pdh_gpu(inst);
        if (gi < 0) continue;
        int eng = parse_gpu_engine_bucket(inst, &g_s.gpu_defs[gi]);
        if (eng < 0) continue;
        eng_sum[gi][eng] += val;
        int pid = parse_pid_from_instance(inst);
        if (pid > 0) {
            int found = -1;
            for (int k = 0; k < acc_n; k++) if (acc_pid[k] == pid) { found = k; break; }
            if (found < 0 && acc_n < 512) {
                found = acc_n++;
                acc_pid[found] = pid;
                acc_total[found] = 0.0;
                acc_gi[found] = gi; acc_eng[found] = eng; acc_best[found] = 0.0;
            }
            if (found >= 0) {
                acc_total[found] += val;
                if (val > acc_best[found]) { acc_best[found] = val; acc_gi[found] = gi; acc_eng[found] = eng; }
            }
        }
    }
    for (uint32_t i = 0; i < g_s.pdh_arr[PD_GPU_DED].count; i++) {
        double val = g_s.pdh_arr[PD_GPU_DED].items[i].val;
        if (!isfinite(val) || val <= 0.0) continue;
        int gi = map_pdh_gpu(g_s.pdh_arr[PD_GPU_DED].items[i].name);
        if (gi >= 0) ded[gi] += val;
    }
    for (uint32_t i = 0; i < g_s.pdh_arr[PD_GPU_SHR].count; i++) {
        double val = g_s.pdh_arr[PD_GPU_SHR].items[i].val;
        if (!isfinite(val) || val <= 0.0) continue;
        int gi = map_pdh_gpu(g_s.pdh_arr[PD_GPU_SHR].items[i].name);
        if (gi >= 0) shr[gi] += val;
    }

    for (uint32_t gi = 0; gi < ng; gi++) {
        TmGpu *g = &g_s.gpu_defs[gi];
        double max_eng = 0.0;
        for (int e = 0; e < 4; e++) {
            double pct = eng_sum[gi][e];
            if (pct < 0.0) pct = 0.0;
            if (pct > 100.0) pct = 100.0;
            g->eng_pct[e] = pct;
            if (pct > max_eng) max_eng = pct;
        }
        g->util_pct = max_eng;
        g->ded_used = ded[gi] > 0.0 ? (uint64_t)ded[gi] : 0;
        g->shared_used = shr[gi] > 0.0 ? (uint64_t)shr[gi] : 0;
    }
    gpu_temps(g_s.gpu_defs, ng);
    double max_gpu = 0.0;
    for (uint32_t gi = 0; gi < ng; gi++) {
        TmGpu *g = &g_s.gpu_defs[gi];
        if (g->ded_total > 0 && g->ded_used > g->ded_total) g->ded_used = g->ded_total;
        if (g->util_pct < 0.0) g->util_pct = 0.0;
        if (g->util_pct > 100.0) g->util_pct = 100.0;
        if (g->util_pct > max_gpu) max_gpu = g->util_pct;
        hist_push(g_s.h_gpu_util[gi], (float)g->util_pct);
        for (int e = 0; e < 4; e++) hist_push(g_s.h_gpu_eng[gi][e], (float)g->eng_pct[e]);
        hist_push(g_s.h_gpu_ded[gi], (float)g->ded_used);
        hist_push(g_s.h_gpu_shr[gi], (float)g->shared_used);
    }

    g_s.proc_gpu_count = 0;
    for (int k = 0; k < acc_n && g_s.proc_gpu_count < 512; k++) {
        double pct = acc_total[k];
        if (pct < 0.05) continue;
        if (pct > 100.0) pct = 100.0;
        int gi = acc_gi[k];
        uint32_t label_idx = gi >= 0 && gi < (int)ng ? g_s.gpu_defs[gi].index : (uint32_t)gi;
        TmProcGpu *pg = &g_s.proc_gpu[g_s.proc_gpu_count++];
        pg->pid = (uint32_t)acc_pid[k];
        pg->pct = pct;
        int eng = acc_eng[k];
        if (eng < 0 || eng > 3) eng = 0;
        snprintf(pg->label, sizeof(pg->label), "GPU %u - %s", label_idx, g_s.gpu_defs[gi].eng_name[eng]);
    }

    b->gpu_count = ng;
    for (uint32_t gi = 0; gi < ng; gi++) b->gpus[gi] = g_s.gpu_defs[gi];
    b->gpu_total_pct = max_gpu;
}

// ============================================================================
// Process sampling
// ============================================================================

static void sample_processes(TmSnap *b, double dt, bool valid_dt, double total_phys_bps, uint32_t ep, bool fast_baseline) {
    g_wincap_count = 0;
    EnumWindows(enum_windows_cb, 0);

    if (!query_processes()) {
        b->proc_count = 0;
        return;
    }
    const uint8_t *base = g_s.proc_buf;
    ULONG ret_len = 0;
    // Re-query ret length not needed; treat buffer as bounded by 64MB, we rely on entries sanity.
    size_t len = g_s.proc_buf_cap;
    (void)ret_len;
    size_t off = 0;
    uint32_t nprocs = 0;
    double cpus = (double)(g_s.logical ? g_s.logical : 1);
    bool eff_all = atomic_exchange(&g_eff_dirty, false);
    PrevProc *pe_of[TM_MAX_PROCS];

    while (off + sizeof(TmSysProcInfo) <= len && nprocs < TM_MAX_PROCS) {
        TmSysProcInfo spi;
        memcpy(&spi, base + off, sizeof(spi));
        uint32_t pid = (uint32_t)spi.UniqueProcessId;
        uint64_t create_time = (uint64_t)spi.CreateTime;
        uint32_t nthreads = spi.NumberOfThreads;

        bool all_suspended = nthreads > 0;
        if (nthreads > 0) {
            size_t thr_off = off + sizeof(TmSysProcInfo);
            size_t thr_bytes = (size_t)nthreads * sizeof(TmSysThreadInfo);
            if (thr_off + thr_bytes <= len) {
                for (uint32_t t = 0; t < nthreads; t++) {
                    TmSysThreadInfo ti;
                    memcpy(&ti, base + thr_off + (size_t)t * sizeof(TmSysThreadInfo), sizeof(ti));
                    if (ti.WaitReason != 5) { all_suspended = false; break; }
                }
            } else {
                all_suspended = false;
            }
        }

        // Name from ImageName
        char name[64];
        name[0] = 0;
        if (spi.ImageName.Buffer && spi.ImageName.Length >= 2) {
            size_t chars = (size_t)spi.ImageName.Length / 2;
            if (chars > 47) chars = 47;
            utf16_to_utf8((const wchar_t *)spi.ImageName.Buffer, chars, name, sizeof(name));
            trim_ws(name);
        }
        if (pid == 0) scopy(name, sizeof(name), "System Idle Process");
        else if (pid == 4 && !name[0]) scopy(name, sizeof(name), "System");
        else if (_stricmp(name, "MemCompression") == 0) scopy(name, sizeof(name), "Memory Compression");
        else if (!name[0]) scopy(name, sizeof(name), "System");

        bool is_new = false;
        PrevProc *pe = prev_get(pid, create_time, ep, &is_new);

        int64_t cpu_100ns = spi.KernelTime + spi.UserTime;
        uint64_t io_r = spi.ReadTransferCount > 0 ? (uint64_t)spi.ReadTransferCount : 0;
        uint64_t io_w = spi.WriteTransferCount > 0 ? (uint64_t)spi.WriteTransferCount : 0;
        uint64_t io_rw = io_r + io_w;

        uint64_t net_total = tm_netflow_bytes(pid);
        double cpu_pct = 0.0, raw_disk_bps = 0.0, net_bps = 0.0;
        if (!is_new && pe->last_epoch == ep - 1 && valid_dt && dt > 0.0) {
            if (cpu_100ns > pe->cpu_100ns) {
                double dsec = (double)(cpu_100ns - pe->cpu_100ns) * 1e-7;
                cpu_pct = dsec / (dt * cpus) * 100.0;
                if (cpu_pct > 100.0) cpu_pct = 100.0;
            }
            if (io_rw > pe->io_rw_bytes) raw_disk_bps = (double)(io_rw - pe->io_rw_bytes) / dt;
            if (net_total > pe->net_bytes) net_bps = (double)(net_total - pe->net_bytes) / dt;
        }
        pe->cpu_100ns = cpu_100ns;
        pe->io_rw_bytes = io_rw;
        pe->net_bytes = net_total;
        pe->last_epoch = ep;

        // resolve path/user/arch once per process lifetime (skipped in the fast sync baseline) and
        // reuse the same handle for the cached efficiency-mode check.
        bool need_res = !fast_baseline && (pe->path_state == 0 || pe->user_state == 0);
        bool need_eff = !fast_baseline && pid > 4 &&
                        (eff_all || is_new || !pe->eff_checked || (ep % 6u == 0u) || spi.BasePriority <= 4);
        HANDLE h_proc = NULL;
        if (!fast_baseline && pid > 4 && (need_res || need_eff)) {
            h_proc = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
        }
        if (need_res) {
            if (pe->path_state == 0) {
                if (h_proc) {
                    wchar_t wbuf[512];
                    DWORD wsz = 511;
                    if (QueryFullProcessImageNameW(h_proc, 0, wbuf, &wsz) && wsz > 0) {
                        wbuf[wsz] = 0;
                        utf16_to_utf8(wbuf, wsz, pe->path, sizeof(pe->path));
                    }
                    query_process_arch(h_proc, pe->arch, sizeof(pe->arch));
                }
                if (!pe->arch[0] && _stricmp(name, "csrss.exe") != 0 && _stricmp(name, "DefenderAIPlatformHost.exe") != 0 && _stricmp(name, "DefenderSessionHelper.exe") != 0) scopy(pe->arch, sizeof(pe->arch), "x64");
                pe->path_state = 1;
            }
            if (pe->user_state == 0) {
                if (h_proc && resolve_process_user(h_proc, pe->user, sizeof(pe->user))) pe->user_state = 1;
                else if (_stricmp(name, "dwm.exe") == 0) {
                    snprintf(pe->user, sizeof(pe->user), "DWM-%u", (unsigned)spi.SessionId);
                    pe->user_state = 2;
                } else if (_stricmp(name, "fontdrvhost.exe") == 0) {
                    snprintf(pe->user, sizeof(pe->user), "UMFD-%u", (unsigned)spi.SessionId);
                    pe->user_state = 2;
                } else if (_stricmp(name, "csrss.exe") == 0) {
                    scopy(pe->user, sizeof(pe->user), "SYSTEM");
                    pe->user_state = 2;
                } else if (_stricmp(name, "dasHost.exe") == 0 || _stricmp(name, "DefenderAIPlatformHost.exe") == 0 || _stricmp(name, "audiodg.exe") == 0 || _stricmp(name, "WUDFHost.exe") == 0) {
                    scopy(pe->user, sizeof(pe->user), "LOCAL SERVICE");
                    pe->user_state = 2;
                } else if (pid == 4 || (pid > 4 && spi.SessionId == 0)) {
                    scopy(pe->user, sizeof(pe->user), "SYSTEM");
                    pe->user_state = 2;
                } else {
                    pe->user_state = 2;
                }
            }
        }
        if (need_eff) {
            pe->eff_checked = 1;
            pe->eff_state = (h_proc && is_efficiency_process(h_proc)) ? 1 : 0;
        }
        bool is_eff = pe->eff_checked && pe->eff_state;
        if (h_proc) CloseHandle(h_proc);

        uint32_t pidx = nprocs++;
        pe_of[pidx] = pe;
        TmProc *p = &b->procs[pidx];
        memset(p, 0, sizeof(*p));
        p->pid = pid;
        p->ppid = (uint32_t)spi.InheritedFromUniqueProcessId;
        p->session_id = spi.SessionId;
        p->create_time = create_time;
        p->cpu_time_100ns = cpu_100ns;
        p->threads = nthreads;
        p->handles = spi.HandleCount;
        p->base_priority = spi.BasePriority;
        p->priority_class = (uint32_t)priority_index_from_base(spi.BasePriority);
        p->status = all_suspended ? 1 : 0;
        p->status_flags = (all_suspended ? 2u : 0u) | (is_eff ? 1u : 0u);
        p->cpu_pct = cpu_pct;
        p->mem_private = spi.WorkingSetPrivateSize > 0 ? (uint64_t)spi.WorkingSetPrivateSize : 0;
        p->mem_ws = spi.WorkingSetSize;
        p->mem_peak_ws = spi.PeakWorkingSetSize;
        p->mem_commit = spi.PrivatePageCount;
        p->paged_pool = spi.QuotaPagedPoolUsage;
        p->nonpaged_pool = spi.QuotaNonPagedPoolUsage;
        p->page_faults = spi.PageFaultCount;
        p->io_reads = spi.ReadOperationCount > 0 ? (uint64_t)spi.ReadOperationCount : 0;
        p->io_writes = spi.WriteOperationCount > 0 ? (uint64_t)spi.WriteOperationCount : 0;
        p->io_other = spi.OtherOperationCount > 0 ? (uint64_t)spi.OtherOperationCount : 0;
        p->io_read_bytes = io_r;
        p->io_write_bytes = io_w;
        p->io_other_bytes = spi.OtherTransferCount > 0 ? (uint64_t)spi.OtherTransferCount : 0;
        p->disk_bps = raw_disk_bps;
        p->net_bps = net_bps;
        p->icon_slot = TM_ICON_DEFAULT_EXE;
        scopy(p->name, sizeof(p->name), name);
        scopy(p->exe_path, sizeof(p->exe_path), pe->path);
        scopy(p->user, sizeof(p->user), pe->user);
        scopy(p->arch, sizeof(p->arch), pe->arch);
        p->is_uwp = ci_contains(pe->path, "\\WindowsApps\\") ? 1 : 0;

        WinCap *wc = find_win_cap(pid);
        if (wc) {
            p->is_app = 1;
            scopy(p->win_title, sizeof(p->win_title), wc->title);
            if (wc->hung) p->status = 2;
        }

        size_t next = spi.NextEntryOffset;
        if (next == 0) break;
        if (next < 8) break;
        if (off + next <= off || off + next > len) break;
        off += next;
    }

    // App promotion: any process with the same exe (and session) as a windowed process becomes an app
    typedef struct { uint32_t session; char key[160]; } AppExe;
    AppExe appexes[256];
    int n_appexes = 0;
    for (uint32_t i = 0; i < nprocs; i++) {
        TmProc *p = &b->procs[i];
        if (!p->is_app) continue;
        char ln[96];
        lower_copy(ln, sizeof(ln), p->name);
        if (strcmp(ln, "svchost.exe") == 0 || strcmp(ln, "conhost.exe") == 0 ||
            strcmp(ln, "dllhost.exe") == 0 || strcmp(ln, "runtimebroker.exe") == 0 ||
            strcmp(ln, "explorer.exe") == 0) continue;
        char key[160];
        if (p->exe_path[0]) lower_copy(key, sizeof(key), p->exe_path);
        else lower_copy(key, sizeof(key), p->name);
        bool dup = false;
        for (int k = 0; k < n_appexes; k++) {
            if (appexes[k].session == p->session_id && strcmp(appexes[k].key, key) == 0) { dup = true; break; }
        }
        if (!dup && n_appexes < 256) {
            appexes[n_appexes].session = p->session_id;
            scopy(appexes[n_appexes].key, sizeof(appexes[n_appexes].key), key);
            n_appexes++;
        }
    }

    for (uint32_t i = 0; i < nprocs; i++) {
        TmProc *p = &b->procs[i];
        if (!p->is_app) {
            char key[160];
            if (p->exe_path[0]) lower_copy(key, sizeof(key), p->exe_path);
            else lower_copy(key, sizeof(key), p->name);
            for (int k = 0; k < n_appexes; k++) {
                if (appexes[k].session == p->session_id && strcmp(appexes[k].key, key) == 0) { p->is_app = 1; break; }
            }
        }
        char ln[96];
        lower_copy(ln, sizeof(ln), p->name);
        if (p->is_app) p->section_id = 0;
        else if (is_core_windows_name_lower(ln)) p->section_id = 2;
        else p->section_id = 1;

        PrevProc *pe = pe_of[i];
        char mdesc[96] = "", mpub[64] = "", mpath[260] = "", march[12] = "";
        uint32_t slot = 0;
        if (p->pid > 0) {
            // Command line is fetched on demand in TM_S_DETAIL_ROW / TM_S_PROC_ROW; skip it here.
            slot = tm_meta_get_info(p->pid, mdesc, sizeof(mdesc), mpub, sizeof(mpub), mpath, sizeof(mpath), NULL, 0, march, sizeof(march));
        }
        if (mpath[0]) scopy(p->exe_path, sizeof(p->exe_path), mpath);
        else if (pe->path[0] && !p->exe_path[0]) scopy(p->exe_path, sizeof(p->exe_path), pe->path);
        if (march[0]) scopy(p->arch, sizeof(p->arch), march);
        if (mdesc[0] && !mdesc[1]) mdesc[0] = 0;
        if (mdesc[0]) scopy(p->desc, sizeof(p->desc), mdesc);
        if (mpub[0]) scopy(p->pub, sizeof(p->pub), mpub);
        p->pkg[0] = 0;
        p->pkg_desc[0] = 0;
        if (p->pid > 4) {
            tm_meta_get_pkg(p->pid, p->pkg, sizeof(p->pkg));
            tm_meta_get_pkg_desc(p->pid, p->pkg_desc, sizeof(p->pkg_desc));
            if (p->pkg[0]) p->is_uwp = 1;
        }

        p->icon_slot = (slot != 0 && slot < TM_ICON_SLOTS) ? slot : TM_ICON_DEFAULT_EXE;
        p->exe_icon_slot = (p->pid > 4) ? tm_meta_get_exe_icon(p->pid) : TM_ICON_DEFAULT_EXE;
        if (!fast_baseline && p->exe_icon_slot == TM_ICON_DEFAULT_EXE && _stricmp(p->name, "conhost.exe") == 0) {
            static _Atomic(uint32_t) s_conhost_slot = 0;
            uint32_t cs = atomic_load_explicit(&s_conhost_slot, memory_order_relaxed);
            if (!cs) { cs = tm_meta_icon_for_path(L"C:\\Windows\\System32\\conhost.exe"); if (cs > TM_ICON_DEFAULT_EXE) atomic_store_explicit(&s_conhost_slot, cs, memory_order_relaxed); }
            if (cs > TM_ICON_DEFAULT_EXE) { p->exe_icon_slot = cs; p->icon_slot = cs; }
        }
        if (p->pid == GetCurrentProcessId()) {
            scopy(p->desc, sizeof(p->desc), "Task Manager");
            p->icon_slot = TM_ICON_APP_LOGO;
            p->exe_icon_slot = TM_ICON_APP_LOGO;
        }
        if (p->pid > 4 && !mdesc[0] && !pe->meta_requested) {
            wchar_t wname[128];
            utf8_to_utf16(p->name, wname, 128);
            if (tm_meta_try_request(p->pid, wname)) pe->meta_requested = 1;
        }

        {
            char _st[96] = "";
            exe_stem(p->name, _st, sizeof(_st));
            if (!p->desc[0] || _stricmp(p->desc, p->name) == 0 || (_st[0] && _stricmp(p->desc, _st) == 0)) {
                const char *bd = builtin_desc_for_name(p->name);
                if (bd) scopy(p->desc, sizeof(p->desc), bd);
            }
        }
        compute_proc_display(p);
        if (_stricmp(p->name, "dasHost.exe") == 0) scopy(p->display, sizeof(p->display), "Device Association Framework Provider Host");
        else if (_stricmp(p->name, "crashpad_handler.exe") == 0 && _stricmp(p->display, p->name) == 0) scopy(p->display, sizeof(p->display), "Crashpad Handler");
        if (_stricmp(p->name, "svchost.exe") == 0 && p->pid > 4 && g_s.svc_count > 0) {
            const char *sdesc = NULL, *sgrp = NULL;
            uint32_t scnt = 0;
            for (uint32_t si = 0; si < g_s.svc_count; si++) {
                if (g_s.svc_all[si].pid == p->pid && g_s.svc_all[si].status == 1) {
                    if (!sdesc) { sdesc = g_s.svc_all[si].desc; sgrp = g_s.svc_all[si].group; }
                    scnt++;
                }
            }
            if (scnt > 0) {
                const char *lbl = (scnt == 1 && sdesc && sdesc[0]) ? sdesc : (sgrp && sgrp[0] ? sgrp : sdesc);
                if (lbl && lbl[0]) snprintf(p->display, sizeof(p->display), "Service Host: %s", lbl);
                p->icon_slot = TM_ICON_SERVICE;
            }
        } else if (p->pid > 4 && !p->is_app && g_s.svc_count > 0 && (!p->desc[0] || _stricmp(p->desc, p->name) == 0)) {
            for (uint32_t si = 0; si < g_s.svc_count; si++) {
                if (g_s.svc_all[si].pid == p->pid && g_s.svc_all[si].status == 1 && g_s.svc_all[si].desc[0]) {
                    scopy(p->display, sizeof(p->display), g_s.svc_all[si].desc);
                    uint32_t us = tm_meta_uwp_icon_for_name(g_s.svc_all[si].desc);
                    if (us > TM_ICON_DEFAULT_EXE) p->icon_slot = us;
                    break;
                }
            }
        }

        // GPU attribution
        for (uint32_t g = 0; g < g_s.proc_gpu_count; g++) {
            if (g_s.proc_gpu[g].pid == p->pid) {
                p->gpu_pct = g_s.proc_gpu[g].pct;
                scopy(p->gpu_engine, sizeof(p->gpu_engine), g_s.proc_gpu[g].label);
                break;
            }
        }

        if (p->is_uwp && p->desc[0] == 0 && p->is_app) compute_proc_display(p);
    }

    // Disk clamping: process IO counters include cached/pipe IPC traffic; cap to physical disk throughput.
    double raw_sum = 0.0;
    for (uint32_t i = 0; i < nprocs; i++) raw_sum += b->procs[i].disk_bps;
    if (raw_sum > 0.0) {
        double factor = 1.0;
        if (total_phys_bps < 65536.0) factor = total_phys_bps > 0.0 ? total_phys_bps / raw_sum : 0.0;
        else if (raw_sum > total_phys_bps) factor = total_phys_bps / raw_sum;
        if (factor < 1.0) {
            for (uint32_t i = 0; i < nprocs; i++) b->procs[i].disk_bps *= factor;
        }
    }

    b->proc_count = nprocs;
    uint32_t threads = 0;
    uint64_t handles = 0;
    uint64_t compressed = 0;
    for (uint32_t i = 0; i < nprocs; i++) {
        threads += b->procs[i].threads;
        handles += b->procs[i].handles;
        if (_stricmp(b->procs[i].name, "Memory Compression") == 0) compressed = b->procs[i].mem_private;
    }
    b->total_threads = threads;
    b->total_handles = handles;
    b->mem_compressed = compressed;
}

static void history_update(TmSnap *b, uint32_t ep) {
    if (!g_s.current_user[0]) {
        if (!GetEnvironmentVariableA("USERNAME", g_s.current_user, sizeof(g_s.current_user)))
            g_s.current_user[0] = 0;
    }
    const char *acct = g_s.current_user;
    for (uint32_t i = 0; i < b->proc_count; i++) {
        const TmProc *p = &b->procs[i];
        if (p->pid == 0) continue;
        HistPrev *hp = hist_prev_lookup(p->pid, ep);
        if (!hp) continue;
        if (hp->create_time == p->create_time && hp->cpu_100ns > 0 && p->cpu_time_100ns >= hp->cpu_100ns) {
            double dsec = (double)(p->cpu_time_100ns - hp->cpu_100ns) * 1e-7;
            if (dsec > 0.0 && dsec < 3600.0 * 24.0) {
                char nm[128];
                if (history_name_for_proc(p, nm, sizeof(nm)) && nm[0]) {
                    TmHist *h = hist_find_or_add(nm, p->is_uwp != 0);
                    if (h) {
                        h->cpu_secs += dsec;
                        if (acct[0] && !h->account[0]) scopy(h->account, sizeof(h->account), acct);
                        if (p->icon_slot && h->icon_slot == TM_ICON_DEFAULT_EXE) h->icon_slot = p->icon_slot;
                    }
                }
            }
        }
        hp->create_time = p->create_time;
        hp->cpu_100ns = p->cpu_time_100ns;
    }
}

// ============================================================================
// Main sample tick
// ============================================================================

static void sample_tick_ex(bool fast_start, bool force) {
    uint32_t ep = ++g_s.epoch;
    LARGE_INTEGER qpc;
    QueryPerformanceCounter(&qpc);
    double dt = 0.0;
    if (g_s.have_qpc && g_s.qpc_freq.QuadPart > 0)
        dt = (double)(qpc.QuadPart - g_s.last_qpc) / (double)g_s.qpc_freq.QuadPart;
    if (!isfinite(dt) || dt < 0.0) dt = 0.0;
    bool valid_dt = g_s.have_qpc && dt > 0.05;

    TmSnap *b = g_back;
    if (!b) return;

    int32_t active_tab;
    AcquireSRWLockShared(&g_lock);
    active_tab = g_opt.active_tab;
    ReleaseSRWLockShared(&g_lock);
    bool perf_tab = (active_tab == 1);

    // GPU engine counters feed Processes, Performance and Users. The fast sample runs on the UI thread before the
    // first frame, and opening those counters takes a few hundred milliseconds, so it leaves them to the sampler.
    bool gpu_tab = !fast_start && (perf_tab || active_tab == 0 || active_tab == 4);
    if (gpu_tab) {
        pdh_init();
        pdh_collect();
    }

    sample_cpu(b, perf_tab);
    sample_memory(b);
    double total_phys = 0.0;
    sample_disks(b, dt, valid_dt, &total_phys, perf_tab);
    sample_nets(b, dt, valid_dt, perf_tab);
    if (gpu_tab) {
        sample_gpus(b);
        if (perf_tab) g_s.perf_sampled = true;
    } else {
        g_s.proc_gpu_count = 0;
        uint32_t ng = g_s.gpu_count < TM_MAX_GPUS ? g_s.gpu_count : TM_MAX_GPUS;
        b->gpu_count = ng;
        for (uint32_t gi = 0; gi < ng; gi++) b->gpus[gi] = g_s.gpu_defs[gi];
        b->gpu_total_pct = 0.0;
    }
    sample_processes(b, dt, valid_dt, total_phys, ep, fast_start);

    bool need_refresh = atomic_exchange(&g_refresh_secondary, false) || force;
    uint64_t now_ms = GetTickCount64();
    // Secondary tables are loaded lazily the first time their tab becomes visible.
    if (active_tab == 6 && (!g_s.svc_loaded || need_refresh || now_ms - g_s.svc_last_ms >= 3000)) {
        refresh_services();
        g_s.svc_loaded = true;
        tm_meta_uwp_enum_bg();
    }
    if (active_tab == 3 && (!g_s.startup_loaded || need_refresh)) {
        refresh_startup();
        g_s.startup_loaded = true;
    }
    if (active_tab == 4 && (!g_s.users_loaded || need_refresh || now_ms - g_s.users_last_ms >= 10000)) {
        refresh_users();
        g_s.users_loaded = true;
        g_s.users_last_ms = now_ms;
    }
    if (active_tab == 2) {
        tm_meta_uwp_prefetch_start();
        seed_uwp_history();
        g_s.hist_seeded = true;
    }
    if (atomic_exchange(&g_delete_history_flag, false)) history_reset();

    history_update(b, ep);

    AcquireSRWLockShared(&g_aux_lock);
    b->svc_total = g_s.svc_count;
    b->startup_total = g_s.startup_count;
    b->has_bios_ms = g_s.has_bios ? 1 : 0;
    b->last_bios_ms = g_s.bios_ms;
    ReleaseSRWLockShared(&g_aux_lock);
    b->user_total = g_s.user_count;
    memcpy(b->users, g_s.users, (size_t)g_s.user_count * sizeof(TmUser));
    b->hist_total = g_s.hist_count;
    memcpy(b->history, g_s.hist, (size_t)g_s.hist_count * sizeof(TmHist));
    {
        SYSTEMTIME st_now, st_then;
        FILETIME ft;
        GetLocalTime(&st_now);
        SystemTimeToFileTime(&st_now, &ft);
        ULARGE_INTEGER ui;
        ui.LowPart = ft.dwLowDateTime; ui.HighPart = ft.dwHighDateTime;
        const uint64_t thirty_days = 30ull * 86400ull * 10000000ull;
        if (ui.QuadPart > thirty_days) ui.QuadPart -= thirty_days;
        ft.dwLowDateTime = ui.LowPart; ft.dwHighDateTime = ui.HighPart;
        FileTimeToSystemTime(&ft, &st_then);
        wchar_t wdate[64] = L"";
        if (GetDateFormatEx(LOCALE_NAME_USER_DEFAULT, DATE_SHORTDATE, &st_then, NULL, wdate, 64, NULL) > 0 && wdate[0]) {
            char d8[64];
            utf16_to_utf8(wdate, wcslen(wdate), d8, sizeof(d8));
            snprintf(b->history_since, sizeof(b->history_since), g_opt.show_all_hist ? "Resource usage since %s for current user and system accounts." : "Resource usage since %s for current user account.", d8);
        } else {
            snprintf(b->history_since, sizeof(b->history_since), "Resource usage since %02u/%02u/%04u for current user and system accounts.", st_then.wDay, st_then.wMonth, st_then.wYear);
        }
    }

    // hardware strings
    scopy(b->os_version, sizeof(b->os_version), g_s.os_version);
    b->os_build = g_s.os_build;
    b->hags_state = g_s.hags_state;

    // histories
    memcpy(b->h_cpu, g_s.h_cpu, sizeof(b->h_cpu));
    memcpy(b->h_cpu_kernel, g_s.h_cpu_kernel, sizeof(b->h_cpu_kernel));
    memcpy(b->h_core, g_s.h_core, sizeof(b->h_core));
    memcpy(b->h_mem, g_s.h_mem, sizeof(b->h_mem));
    for (uint32_t i = 0; i < b->disk_count && i < TM_MAX_DISKS; i++) {
        memcpy(b->disks[i].h_active, g_s.h_disk_active[i], sizeof(b->disks[i].h_active));
        memcpy(b->disks[i].h_read_raw, g_s.h_disk_read[i], sizeof(b->disks[i].h_read_raw));
        memcpy(b->disks[i].h_write_raw, g_s.h_disk_write[i], sizeof(b->disks[i].h_write_raw));
    }
    for (uint32_t i = 0; i < b->net_count && i < TM_MAX_NETS; i++) {
        memcpy(b->nets[i].h_recv_raw, g_s.h_net_recv[i], sizeof(b->nets[i].h_recv_raw));
        memcpy(b->nets[i].h_send_raw, g_s.h_net_send[i], sizeof(b->nets[i].h_send_raw));
    }
    for (uint32_t i = 0; i < b->gpu_count && i < TM_MAX_GPUS; i++) {
        memcpy(b->gpus[i].h_util, g_s.h_gpu_util[i], sizeof(b->gpus[i].h_util));
        for (int e = 0; e < 4; e++) memcpy(b->gpus[i].h_eng[e], g_s.h_gpu_eng[i][e], sizeof(b->gpus[i].h_eng[e]));
        memcpy(b->gpus[i].h_ded_raw, g_s.h_gpu_ded[i], sizeof(b->gpus[i].h_ded_raw));
        memcpy(b->gpus[i].h_shr_raw, g_s.h_gpu_shr[i], sizeof(b->gpus[i].h_shr_raw));
    }

    b->grid_offset = ++g_s.grid_offset;
    b->seq = ++g_s.seq;
    b->uptime_sec = GetTickCount64() / 1000;

    TmOpt o;
    AcquireSRWLockShared(&g_lock);
    o = g_opt;
    uint64_t opt_ver = (uint64_t)atomic_load(&g_opt_ver);
    ReleaseSRWLockShared(&g_lock);

    rebuild_view(b, &o);

    g_s.last_qpc = qpc.QuadPart;
    g_s.have_qpc = true;
    g_s.last_cpu_total = b->cpu_total;

    double tray_cpu = b->cpu_total;
    AcquireSRWLockExclusive(&g_lock);
    if ((uint64_t)atomic_load(&g_opt_ver) != opt_ver) {
        // A setter changed view options while we sampled; rebuild with the latest options.
        o = g_opt;
        rebuild_view(b, &o);
    }
    publish_sampler_ready_locked(b);
    ReleaseSRWLockExclusive(&g_lock);

    tm_win_update_tray(tray_cpu);
    tm_win_wake();
}

// While the update speed is Paused (0), a tab switch still loads that tab's lazy table and
// refreshes only the secondary view rows, preserving the published Processes/Perf numbers.
static void secondary_tick_paused(bool force_publish) {
    int32_t active_tab;
    AcquireSRWLockShared(&g_lock);
    active_tab = g_opt.active_tab;
    ReleaseSRWLockShared(&g_lock);
    if (active_tab == 1 && !g_s.perf_sampled) {
        // Performance data was never collected (started on another tab): take one real
        // sample so PDH/GPU values are populated even while Paused.
        sample_tick_ex(false, false);
        return;
    }
    uint64_t now_ms = GetTickCount64();
    bool loaded = false;
    if (active_tab == 6 && !g_s.svc_loaded) {
        refresh_services();
        g_s.svc_loaded = true;
        loaded = true;
    }
    if (active_tab == 3 && !g_s.startup_loaded) {
        refresh_startup();
        g_s.startup_loaded = true;
        loaded = true;
    }
    if (active_tab == 4 && !g_s.users_loaded) {
        refresh_users();
        g_s.users_loaded = true;
        g_s.users_last_ms = now_ms;
        loaded = true;
    }
    if (active_tab == 2 && !g_s.hist_seeded) {
        tm_meta_uwp_prefetch_start();
        seed_uwp_history();
        g_s.hist_seeded = true;
        loaded = true;
    }
    if (!loaded && !force_publish) return;
    TmSnap *b = g_back;
    if (!b) return;
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *pub = atomic_load(&g_ui_ptr);
    if (!pub) { ReleaseSRWLockShared(&g_snap_lock); return; }
    memcpy(b, pub, sizeof(TmSnap));
    ReleaseSRWLockShared(&g_snap_lock);
    AcquireSRWLockShared(&g_aux_lock);
    b->svc_total = g_s.svc_count;
    b->startup_total = g_s.startup_count;
    b->has_bios_ms = g_s.has_bios ? 1 : 0;
    b->last_bios_ms = g_s.bios_ms;
    ReleaseSRWLockShared(&g_aux_lock);
    b->user_total = g_s.user_count;
    memcpy(b->users, g_s.users, (size_t)g_s.user_count * sizeof(TmUser));
    b->hist_total = g_s.hist_count;
    memcpy(b->history, g_s.hist, (size_t)g_s.hist_count * sizeof(TmHist));
    AcquireSRWLockExclusive(&g_lock);
    TmOpt o = g_opt;
    rebuild_view(b, &o);
    publish_sampler_ready_locked(b);
    ReleaseSRWLockExclusive(&g_lock);
    tm_win_wake();
}

static void sample_tick(void) {
    sample_tick_ex(false, false);
}

// Lists only their own tabs show, read once the first readings are on screen so those tabs open filled.
static void preload_secondary(void) {
    // Paused publishes no further readings; each tab then loads its own list when opened.
    AcquireSRWLockShared(&g_lock);
    bool paused = g_opt.update_speed_ms <= 0;
    ReleaseSRWLockShared(&g_lock);
    if (paused) return;
    if (!g_s.svc_loaded) {
        refresh_services();
        g_s.svc_loaded = true;
        tm_meta_uwp_enum_bg();
    }
    if (!g_s.users_loaded) {
        refresh_users();
        g_s.users_loaded = true;
        g_s.users_last_ms = GetTickCount64();
    }
}

// ============================================================================
// Sampler thread + lifecycle API
// ============================================================================

static DWORD WINAPI sampler_thread_proc(LPVOID arg) {
    (void)arg;
    // Heavy static probes are deferred here so tm_sys_start() stays under a few milliseconds.
    probe_smbios();
    probe_disks();
    probe_nets();
    probe_gpus();
    (void)tm_netflow_start();
    if (!atomic_load(&g_freeze_flag)) sample_tick();
    ULONGLONG last_sample = GetTickCount64();
    preload_secondary();
    bool first = true;
    for (;;) {
        if (atomic_load(&g_stop_flag)) break;
        if (atomic_load(&g_freeze_flag)) {
            // Ctrl-hold freeze gate: suppress all sampling and forced ticks.
            atomic_store(&g_force_flag, false);
            WaitForSingleObject(g_wake_event, INFINITE);
            continue;
        }
        if (atomic_exchange(&g_unfreeze_refresh, false)) {
            int speed_ms;
            AcquireSRWLockShared(&g_lock);
            speed_ms = g_opt.update_speed_ms;
            ReleaseSRWLockShared(&g_lock);
            // Releasing Ctrl-hold freeze must not force a sample while Paused.
            if (speed_ms > 0) {
                sample_tick();
                last_sample = GetTickCount64();
                first = false;
            }
            continue;
        }
        AcquireSRWLockShared(&g_lock);
        int interval = g_opt.update_speed_ms;
        ReleaseSRWLockShared(&g_lock);
        if (interval <= 0) {
            // Paused: service explicit force refresh (F5), history delete and tab-switch lazy refreshes.
            bool force_now = atomic_exchange(&g_force_flag, false);
            bool del_now = atomic_exchange(&g_delete_history_flag, false);
            if (del_now) {
                history_reset();
                secondary_tick_paused(true);
                continue;
            }
            if (force_now) {
                sample_tick_ex(false, true);
                last_sample = GetTickCount64();
                first = false;
                continue;
            }
            if (atomic_exchange(&g_paused_tab_refresh, false)) secondary_tick_paused(false);
            WaitForSingleObject(g_wake_event, INFINITE);
            continue;
        }
        if (atomic_exchange(&g_force_flag, false)) {
            sample_tick_ex(false, true);
            last_sample = GetTickCount64();
            first = false;
            continue;
        }
        ULONGLONG due = first ? last_sample + 120 : last_sample + (ULONGLONG)interval;
        ULONGLONG now = GetTickCount64();
        if (now >= due) {
            sample_tick();
            // Keep a steady beat: count from when this reading was due, not from when it finished.
            last_sample = now - due < (ULONGLONG)interval ? due : now;
            first = false;
            continue;
        }
        ULONGLONG rem = due - now;
        DWORD wait = rem > 60000 ? 60000 : (DWORD)rem;
        WaitForSingleObject(g_wake_event, wait);
    }
    return 0;
}

void tm_sys_start(uint64_t host) {
    if (g_snap_a || g_snap_b || g_snap_c || g_thread_handle) {
        tm_sys_stop();
        if (g_snap_a || g_snap_b || g_snap_c || g_thread_handle) return; // previous sampler never exited
    }
    g_host = host;
    AcquireSRWLockExclusive(&g_lock);
    g_pool_count = 0;
    g_snap_a = snap_new_locked();
    g_snap_b = snap_new_locked();
    g_snap_c = snap_new_locked();
    if (!g_snap_a || !g_snap_b || !g_snap_c) {
        for (uint32_t i = 0; i < g_pool_count; i++) free(g_pool[i]);
        g_pool_count = 0;
        g_snap_a = g_snap_b = g_snap_c = NULL;
        ReleaseSRWLockExclusive(&g_lock);
        return;
    }
    ReleaseSRWLockExclusive(&g_lock);
    tls_snap = NULL;
    memset(&g_s, 0, sizeof(g_s));
    g_s.proc_buf_cap = 384 * 1024;
    g_s.proc_buf = (uint8_t *)malloc(g_s.proc_buf_cap);
    QueryPerformanceFrequency(&g_s.qpc_freq);
    g_s.have_qpc = false;
    g_s.wlan_tried = false;
    g_s.wlan_mod = NULL;
    g_s.pdh_q = NULL;
    AcquireSRWLockExclusive(&g_lock);
    opt_defaults(&g_opt);
    atomic_store(&g_opt_ver, 0);
    ReleaseSRWLockExclusive(&g_lock);
    atomic_store(&g_show_values, 0);
    atomic_store(&g_mem_values, 1);
    atomic_store(&g_disk_values, 1);
    atomic_store(&g_net_values, 1);
    atomic_store(&g_show_full_user, 0);

    probe_os_version();
    probe_cpu_static();
    probe_hags();
    // probe_smbios / probe_disks / probe_nets / probe_gpus run on the background sampler thread.
    // PDH, WLAN, services, startup, users and UWP history load lazily on demand.

    atomic_store(&g_stop_flag, false);
    atomic_store(&g_force_flag, false);
    atomic_store(&g_refresh_secondary, false);
    atomic_store(&g_delete_history_flag, false);
    atomic_store(&g_eff_dirty, false);
    atomic_store(&g_freeze_flag, false);
    atomic_store(&g_paused_tab_refresh, false);
    atomic_store(&g_unfreeze_refresh, false);
    AcquireSRWLockExclusive(&g_lock);
    atomic_store(&g_ui_ptr, g_snap_a);
    g_back = g_snap_b;
    ReleaseSRWLockExclusive(&g_lock);
    g_s.seq = 0;
    g_s.grid_offset = 0;
    g_wake_event = CreateEventW(NULL, FALSE, FALSE, NULL);
    atomic_store(&g_gen, 0);

    // Fast synchronous baseline sample: frame 0 has real processes, CPU and memory; the background
    // thread resolves paths/users and publishes the fully probed frame immediately after.
    sample_tick_ex(true, false);

    if (g_wake_event) {
        g_thread_handle = CreateThread(NULL, 0, sampler_thread_proc, NULL, 0, NULL);
        if (g_thread_handle) SetThreadPriority(g_thread_handle, THREAD_PRIORITY_BELOW_NORMAL);
    }
}

void tm_sys_stop(void) {
    atomic_store(&g_stop_flag, true);
    if (g_wake_event) SetEvent(g_wake_event);
    if (g_thread_handle) {
        DWORD wait = WaitForSingleObject(g_thread_handle, 5000);
        if (wait != WAIT_OBJECT_0) {
            // Sampler is still alive (stuck in a long OS call): do NOT free its buffers/handles (UAF).
            return;
        }
        CloseHandle(g_thread_handle);
        g_thread_handle = NULL;
    }
    if (g_wake_event) { CloseHandle(g_wake_event); g_wake_event = NULL; }
    tm_netflow_stop();
    pdh_close();
    for (uint32_t i = 0; i < g_s.disk_track_count && i < TM_MAX_DISKS; i++) {
        close_handle_safe(g_s.disk_tracks[i].h);
        g_s.disk_tracks[i].h = NULL;
    }
    g_s.disk_track_count = 0;
    if (g_s.wlan_mod) { FreeLibrary(g_s.wlan_mod); g_s.wlan_mod = NULL; }
    free(g_s.proc_buf);
    g_s.proc_buf = NULL;
    g_s.proc_buf_cap = 0;

    AcquireSRWLockExclusive(&g_lock);
    AcquireSRWLockExclusive(&g_snap_lock);
    atomic_store(&g_ui_ptr, NULL);
    for (uint32_t i = 0; i < g_pool_count; i++) free(g_pool[i]);
    g_pool_count = 0;
    g_snap_a = g_snap_b = g_snap_c = NULL;
    g_back = NULL;
    ReleaseSRWLockExclusive(&g_snap_lock);
    ReleaseSRWLockExclusive(&g_lock);
    tls_snap = NULL;
}

void tm_sys_force_refresh(void) {
    atomic_store(&g_force_flag, true);
    if (g_wake_event) SetEvent(g_wake_event);
}

void tm_sys_refresh_startup_and_services(void) {
    atomic_store(&g_refresh_secondary, true);
    atomic_store(&g_force_flag, true);
    if (g_wake_event) SetEvent(g_wake_event);
}

void tm_sys_delete_history(void) {
    atomic_store(&g_delete_history_flag, true);
    atomic_store(&g_force_flag, true);
    if (g_wake_event) SetEvent(g_wake_event);
}

void tm_sys_mark_eff_dirty(void) {
    atomic_store(&g_eff_dirty, true);
    tm_sys_force_refresh();
}

bool tm_sys_is_pid_explorer(uint32_t pid) {
    if (pid == 0) return false;
    bool is_explorer = false;
    AcquireSRWLockShared(&g_snap_lock);
    const TmSnap *s = snap_read_locked();
    if (s) {
        for (uint32_t i = 0; i < s->proc_count && i < TM_MAX_PROCS; i++) {
            if (s->procs[i].pid == pid) {
                is_explorer = (ci_cmp(s->procs[i].name, "explorer.exe") == 0);
                break;
            }
        }
    }
    ReleaseSRWLockShared(&g_snap_lock);
    return is_explorer;
}

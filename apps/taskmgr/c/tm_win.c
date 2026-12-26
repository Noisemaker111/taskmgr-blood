#define _CRT_SECURE_NO_WARNINGS
#include "tm_internal.h"
#include "tm_mock.h"
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <wchar.h>
#include <windowsx.h>
#include <shellapi.h>
#include <commctrl.h>
#include <dwmapi.h>
#include <winreg.h>
#include <tlhelp32.h>
#include <shlwapi.h>

#ifndef DWMWA_USE_IMMERSIVE_DARK_MODE
#define DWMWA_USE_IMMERSIVE_DARK_MODE 20
#endif
#ifndef DWMWA_WINDOW_CORNER_PREFERENCE
#define DWMWA_WINDOW_CORNER_PREFERENCE 33
#endif
#ifndef DWMWCP_ROUND
#define DWMWCP_ROUND 2
#endif
#ifndef DWMWA_CAPTION_COLOR
#define DWMWA_CAPTION_COLOR 35
#endif
#ifndef DWMWA_COLOR_NONE
#define DWMWA_COLOR_NONE 0xFFFFFFFEu
#endif
#ifndef DWMWA_SYSTEMBACKDROP_TYPE
#define DWMWA_SYSTEMBACKDROP_TYPE 38
#endif
#ifndef DWMSBT_NONE
#define DWMSBT_NONE 1
#endif
#ifndef DWMSBT_MAINWINDOW
#define DWMSBT_MAINWINDOW 2
#endif
#ifndef DWMWA_BORDER_COLOR
#define DWMWA_BORDER_COLOR 34
#endif
#ifndef DWMWA_COLOR_DEFAULT
#define DWMWA_COLOR_DEFAULT 0xFFFFFFFFu
#endif

#define TM_WM_EXT_TAB   (WM_APP + 42)
#define TM_WM_TRAY      (WM_APP + 43)
#define TM_TRAY_UID     1u
#define TM_TITLEBAR_PT  52
#define TM_CAPTION_W_PT 138
#define TM_CAPTION_BTN_W 46
#define TM_CAPTION_RPAD 2.5

// ---------------------------------------------------------------------------
// Global state (single UI process; accessed from UI and sys threads)
// ---------------------------------------------------------------------------
static _Atomic(uintptr_t) g_hwnd = 0;
static _Atomic(uint64_t)  g_host = 0;
static _Atomic(int)       g_dpi = 96;
static _Atomic(int)       g_win_w_pt = 1200;
static _Atomic(int)       g_win_h_pt = 900;
static _Atomic(int)       g_maximized = 0;
static _Atomic(int)       g_subclassed = 0;

static _Atomic(int64_t)   g_rclick_seq = 0;
static _Atomic(int)       g_rclick_x = 0;
static _Atomic(int)       g_rclick_y = 0;
static _Atomic(int64_t)   g_dblclick_seq = 0;
static _Atomic(int)       g_dblclick_x = 0;
static _Atomic(int)       g_dblclick_y = 0;
static _Atomic(int64_t)   g_wheel_seq = 0;
static _Atomic(int64_t)   g_wheel_dy = 0;
static _Atomic(int64_t)   g_hwheel_seq = 0;
static _Atomic(int64_t)   g_hwheel_dx = 0;
static _Atomic(int)       g_resize_cursor = 0;
static _Atomic(int)       g_dpi_pct = 0;
static _Atomic(int)       g_scale_pct = -1; // cached TASKMGR_SCALE * 100 (-1 = unread, 0 = unset)

static bool get_env_w(const wchar_t *name, wchar_t *out, size_t cap);
static int  scale_percent(void);
static _Atomic(int)       g_mouse_x = -10000;
static _Atomic(int)       g_mouse_y = -10000;
static _Atomic(int64_t)   g_ext_tab_seq = 0;
static _Atomic(int)       g_ext_tab_val = 0;
static _Atomic(int)       g_ext_sub_val = 0;
static _Atomic(int)       g_ext_tab_valid = 0;
static _Atomic(int)       g_ext_sub_valid = 0;

static _Atomic(int)       g_accent_rgb = 0x8FA1AB;
static _Atomic(int)       g_dark_mode = 1;
static _Atomic(int)       g_os_build = 0;
static _Atomic(int)       g_elevated = 0;
static _Atomic(int)       g_always_on_top = 0;
static _Atomic(int)       g_search_x = 0;
static _Atomic(int)       g_search_w = 0;
static _Atomic(int)       g_hide_minimized = 0;
static _Atomic(int)       g_min_on_use = 0;
static _Atomic(int64_t)   g_tray_opt_seq = 0;
static _Atomic(int64_t)   g_key_seq = 0;
static _Atomic(int32_t)   g_key_ring[64];
static _Atomic(uint32_t)  g_key_head = 0;
static _Atomic(uint32_t)  g_key_tail = 0;
static _Atomic(int)       g_ctrl_held = 0;
static _Atomic(int)       g_tab_explicit = 0;
static _Atomic(int64_t)   g_ext_run_new_seq = 0;
static _Atomic(int)       g_ext_nav_valid = 0;
static _Atomic(int)       g_ext_nav_val = 0;
static _Atomic(int64_t)   g_last_msg_seq = 0;
static _Atomic(int)       g_last_msg_is_err = 0;
static _Atomic(int)       g_lbtn_down = 0;
static _Atomic(int)       g_search_visible = 1;
static _Atomic(int)       g_text_focused = 0;
static ULONGLONG          g_last_lclick_ms = 0;
static int                g_last_lclick_x = 0;
static int                g_last_lclick_y = 0;
static int                g_nc_pressed = 0;
static UINT               g_wm_taskbar_created = 0;

typedef struct TmIpcMsg {
    uint32_t magic;
    int32_t  tab;
    int32_t  sub;
    int32_t  nav;
    uint32_t flags;
} TmIpcMsg;

#define TM_IPC_MAGIC        0x544D424Cu
#define TM_IPC_F_TAB        0x01u
#define TM_IPC_F_SUB        0x02u
#define TM_IPC_F_NAV        0x04u
#define TM_IPC_F_RUNNEW     0x08u
#define TM_IPC_F_MIN        0x10u

static bool   g_headless = false;
static bool   g_opaque = false;
static bool   g_tracking_client = false;
static bool   g_tracking_nc = false;
static HANDLE g_mutex = NULL;

static SRWLOCK g_msg_lock = SRWLOCK_INIT;
static char g_last_msg[1024] = {0};
static char g_browse_result[2048] = {0};

static SRWLOCK g_ui_lock = SRWLOCK_INIT;
static bool   g_tray_added = false;
static bool tm_capturing(void);
static HICON  g_tray_icon = NULL;
static int    g_tray_last_px = -1;
static int    g_tray_last_pct = -1;
static int    g_tray_last_sz = -1;
static HICON  g_app_icon_small = NULL;
static HICON  g_app_icon_big = NULL;

// ---------------------------------------------------------------------------
// Small string helpers
// ---------------------------------------------------------------------------
static bool tm_is_high_surrogate(wchar_t c) {
    return c >= (wchar_t)0xD800 && c <= (wchar_t)0xDBFF;
}

static bool tm_is_low_surrogate(wchar_t c) {
    return c >= (wchar_t)0xDC00 && c <= (wchar_t)0xDFFF;
}

size_t tm_wstr_to_utf8(const wchar_t *ws, char *out, size_t cap) {
    if (!out || cap == 0) return 0;
    out[0] = 0;
    if (!ws) return 0;
    size_t wlen = 0;
    while (wlen < 65536 && ws[wlen]) wlen++;
    if (wlen == 0 || cap <= 1) return 0;
    int max_out = (int)(cap - 1);
    if (max_out > 0x7FFFFFFF) max_out = 0x7FFFFFFF;
    int n = WideCharToMultiByte(CP_UTF8, 0, ws, (int)wlen, out, max_out, NULL, NULL);
    if (n <= 0) {
        // Output buffer was too small: binary-search the longest UTF-16 prefix
        // that converts into max_out bytes (never splitting a surrogate pair).
        size_t lo = 0, hi = wlen;
        while (lo + 1 < hi) {
            size_t mid = lo + (hi - lo) / 2;
            int t = WideCharToMultiByte(CP_UTF8, 0, ws, (int)mid, out, max_out, NULL, NULL);
            if (t > 0) lo = mid; else hi = mid;
        }
        size_t k = lo;
        while (k > 0 && k < wlen && tm_is_high_surrogate(ws[k - 1]) && tm_is_low_surrogate(ws[k])) {
            k--;
        }
        if (k == 0) {
            out[0] = 0;
            return 0;
        }
        n = WideCharToMultiByte(CP_UTF8, 0, ws, (int)k, out, max_out, NULL, NULL);
        if (n <= 0) {
            out[0] = 0;
            return 0;
        }
    }
    if (n > max_out) n = max_out;
    out[n] = 0;
    return (size_t)n;
}

size_t tm_utf8_to_wstr(const char *s, size_t len, wchar_t *out, size_t cap) {
    if (!out || cap == 0) return 0;
    out[0] = 0;
    if (!s || len == 0) return 0;
    if (len > (size_t)0x7FFFFFFF) len = (size_t)0x7FFFFFFF;
    size_t max_chars = cap - 1;
    int n = MultiByteToWideChar(CP_UTF8, 0, s, (int)len, out, (int)(max_chars > 0x7FFFFFFF ? 0x7FFFFFFF : max_chars));
    if (n < 0) n = 0;
    if ((size_t)n >= cap) n = (int)(cap - 1);
    out[n] = 0;
    return (size_t)n;
}

uint64_t tm_copy_str(const char *src, uint8_t *out, uint64_t cap) {
    if (!src || !out || cap == 0) return 0;
    size_t n = strlen(src);
    if (n > cap) {
        n = (size_t)cap;
        // Never split a multi-byte UTF-8 sequence: if the next byte is a
        // continuation byte, back up to the start of that sequence's lead byte.
        if (((unsigned char)src[n] & 0xC0u) == 0x80u) {
            while (n > 0 && (((unsigned char)src[n] & 0xC0u) == 0x80u)) n--;
        }
    }
    if (n > 0) memcpy(out, src, n);
    return (uint64_t)n;
}

void tm_fmt_u64_commas(uint64_t v, char *out, size_t cap) {
    if (!out || cap == 0) return;
    char digits[32];
    int nd = 0;
    if (v == 0) {
        digits[nd++] = '0';
    } else {
        while (v > 0 && nd < 31) {
            digits[nd++] = (char)('0' + (int)(v % 10));
            v /= 10;
        }
    }
    char tmp[48];
    int ti = 0;
    for (int i = nd - 1; i >= 0; --i) {
        int from_right = nd - 1 - i;
        if (from_right > 0 && (from_right % 3) == 0 && ti < (int)sizeof(tmp) - 1) {
            tmp[ti++] = ',';
        }
        if (ti < (int)sizeof(tmp) - 1) tmp[ti++] = digits[i];
    }
    tmp[ti] = 0;
    size_t len = (size_t)ti;
    if (len >= cap) len = cap - 1;
    memcpy(out, tmp, len);
    out[len] = 0;
}

void tm_fmt_f64_commas1(double v, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (!isfinite(v)) {
        const char *z = "0.0";
        size_t l = 3;
        if (l >= cap) l = cap - 1;
        memcpy(out, z, l);
        out[l] = 0;
        return;
    }
    bool neg = v < 0.0;
    double av = fabs(v);
    if (av > 4.0e15) av = 4.0e15;
    uint64_t scaled = (uint64_t)llround(av * 10.0);
    uint64_t ip = scaled / 10;
    unsigned frac = (unsigned)(scaled % 10);
    char ibuf[40];
    tm_fmt_u64_commas(ip, ibuf, sizeof(ibuf));
    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp), "%s%s.%u", neg && scaled != 0 ? "-" : "", ibuf, frac);
    if (n < 0) n = 0;
    size_t len = (size_t)n;
    if (len >= sizeof(tmp)) len = sizeof(tmp) - 1;
    if (len >= cap) len = cap - 1;
    memcpy(out, tmp, len);
    out[len] = 0;
}

static int ascii_lower(int c) {
    if (c >= 'A' && c <= 'Z') return c + ('a' - 'A');
    return c;
}

bool tm_str_icontains(const char *hay, const char *needle) {
    if (!hay || !needle) return false;
    if (!*needle) return true;
    size_t nl = strlen(needle);
    for (const char *p = hay; *p; ++p) {
        size_t i = 0;
        while (i < nl && p[i] && ascii_lower((unsigned char)p[i]) == ascii_lower((unsigned char)needle[i])) i++;
        if (i == nl) return true;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Win helpers & accessors
// ---------------------------------------------------------------------------
HWND tm_win_hwnd(void) {
    return (HWND)atomic_load_explicit(&g_hwnd, memory_order_acquire);
}

uint64_t tm_win_host(void) {
    return atomic_load_explicit(&g_host, memory_order_relaxed);
}

void tm_win_wake(void) {
    uint64_t h = atomic_load_explicit(&g_host, memory_order_relaxed);
    if (h != 0) (void)ui_win_post_wake(h);
}

void tm_win_set_last_msg_ex(const char *msg, int is_err) {
    AcquireSRWLockExclusive(&g_msg_lock);
    if (!msg) {
        g_last_msg[0] = 0;
    } else {
        size_t n = strlen(msg);
        if (n >= sizeof(g_last_msg)) n = sizeof(g_last_msg) - 1;
        memcpy(g_last_msg, msg, n);
        g_last_msg[n] = 0;
    }
    ReleaseSRWLockExclusive(&g_msg_lock);
    atomic_store_explicit(&g_last_msg_is_err, is_err ? 1 : 0, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_last_msg_seq, 1, memory_order_release);
    tm_win_wake();
}

void tm_win_set_last_msg(const char *msg) {
    tm_win_set_last_msg_ex(msg, 0);
}

void tm_win_get_last_msg(char *out, size_t cap) {
    if (!out || cap == 0) return;
    AcquireSRWLockShared(&g_msg_lock);
    size_t n = strlen(g_last_msg);
    if (n >= cap) n = cap - 1;
    if (n) memcpy(out, g_last_msg, n);
    out[n] = 0;
    ReleaseSRWLockShared(&g_msg_lock);
}

void tm_win_set_browse_result(const char *path) {
    AcquireSRWLockExclusive(&g_msg_lock);
    if (!path) {
        g_browse_result[0] = 0;
    } else {
        size_t n = strlen(path);
        if (n >= sizeof(g_browse_result)) n = sizeof(g_browse_result) - 1;
        memcpy(g_browse_result, path, n);
        g_browse_result[n] = 0;
    }
    ReleaseSRWLockExclusive(&g_msg_lock);
}

void tm_win_get_browse_result(char *out, size_t cap) {
    if (!out || cap == 0) return;
    AcquireSRWLockShared(&g_msg_lock);
    size_t n = strlen(g_browse_result);
    if (n >= cap) n = cap - 1;
    if (n) memcpy(out, g_browse_result, n);
    out[n] = 0;
    ReleaseSRWLockShared(&g_msg_lock);
}

// ---------------------------------------------------------------------------
// Settings persistence (%LOCALAPPDATA%\BloodTaskMgr\settings.json)
// ---------------------------------------------------------------------------
enum {
    SV_DEFAULT_TAB = 0,
    SV_UPDATE_SPEED_MS,
    SV_ALWAYS_ON_TOP,
    SV_GROUP_BY_TYPE,
    SV_SHOW_VALUES,
    SV_SHOW_FULL_USER,
    SV_SHOW_LOGICAL_CPU,
    SV_SHOW_KERNEL_TIMES,
    SV_SHOW_ALL_HIST,
    SV_MIN_ON_USE,
    SV_HIDE_MIN,
    SV_DETAIL_COL_MASK,
    SV_NAV_OPEN,
    SV_WIN_X,
    SV_MEM_VALUES,
    SV_DISK_VALUES,
    SV_NET_VALUES,
    SV_PROC_COL_MASK,    // 17
    SV_HIST_COL_MASK,    // 18
    SV_STARTUP_COL_MASK, // 19
    SV_USER_COL_MASK,    // 20
    SV_SVC_COL_MASK,     // 21
    SV_WIN_Y,            // 22
    SV_WIN_W,            // 23
    SV_WIN_H,            // 24
    SV_WIN_MAX,          // 25
    SV_SORT_BASE, // 26..37: 12 slots proc/detail/svc/startup/user/hist col+asc (opts 1,2,6..15)
    SV_COUNT = SV_SORT_BASE + 12
};

typedef struct SavedSettings {
    int64_t v[SV_COUNT];
    bool has_rect;
} SavedSettings;

static SavedSettings g_saved = {{
    0,              // 0  default_tab
    1000,           // 1  update_speed_ms
    0,              // 2  always_on_top
    1,              // 3  group_by_type
    1,              // 4  show_values
    0,              // 5  show_full_user
    0,              // 6  show_logical_cpu
    0,              // 7  show_kernel_times
    0,              // 8  show_all_hist
    0,              // 9  min_on_use
    0,              // 10 hide_min
    0xFF,           // 11 detail_col_mask
    1,              // 12 nav_open
    0,              // 13 win_x
    1,              // 14 mem_values
    1,              // 15 disk_values
    1,              // 16 net_values
    0x7F,           // 17 proc_col_mask
    0x0F,           // 18 hist_col_mask
    0x0F,           // 19 startup_col_mask
    0x7F,           // 20 user_col_mask
    0x1F,           // 21 svc_col_mask
    0, 1200, 900,   // 22..24 win_y, win_w, win_h
    0,              // 25 win_max
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1 // 26..37 sorts col/asc pairs
}, false};

static SRWLOCK g_saved_lock = SRWLOCK_INIT;
static SRWLOCK g_persist_lock = SRWLOCK_INIT;
static char g_col_order[6][96]; // 0=proc,1=hist,2=startup,3=user,4=detail,5=svc
static bool g_saved_loaded = false;
static bool g_no_persist = false;
static bool g_settings_active = false;

static bool col_order_valid(const char *s, size_t len) {
    if (!s) return false;
    if (len >= 96) return false;
    for (size_t i = 0; i < len; i++) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || c == ',')) return false;
    }
    return true;
}

static int64_t saved_get_value(int idx) {
    if (idx < 0 || idx >= SV_COUNT) return 0;
    AcquireSRWLockShared(&g_saved_lock);
    int64_t v = g_saved.v[idx];
    ReleaseSRWLockShared(&g_saved_lock);
    return v;
}

static bool saved_set_value(int idx, int64_t val) {
    if (idx < 0 || idx >= SV_COUNT) return false;
    AcquireSRWLockExclusive(&g_saved_lock);
    bool changed = (g_saved.v[idx] != val);
    if (changed) g_saved.v[idx] = val;
    ReleaseSRWLockExclusive(&g_saved_lock);
    return changed;
}

static bool json_get_int(const char *json, const char *key, int64_t *out) {
    if (!json || !key || !out) return false;
    char pat[64];
    int pn = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (pn <= 0 || (size_t)pn >= sizeof(pat)) return false;
    const char *p = json;
    while ((p = strstr(p, pat)) != NULL) {
        const char *q = p + pn;
        while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
        if (*q == ':') {
            q++;
            while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
            char *end = NULL;
            long long v = strtoll(q, &end, 10);
            if (end != q) {
                *out = (int64_t)v;
                return true;
            }
            return false;
        }
        p += pn;
    }
    return false;
}

static bool json_get_str(const char *json, const char *key, char *out, size_t cap) {
    if (!json || !key || !out || cap == 0) return false;
    out[0] = 0;
    char pat[64];
    int pn = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (pn <= 0 || (size_t)pn >= sizeof(pat)) return false;
    const char *p = json;
    while ((p = strstr(p, pat)) != NULL) {
        const char *q = p + pn;
        while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
        if (*q == ':') {
            q++;
            while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
            if (*q != '"') return false;
            q++;
            size_t o = 0;
            while (*q && *q != '"') {
                if (*q == '\\' && q[1]) q++;
                if (o + 1 < cap) out[o++] = *q;
                q++;
            }
            out[o] = 0;
            return true;
        }
        p += pn;
    }
    return false;
}

static bool json_get_int_array(const char *json, const char *key, int64_t *out, int count) {
    if (!json || !key || !out || count <= 0) return false;
    char pat[64];
    int pn = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (pn <= 0 || (size_t)pn >= sizeof(pat)) return false;
    const char *p = strstr(json, pat);
    if (!p) return false;
    p += pn;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (*p != ':') return false;
    p++;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (*p != '[') return false;
    p++;
    for (int i = 0; i < count; i++) {
        while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n' || *p == ',') p++;
        char *end = NULL;
        long long v = strtoll(p, &end, 10);
        if (end == p) return false;
        out[i] = (int64_t)v;
        p = end;
    }
    return true;
}

static bool settings_paths(wchar_t *dir, size_t dcap, wchar_t *file, size_t fcap,
                           wchar_t *tmp, size_t tcap) {
    wchar_t base[1024];
    DWORD n = GetEnvironmentVariableW(L"LOCALAPPDATA", base, 1024);
    if (n == 0 || n >= (DWORD)(sizeof(base) / sizeof(base[0]))) return false;
    if (!dir || dcap == 0 || !file || fcap == 0) return false;
    swprintf(dir, dcap, L"%s\\BloodTaskMgr", base);
    swprintf(file, fcap, L"%s\\settings.json", dir);
    if (tmp && tcap > 0) swprintf(tmp, tcap, L"%s\\settings.json.tmp", dir);
    return true;
}

static void load_settings_field(const char *buf, const char *key, int idx, bool *any) {
    int64_t v = 0;
    if (json_get_int(buf, key, &v)) {
        g_saved.v[idx] = v;
        *any = true;
    }
}

static void load_settings(void) {
    wchar_t dir[1024], file[1200], tmp[1200];
    if (!settings_paths(dir, 1024, file, 1200, tmp, 1200)) return;
    HANDLE h = CreateFileW(file, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h == INVALID_HANDLE_VALUE) return;
    char buf[16384];
    DWORD n = 0;
    BOOL ok = ReadFile(h, buf, sizeof(buf) - 1, &n, NULL);
    CloseHandle(h);
    if (!ok || n == 0) return;
    if (n >= (DWORD)(sizeof(buf) - 1)) n = (DWORD)(sizeof(buf) - 1);
    buf[n] = 0;

    bool any = false;
    load_settings_field(buf, "default_tab", SV_DEFAULT_TAB, &any);
    load_settings_field(buf, "update_speed_ms", SV_UPDATE_SPEED_MS, &any);
    load_settings_field(buf, "always_on_top", SV_ALWAYS_ON_TOP, &any);
    load_settings_field(buf, "group_by_type", SV_GROUP_BY_TYPE, &any);
    load_settings_field(buf, "show_values", SV_SHOW_VALUES, &any);
    load_settings_field(buf, "show_full_user", SV_SHOW_FULL_USER, &any);
    load_settings_field(buf, "show_logical_cpu", SV_SHOW_LOGICAL_CPU, &any);
    load_settings_field(buf, "show_kernel_times", SV_SHOW_KERNEL_TIMES, &any);
    load_settings_field(buf, "show_all_hist", SV_SHOW_ALL_HIST, &any);
    load_settings_field(buf, "min_on_use", SV_MIN_ON_USE, &any);
    load_settings_field(buf, "hide_min", SV_HIDE_MIN, &any);
    load_settings_field(buf, "detail_col_mask", SV_DETAIL_COL_MASK, &any);
    load_settings_field(buf, "nav_open", SV_NAV_OPEN, &any);
    load_settings_field(buf, "mem_values", SV_MEM_VALUES, &any);
    load_settings_field(buf, "disk_values", SV_DISK_VALUES, &any);
    load_settings_field(buf, "net_values", SV_NET_VALUES, &any);
    load_settings_field(buf, "proc_col_mask", SV_PROC_COL_MASK, &any);
    load_settings_field(buf, "hist_col_mask", SV_HIST_COL_MASK, &any);
    load_settings_field(buf, "startup_col_mask", SV_STARTUP_COL_MASK, &any);
    load_settings_field(buf, "user_col_mask", SV_USER_COL_MASK, &any);
    load_settings_field(buf, "svc_col_mask", SV_SVC_COL_MASK, &any);
    for (int i = 0; i < 6; i++) {
        char ck[32], cv[96];
        snprintf(ck, sizeof(ck), "col_order_%d", i);
        if (json_get_str(buf, ck, cv, sizeof(cv))) {
            size_t cl = strlen(cv);
            if (col_order_valid(cv, cl) && cl > 0) {
                AcquireSRWLockExclusive(&g_saved_lock);
                memcpy(g_col_order[i], cv, cl + 1);
                ReleaseSRWLockExclusive(&g_saved_lock);
                any = true;
            }
        }
    }
    int64_t parsed_sorts[12];
    if (json_get_int_array(buf, "sorts", parsed_sorts, 12)) {
        for (int i = 0; i < 12; i++) g_saved.v[SV_SORT_BASE + i] = parsed_sorts[i];
        any = true;
    }
    load_settings_field(buf, "win_x", SV_WIN_X, &any);
    load_settings_field(buf, "win_y", SV_WIN_Y, &any);
    bool have_w = false, have_h = false;
    int64_t tmpv = 0;
    if (json_get_int(buf, "win_w", &tmpv)) { g_saved.v[SV_WIN_W] = tmpv; any = true; have_w = true; }
    if (json_get_int(buf, "win_h", &tmpv)) { g_saved.v[SV_WIN_H] = tmpv; any = true; have_h = true; }
    load_settings_field(buf, "win_max", SV_WIN_MAX, &any);
    if (!any) return;

    if (g_saved.v[SV_DEFAULT_TAB] < 0) g_saved.v[SV_DEFAULT_TAB] = 0;
    if (g_saved.v[SV_DEFAULT_TAB] > 7) g_saved.v[SV_DEFAULT_TAB] = 7;
    if (g_saved.v[SV_UPDATE_SPEED_MS] < 0) g_saved.v[SV_UPDATE_SPEED_MS] = 0;
    if (g_saved.v[SV_UPDATE_SPEED_MS] > 60000) g_saved.v[SV_UPDATE_SPEED_MS] = 60000;
    g_saved.v[SV_ALWAYS_ON_TOP] = g_saved.v[SV_ALWAYS_ON_TOP] ? 1 : 0;
    g_saved.v[SV_GROUP_BY_TYPE] = g_saved.v[SV_GROUP_BY_TYPE] ? 1 : 0;
    g_saved.v[SV_SHOW_VALUES] = g_saved.v[SV_SHOW_VALUES] ? 1 : 0;
    g_saved.v[SV_SHOW_FULL_USER] = g_saved.v[SV_SHOW_FULL_USER] ? 1 : 0;
    g_saved.v[SV_SHOW_LOGICAL_CPU] = g_saved.v[SV_SHOW_LOGICAL_CPU] ? 1 : 0;
    g_saved.v[SV_SHOW_KERNEL_TIMES] = g_saved.v[SV_SHOW_KERNEL_TIMES] ? 1 : 0;
    g_saved.v[SV_SHOW_ALL_HIST] = g_saved.v[SV_SHOW_ALL_HIST] ? 1 : 0;
    g_saved.v[SV_MIN_ON_USE] = g_saved.v[SV_MIN_ON_USE] ? 1 : 0;
    g_saved.v[SV_HIDE_MIN] = g_saved.v[SV_HIDE_MIN] ? 1 : 0;
    g_saved.v[SV_DETAIL_COL_MASK] = (int64_t)(uint32_t)g_saved.v[SV_DETAIL_COL_MASK];
    g_saved.v[SV_PROC_COL_MASK] = (int64_t)(uint32_t)g_saved.v[SV_PROC_COL_MASK];
    g_saved.v[SV_HIST_COL_MASK] = (int64_t)(uint32_t)g_saved.v[SV_HIST_COL_MASK];
    g_saved.v[SV_STARTUP_COL_MASK] = (int64_t)(uint32_t)g_saved.v[SV_STARTUP_COL_MASK];
    g_saved.v[SV_USER_COL_MASK] = (int64_t)(uint32_t)g_saved.v[SV_USER_COL_MASK];
    g_saved.v[SV_SVC_COL_MASK] = (int64_t)(uint32_t)g_saved.v[SV_SVC_COL_MASK];
    g_saved.v[SV_NAV_OPEN] = g_saved.v[SV_NAV_OPEN] ? 1 : 0;
    g_saved.v[SV_WIN_MAX] = g_saved.v[SV_WIN_MAX] ? 1 : 0;
    g_saved.v[SV_MEM_VALUES] = g_saved.v[SV_MEM_VALUES] ? 1 : 0;
    g_saved.v[SV_DISK_VALUES] = g_saved.v[SV_DISK_VALUES] ? 1 : 0;
    g_saved.v[SV_NET_VALUES] = g_saved.v[SV_NET_VALUES] ? 1 : 0;
    for (int i = 0; i < 12; i++) {
        int64_t sv = g_saved.v[SV_SORT_BASE + i];
        if ((i & 1) != 0) sv = sv ? 1 : 0;
        else if (sv < 0) sv = 0;
        g_saved.v[SV_SORT_BASE + i] = sv;
    }
    bool rect_ok = have_w && have_h && g_saved.v[SV_WIN_W] > 0 && g_saved.v[SV_WIN_H] > 0;
    if (g_saved.v[SV_WIN_W] <= 0) g_saved.v[SV_WIN_W] = 1200;
    if (g_saved.v[SV_WIN_H] <= 0) g_saved.v[SV_WIN_H] = 900;
    g_saved.has_rect = rect_ok;
    g_saved_loaded = true;
}

static void capture_window_geometry_locked(void) {
    HWND hwnd = tm_win_hwnd();
    if (!hwnd || !IsWindow(hwnd)) return;
    bool zoomed = IsZoomed(hwnd) != FALSE;
    g_saved.v[SV_WIN_MAX] = zoomed ? 1 : 0;
    RECT rc;
    memset(&rc, 0, sizeof(rc));
    if (zoomed) {
        WINDOWPLACEMENT wp;
        memset(&wp, 0, sizeof(wp));
        wp.length = sizeof(wp);
        if (GetWindowPlacement(hwnd, &wp)) {
            rc = wp.rcNormalPosition;
        } else if (!GetWindowRect(hwnd, &rc)) {
            return;
        }
    } else if (!GetWindowRect(hwnd, &rc)) {
        return;
    }
    int w = (int)(rc.right - rc.left);
    int h = (int)(rc.bottom - rc.top);
    if (w > 0 && h > 0) {
        g_saved.v[SV_WIN_X] = (int64_t)rc.left;
        g_saved.v[SV_WIN_Y] = (int64_t)rc.top;
        g_saved.v[SV_WIN_W] = (int64_t)w;
        g_saved.v[SV_WIN_H] = (int64_t)h;
        g_saved.has_rect = true;
    }
}

static void persist_settings(void) {
    if (!g_settings_active || g_no_persist || g_headless) return;
    wchar_t dir[1024], file[1200], tmp[1200];
    if (!settings_paths(dir, 1024, file, 1200, tmp, 1200)) return;
    AcquireSRWLockExclusive(&g_persist_lock);
    AcquireSRWLockExclusive(&g_saved_lock);
    capture_window_geometry_locked();
    SavedSettings s = g_saved;
    char orders[6][96];
    memcpy(orders, g_col_order, sizeof(orders));
    ReleaseSRWLockExclusive(&g_saved_lock);

    char out[4096];
    int len = snprintf(out, sizeof(out),
        "{\n"
        "  \"default_tab\": %lld,\n"
        "  \"update_speed_ms\": %lld,\n"
        "  \"always_on_top\": %lld,\n"
        "  \"group_by_type\": %lld,\n"
        "  \"show_values\": %lld,\n"
        "  \"show_full_user\": %lld,\n"
        "  \"show_logical_cpu\": %lld,\n"
        "  \"show_kernel_times\": %lld,\n"
        "  \"show_all_hist\": %lld,\n"
        "  \"min_on_use\": %lld,\n"
        "  \"hide_min\": %lld,\n"
        "  \"detail_col_mask\": %lld,\n"
        "  \"proc_col_mask\": %lld,\n"
        "  \"hist_col_mask\": %lld,\n"
        "  \"startup_col_mask\": %lld,\n"
        "  \"user_col_mask\": %lld,\n"
        "  \"svc_col_mask\": %lld,\n"
        "  \"nav_open\": %lld,\n"
        "  \"mem_values\": %lld,\n"
        "  \"disk_values\": %lld,\n"
        "  \"net_values\": %lld,\n"
        "  \"sorts\": [%lld, %lld, %lld, %lld, %lld, %lld, %lld, %lld, %lld, %lld, %lld, %lld],\n"
        "  \"col_order_0\": \"%s\",\n"
        "  \"col_order_1\": \"%s\",\n"
        "  \"col_order_2\": \"%s\",\n"
        "  \"col_order_3\": \"%s\",\n"
        "  \"col_order_4\": \"%s\",\n"
        "  \"col_order_5\": \"%s\",\n"
        "  \"win_x\": %lld,\n"
        "  \"win_y\": %lld,\n"
        "  \"win_w\": %lld,\n"
        "  \"win_h\": %lld,\n"
        "  \"win_max\": %lld\n"
        "}\n",
        (long long)s.v[SV_DEFAULT_TAB],
        (long long)s.v[SV_UPDATE_SPEED_MS],
        (long long)s.v[SV_ALWAYS_ON_TOP],
        (long long)s.v[SV_GROUP_BY_TYPE],
        (long long)s.v[SV_SHOW_VALUES],
        (long long)s.v[SV_SHOW_FULL_USER],
        (long long)s.v[SV_SHOW_LOGICAL_CPU],
        (long long)s.v[SV_SHOW_KERNEL_TIMES],
        (long long)s.v[SV_SHOW_ALL_HIST],
        (long long)s.v[SV_MIN_ON_USE],
        (long long)s.v[SV_HIDE_MIN],
        (long long)s.v[SV_DETAIL_COL_MASK],
        (long long)s.v[SV_PROC_COL_MASK],
        (long long)s.v[SV_HIST_COL_MASK],
        (long long)s.v[SV_STARTUP_COL_MASK],
        (long long)s.v[SV_USER_COL_MASK],
        (long long)s.v[SV_SVC_COL_MASK],
        (long long)s.v[SV_NAV_OPEN],
        (long long)s.v[SV_MEM_VALUES],
        (long long)s.v[SV_DISK_VALUES],
        (long long)s.v[SV_NET_VALUES],
        (long long)s.v[SV_SORT_BASE + 0],
        (long long)s.v[SV_SORT_BASE + 1],
        (long long)s.v[SV_SORT_BASE + 2],
        (long long)s.v[SV_SORT_BASE + 3],
        (long long)s.v[SV_SORT_BASE + 4],
        (long long)s.v[SV_SORT_BASE + 5],
        (long long)s.v[SV_SORT_BASE + 6],
        (long long)s.v[SV_SORT_BASE + 7],
        (long long)s.v[SV_SORT_BASE + 8],
        (long long)s.v[SV_SORT_BASE + 9],
        (long long)s.v[SV_SORT_BASE + 10],
        (long long)s.v[SV_SORT_BASE + 11],
        orders[0], orders[1], orders[2], orders[3], orders[4], orders[5],
        (long long)s.v[SV_WIN_X],
        (long long)s.v[SV_WIN_Y],
        (long long)s.v[SV_WIN_W],
        (long long)s.v[SV_WIN_H],
        (long long)s.v[SV_WIN_MAX]);
    if (len <= 0 || (size_t)len >= sizeof(out)) {
        ReleaseSRWLockExclusive(&g_persist_lock);
        return;
    }
    CreateDirectoryW(dir, NULL);
    HANDLE h = CreateFileW(tmp, GENERIC_WRITE, 0, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h == INVALID_HANDLE_VALUE) {
        ReleaseSRWLockExclusive(&g_persist_lock);
        return;
    }
    DWORD wr = 0;
    BOOL ok = WriteFile(h, out, (DWORD)len, &wr, NULL);
    if (ok && wr == (DWORD)len) (void)FlushFileBuffers(h);
    CloseHandle(h);
    if (!ok || wr != (DWORD)len) {
        DeleteFileW(tmp);
        ReleaseSRWLockExclusive(&g_persist_lock);
        return;
    }
    if (!MoveFileExW(tmp, file, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)) {
        if (!MoveFileExW(tmp, file, MOVEFILE_REPLACE_EXISTING)) DeleteFileW(tmp);
    }
    ReleaseSRWLockExclusive(&g_persist_lock);
}

static int64_t settings_get_i64(uint32_t a) {
    if (a == 100) return g_saved_loaded ? 1 : 0;
    if (a == 101) return atomic_load(&g_tab_explicit) ? 1 : 0;
    if (a >= (uint32_t)SV_COUNT) return 0;
    return saved_get_value((int)a);
}

static bool saved_mirror_opt(uint32_t key, int64_t val) {
    switch (key) {
        case TM_OPT_GROUP_BY_TYPE:
            return saved_set_value(SV_GROUP_BY_TYPE, val ? 1 : 0);
        case TM_OPT_UPDATE_SPEED_MS:
            if (val < 0) val = 0;
            if (val > 60000) val = 60000;
            return saved_set_value(SV_UPDATE_SPEED_MS, val);
        case TM_OPT_ALWAYS_ON_TOP:
            return saved_set_value(SV_ALWAYS_ON_TOP, val ? 1 : 0);
        case TM_OPT_SHOW_FULL_USER:
            return saved_set_value(SV_SHOW_FULL_USER, val ? 1 : 0);
        case TM_OPT_SHOW_ALL_HIST:
            return saved_set_value(SV_SHOW_ALL_HIST, val ? 1 : 0);
        case TM_OPT_MINIMIZE_ON_USE:
            return saved_set_value(SV_MIN_ON_USE, val ? 1 : 0);
        case TM_OPT_HIDE_MINIMIZED:
            return saved_set_value(SV_HIDE_MIN, val ? 1 : 0);
        case TM_OPT_SHOW_KERNEL_TIMES:
            return saved_set_value(SV_SHOW_KERNEL_TIMES, val ? 1 : 0);
        case TM_OPT_SHOW_LOGICAL_CPU:
            return saved_set_value(SV_SHOW_LOGICAL_CPU, val ? 1 : 0);
        case TM_OPT_PROC_SHOW_VALUES:
            // Opt 28 is 0=values, 1=percents; the saved field is show_values.
            return saved_set_value(SV_SHOW_VALUES, val ? 0 : 1);
        case 29: {
            if (val < 0) val = 0;
            if (val > 7) val = 7;
            return saved_set_value(SV_DEFAULT_TAB, val);
        }
        case 30:
            return saved_set_value(SV_DETAIL_COL_MASK, (int64_t)(uint32_t)val);
        case 31:
            return saved_set_value(SV_NAV_OPEN, val ? 1 : 0);
        case TM_OPT_MEM_VALUES:
            return saved_set_value(SV_MEM_VALUES, val ? 1 : 0);
        case TM_OPT_DISK_VALUES:
            return saved_set_value(SV_DISK_VALUES, val ? 1 : 0);
        case TM_OPT_NET_VALUES:
            return saved_set_value(SV_NET_VALUES, val ? 1 : 0);
        case TM_OPT_PROC_COL_MASK:
            return saved_set_value(SV_PROC_COL_MASK, (int64_t)(uint32_t)val);
        case TM_OPT_HIST_COL_MASK:
            return saved_set_value(SV_HIST_COL_MASK, (int64_t)(uint32_t)val);
        case TM_OPT_STARTUP_COL_MASK:
            return saved_set_value(SV_STARTUP_COL_MASK, (int64_t)(uint32_t)val);
        case TM_OPT_USER_COL_MASK:
            return saved_set_value(SV_USER_COL_MASK, (int64_t)(uint32_t)val);
        case TM_OPT_SVC_COL_MASK:
            return saved_set_value(SV_SVC_COL_MASK, (int64_t)(uint32_t)val);
        case TM_OPT_PROC_SORT_COL:
            return saved_set_value(SV_SORT_BASE + 0, val);
        case TM_OPT_PROC_SORT_ASC:
            return saved_set_value(SV_SORT_BASE + 1, val ? 1 : 0);
        case TM_OPT_DETAIL_SORT_COL:
            return saved_set_value(SV_SORT_BASE + 2, val);
        case TM_OPT_DETAIL_SORT_ASC:
            return saved_set_value(SV_SORT_BASE + 3, val ? 1 : 0);
        case TM_OPT_SVC_SORT_COL:
            return saved_set_value(SV_SORT_BASE + 4, val);
        case TM_OPT_SVC_SORT_ASC:
            return saved_set_value(SV_SORT_BASE + 5, val ? 1 : 0);
        case TM_OPT_STARTUP_SORT_COL:
            return saved_set_value(SV_SORT_BASE + 6, val);
        case TM_OPT_STARTUP_SORT_ASC:
            return saved_set_value(SV_SORT_BASE + 7, val ? 1 : 0);
        case TM_OPT_USER_SORT_COL:
            return saved_set_value(SV_SORT_BASE + 8, val);
        case TM_OPT_USER_SORT_ASC:
            return saved_set_value(SV_SORT_BASE + 9, val ? 1 : 0);
        case TM_OPT_HIST_SORT_COL:
            return saved_set_value(SV_SORT_BASE + 10, val);
        case TM_OPT_HIST_SORT_ASC:
            return saved_set_value(SV_SORT_BASE + 11, val ? 1 : 0);
        default:
            return false;
    }
}

void tm_win_set_col_order(uint32_t key, const uint8_t *s, uint64_t len) {
    if (key < TM_STR_COL_ORDER_PROC || key > TM_STR_COL_ORDER_SVC) return;
    size_t idx = (size_t)(key - TM_STR_COL_ORDER_PROC);
    if (idx >= 6u) return;
    char tmp[96];
    size_t n = 0;
    if (s && len) {
        uint64_t lim = len;
        if (lim > 95u) lim = 95u;
        for (uint64_t i = 0; i < lim; i++) {
            uint8_t c = s[i];
            if (c == 0) break;
            if (!((c >= '0' && c <= '9') || c == ',')) return;
            tmp[n++] = (char)c;
        }
    }
    tmp[n] = 0;
    bool changed = false;
    AcquireSRWLockExclusive(&g_saved_lock);
    if (strcmp(g_col_order[idx], tmp) != 0) {
        memcpy(g_col_order[idx], tmp, n + 1);
        changed = true;
    }
    ReleaseSRWLockExclusive(&g_saved_lock);
    if (changed) persist_settings();
}

uint64_t tm_win_get_col_order(uint32_t tab_id, uint8_t *out, uint64_t cap) {
    int idx;
    switch (tab_id) {
        case 0: idx = 0; break;
        case 2: idx = 1; break;
        case 3: idx = 2; break;
        case 4: idx = 3; break;
        case 5: idx = 4; break;
        case 6: idx = 5; break;
        default: return 0;
    }
    char tmp[96];
    AcquireSRWLockShared(&g_saved_lock);
    memcpy(tmp, g_col_order[idx], sizeof(tmp));
    ReleaseSRWLockShared(&g_saved_lock);
    return tm_copy_str(tmp, out, cap);
}

// ---------------------------------------------------------------------------
// Procedural icons (DIB -> HICON)
// ---------------------------------------------------------------------------
static HICON create_hicon_from_bgra(int size, const uint8_t *bgra) {
    if (size <= 0 || size > 32 || !bgra) return NULL;
    BITMAPINFO bmi;
    memset(&bmi, 0, sizeof(bmi));
    bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth = size;
    bmi.bmiHeader.biHeight = -size;
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;

    void *bits = NULL;
    HBITMAP color_bmp = CreateDIBSection(NULL, &bmi, DIB_RGB_COLORS, &bits, NULL, 0);
    if (!color_bmp || !bits) {
        if (color_bmp) DeleteObject(color_bmp);
        return NULL;
    }
    memcpy(bits, bgra, (size_t)size * (size_t)size * 4u);
    GdiFlush();

    uint8_t mask[256];
    memset(mask, 0, sizeof(mask));
    int stride = ((size + 31) / 32) * 4;
    int mask_bytes = stride * size;
    if (mask_bytes > (int)sizeof(mask)) mask_bytes = (int)sizeof(mask);
    HBITMAP mask_bmp = CreateBitmap(size, size, 1, 1, mask);
    HICON icon = NULL;
    if (mask_bmp) {
        ICONINFO ii;
        memset(&ii, 0, sizeof(ii));
        ii.fIcon = TRUE;
        ii.hbmMask = mask_bmp;
        ii.hbmColor = color_bmp;
        icon = CreateIconIndirect(&ii);
        DeleteObject(mask_bmp);
    }
    DeleteObject(color_bmp);
    return icon;
}

static int tray_icon_size(HWND hwnd) {
    int px = 16;
    UINT dpi = hwnd ? GetDpiForWindow(hwnd) : 0;
    if (dpi == 0) dpi = 96;
    HMODULE user32 = GetModuleHandleW(L"user32.dll");
    if (user32) {
        typedef int (WINAPI *FnGetSystemMetricsForDpi)(int, UINT);
        FnGetSystemMetricsForDpi fn = NULL;
        FARPROC p = GetProcAddress(user32, "GetSystemMetricsForDpi");
        if (p && sizeof(fn) == sizeof(p)) memcpy(&fn, &p, sizeof(fn));
        if (fn) {
            int v = fn(SM_CXSMICON, dpi);
            if (v > 0) px = v;
        }
    }
    if (px < 16) px = 16;
    if (px > 32) px = 32;
    return px;
}

static HICON create_tray_cpu_icon(int fill_px, int size) {
    if (size < 16) size = 16;
    if (size > 32) size = 32;
    if (fill_px < 0) fill_px = 0;
    if (fill_px > size) fill_px = size;
    uint8_t *bgra = (uint8_t *)calloc((size_t)size * (size_t)size * 4u, 1u);
    if (!bgra) return NULL;
    for (int y = 0; y < size; ++y) {
        for (int x = 0; x < size; ++x) {
            bool border = (x == 0 || x == size - 1 || y == 0 || y == size - 1);
            bool filled = (x >= 1 && x <= size - 2 && y <= size - 2 && y >= size - fill_px);
            uint8_t r, g, b;
            if (border) { r = 0x40; g = 0x40; b = 0x40; }
            else if (filled) { r = 0x16; g = 0xC6; b = 0x0C; }
            else { r = 0x1A; g = 0x1A; b = 0x1A; }
            uint8_t *p = bgra + ((size_t)y * (size_t)size + (size_t)x) * 4u;
            p[0] = b; p[1] = g; p[2] = r; p[3] = 0xFF;
        }
    }
    HICON icon = create_hicon_from_bgra(size, bgra);
    free(bgra);
    return icon;
}

static double dclamp(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static double round_rect_sdf(double px, double py, double cx, double cy, double hx, double hy, double r) {
    double dx = fabs(px - cx) - hx + r;
    double dy = fabs(py - cy) - hy + r;
    double ax = dx > 0.0 ? dx : 0.0;
    double ay = dy > 0.0 ? dy : 0.0;
    double outside = sqrt(ax * ax + ay * ay);
    double inside = dx > dy ? dx : dy;
    if (inside > 0.0) inside = 0.0;
    return outside + inside - r;
}

static double dist_to_seg(double px, double py, double ax, double ay, double bx, double by) {
    double vx = bx - ax, vy = by - ay;
    double wx = px - ax, wy = py - ay;
    double len2 = vx * vx + vy * vy;
    double t = len2 > 0.0 ? (wx * vx + wy * vy) / len2 : 0.0;
    t = dclamp(t, 0.0, 1.0);
    double qx = ax + t * vx, qy = ay + t * vy;
    double dx = px - qx, dy = py - qy;
    return sqrt(dx * dx + dy * dy);
}

static HICON create_app_icon(int size) {
    if (size <= 0 || size > 32) return NULL;
    static const double wave[8][2] = {
        {0.175, 0.585}, {0.31, 0.585}, {0.375, 0.67}, {0.45, 0.325},
        {0.54, 0.705}, {0.61, 0.48}, {0.67, 0.585}, {0.825, 0.585}
    };
    uint8_t *bgra = (uint8_t *)calloc((size_t)size * (size_t)size * 4u, 1u);
    if (!bgra) return NULL;
    double half = 0.46;
    double rad = 0.20;
    double stroke_half = (size <= 16) ? 0.088 : 0.075;
    double border_px = 1.25;

    for (int y = 0; y < size; ++y) {
        for (int x = 0; x < size; ++x) {
            double u = (x + 0.5) / (double)size;
            double v = (y + 0.5) / (double)size;
            double sdf = round_rect_sdf(u, v, 0.5, 0.5, half, half, rad);
            double cov = dclamp(0.5 - sdf * (double)size, 0.0, 1.0);
            uint8_t *p = bgra + ((size_t)y * (size_t)size + (size_t)x) * 4u;
            if (cov <= 0.002) {
                p[0] = p[1] = p[2] = p[3] = 0;
                continue;
            }
            // Dark slate tile with a subtle vertical gradient.
            double t = dclamp((v - 0.04) / 0.92, 0.0, 1.0);
            double r = 0x27 + (0x13 - 0x27) * t;
            double g = 0x2D + (0x17 - 0x2D) * t;
            double b = 0x34 + (0x1C - 0x34) * t;
            // Lighter rounded frame rim.
            double rim = dclamp(border_px - (-sdf * (double)size), 0.0, 1.0) * 0.9;
            r += (0x42 - r) * rim;
            g += (0x4B - g) * rim;
            b += (0x55 - b) * rim;

            // Bright pulse waveform (#4CC2FF / #60CDFF).
            double min_d = 1e9;
            for (int i = 0; i < 7; ++i) {
                double d = dist_to_seg(u, v, wave[i][0], wave[i][1], wave[i + 1][0], wave[i + 1][1]);
                if (d < min_d) min_d = d;
            }
            double dpix = min_d * (double)size;
            double glow = dclamp((stroke_half * 2.1 + 0.6 / (double)size) * (double)size - dpix, 0.0, 1.0) * 0.22;
            r += (0x4C - r) * glow; g += (0xC2 - g) * glow; b += (0xFF - b) * glow;
            double wcov = dclamp(stroke_half * (double)size + 0.5 - dpix, 0.0, 1.0);
            if (wcov > 0.0) {
                double core = dclamp(stroke_half * 0.32 * (double)size + 0.5 - dpix, 0.0, 1.0) * 0.55;
                double wr = 0x60 + (0xC8 - 0x60) * core;
                double wg = 0xCD + (0xF2 - 0xCD) * core;
                double wb = 0xFF;
                r += (wr - r) * wcov;
                g += (wg - g) * wcov;
                b += (wb - b) * wcov;
            }
            r = dclamp(r, 0.0, 255.0);
            g = dclamp(g, 0.0, 255.0);
            b = dclamp(b, 0.0, 255.0);
            p[0] = (uint8_t)(b + 0.5);
            p[1] = (uint8_t)(g + 0.5);
            p[2] = (uint8_t)(r + 0.5);
            p[3] = (uint8_t)(cov * 255.0 + 0.5);
        }
    }
    HICON icon = create_hicon_from_bgra(size, bgra);
    free(bgra);
    return icon;
}

static void apply_window_icons(HWND hwnd) {
    if (!hwnd) return;
    AcquireSRWLockShared(&g_ui_lock);
    bool have = (g_app_icon_small != NULL && g_app_icon_big != NULL);
    ReleaseSRWLockShared(&g_ui_lock);
    if (!have) {
        HICON s = create_app_icon(16);
        HICON b = create_app_icon(32);
        HICON extra_s = NULL, extra_b = NULL;
        AcquireSRWLockExclusive(&g_ui_lock);
        if (!g_app_icon_small && s) g_app_icon_small = s; else extra_s = s;
        if (!g_app_icon_big && b) g_app_icon_big = b; else extra_b = b;
        ReleaseSRWLockExclusive(&g_ui_lock);
        if (extra_s) DestroyIcon(extra_s);
        if (extra_b) DestroyIcon(extra_b);
    }
    HICON s = NULL, b = NULL;
    AcquireSRWLockShared(&g_ui_lock);
    s = g_app_icon_small;
    b = g_app_icon_big;
    ReleaseSRWLockShared(&g_ui_lock);
    if (s) SendMessageW(hwnd, WM_SETICON, ICON_SMALL, (LPARAM)s);
    if (b) SendMessageW(hwnd, WM_SETICON, ICON_BIG, (LPARAM)b);
}

// Windows 11 draws the outer 2px window border from DWMWA_BORDER_COLOR. When
// "Show accent color on title bars and window borders" is enabled (DWM
// ColorPrevalence == 1) the focused window uses the user's accent color;
// otherwise (and when inactive) it uses the neutral dark default (#353536).
static void apply_dwm_border(HWND hwnd, bool active) {
    if (!hwnd) return;
    COLORREF cr = (COLORREF)DWMWA_COLOR_DEFAULT;
    if (active) {
        HKEY k = NULL;
        if (RegOpenKeyExW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\DWM", 0, KEY_READ, &k) == ERROR_SUCCESS) {
            DWORD prev = 0, acc = 0, type = 0, sz = sizeof(prev);
            if (RegQueryValueExW(k, L"ColorPrevalence", NULL, &type, (LPBYTE)&prev, &sz) == ERROR_SUCCESS &&
                type == REG_DWORD && prev == 1) {
                sz = sizeof(acc);
                type = 0;
                if (RegQueryValueExW(k, L"AccentColor", NULL, &type, (LPBYTE)&acc, &sz) == ERROR_SUCCESS &&
                    type == REG_DWORD && sz == 4) {
                    // DWM stores AccentColor as 0xAABBGGRR; low 24 bits are already COLORREF (0x00BBGGRR).
                    cr = (COLORREF)(acc & 0x00FFFFFFu);
                }
            }
            RegCloseKey(k);
        }
    }
    DwmSetWindowAttribute(hwnd, DWMWA_BORDER_COLOR, &cr, sizeof(cr));
}

static void apply_mica_backdrop(HWND hwnd) {
    if (!hwnd) return;
    DWORD want = g_opaque ? DWMSBT_NONE : DWMSBT_MAINWINDOW;
    DWORD cur = 0;
    if (!SUCCEEDED(DwmGetWindowAttribute(hwnd, DWMWA_SYSTEMBACKDROP_TYPE, &cur, sizeof(cur))) || cur != want) {
        DwmSetWindowAttribute(hwnd, DWMWA_SYSTEMBACKDROP_TYPE, &want, sizeof(want));
    }
    DWORD corner = DWMWCP_ROUND;
    DwmSetWindowAttribute(hwnd, DWMWA_WINDOW_CORNER_PREFERENCE, &corner, sizeof(corner));
    if (!g_opaque) {
        COLORREF none = (COLORREF)DWMWA_COLOR_NONE;
        DwmSetWindowAttribute(hwnd, DWMWA_CAPTION_COLOR, &none, sizeof(none));
        MARGINS m = { -1, -1, -1, -1 };
        DwmExtendFrameIntoClientArea(hwnd, &m);
    }
    apply_dwm_border(hwnd, true);
}

// ---------------------------------------------------------------------------
// Tray icon
// ---------------------------------------------------------------------------
static void remove_tray_icon(void) {
    AcquireSRWLockExclusive(&g_ui_lock);
    if (g_tray_added) {
        NOTIFYICONDATAW nid;
        memset(&nid, 0, sizeof(nid));
        nid.cbSize = sizeof(nid);
        nid.hWnd = tm_win_hwnd();
        nid.uID = TM_TRAY_UID;
        if (nid.hWnd) Shell_NotifyIconW(NIM_DELETE, &nid);
        g_tray_added = false;
    }
    if (g_tray_icon) {
        DestroyIcon(g_tray_icon);
        g_tray_icon = NULL;
    }
    g_tray_last_px = -1;
    g_tray_last_pct = -1;
    g_tray_last_sz = -1;
    ReleaseSRWLockExclusive(&g_ui_lock);
}

void tm_win_update_tray(double cpu_pct) {
    if (tm_capturing()) return;
    if (g_headless || tm_mock_active()) return;
    HWND hwnd = tm_win_hwnd();
    if (!hwnd) return;
    int pct_i;
    if (!isfinite(cpu_pct)) pct_i = 0;
    else {
        double c = dclamp(cpu_pct, 0.0, 100.0);
        pct_i = (int)llround(c);
    }
    if (pct_i < 0) pct_i = 0;
    if (pct_i > 100) pct_i = 100;
    int tsz = tray_icon_size(hwnd);
    int px = (pct_i * tsz + 50) / 100;
    if (px < 0) px = 0;
    if (px > tsz) px = tsz;

    AcquireSRWLockExclusive(&g_ui_lock);
    if (g_tray_added && pct_i == g_tray_last_pct && px == g_tray_last_px && tsz == g_tray_last_sz) {
        ReleaseSRWLockExclusive(&g_ui_lock);
        return;
    }
    HICON new_icon = g_tray_icon;
    bool created = false;
    if (px != g_tray_last_px || tsz != g_tray_last_sz || !g_tray_icon) {
        HICON c = create_tray_cpu_icon(px, tsz);
        if (c) { new_icon = c; created = true; }
    }
    if (!new_icon) {
        ReleaseSRWLockExclusive(&g_ui_lock);
        return;
    }
    NOTIFYICONDATAW nid;
    memset(&nid, 0, sizeof(nid));
    nid.cbSize = sizeof(nid);
    nid.hWnd = hwnd;
    nid.uID = TM_TRAY_UID;
    nid.uFlags = NIF_ICON | NIF_TIP | NIF_MESSAGE;
    nid.uCallbackMessage = TM_WM_TRAY;
    nid.hIcon = new_icon;
    swprintf(nid.szTip, 128, L"Task Manager\nCPU usage: %d%%", pct_i);
    nid.szTip[127] = 0;

    BOOL ok = FALSE;
    if (!g_tray_added) {
        ok = Shell_NotifyIconW(NIM_ADD, &nid);
        if (ok) g_tray_added = true;
    } else {
        ok = Shell_NotifyIconW(NIM_MODIFY, &nid);
        if (!ok) {
            ok = Shell_NotifyIconW(NIM_ADD, &nid);
            if (ok) g_tray_added = true;
        }
    }
    if (ok) {
        if (created) {
            if (g_tray_icon) DestroyIcon(g_tray_icon);
            g_tray_icon = new_icon;
            g_tray_last_px = px;
            g_tray_last_sz = tsz;
        }
        g_tray_last_pct = pct_i;
    } else if (created) {
        DestroyIcon(new_icon);
    }
    ReleaseSRWLockExclusive(&g_ui_lock);
}

// ---------------------------------------------------------------------------
// Window geometry helpers
// ---------------------------------------------------------------------------
static int window_dpi(HWND hwnd) {
    if (hwnd) {
        UINT d = GetDpiForWindow(hwnd);
        if (d > 0) return (int)d;
    }
    int cached = atomic_load_explicit(&g_dpi, memory_order_relaxed);
    return cached > 0 ? cached : 96;
}

static void update_dpi_pct(int dpi) {
    if (dpi < 48) dpi = 96;
    int pct = (int)MulDiv(dpi, 100, 96);
    if (pct <= 0) pct = 100;
    atomic_store(&g_dpi_pct, pct);
}

static int px_to_pt(int px, int dpi) {
    if (dpi <= 0) dpi = 96;
    return (int)llround((double)px * 96.0 / (double)dpi);
}

static void update_search_defaults(int ww) {
    if (ww <= 0) return;
    // Must match calc_search_w / calc_search_x in theme.blood.
    double sw = 276.0 + ((double)ww - 816.0) * 0.33448276;
    sw = dclamp(sw, 230.0, 440.0);
    double sx = 254.66667 + ((double)ww - 816.0) * 0.33103448;
    sx = dclamp(sx, 40.0, 620.0);
    atomic_store(&g_search_w, (int)llround(sw));
    atomic_store(&g_search_x, (int)llround(sx));
}

static void update_metrics_from_hwnd(HWND hwnd) {
    if (!hwnd) return;
    RECT rc;
    if (GetClientRect(hwnd, &rc)) {
        int dpi = window_dpi(hwnd);
        int ww = px_to_pt((int)(rc.right - rc.left), dpi);
        int wh = px_to_pt((int)(rc.bottom - rc.top), dpi);
        atomic_store(&g_dpi, dpi);
        update_dpi_pct(dpi);
        atomic_store(&g_win_w_pt, ww);
        atomic_store(&g_win_h_pt, wh);
        update_search_defaults(ww);
    }
    atomic_store(&g_maximized, IsZoomed(hwnd) ? 1 : 0);
}

// ---------------------------------------------------------------------------
// Subclass proc
// ---------------------------------------------------------------------------
static int hover_button(int mx, int my);
static void read_os_settings(void);

// 64-entry single-producer (UI thread) / single-consumer (Blood thread) ring.
static void key_emit(int code) {
    uint32_t tail = atomic_load_explicit(&g_key_tail, memory_order_acquire);
    uint32_t head = atomic_load_explicit(&g_key_head, memory_order_relaxed);
    if ((uint32_t)(head - tail) < 64u) {
        atomic_store_explicit(&g_key_ring[head & 63u], (int32_t)code, memory_order_relaxed);
        atomic_store_explicit(&g_key_head, head + 1u, memory_order_release);
    }
    atomic_fetch_add_explicit(&g_key_seq, 1, memory_order_release);
    tm_win_wake();
}

static void ctrl_freeze_set(int down) {
    int want = down ? 1 : 0;
    int prev = atomic_exchange(&g_ctrl_held, want);
    if (prev != want) {
        tm_set_opt_sys(35, (int64_t)want);
        tm_win_wake();
    }
}

static void tm_minimize_window(HWND hwnd) {
    if (!hwnd) return;
    if (atomic_load(&g_hide_minimized)) ShowWindow(hwnd, SW_HIDE);
    else ShowWindow(hwnd, SW_MINIMIZE);
}

static void tm_restore_or_show(HWND hw) {
    if (!hw) return;
    if (IsIconic(hw)) ShowWindow(hw, SW_RESTORE);
    else ShowWindow(hw, SW_SHOW);
    SetForegroundWindow(hw);
}

static LRESULT CALLBACK tm_subclass_proc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam,
                                         UINT_PTR uIdSubclass, DWORD_PTR dwRefData) {
    (void)dwRefData;
    if (g_wm_taskbar_created && msg == g_wm_taskbar_created) {
        AcquireSRWLockExclusive(&g_ui_lock);
        g_tray_added = false;
        g_tray_last_px = -1;
        g_tray_last_pct = -1;
        g_tray_last_sz = -1;
        ReleaseSRWLockExclusive(&g_ui_lock);
        tm_win_update_tray(0.0);
        return 0;
    }
    switch (msg) {
        case WM_SETTEXT: {
            LONG_PTR st = GetWindowLongPtrW(hwnd, GWL_STYLE);
            if (st & WS_VISIBLE) {
                SetWindowLongPtrW(hwnd, GWL_STYLE, st & ~((LONG_PTR)WS_VISIBLE));
                LRESULT r = DefSubclassProc(hwnd, msg, wParam, lParam);
                SetWindowLongPtrW(hwnd, GWL_STYLE, st);
                return r;
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_NCPAINT:
            return 0;
        case WM_SETCURSOR:
            if (LOWORD(lParam) == HTCLIENT && atomic_load(&g_resize_cursor) != 0) {
                SetCursor(LoadCursorW(NULL, IDC_SIZEWE));
                return TRUE;
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        case WM_NCACTIVATE:
            return DefWindowProcW(hwnd, msg, wParam, (LPARAM)-1);
        case WM_NCCALCSIZE: {
            if (wParam) {
                NCCALCSIZE_PARAMS *p = (NCCALCSIZE_PARAMS *)lParam;
                if (p && IsZoomed(hwnd)) {
                    int dpi = window_dpi(hwnd);
                    int bx = GetSystemMetricsForDpi(SM_CXFRAME, (UINT)dpi) + GetSystemMetricsForDpi(SM_CXPADDEDBORDER, (UINT)dpi);
                    int by = GetSystemMetricsForDpi(SM_CYFRAME, (UINT)dpi) + GetSystemMetricsForDpi(SM_CXPADDEDBORDER, (UINT)dpi);
                    p->rgrc[0].left += bx;
                    p->rgrc[0].right -= bx;
                    p->rgrc[0].top += by;
                    p->rgrc[0].bottom -= by;
                }
                return 0;
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_NCHITTEST: {
            int sx = GET_X_LPARAM(lParam);
            int sy = GET_Y_LPARAM(lParam);
            POINT pt;
            pt.x = sx;
            pt.y = sy;
            ScreenToClient(hwnd, &pt);
            int dpi = window_dpi(hwnd);
            int lx = px_to_pt((int)pt.x, dpi);
            int ly = px_to_pt((int)pt.y, dpi);
            int ww = atomic_load_explicit(&g_win_w_pt, memory_order_relaxed);
            int wh = atomic_load_explicit(&g_win_h_pt, memory_order_relaxed);
            if (ww <= 0 || wh <= 0) {
                RECT rc;
                if (GetClientRect(hwnd, &rc)) {
                    ww = px_to_pt((int)(rc.right - rc.left), dpi);
                    wh = px_to_pt((int)(rc.bottom - rc.top), dpi);
                }
            }
            if (!IsZoomed(hwnd)) {
                const int bw = 6;
                bool left = lx < bw;
                bool right = lx >= ww - bw;
                bool top = ly < bw;
                bool bottom = ly >= wh - bw;
                if (top && left) return HTTOPLEFT;
                if (top && right) return HTTOPRIGHT;
                if (bottom && left) return HTBOTTOMLEFT;
                if (bottom && right) return HTBOTTOMRIGHT;
                if (left) return HTLEFT;
                if (right) return HTRIGHT;
                if (top) return HTTOP;
                if (bottom) return HTBOTTOM;
            }
            if (ly >= 0 && ly < TM_TITLEBAR_PT && lx >= 0 && lx < ww) {
                const double rpad = (double)TM_CAPTION_RPAD;
                double dww = (double)ww;
                double ddx = (double)lx;
                double cap_left = dww - (double)TM_CAPTION_W_PT - rpad;
                double cap_right = dww - rpad;
                if (ly < 32 && ddx >= cap_left && ddx < cap_right) {
                    if (ddx >= dww - 46.0 - rpad) return HTCLOSE;
                    if (ddx >= dww - 92.0 - rpad) return HTMAXBUTTON;
                    return HTMINBUTTON;
                }
                if (ddx >= cap_right) return HTCLIENT;
                if (ly >= 32 && ddx >= cap_left) return HTCLIENT;
                if (lx >= 14 && lx <= 38 && ly >= 10 && ly <= 42) return HTSYSMENU;
                int sx0 = atomic_load_explicit(&g_search_x, memory_order_relaxed);
                int sw = atomic_load_explicit(&g_search_w, memory_order_relaxed);
                if (atomic_load(&g_search_visible) != 0 && sw > 0 && lx >= sx0 && lx < sx0 + sw) return HTCLIENT;
                return HTCAPTION;
            }
            return HTCLIENT;
        }
        case WM_NCLBUTTONDOWN: {
            if (wParam == HTMINBUTTON || wParam == HTMAXBUTTON || wParam == HTCLOSE) {
                g_nc_pressed = (int)wParam;
                return 0;
            }
            if (wParam == HTSYSMENU) return DefWindowProcW(hwnd, msg, wParam, lParam);
            g_nc_pressed = 0;
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_NCLBUTTONUP: {
            if (wParam == HTMINBUTTON || wParam == HTMAXBUTTON || wParam == HTCLOSE) {
                int pressed = g_nc_pressed;
                g_nc_pressed = 0;
                if (pressed == (int)wParam) {
                    if (wParam == HTMINBUTTON) {
                        tm_minimize_window(hwnd);
                    } else if (wParam == HTMAXBUTTON) {
                        ShowWindow(hwnd, IsZoomed(hwnd) ? SW_RESTORE : SW_MAXIMIZE);
                    } else {
                        PostMessageW(hwnd, WM_CLOSE, 0, 0);
                    }
                    tm_win_wake();
                }
                return 0;
            }
            if (wParam == HTSYSMENU) return DefWindowProcW(hwnd, msg, wParam, lParam);
            g_nc_pressed = 0;
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_NCLBUTTONDBLCLK: {
            if (wParam == HTSYSMENU) {
                PostMessageW(hwnd, WM_CLOSE, 0, 0);
                return 0;
            }
            LRESULT r = DefSubclassProc(hwnd, msg, wParam, lParam);
            tm_win_wake();
            return r;
        }
        case WM_SYSCOMMAND: {
            if ((wParam & 0xFFF0u) == SC_MINIMIZE) {
                if (atomic_load(&g_hide_minimized)) {
                    ShowWindow(hwnd, SW_HIDE);
                    return 0;
                }
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_CONTEXTMENU: {
            if ((INT_PTR)lParam == -1) {
                key_emit(19);
                return 0;
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_SIZE: {
            int dpi = window_dpi(hwnd);
            int cw = (int)LOWORD(lParam);
            int ch = (int)HIWORD(lParam);
            int ww = px_to_pt(cw, dpi);
            int wh = px_to_pt(ch, dpi);
            atomic_store(&g_dpi, dpi);
            atomic_store(&g_win_w_pt, ww);
            atomic_store(&g_win_h_pt, wh);
            if (ww > 0) update_search_defaults(ww);
            atomic_store(&g_maximized, IsZoomed(hwnd) ? 1 : 0);
            if (wParam == SIZE_MINIMIZED && atomic_load(&g_hide_minimized)) {
                ShowWindow(hwnd, SW_HIDE);
            }
            tm_win_wake();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_EXITSIZEMOVE: {
            persist_settings();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_CLOSE: {
            persist_settings();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_QUERYENDSESSION: {
            persist_settings();
            return TRUE;
        }
        case WM_ENDSESSION: {
            if (wParam) persist_settings();
            return 0;
        }
        case WM_DESTROY: {
            remove_tray_icon();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_DWMCOLORIZATIONCOLORCHANGED: {
            read_os_settings();
            apply_dwm_border(hwnd, GetForegroundWindow() == hwnd);
            tm_win_wake();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_SETTINGCHANGE: {
            if (lParam && lstrcmpiW((LPCWSTR)lParam, L"ImmersiveColorSet") == 0) {
                read_os_settings();
                apply_dwm_border(hwnd, GetForegroundWindow() == hwnd);
                tm_win_wake();
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_DPICHANGED: {
            UINT nd = (UINT)HIWORD(wParam);
            if (nd == 0) nd = (UINT)LOWORD(wParam);
            if (nd == 0) nd = (UINT)window_dpi(hwnd);
            if (nd > 0) {
                atomic_store(&g_dpi, (int)nd);
                update_dpi_pct((int)nd);
            }
            LRESULT r = DefSubclassProc(hwnd, msg, wParam, lParam);
            update_metrics_from_hwnd(hwnd);
            tm_win_wake();
            return r;
        }
        case WM_ACTIVATE: {
            if (LOWORD(wParam) != WA_INACTIVE) apply_mica_backdrop(hwnd);
            else apply_dwm_border(hwnd, false);
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_GETMINMAXINFO: {
            // Let the default proc populate the structure first, then enforce the
            // frameless 700x500 pt minimum track size.
            LRESULT r = DefSubclassProc(hwnd, msg, wParam, lParam);
            MINMAXINFO *mmi = (MINMAXINFO *)lParam;
            if (mmi) {
                int dpi = window_dpi(hwnd);
                if (dpi < 48) dpi = 96;
                int spct = scale_percent();
                if (spct > 0) {
                    mmi->ptMinTrackSize.x = MulDiv(700, spct, 100);
                    mmi->ptMinTrackSize.y = MulDiv(500, spct, 100);
                } else {
                    mmi->ptMinTrackSize.x = MulDiv(700, dpi, 96);
                    mmi->ptMinTrackSize.y = MulDiv(500, dpi, 96);
                }
            }
            return r;
        }
        case WM_KEYDOWN:
        case WM_SYSKEYDOWN: {
            UINT vk = (UINT)wParam;
            bool ctrl = (GetKeyState(VK_CONTROL) & 0x8000) != 0;
            bool shift = (GetKeyState(VK_SHIFT) & 0x8000) != 0;
            bool alt = ((GetKeyState(VK_MENU) & 0x8000) != 0) || (msg == WM_SYSKEYDOWN);
            bool text_focused = atomic_load(&g_text_focused) != 0;
            if (vk == VK_CONTROL || vk == VK_LCONTROL || vk == VK_RCONTROL) {
                ctrl_freeze_set(1);
                return DefSubclassProc(hwnd, msg, wParam, lParam);
            }
            // Guard Ctrl-hold freeze against AltGr (which reports Ctrl+Alt).
            if (ctrl && !(GetKeyState(VK_RMENU) & 0x8000)) ctrl_freeze_set(1);
            // Alt+Space opens the system menu.
            if (vk == VK_SPACE && alt) {
                return DefWindowProcW(hwnd, msg, wParam, lParam);
            }
            // Task Manager has no fullscreen.
            if (vk == VK_F11 && !ctrl && !alt && !shift) {
                return 0;
            }
            bool suppress = false;
            if (vk == 'F' && ctrl && !alt) {
                key_emit(1);
                suppress = true;
            } else if (vk == VK_F5 && !alt) {
                key_emit(2);
                suppress = true;
            } else if (vk == 'R' && ctrl && shift) {
                key_emit(2);
                suppress = true;
            } else if (vk == VK_DELETE) {
                if (!ctrl && !alt && !text_focused) {
                    key_emit(3);
                    suppress = true;
                }
            } else if (vk == VK_ESCAPE) {
                key_emit(4);
            } else if (vk == VK_TAB && ctrl) {
                key_emit(shift ? 6 : 5);
                suppress = true;
            } else if (vk == 'N' && alt && !ctrl) {
                key_emit(7);
                suppress = true;
            } else if (vk == VK_RETURN && alt) {
                key_emit(17);
                suppress = true;
            } else if (vk == VK_RETURN) {
                if (!alt) key_emit(8);
            } else if (vk == VK_UP) {
                if (!text_focused) key_emit(9);
            } else if (vk == VK_DOWN) {
                if (!text_focused) key_emit(10);
            } else if (vk == VK_PRIOR) {
                if (!text_focused) key_emit(11);
            } else if (vk == VK_NEXT) {
                if (!text_focused) key_emit(12);
            } else if (vk == VK_HOME) {
                if (!text_focused) key_emit(13);
            } else if (vk == VK_END) {
                if (!text_focused) key_emit(14);
            } else if (vk == VK_LEFT) {
                if (!text_focused) key_emit(15);
            } else if (vk == VK_RIGHT) {
                if (!text_focused) key_emit(16);
            } else if (vk == 'S' && alt && !ctrl) {
                key_emit(18);
                suppress = true;
            } else if ((vk == VK_F10 && shift && !ctrl && !alt) || vk == VK_APPS) {
                key_emit(19);
                suppress = true;
            } else if (vk == 'C' && ctrl && !alt && !shift && !text_focused) {
                key_emit(20);
                suppress = true;
            } else if (vk == 'E' && ctrl && !alt && !shift && !text_focused) {
                key_emit(21);
                suppress = true;
            } else if (vk == VK_F1) {
                key_emit(22);
                suppress = true;
            } else if (vk >= '1' && vk <= '8' && ctrl && !alt && !shift) {
                key_emit(23 + (int)(vk - '1'));
                suppress = true;
            } else if (vk == 'E' && alt && !ctrl) {
                key_emit(31);
                suppress = true;
            }
            if (suppress) return 0;
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_SYSCHAR: {
            UINT ch = (UINT)wParam;
            if (ch == 'n' || ch == 'N' || ch == 's' || ch == 'S' ||
                ch == 'e' || ch == 'E' || ch == VK_RETURN) {
                return 0;
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_KEYUP:
        case WM_SYSKEYUP: {
            UINT vk = (UINT)wParam;
            if (vk == VK_CONTROL || vk == VK_LCONTROL || vk == VK_RCONTROL) {
                ctrl_freeze_set(0);
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_KILLFOCUS: {
            ctrl_freeze_set(0);
            atomic_store(&g_lbtn_down, 0);
            g_nc_pressed = 0;
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_MOUSEMOVE: {
            int dpi = window_dpi(hwnd);
            int lx = px_to_pt(GET_X_LPARAM(lParam), dpi);
            int ly = px_to_pt(GET_Y_LPARAM(lParam), dpi);
            int oldx = atomic_load_explicit(&g_mouse_x, memory_order_relaxed);
            int oldy = atomic_load_explicit(&g_mouse_y, memory_order_relaxed);
            if (oldx != lx || oldy != ly) {
                atomic_store_explicit(&g_mouse_x, lx, memory_order_relaxed);
                atomic_store_explicit(&g_mouse_y, ly, memory_order_relaxed);
            }
            if (!g_tracking_client) {
                g_tracking_client = true;
                TRACKMOUSEEVENT tme;
                memset(&tme, 0, sizeof(tme));
                tme.cbSize = sizeof(tme);
                tme.dwFlags = TME_LEAVE;
                tme.hwndTrack = hwnd;
                TrackMouseEvent(&tme);
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_MOUSELEAVE: {
            g_tracking_client = false;
            if (atomic_load_explicit(&g_mouse_x, memory_order_relaxed) != -10000 ||
                atomic_load_explicit(&g_mouse_y, memory_order_relaxed) != -10000) {
                atomic_store_explicit(&g_mouse_x, -10000, memory_order_relaxed);
                atomic_store_explicit(&g_mouse_y, -10000, memory_order_relaxed);
                tm_win_wake();
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_NCMOUSEMOVE: {
            POINT pt;
            pt.x = GET_X_LPARAM(lParam);
            pt.y = GET_Y_LPARAM(lParam);
            ScreenToClient(hwnd, &pt);
            int dpi = window_dpi(hwnd);
            int nx = px_to_pt((int)pt.x, dpi);
            int ny = px_to_pt((int)pt.y, dpi);
            int old_hover = hover_button(atomic_load_explicit(&g_mouse_x, memory_order_relaxed),
                                         atomic_load_explicit(&g_mouse_y, memory_order_relaxed));
            if (atomic_load_explicit(&g_mouse_x, memory_order_relaxed) != nx ||
                atomic_load_explicit(&g_mouse_y, memory_order_relaxed) != ny) {
                atomic_store_explicit(&g_mouse_x, nx, memory_order_relaxed);
                atomic_store_explicit(&g_mouse_y, ny, memory_order_relaxed);
            }
            if (!g_tracking_nc) {
                g_tracking_nc = true;
                TRACKMOUSEEVENT tme;
                memset(&tme, 0, sizeof(tme));
                tme.cbSize = sizeof(tme);
                tme.dwFlags = TME_LEAVE | TME_NONCLIENT;
                tme.hwndTrack = hwnd;
                TrackMouseEvent(&tme);
            }
            int new_hover = hover_button(nx, ny);
            if (new_hover != old_hover) tm_win_wake();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_NCMOUSELEAVE: {
            g_tracking_nc = false;
            if (atomic_load_explicit(&g_mouse_x, memory_order_relaxed) != -10000 ||
                atomic_load_explicit(&g_mouse_y, memory_order_relaxed) != -10000) {
                atomic_store_explicit(&g_mouse_x, -10000, memory_order_relaxed);
                atomic_store_explicit(&g_mouse_y, -10000, memory_order_relaxed);
                tm_win_wake();
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_RBUTTONDOWN:
        case WM_RBUTTONDBLCLK: {
            int dpi = window_dpi(hwnd);
            int lx = px_to_pt(GET_X_LPARAM(lParam), dpi);
            int ly = px_to_pt(GET_Y_LPARAM(lParam), dpi);
            atomic_store(&g_mouse_x, lx);
            atomic_store(&g_mouse_y, ly);
            atomic_store(&g_rclick_x, lx);
            atomic_store(&g_rclick_y, ly);
            atomic_fetch_add(&g_rclick_seq, 1);
            tm_win_wake();
            return 0;
        }
        case WM_RBUTTONUP:
            return 0;
        case WM_LBUTTONDOWN: {
            int dpi = window_dpi(hwnd);
            int lx = px_to_pt(GET_X_LPARAM(lParam), dpi);
            int ly = px_to_pt(GET_Y_LPARAM(lParam), dpi);
            atomic_store(&g_mouse_x, lx);
            atomic_store(&g_mouse_y, ly);
            atomic_store(&g_lbtn_down, 1);
            // shell_win.c does not set CS_DBLCLKS, so synthesize the double-click
            // sequence from two consecutive left button downs.
            ULONGLONG now = GetTickCount64();
            ULONGLONG prev = g_last_lclick_ms;
            bool doubled = false;
            if (prev != 0 && now - prev <= (ULONGLONG)GetDoubleClickTime()) {
                int dx = lx - g_last_lclick_x;
                int dy = ly - g_last_lclick_y;
                if (dx < 0) dx = -dx;
                if (dy < 0) dy = -dy;
                int cx = GetSystemMetrics(SM_CXDOUBLECLK) / 2;
                int cy = GetSystemMetrics(SM_CYDOUBLECLK) / 2;
                if (dx <= cx && dy <= cy) {
                    atomic_store(&g_dblclick_x, lx);
                    atomic_store(&g_dblclick_y, ly);
                    atomic_fetch_add(&g_dblclick_seq, 1);
                    tm_win_wake();
                    g_last_lclick_ms = 0;
                    doubled = true;
                }
            }
            if (!doubled) {
                g_last_lclick_ms = now;
                g_last_lclick_x = lx;
                g_last_lclick_y = ly;
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_LBUTTONUP: {
            atomic_store(&g_lbtn_down, 0);
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_CAPTURECHANGED: {
            atomic_store(&g_lbtn_down, 0);
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_LBUTTONDBLCLK: {
            int dpi = window_dpi(hwnd);
            int lx = px_to_pt(GET_X_LPARAM(lParam), dpi);
            int ly = px_to_pt(GET_Y_LPARAM(lParam), dpi);
            atomic_store(&g_mouse_x, lx);
            atomic_store(&g_mouse_y, ly);
            atomic_store(&g_dblclick_x, lx);
            atomic_store(&g_dblclick_y, ly);
            atomic_fetch_add(&g_dblclick_seq, 1);
            tm_win_wake();
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        case WM_MOUSEWHEEL: {
            int delta = GET_WHEEL_DELTA_WPARAM(wParam);
            if ((GET_KEYSTATE_WPARAM(wParam) & MK_SHIFT) != 0) {
                atomic_fetch_add_explicit(&g_hwheel_dx, (int64_t)delta, memory_order_relaxed);
                atomic_fetch_add_explicit(&g_hwheel_seq, 1, memory_order_release);
                tm_win_wake();
                return 0;
            }
            atomic_fetch_add_explicit(&g_wheel_dy, (int64_t)delta, memory_order_relaxed);
            atomic_fetch_add_explicit(&g_wheel_seq, 1, memory_order_release);
            tm_win_wake();
            return 0;
        }
        case WM_MOUSEHWHEEL: {
            int delta = GET_WHEEL_DELTA_WPARAM(wParam);
            atomic_fetch_add_explicit(&g_hwheel_dx, (int64_t)delta, memory_order_relaxed);
            atomic_fetch_add_explicit(&g_hwheel_seq, 1, memory_order_release);
            tm_win_wake();
            return 0;
        }
        case TM_WM_EXT_TAB: {
            uint32_t tv = (uint32_t)wParam;
            uint32_t sv = (uint32_t)lParam;
            atomic_store(&g_ext_tab_val, (int)tv);
            atomic_store(&g_ext_sub_val, (int)sv);
            atomic_store(&g_ext_tab_valid, (tv != 0xFFFFu) ? 1 : 0);
            atomic_store(&g_ext_sub_valid, (sv != 0xFFFFu) ? 1 : 0);
            atomic_fetch_add(&g_ext_tab_seq, 1);
            tm_win_wake();
            return 0;
        }
        case WM_COPYDATA: {
            const COPYDATASTRUCT *cds = (const COPYDATASTRUCT *)lParam;
            if (!cds || cds->dwData != TM_IPC_MAGIC || !cds->lpData || cds->cbData < (DWORD)sizeof(TmIpcMsg)) {
                return 0;
            }
            TmIpcMsg ipc;
            memcpy(&ipc, cds->lpData, sizeof ipc);
            if (ipc.magic != TM_IPC_MAGIC) return 0;
            if (ipc.flags & TM_IPC_F_TAB) {
                atomic_store(&g_ext_tab_val, (int)ipc.tab);
                atomic_store(&g_ext_tab_valid, 1);
            }
            if (ipc.flags & TM_IPC_F_SUB) {
                atomic_store(&g_ext_sub_val, (int)ipc.sub);
                atomic_store(&g_ext_sub_valid, 1);
            }
            if (ipc.flags & TM_IPC_F_NAV) {
                atomic_store(&g_ext_nav_val, ipc.nav ? 1 : 0);
                atomic_store(&g_ext_nav_valid, 1);
            }
            if (ipc.flags & (TM_IPC_F_TAB | TM_IPC_F_SUB | TM_IPC_F_NAV)) {
                atomic_fetch_add(&g_ext_tab_seq, 1);
            }
            if (ipc.flags & TM_IPC_F_RUNNEW) {
                atomic_fetch_add(&g_ext_run_new_seq, 1);
            }
            if (ipc.flags & TM_IPC_F_MIN) {
                tm_minimize_window(hwnd);
            }
            tm_win_wake();
            return 1;
        }
        case TM_WM_TRAY: {
            UINT ev = (UINT)(lParam & 0xFFFFu);
            if (ev == WM_LBUTTONUP || ev == WM_LBUTTONDBLCLK) {
                HWND hw = tm_win_hwnd();
                if (hw) tm_restore_or_show(hw);
            } else if (ev == WM_RBUTTONUP || ev == WM_CONTEXTMENU) {
                HWND hw = tm_win_hwnd();
                if (hw) {
                    SetForegroundWindow(hw);
                    bool visible = IsWindowVisible(hw) != FALSE;
                    bool iconic = IsIconic(hw) != FALSE;
                    HMENU m = CreatePopupMenu();
                    if (m) {
                        AppendMenuW(m, MF_STRING, 101,
                                    (visible && !iconic) ? L"Minimize" : L"Restore");
                        AppendMenuW(m, MF_SEPARATOR, 0, NULL);
                        AppendMenuW(m, MF_STRING | (atomic_load(&g_always_on_top) ? MF_CHECKED : 0),
                                    102, L"Always on top");
                        AppendMenuW(m, MF_STRING | (atomic_load(&g_min_on_use) ? MF_CHECKED : 0),
                                    103, L"Minimize on use");
                        AppendMenuW(m, MF_STRING | (atomic_load(&g_hide_minimized) ? MF_CHECKED : 0),
                                    104, L"Hide when minimized");
                        AppendMenuW(m, MF_SEPARATOR, 0, NULL);
                        AppendMenuW(m, MF_STRING, 105, L"Close");
                        POINT pt;
                        if (!GetCursorPos(&pt)) { pt.x = 0; pt.y = 0; }
                        int cmd = (int)TrackPopupMenu(m,
                            TPM_RIGHTBUTTON | TPM_RETURNCMD | TPM_NONOTIFY,
                            pt.x, pt.y, 0, hw, NULL);
                        PostMessageW(hw, WM_NULL, 0, 0);
                        DestroyMenu(m);
                        if (cmd == 101) {
                            if (visible && !iconic) {
                                tm_minimize_window(hw);
                            } else {
                                tm_restore_or_show(hw);
                            }
                        } else if (cmd == 102 || cmd == 103 || cmd == 104) {
                            if (cmd == 102) {
                                int on = !atomic_load(&g_always_on_top);
                                tm_set_opt(TM_OPT_ALWAYS_ON_TOP, on);
                            } else if (cmd == 103) {
                                int on = !atomic_load(&g_min_on_use);
                                tm_set_opt(TM_OPT_MINIMIZE_ON_USE, on);
                            } else {
                                int on = !atomic_load(&g_hide_minimized);
                                tm_set_opt(TM_OPT_HIDE_MINIMIZED, on);
                            }
                            atomic_fetch_add(&g_tray_opt_seq, 1);
                            tm_win_wake();
                        } else if (cmd == 105) {
                            PostMessageW(hw, WM_CLOSE, 0, 0);
                        }
                    }
                }
            }
            return 0;
        }
        case WM_NCDESTROY: {
            RemoveWindowSubclass(hwnd, tm_subclass_proc, uIdSubclass);
            HWND cur = tm_win_hwnd();
            if (cur == hwnd) {
                atomic_store(&g_hwnd, 0);
                atomic_store(&g_subclassed, 0);
            }
            return DefSubclassProc(hwnd, msg, wParam, lParam);
        }
        default:
            break;
    }
    return DefSubclassProc(hwnd, msg, wParam, lParam);
}

// ---------------------------------------------------------------------------
// Launch config parsing
// ---------------------------------------------------------------------------
typedef struct LaunchCfg {
    bool headless;
    bool opaque;
    bool nav_set;
    bool nav_open;
    int  tab;
    int  sub;
    bool tab_set;
    bool sub_set;
    bool allow_multi;
    bool keep_console;
    bool no_persist;
    bool pos_set;
    bool size_set;
    bool start_minimized;
    bool open_run_new;
    int  px, py, sw, sh;
} LaunchCfg;

static bool get_env_w(const wchar_t *name, wchar_t *out, size_t cap) {
    if (!out || cap == 0) return false;
    out[0] = 0;
    DWORD n = GetEnvironmentVariableW(name, out, (DWORD)cap);
    if (n == 0) { out[0] = 0; return false; }
    if (n >= cap) { out[cap - 1] = 0; return true; }
    return true;
}

// Returns TASKMGR_SCALE * 100 clamped to 75..300, or 0 when unset/invalid.
static int scale_percent(void) {
    int cached = atomic_load_explicit(&g_scale_pct, memory_order_relaxed);
    if (cached >= 0) return cached;
    int pct = 0;
    wchar_t wb[64];
    if (get_env_w(L"TASKMGR_SCALE", wb, 64) && wb[0]) {
        wchar_t *end = NULL;
        double sc = wcstod(wb, &end);
        if (end != wb && isfinite(sc)) {
            if (sc < 0.75) sc = 0.75;
            if (sc > 3.0) sc = 3.0;
            pct = (int)llround(sc * 100.0);
        }
    }
    atomic_store_explicit(&g_scale_pct, pct, memory_order_relaxed);
    return pct;
}

static bool next_cmd_arg(const wchar_t **pp, wchar_t *out, size_t cap) {
    const wchar_t *p = *pp;
    while (*p == L' ' || *p == L'\t') p++;
    if (!*p) {
        *pp = p;
        if (cap) out[0] = 0;
        return false;
    }
    size_t o = 0;
    bool in_quotes = false;
    while (*p) {
        wchar_t c = *p;
        if (c == L'"') { in_quotes = !in_quotes; p++; continue; }
        if (!in_quotes && (c == L' ' || c == L'\t')) break;
        if (o + 1 < cap) out[o++] = c;
        p++;
    }
    if (cap) out[o] = 0;
    while (*p && *p != L' ' && *p != L'\t') p++;
    *pp = p;
    return true;
}

static bool parse_int_w(const wchar_t *s, int *out) {
    if (!s || !*s) return false;
    wchar_t *end = NULL;
    long v = wcstol(s, &end, 10);
    if (end == s) return false;
    while (*end == L' ' || *end == L'\t') end++;
    if (*end != 0) return false;
    *out = (int)v;
    return true;
}

static bool parse_two_ints_w(const wchar_t *s, const wchar_t *seps, int *a, int *b) {
    if (!s || !*s) return false;
    wchar_t *end = NULL;
    long va = wcstol(s, &end, 10);
    if (end == s) return false;
    bool hit_sep = false;
    for (const wchar_t *q = seps; q && *q; ++q) {
        if (*end == *q) { hit_sep = true; break; }
    }
    if (!hit_sep) return false;
    const wchar_t *p = end + 1;
    wchar_t *end2 = NULL;
    long vb = wcstol(p, &end2, 10);
    if (end2 == p) return false;
    while (*end2 == L' ' || *end2 == L'\t') end2++;
    if (*end2 != 0) return false;
    *a = (int)va;
    *b = (int)vb;
    return true;
}

// ---------------------------------------------------------------------------
// Command line
// ---------------------------------------------------------------------------
#define TM_VERSION "0.1.3"

static char g_shot_path[1024];  // --screenshot destination (UTF-8); empty = normal run
static int g_shot_samples = 4;  // one-second readings to collect before capturing
static uint64_t g_shot_start;

static const wchar_t *const k_tab_names[] = {
    L"processes", L"performance", L"app-history", L"startup", L"users", L"details", L"services", L"settings"
};

static bool tm_capturing(void) { return g_shot_path[0] != 0; }

static int tab_from_arg(const wchar_t *v) {
    for (int i = 0; i < 8; i++)
        if (_wcsicmp(v, k_tab_names[i]) == 0) return i;
    int n;
    return parse_int_w(v, &n) && n >= 0 && n <= 7 ? n : -1;
}

static const char k_help[] =
    "taskmgr-blood " TM_VERSION " - Task Manager that draws on the CPU only\n"
    "\n"
    "usage: taskmgr-blood [options]\n"
    "  --tab <name>          processes, performance, app-history, startup, users, details, services, settings\n"
    "  --sub <n>             Performance page: 0 CPU, 1 Memory, 2+ disks, 18+ networks, 34+ GPUs\n"
    "  --screenshot <file>   save a PNG of the chosen view without showing a window, then exit\n"
    "  --delay <samples>     readings to collect before --screenshot (default 4, one per second)\n"
    "  --admin               restart as administrator (adds per-process network)\n"
    "  --replace-task-manager  open this instead of Windows Task Manager (asks for administrator)\n"
    "  --restore-task-manager  go back to Windows Task Manager\n"
    "  --version             print the version\n"
    "  --help                print this help\n";

// Writes to redirected output, or to the console that started this GUI program.
static void cli_print(const char *text) {
    HANDLE out = GetStdHandle(STD_OUTPUT_HANDLE);
    bool attached = false;
    if (!out || out == INVALID_HANDLE_VALUE) {
        if (!AttachConsole(ATTACH_PARENT_PROCESS)) return;
        attached = true;
        out = CreateFileW(L"CONOUT$", GENERIC_WRITE, FILE_SHARE_WRITE, NULL, OPEN_EXISTING, 0, NULL);
        if (out == INVALID_HANDLE_VALUE) return;
    }
    DWORD n = 0;
    WriteFile(out, text, (DWORD)strlen(text), &n, NULL);
    if (attached) {
        CloseHandle(out);
        FreeConsole();
    }
}

// ---- Opening instead of Windows Task Manager ----
// Windows runs the "Debugger" set for taskmgr.exe in its place; that covers Ctrl+Shift+Esc, Ctrl+Alt+Del and the
// taskbar menu. It may start elevated, so it points at a copy in Program Files that only administrators can change.

#define TM_IFEO L"SOFTWARE\\Microsoft\\Windows NT\\CurrentVersion\\Image File Execution Options\\taskmgr.exe"

static bool installed_paths(wchar_t *dir, wchar_t *exe) {
    wchar_t root[MAX_PATH];
    DWORD n = GetEnvironmentVariableW(L"ProgramW6432", root, MAX_PATH);
    if (!n || n >= MAX_PATH) return false;
    swprintf(dir, MAX_PATH, L"%ls\\taskmgr-blood", root);
    swprintf(exe, MAX_PATH, L"%ls\\taskmgr-blood.exe", dir);
    return true;
}

// The registry value is exactly our installed copy, quoted.
uint64_t tm_replaces_windows(void) {
    wchar_t dir[MAX_PATH], exe[MAX_PATH], want[MAX_PATH + 2], have[MAX_PATH + 2];
    DWORD size = sizeof(have);
    if (!installed_paths(dir, exe)) return 0;
    swprintf(want, MAX_PATH + 2, L"\"%ls\"", exe);
    if (RegGetValueW(HKEY_LOCAL_MACHINE, TM_IFEO, L"Debugger", RRF_RT_REG_SZ | RRF_SUBKEY_WOW6464KEY, NULL, have, &size) != ERROR_SUCCESS)
        return 0;
    return _wcsicmp(want, have) == 0;
}

static bool replace_windows_taskmgr(void) {
    wchar_t dir[MAX_PATH], exe[MAX_PATH], old[MAX_PATH + 8], self[1024], value[MAX_PATH + 2];
    if (!installed_paths(dir, exe) || !GetModuleFileNameW(NULL, self, 1024)) return false;
    if (_wcsicmp(self, exe) != 0) {
        CreateDirectoryW(dir, NULL);
        // A running copy cannot be overwritten, but it can be moved out of the way.
        swprintf(old, MAX_PATH + 8, L"%ls.old", exe);
        DeleteFileW(old);
        MoveFileW(exe, old);
        if (!CopyFileW(self, exe, FALSE)) return false;
        DeleteFileW(old);
    }
    swprintf(value, MAX_PATH + 2, L"\"%ls\"", exe);
    HKEY key;
    if (RegCreateKeyExW(HKEY_LOCAL_MACHINE, TM_IFEO, 0, NULL, 0, KEY_SET_VALUE | KEY_WOW64_64KEY, NULL, &key, NULL) != ERROR_SUCCESS)
        return false;
    LSTATUS s = RegSetValueExW(key, L"Debugger", 0, REG_SZ, (const BYTE *)value, (DWORD)((wcslen(value) + 1) * sizeof(wchar_t)));
    RegCloseKey(key);
    return s == ERROR_SUCCESS;
}

// Removes the redirect only when it is ours, so another replacement is left alone.
static bool restore_windows_taskmgr(void) {
    wchar_t dir[MAX_PATH], exe[MAX_PATH];
    if (!installed_paths(dir, exe)) return false;
    if (tm_replaces_windows()) {
        HKEY key;
        if (RegOpenKeyExW(HKEY_LOCAL_MACHINE, TM_IFEO, 0, KEY_SET_VALUE | KEY_WOW64_64KEY, &key) != ERROR_SUCCESS) return false;
        LSTATUS s = RegDeleteValueW(key, L"Debugger");
        RegCloseKey(key);
        if (s != ERROR_SUCCESS) return false;
    }
    if (!DeleteFileW(exe)) MoveFileExW(exe, NULL, MOVEFILE_DELAY_UNTIL_REBOOT);
    RemoveDirectoryW(dir);
    return true;
}

static bool is_elevated(void) {
    HANDLE token;
    TOKEN_ELEVATION e = { 0 };
    DWORD n = 0;
    if (!OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &token)) return false;
    GetTokenInformation(token, TokenElevation, &e, sizeof(e), &n);
    CloseHandle(token);
    return e.TokenIsElevated != 0;
}

static bool run_self_as_admin(const wchar_t *args) {
    wchar_t self[1024];
    return GetModuleFileNameW(NULL, self, 1024) &&
           (INT_PTR)ShellExecuteW(NULL, L"runas", self, args, NULL, SW_SHOWNORMAL) > 32;
}

// The Settings checkbox. The elevated copy does the change; the checkbox follows the registry.
void tm_set_replaces_windows(uint64_t on) {
    (void)run_self_as_admin(on ? L"--replace-task-manager" : L"--restore-task-manager");
}

// Before any window exists: 0 = run the app, 1 = handled, 2 = bad usage.
uint64_t tm_cli(void) {
    const wchar_t *p = GetCommandLineW();
    wchar_t arg[2048], val[2048];
    wchar_t rest[2048] = L"";
    bool first = true, admin = false;
    while (p && next_cmd_arg(&p, arg, 2048)) {
        if (first) { first = false; continue; }
        if (!wcscmp(arg, L"--help") || !wcscmp(arg, L"-?") || !wcscmp(arg, L"/?")) { cli_print(k_help); return 1; }
        if (!wcscmp(arg, L"--version")) { cli_print("taskmgr-blood " TM_VERSION "\n"); return 1; }
        if (!wcscmp(arg, L"--admin")) { admin = true; continue; }
        bool replace = !wcscmp(arg, L"--replace-task-manager");
        if (replace || !wcscmp(arg, L"--restore-task-manager")) {
            if (!is_elevated()) return run_self_as_admin(arg) ? 1 : 2;
            bool ok = replace ? replace_windows_taskmgr() : restore_windows_taskmgr();
            cli_print(!ok ? "taskmgr-blood: could not change what opens as Task Manager\n"
                      : replace ? "taskmgr-blood now opens instead of Windows Task Manager\n"
                                : "Windows Task Manager is back\n");
            return ok ? 1 : 2;
        }
        if (wcslen(rest) + wcslen(arg) + 4 < 2048) { wcscat(rest, L"\""); wcscat(rest, arg); wcscat(rest, L"\" "); }
        bool is_tab = !wcscmp(arg, L"--tab"), is_shot = !wcscmp(arg, L"--screenshot"), is_delay = !wcscmp(arg, L"--delay");
        if (!is_tab && !is_shot && !is_delay) continue;
        int n = 0;
        if (!next_cmd_arg(&p, val, 2048) || (is_tab && tab_from_arg(val) < 0) ||
            (is_delay && (!parse_int_w(val, &n) || n < 1 || n > 600))) {
            cli_print("taskmgr-blood: bad or missing value; see --help\n");
            return 2;
        }
        if (wcslen(rest) + wcslen(val) + 4 < 2048) { wcscat(rest, L"\""); wcscat(rest, val); wcscat(rest, L"\" "); }
        if (is_delay) g_shot_samples = n;
        if (is_shot && !WideCharToMultiByte(CP_UTF8, 0, val, -1, g_shot_path, (int)sizeof(g_shot_path), NULL, NULL)) {
            cli_print("taskmgr-blood: screenshot path is too long\n");
            return 2;
        }
    }
    g_shot_start = GetTickCount64();
    if (!admin) return 0;
    wchar_t self[1024];
    if (!GetModuleFileNameW(NULL, self, 1024) ||
        (INT_PTR)ShellExecuteW(NULL, L"runas", self, rest, NULL, SW_SHOWNORMAL) <= 32) {
        cli_print("taskmgr-blood: could not restart as administrator\n");
        return 2;
    }
    return 1;
}

uint64_t tm_shot_path(uint8_t *out, uint64_t cap) {
    size_t n = strlen(g_shot_path);
    if (n > cap) return 0;
    memcpy(out, g_shot_path, n);
    return n;
}

uint64_t tm_shot_due(void) { return GetTickCount64() - g_shot_start >= (uint64_t)g_shot_samples * 1000u + 500u; }

void tm_shot_done(uint64_t ok) {
    cli_print(ok ? "saved screenshot: " : "taskmgr-blood: could not save screenshot: ");
    cli_print(g_shot_path);
    cli_print("\n");
}

static void parse_launch_cfg(LaunchCfg *cfg, uint32_t w_pt) {
    memset(cfg, 0, sizeof(*cfg));
    cfg->nav_open = (w_pt >= 1000);
    wchar_t buf[2048];
    if (get_env_w(L"TASKMGR_ALLOW_MULTI", buf, 2048) && wcscmp(buf, L"1") == 0) cfg->allow_multi = true;
    if (get_env_w(L"TASKMGR_OPAQUE", buf, 2048) && wcscmp(buf, L"1") == 0) cfg->opaque = true;
    if (get_env_w(L"TASKMGR_NAV", buf, 2048)) {
        int v;
        if (parse_int_w(buf, &v)) { cfg->nav_set = true; cfg->nav_open = (v != 0); }
    }
    if (get_env_w(L"TASKMGR_TAB", buf, 2048)) {
        int v;
        if (parse_int_w(buf, &v) && v >= 0 && v <= 7) { cfg->tab = v; cfg->tab_set = true; }
    }
    if (get_env_w(L"TASKMGR_SUB", buf, 2048)) {
        int v;
        if (parse_int_w(buf, &v) && v >= 0 && v <= 65535) { cfg->sub = v; cfg->sub_set = true; }
    }
    if (get_env_w(L"TASKMGR_POS", buf, 2048)) {
        int x, y;
        if (parse_two_ints_w(buf, L",", &x, &y)) { cfg->pos_set = true; cfg->px = x; cfg->py = y; }
    }
    if (get_env_w(L"TASKMGR_SIZE", buf, 2048)) {
        int w, h;
        if (parse_two_ints_w(buf, L"xX*,", &w, &h) && w > 0 && h > 0) { cfg->size_set = true; cfg->sw = w; cfg->sh = h; }
    }
    if (get_env_w(L"TASKMGR_KEEP_CONSOLE", buf, 2048)) cfg->keep_console = true;
    if (get_env_w(L"TASKMGR_NO_PERSIST", buf, 2048) &&
        (wcscmp(buf, L"1") == 0 || _wcsicmp(buf, L"true") == 0)) cfg->no_persist = true;

    const wchar_t *p = GetCommandLineW();
    if (!p) return;
    wchar_t arg[2048];
    wchar_t val[2048];
    bool first = true;
    while (next_cmd_arg(&p, arg, 2048)) {
        if (first) { first = false; continue; }
        // IFEO (Image File Execution Options) forwards the original path as an
        // argument (e.g. "C:\Windows\System32\taskmgr.exe"); ignore it.
        size_t alen = wcslen(arg);
        if (alen >= 11 && _wcsicmp(arg + alen - 11, L"taskmgr.exe") == 0) continue;
        if (wcscmp(arg, L"--headless-render") == 0) {
            cfg->headless = true;
            cfg->opaque = true;
        } else if ((arg[0] == L'/' || arg[0] == L'-') && arg[1] >= L'0' && arg[1] <= L'6' && arg[2] == 0) {
            cfg->tab = (int)(arg[1] - L'0');
            cfg->tab_set = true;
        } else if (_wcsicmp(arg, L"/7") == 0 || _wcsicmp(arg, L"-7") == 0) {
            cfg->tab = 0;
            cfg->tab_set = true;
        } else if (_wcsicmp(arg, L"/d") == 0 || _wcsicmp(arg, L"-d") == 0 ||
                   _wcsicmp(arg, L"/h") == 0 || _wcsicmp(arg, L"-h") == 0) {
            cfg->start_minimized = true;
        } else if (_wcsicmp(arg, L"/n") == 0 || _wcsicmp(arg, L"-n") == 0) {
            cfg->open_run_new = true;
        } else if (wcsncmp(arg, L"--tab=", 6) == 0) {
            int v = tab_from_arg(arg + 6);
            if (v >= 0) { cfg->tab = v; cfg->tab_set = true; }
        } else if (wcscmp(arg, L"--tab") == 0) {
            if (next_cmd_arg(&p, val, 2048)) {
                int v = tab_from_arg(val);
                if (v >= 0) { cfg->tab = v; cfg->tab_set = true; }
            }
        } else if (wcscmp(arg, L"--screenshot") == 0) {
            // A capture must not touch saved settings or hand off to a running copy.
            (void)next_cmd_arg(&p, val, 2048);
            cfg->opaque = true;
            cfg->no_persist = true;
            cfg->allow_multi = true;
        } else if (wcsncmp(arg, L"--sub=", 6) == 0) {
            int v;
            if (parse_int_w(arg + 6, &v) && v >= 0 && v <= 65535) { cfg->sub = v; cfg->sub_set = true; }
        } else if (wcscmp(arg, L"--sub") == 0) {
            if (next_cmd_arg(&p, val, 2048)) {
                int v;
                if (parse_int_w(val, &v) && v >= 0 && v <= 65535) { cfg->sub = v; cfg->sub_set = true; }
            }
        } else if (wcsncmp(arg, L"--nav=", 6) == 0) {
            int v;
            if (parse_int_w(arg + 6, &v)) { cfg->nav_set = true; cfg->nav_open = (v != 0); }
        } else if (wcscmp(arg, L"--nav") == 0) {
            if (next_cmd_arg(&p, val, 2048)) {
                int v;
                if (parse_int_w(val, &v)) { cfg->nav_set = true; cfg->nav_open = (v != 0); }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// OS settings (accent, dark mode, build, elevation)
// ---------------------------------------------------------------------------
static uint32_t accent_abgr_to_pill(DWORD abgr) {
    if (abgr == 0) return 0x4CC2FF;
    int r = (int)(abgr & 0xFF);
    int g = (int)((abgr >> 8) & 0xFF);
    int b = (int)((abgr >> 16) & 0xFF);
    int mx = r > g ? (r > b ? r : b) : (g > b ? g : b);
    int mn = r < g ? (r < b ? r : b) : (g < b ? g : b);
    double lum = 0.2126 * r + 0.7152 * g + 0.0722 * b;
    double sat = mx > 0 ? (double)(mx - mn) / (double)mx : 0.0;
    if (lum < 70.0 || sat < 0.15 || (sat < 0.25 && lum < 130.0)) return 0x8FA1AB;
    r = r + (int)llround((255 - r) * 0.40);
    g = g + (int)llround((255 - g) * 0.40);
    b = b + (int)llround((255 - b) * 0.40);
    int mm = r > g ? (r > b ? r : b) : (g > b ? g : b);
    if (mm < 175) {
        int add = 175 - mm;
        r += add; g += add; b += add;
    }
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    if (r < 0) r = 0;
    if (g < 0) g = 0;
    if (b < 0) b = 0;
    return ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
}

typedef struct TmOsVersionInfoW {
    ULONG dwOSVersionInfoSize;
    ULONG dwMajorVersion;
    ULONG dwMinorVersion;
    ULONG dwBuildNumber;
    ULONG dwPlatformId;
    WCHAR szCSDVersion[128];
} TmOsVersionInfoW;

typedef LONG (WINAPI *tm_fn_rtl_get_version)(TmOsVersionInfoW *);

static void read_os_settings(void) {
    // Windows accent color (ABGR in DWM registry value).
    DWORD abgr = 0;
    bool got_accent = false;
    HKEY k = NULL;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\DWM", 0, KEY_READ, &k) == ERROR_SUCCESS) {
        DWORD type = 0, sz = sizeof(abgr);
        if (RegQueryValueExW(k, L"AccentColor", NULL, &type, (LPBYTE)&abgr, &sz) == ERROR_SUCCESS && sz == 4) got_accent = true;
        RegCloseKey(k);
    }
    uint32_t pill = got_accent ? accent_abgr_to_pill(abgr) : 0x4CC2FF;
    atomic_store(&g_accent_rgb, (int)pill);

    // AppsUseLightTheme: 0 = dark mode.
    DWORD light = 0;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, L"Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize", 0, KEY_READ, &k) == ERROR_SUCCESS) {
        DWORD type = 0, sz = sizeof(light);
        if (RegQueryValueExW(k, L"AppsUseLightTheme", NULL, &type, (LPBYTE)&light, &sz) != ERROR_SUCCESS) light = 0;
        RegCloseKey(k);
    }
    atomic_store(&g_dark_mode, light == 0 ? 1 : 0);

    // Real OS build via ntdll!RtlGetVersion.
    int build = 0;
    HMODULE nt = GetModuleHandleW(L"ntdll.dll");
    if (nt) {
        FARPROC p = GetProcAddress(nt, "RtlGetVersion");
        tm_fn_rtl_get_version fn = NULL;
        if (p && sizeof(fn) == sizeof(p)) memcpy(&fn, &p, sizeof(fn));
        if (fn) {
            TmOsVersionInfoW vi;
            memset(&vi, 0, sizeof(vi));
            vi.dwOSVersionInfoSize = sizeof(vi);
            if (fn(&vi) == 0) build = (int)vi.dwBuildNumber;
        }
    }
    atomic_store(&g_os_build, build);

    // Elevation via process token.
    int elevated = 0;
    HANDLE tok = NULL;
    if (OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &tok)) {
        TOKEN_ELEVATION te;
        memset(&te, 0, sizeof(te));
        DWORD len = 0;
        if (GetTokenInformation(tok, TokenElevation, &te, sizeof(te), &len)) {
            elevated = te.TokenIsElevated ? 1 : 0;
        }
        CloseHandle(tok);
    }
    atomic_store(&g_elevated, elevated);
}

static void allow_uipi_messages(HWND hwnd) {
    if (!hwnd) return;
    HMODULE user32 = GetModuleHandleW(L"user32.dll");
    if (!user32) return;
    typedef BOOL (WINAPI *FnChangeWindowMessageFilterEx)(HWND, UINT, DWORD, void *);
    FnChangeWindowMessageFilterEx fn = NULL;
    FARPROC p = GetProcAddress(user32, "ChangeWindowMessageFilterEx");
    if (p && sizeof(fn) == sizeof(p)) memcpy(&fn, &p, sizeof(fn));
    if (!fn) return;
    const DWORD msgflt_allow = 1u; // MSGFLT_ALLOW
    fn(hwnd, WM_COPYDATA, msgflt_allow, NULL);
    fn(hwnd, TM_WM_EXT_TAB, msgflt_allow, NULL);
}

static void clamp_rect_to_work_area(int *x, int *y, int *w, int *h) {
    if (!x || !y || !w || !h) return;
    RECT rc;
    rc.left = *x;
    rc.top = *y;
    rc.right = *x + *w;
    rc.bottom = *y + *h;
    HMONITOR mon = MonitorFromRect(&rc, MONITOR_DEFAULTTONEAREST);
    if (!mon) return;
    MONITORINFO mi;
    memset(&mi, 0, sizeof(mi));
    mi.cbSize = sizeof(mi);
    if (!GetMonitorInfoW(mon, &mi)) return;
    const RECT *wa = &mi.rcWork;
    int wa_w = (int)(wa->right - wa->left);
    int wa_h = (int)(wa->bottom - wa->top);
    if (wa_w > 0 && *w > wa_w) *w = wa_w;
    if (wa_h > 0 && *h > wa_h) *h = wa_h;
    if (*x + *w > wa->right) *x = (int)wa->right - *w;
    if (*y + *h > wa->bottom) *y = (int)wa->bottom - *h;
    if (*x < wa->left) *x = (int)wa->left;
    if (*y < wa->top) *y = (int)wa->top;
}

// ---------------------------------------------------------------------------
// tm_init / tm_shutdown
// ---------------------------------------------------------------------------
uint64_t tm_init(uint64_t host, uint32_t w_pt, uint32_t h_pt) {
    LaunchCfg cfg;
    parse_launch_cfg(&cfg, w_pt);
    g_wm_taskbar_created = RegisterWindowMessageW(L"TaskbarCreated");

    // Deterministic mock loader: TASKMGR_MOCK_JSON points at a captured snapshot
    // JSON (plus optional TASKMGR_MOCK_ICONS dir). Mock mode never touches the
    // user's settings.json, never adds a tray icon and never starts the sampler.
    wchar_t mock_path[1024];
    wchar_t mock_icons[1024];
    mock_path[0] = 0;
    mock_icons[0] = 0;
    bool mock_env = false;
    if (GetEnvironmentVariableW(L"TASKMGR_MOCK_JSON", mock_path, 1024) > 0 && mock_path[0]) {
        mock_path[1023] = 0;
        if (GetEnvironmentVariableW(L"TASKMGR_MOCK_ICONS", mock_icons, 1024) > 0) mock_icons[1023] = 0;
        (void)tm_mock_load(mock_path, mock_icons[0] ? mock_icons : NULL);
        mock_env = true;
    }

    g_headless = cfg.headless;
    g_opaque = cfg.opaque;
    g_no_persist = cfg.headless || cfg.no_persist || host == 0 || mock_env;
    g_settings_active = !g_no_persist;
    if (g_settings_active) load_settings();
    atomic_store(&g_tab_explicit, cfg.tab_set ? 1 : 0);
    if (g_saved_loaded) {
        atomic_store(&g_always_on_top, g_saved.v[SV_ALWAYS_ON_TOP] ? 1 : 0);
        atomic_store(&g_min_on_use, g_saved.v[SV_MIN_ON_USE] ? 1 : 0);
        atomic_store(&g_hide_minimized, g_saved.v[SV_HIDE_MIN] ? 1 : 0);
    } else {
        atomic_store(&g_always_on_top, 0);
        atomic_store(&g_min_on_use, 0);
        atomic_store(&g_hide_minimized, 0);
    }

    // Single-instance check (skipped for headless renders, mock captures and explicit multi-instance runs).
    if (!cfg.headless && !cfg.allow_multi && !mock_env) {
        if (!g_mutex) {
            g_mutex = CreateMutexW(NULL, FALSE, L"Local\\BloodTaskMgrSingleInstance");
            if (g_mutex && GetLastError() == ERROR_ALREADY_EXISTS) {
                CloseHandle(g_mutex);
                g_mutex = NULL;
                HWND existing = FindWindowW(L"BloodUiWindowClass", L"Task Manager");
                if (!existing) existing = FindWindowW(NULL, L"Task Manager");
                if (existing) {
                    tm_restore_or_show(existing);
                    TmIpcMsg ipc;
                    memset(&ipc, 0, sizeof(ipc));
                    ipc.magic = TM_IPC_MAGIC;
                    ipc.tab = cfg.tab;
                    ipc.sub = cfg.sub;
                    ipc.nav = cfg.nav_open ? 1 : 0;
                    if (cfg.tab_set) ipc.flags |= TM_IPC_F_TAB;
                    if (cfg.sub_set) ipc.flags |= TM_IPC_F_SUB;
                    if (cfg.nav_set) ipc.flags |= TM_IPC_F_NAV;
                    if (cfg.open_run_new) ipc.flags |= TM_IPC_F_RUNNEW;
                    if (cfg.start_minimized) ipc.flags |= TM_IPC_F_MIN;
                    COPYDATASTRUCT cds;
                    cds.dwData = TM_IPC_MAGIC;
                    cds.cbData = (DWORD)sizeof(ipc);
                    cds.lpData = &ipc;
                    DWORD_PTR res = 0;
                    (void)SendMessageTimeoutW(existing, WM_COPYDATA, 0, (LPARAM)&cds,
                                              SMTO_ABORTIFHUNG | SMTO_BLOCK, 2000, &res);
                }
                g_settings_active = false;
                g_no_persist = true;
                return TM_INIT_ALREADY_RUNNING;
            }
        }
    }

    tm_meta_init();
    read_os_settings();

    atomic_store(&g_host, host);
    atomic_store(&g_win_w_pt, (int)w_pt);
    atomic_store(&g_win_h_pt, (int)h_pt);
    update_search_defaults((int)w_pt);
    atomic_store(&g_dpi, 96);

    if (cfg.headless) {
        UINT d = GetDpiForSystem();
        if (d > 0) atomic_store(&g_dpi, (int)d);
    } else if (host != 0) {
        HWND hwnd = (HWND)ui_win_hwnd_for_host(host);
        if (hwnd) {
            atomic_store(&g_hwnd, (uintptr_t)hwnd);
            allow_uipi_messages(hwnd);
            UINT d = GetDpiForWindow(hwnd);
            if (d == 0) d = 96;
            atomic_store(&g_dpi, (int)d);

            BOOL dark = TRUE;
            DwmSetWindowAttribute(hwnd, DWMWA_USE_IMMERSIVE_DARK_MODE, &dark, sizeof(dark));
            DWORD corner = DWMWCP_ROUND;
            DwmSetWindowAttribute(hwnd, DWMWA_WINDOW_CORNER_PREFERENCE, &corner, sizeof(corner));
            apply_mica_backdrop(hwnd);
            MARGINS margins = { -1, -1, -1, -1 };
            DwmExtendFrameIntoClientArea(hwnd, &margins);

            // No WS_CAPTION: DWM must not paint its own 9 px-shifted caption
            // buttons over Blood's rendered ones.
            LONG_PTR st = GetWindowLongPtrW(hwnd, GWL_STYLE);
            st &= ~((LONG_PTR)WS_POPUP | (LONG_PTR)WS_CHILD | (LONG_PTR)WS_CAPTION);
            st |= (LONG_PTR)(WS_OVERLAPPED | WS_THICKFRAME | WS_SYSMENU |
                             WS_MINIMIZEBOX | WS_MAXIMIZEBOX | WS_CLIPCHILDREN);
            SetWindowLongPtrW(hwnd, GWL_STYLE, st);

            if (SetWindowSubclass(hwnd, tm_subclass_proc, 1, 0)) atomic_store(&g_subclassed, 1);

            update_metrics_from_hwnd(hwnd);

            bool saved_rect = g_saved_loaded && g_saved.has_rect &&
                              g_saved.v[SV_WIN_W] > 0 && g_saved.v[SV_WIN_H] > 0;
            if (cfg.pos_set || cfg.size_set || saved_rect) {
                RECT wr;
                GetWindowRect(hwnd, &wr);
                int x = cfg.pos_set ? cfg.px : (saved_rect ? (int)g_saved.v[SV_WIN_X] : (int)wr.left);
                int y = cfg.pos_set ? cfg.py : (saved_rect ? (int)g_saved.v[SV_WIN_Y] : (int)wr.top);
                int w = cfg.size_set ? cfg.sw : (saved_rect ? (int)g_saved.v[SV_WIN_W] : (int)(wr.right - wr.left));
                int h = cfg.size_set ? cfg.sh : (saved_rect ? (int)g_saved.v[SV_WIN_H] : (int)(wr.bottom - wr.top));
                if (saved_rect && !cfg.pos_set && !cfg.size_set) {
                    clamp_rect_to_work_area(&x, &y, &w, &h);
                }
                SetWindowPos(hwnd, NULL, x, y, w, h,
                             SWP_FRAMECHANGED | SWP_NOZORDER | SWP_NOACTIVATE);
                if (saved_rect && g_saved.v[SV_WIN_MAX] && !cfg.pos_set && !cfg.size_set) {
                    ShowWindow(hwnd, SW_MAXIMIZE);
                }
            } else {
                SetWindowPos(hwnd, NULL, 0, 0, 0, 0,
                             SWP_FRAMECHANGED | SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE);
            }
            if (g_saved_loaded && g_saved.v[SV_ALWAYS_ON_TOP]) {
                SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                             SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
            }
            update_metrics_from_hwnd(hwnd);
            apply_window_icons(hwnd);
            if (cfg.start_minimized) tm_minimize_window(hwnd);
        } else {
            UINT d = GetDpiForSystem();
            if (d > 0) atomic_store(&g_dpi, (int)d);
        }
    } else {
        UINT d = GetDpiForSystem();
        if (d > 0) atomic_store(&g_dpi, (int)d);
    }

    if (!cfg.headless && !cfg.keep_console) {
        HWND cw = GetConsoleWindow();
        if (cw) ShowWindow(cw, SW_HIDE);
    }

    if (!cfg.nav_set) {
        if (g_saved_loaded) {
            cfg.nav_open = (g_saved.v[SV_NAV_OPEN] != 0);
        } else {
            int actual_w = atomic_load_explicit(&g_win_w_pt, memory_order_relaxed);
            cfg.nav_open = (actual_w >= 1000);
        }
    }

    if (!tm_mock_active()) tm_sys_start(host);

    if (g_saved_loaded) {
        tm_set_opt_sys(TM_OPT_GROUP_BY_TYPE, g_saved.v[SV_GROUP_BY_TYPE]);
        tm_set_opt_sys(TM_OPT_UPDATE_SPEED_MS, g_saved.v[SV_UPDATE_SPEED_MS]);
        tm_set_opt_sys(TM_OPT_ALWAYS_ON_TOP, g_saved.v[SV_ALWAYS_ON_TOP]);
        tm_set_opt_sys(TM_OPT_SHOW_FULL_USER, g_saved.v[SV_SHOW_FULL_USER]);
        tm_set_opt_sys(TM_OPT_SHOW_ALL_HIST, g_saved.v[SV_SHOW_ALL_HIST]);
        tm_set_opt_sys(TM_OPT_MINIMIZE_ON_USE, g_saved.v[SV_MIN_ON_USE]);
        tm_set_opt_sys(TM_OPT_HIDE_MINIMIZED, g_saved.v[SV_HIDE_MIN]);
        tm_set_opt_sys(TM_OPT_SHOW_KERNEL_TIMES, g_saved.v[SV_SHOW_KERNEL_TIMES]);
        tm_set_opt_sys(TM_OPT_SHOW_LOGICAL_CPU, g_saved.v[SV_SHOW_LOGICAL_CPU]);
        tm_set_opt_sys(TM_OPT_PROC_SHOW_VALUES, g_saved.v[SV_SHOW_VALUES] ? 0 : 1);
        tm_set_opt_sys(TM_OPT_MEM_VALUES, g_saved.v[SV_MEM_VALUES]);
        tm_set_opt_sys(TM_OPT_DISK_VALUES, g_saved.v[SV_DISK_VALUES]);
        tm_set_opt_sys(TM_OPT_NET_VALUES, g_saved.v[SV_NET_VALUES]);
        tm_set_opt_sys(TM_OPT_PROC_COL_MASK, g_saved.v[SV_PROC_COL_MASK]);
        tm_set_opt_sys(TM_OPT_HIST_COL_MASK, g_saved.v[SV_HIST_COL_MASK]);
        tm_set_opt_sys(TM_OPT_STARTUP_COL_MASK, g_saved.v[SV_STARTUP_COL_MASK]);
        tm_set_opt_sys(TM_OPT_USER_COL_MASK, g_saved.v[SV_USER_COL_MASK]);
        tm_set_opt_sys(TM_OPT_SVC_COL_MASK, g_saved.v[SV_SVC_COL_MASK]);
        tm_set_opt_sys(TM_OPT_PROC_SORT_COL, g_saved.v[SV_SORT_BASE + 0]);
        tm_set_opt_sys(TM_OPT_PROC_SORT_ASC, g_saved.v[SV_SORT_BASE + 1]);
        tm_set_opt_sys(TM_OPT_DETAIL_SORT_COL, g_saved.v[SV_SORT_BASE + 2]);
        tm_set_opt_sys(TM_OPT_DETAIL_SORT_ASC, g_saved.v[SV_SORT_BASE + 3]);
        tm_set_opt_sys(TM_OPT_SVC_SORT_COL, g_saved.v[SV_SORT_BASE + 4]);
        tm_set_opt_sys(TM_OPT_SVC_SORT_ASC, g_saved.v[SV_SORT_BASE + 5]);
        tm_set_opt_sys(TM_OPT_STARTUP_SORT_COL, g_saved.v[SV_SORT_BASE + 6]);
        tm_set_opt_sys(TM_OPT_STARTUP_SORT_ASC, g_saved.v[SV_SORT_BASE + 7]);
        tm_set_opt_sys(TM_OPT_USER_SORT_COL, g_saved.v[SV_SORT_BASE + 8]);
        tm_set_opt_sys(TM_OPT_USER_SORT_ASC, g_saved.v[SV_SORT_BASE + 9]);
        tm_set_opt_sys(TM_OPT_HIST_SORT_COL, g_saved.v[SV_SORT_BASE + 10]);
        tm_set_opt_sys(TM_OPT_HIST_SORT_ASC, g_saved.v[SV_SORT_BASE + 11]);
    }
    if (cfg.open_run_new) atomic_store(&g_ext_run_new_seq, 1);

    int init_tab = cfg.tab;
    if (!cfg.tab_set && g_saved_loaded) init_tab = (int)g_saved.v[SV_DEFAULT_TAB];

    uint64_t flags = 0;
    if (cfg.opaque) flags |= TM_INIT_OPAQUE;
    if (cfg.nav_open) flags |= TM_INIT_NAV_OPEN;
    if (cfg.headless) flags |= TM_INIT_HEADLESS;
    flags |= ((uint64_t)(init_tab & 0xFF)) << TM_INIT_TAB_SHIFT;
    flags |= ((uint64_t)(cfg.sub & 0xFFFF)) << TM_INIT_SUB_SHIFT;
    return flags;
}

void tm_shutdown(void) {
    persist_settings();
    tm_sys_stop();
    tm_meta_stop();
    remove_tray_icon();
    AcquireSRWLockExclusive(&g_ui_lock);
    if (g_app_icon_small) { DestroyIcon(g_app_icon_small); g_app_icon_small = NULL; }
    if (g_app_icon_big) { DestroyIcon(g_app_icon_big); g_app_icon_big = NULL; }
    ReleaseSRWLockExclusive(&g_ui_lock);
    if (tm_mock_active()) tm_mock_free();
    HWND hwnd = tm_win_hwnd();
    if (hwnd && atomic_exchange(&g_subclassed, 0)) {
        if (IsWindow(hwnd)) RemoveWindowSubclass(hwnd, tm_subclass_proc, 1);
    }
    atomic_store(&g_hwnd, 0);
    atomic_store(&g_host, 0);
    if (g_mutex) {
        CloseHandle(g_mutex);
        g_mutex = NULL;
    }
}

// ---------------------------------------------------------------------------
// tm_get_i64 / tm_set_opt / tm_action
// ---------------------------------------------------------------------------
static int hover_button(int mx, int my) {
    int ww = atomic_load_explicit(&g_win_w_pt, memory_order_relaxed);
    if (mx < 0 || my < 0 || my >= 32) return 0;
    const double rpad = (double)TM_CAPTION_RPAD;
    double left = (double)ww - (double)TM_CAPTION_W_PT - rpad;
    double right = (double)ww - rpad;
    if ((double)mx < left || (double)mx >= right) return 0;
    double rel = right - (double)mx;
    int idx;
    if (rel <= (double)TM_CAPTION_BTN_W) idx = 2;
    else if (rel <= (double)(TM_CAPTION_BTN_W * 2)) idx = 1;
    else idx = 0;
    return 1 << idx; // bit0=min, bit1=max, bit2=close
}

int64_t tm_get_i64(uint32_t cat, uint32_t a, uint32_t b) {
    switch (cat) {
        case TM_I_WIN_MAXIMIZED: return (int64_t)atomic_load(&g_maximized);
        case TM_I_WIN_W_PT: return (int64_t)atomic_load(&g_win_w_pt);
        case TM_I_WIN_H_PT: return (int64_t)atomic_load(&g_win_h_pt);
        case TM_I_RCLICK_SEQ: return atomic_load(&g_rclick_seq);
        case TM_I_RCLICK_X: return (int64_t)atomic_load(&g_rclick_x);
        case TM_I_RCLICK_Y: return (int64_t)atomic_load(&g_rclick_y);
        case TM_I_DBLCLICK_SEQ: return atomic_load(&g_dblclick_seq);
        case TM_I_DBLCLICK_X: return (int64_t)atomic_load(&g_dblclick_x);
        case TM_I_DBLCLICK_Y: return (int64_t)atomic_load(&g_dblclick_y);
        case TM_I_ACCENT_RGB: {
            // Mock mode: 513 is the captured accent override (0 = default slate -> #9EABAE).
            if (tm_mock_active()) return tm_mock_get_i64(513, 0, 0);
            uint32_t acc = (uint32_t)atomic_load(&g_accent_rgb);
            // Default Windows slate accent -> 0 so theme.blood uses #9EABAE (matching Taskmgr.exe).
            if (acc == 0x8FA1ABu) return 0;
            return (int64_t)acc;
        }
        case TM_I_DARK_MODE: return (int64_t)atomic_load(&g_dark_mode);
        case TM_I_OS_BUILD: return (int64_t)atomic_load(&g_os_build);
        case TM_I_DPI_PERCENT: {
            int spct = scale_percent();
            if (spct > 0) return (int64_t)spct;
            int dpi = window_dpi(tm_win_hwnd());
            if (dpi < 48) dpi = 96;
            return (int64_t)MulDiv(dpi, 100, 96);
        }
        case TM_I_SCROLL_WHEEL_SEQ: return atomic_load(&g_wheel_seq);
        case TM_I_SCROLL_WHEEL_DY: return atomic_load(&g_wheel_dy);
        case TM_I_HWHEEL_SEQ: return atomic_load(&g_hwheel_seq);
        case TM_I_HWHEEL_DX: return atomic_load(&g_hwheel_dx);
        case TM_I_MOUSE_X: return (int64_t)atomic_load(&g_mouse_x);
        case TM_I_MOUSE_Y: return (int64_t)atomic_load(&g_mouse_y);
        case TM_I_EXT_TAB_SEQ: return atomic_load(&g_ext_tab_seq);
        case TM_I_EXT_TAB_VAL: return (int64_t)atomic_load(&g_ext_tab_val);
        case TM_I_EXT_SUB_VAL: return (int64_t)atomic_load(&g_ext_sub_val);
        case TM_I_IS_ELEVATED: return (int64_t)atomic_load(&g_elevated);
        case TM_I_ALWAYS_ON_TOP: return (int64_t)atomic_load(&g_always_on_top);
        case TM_I_HOVER_MIN:
        case TM_I_HOVER_MAX:
        case TM_I_HOVER_CLOSE: {
            int h = hover_button(atomic_load(&g_mouse_x), atomic_load(&g_mouse_y));
            if (cat == TM_I_HOVER_MIN) return (h & 1) ? 1 : 0;
            if (cat == TM_I_HOVER_MAX) return (h & 2) ? 1 : 0;
            return (h & 4) ? 1 : 0;
        }
        case TM_I_KEY_SEQ: return atomic_load(&g_key_seq);
        case TM_I_KEY_CODE: {
            uint32_t tail = atomic_load_explicit(&g_key_tail, memory_order_relaxed);
            uint32_t head = atomic_load_explicit(&g_key_head, memory_order_acquire);
            if (tail == head) return -1;
            int32_t code = atomic_load_explicit(&g_key_ring[tail & 63u], memory_order_relaxed);
            atomic_store_explicit(&g_key_tail, tail + 1u, memory_order_release);
            return (int64_t)code;
        }
        case TM_I_EXT_TAB_VALID: return (int64_t)atomic_load(&g_ext_tab_valid);
        case TM_I_EXT_SUB_VALID: return (int64_t)atomic_load(&g_ext_sub_valid);
        case TM_I_TRAY_OPT_SEQ: return atomic_load(&g_tray_opt_seq);
        case TM_I_CTRL_HELD: return (int64_t)atomic_load(&g_ctrl_held);
        case TM_I_EXT_RUN_NEW_SEQ: return atomic_load(&g_ext_run_new_seq);
        case TM_I_EXT_NAV_VALID: return (int64_t)atomic_load(&g_ext_nav_valid);
        case TM_I_EXT_NAV_VAL: return (int64_t)atomic_load(&g_ext_nav_val);
        case TM_I_LAST_MSG_SEQ: return atomic_load(&g_last_msg_seq);
        case TM_I_LAST_MSG_IS_ERR: return (int64_t)atomic_load(&g_last_msg_is_err);
        case TM_I_LBTN_DOWN: return (int64_t)atomic_load(&g_lbtn_down);
        case TM_I_DETAIL_ROW_IDX:
        case TM_I_SVC_ROW_IDX_PID:
            return tm_get_i64_sys(cat, a, b);
        case TM_I_SAVED_OPT: return settings_get_i64(a);
        case TM_I_ICON_DIRTY_COUNT:
            return (int64_t)(tm_mock_active() ? tm_mock_icon_rev(0) : tm_meta_icon_rev(0));
        case TM_I_ICON_REV:
            return (int64_t)(tm_mock_active() ? tm_mock_icon_rev(a) : tm_meta_icon_rev(a));
        default: break;
    }
    if (cat >= 500u && cat <= 520u) {
        return tm_mock_active() ? tm_mock_get_i64(cat, a, b) : 0;
    }
    if (cat >= TM_I_AFFINITY_MASK && cat <= TM_I_WAIT_CHAIN_DEADLOCK) {
        if (tm_mock_active()) return tm_mock_get_i64(cat, a, b);
        return tm_actions_get_i64(cat, a, b);
    }
    return tm_get_i64_sys(cat, a, b);
}

void tm_set_opt(uint32_t key, int64_t val) {
    bool changed = saved_mirror_opt(key, val);
    switch (key) {
        case TM_OPT_SEARCH_X:
            atomic_store(&g_search_x, (int)val);
            break;
        case TM_OPT_SEARCH_W:
            atomic_store(&g_search_w, (int)val);
            break;
        case TM_OPT_SEARCH_VISIBLE:
            atomic_store(&g_search_visible, val ? 1 : 0);
            break;
        case TM_OPT_TEXT_FOCUSED:
            atomic_store(&g_text_focused, val ? 1 : 0);
            break;
        case TM_OPT_ALWAYS_ON_TOP: {
            int on = val ? 1 : 0;
            int old = atomic_exchange(&g_always_on_top, on);
            if (old != on) changed = true;
            HWND hwnd = tm_win_hwnd();
            if (hwnd) {
                SetWindowPos(hwnd, on ? HWND_TOPMOST : HWND_NOTOPMOST, 0, 0, 0, 0,
                             SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
            }
            break;
        }
        case TM_OPT_MINIMIZE_ON_USE: {
            int on = val ? 1 : 0;
            int old = atomic_exchange(&g_min_on_use, on);
            if (old != on) changed = true;
            break;
        }
        case TM_OPT_HIDE_MINIMIZED: {
            int on = val ? 1 : 0;
            int old = atomic_exchange(&g_hide_minimized, on);
            if (old != on) changed = true;
            break;
        }
        case TM_OPT_RESIZE_CURSOR:
            atomic_store(&g_resize_cursor, val ? 1 : 0);
            break;
        default:
            break;
    }
    if (changed) persist_settings();
    if (tm_mock_active()) tm_mock_set_opt(key, val);
    else tm_set_opt_sys(key, val);
}

int64_t tm_action(uint32_t act, uint64_t a, uint64_t b, const uint8_t *text, uint64_t len) {
    HWND hwnd = tm_win_hwnd();
    switch (act) {
        case TM_ACT_WIN_MIN:
            if (!hwnd) return 0;
            tm_minimize_window(hwnd);
            return 1;
        case TM_ACT_WIN_MAX:
            if (!hwnd) return 0;
            ShowWindow(hwnd, IsZoomed(hwnd) ? SW_RESTORE : SW_MAXIMIZE);
            return 1;
        case TM_ACT_WIN_CLOSE:
            if (!hwnd) return 0;
            PostMessageW(hwnd, WM_CLOSE, 0, 0);
            return 1;
        default:
            if (tm_mock_active() && act >= 10u) return tm_mock_action(act, a, b, text, len);
            return tm_action_sys(act, a, b, text, len);
    }
}

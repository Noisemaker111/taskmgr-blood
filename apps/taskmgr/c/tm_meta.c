// tm_meta.c - icon slot table, procedural built-in icons, HICON extraction,
// and background process metadata cache for the Blood Task Manager.
#include "tm_internal.h"

#include <objbase.h>
#include <shellapi.h>
#include <shobjidl.h>
#include <winver.h>
#include <math.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

// ============================================================================
// Mock overlay hook (tm_mock.c / tm_mock.h, Agent 1A)
// ============================================================================
// tm_mock.h may not exist in standalone builds; fall back to the frozen
// prototypes so this translation unit always compiles and links once the mock
// implementation is present.
#if defined(__has_include)
#  if __has_include("tm_mock.h")
#    include "tm_mock.h"
#    define TM_MOCK_HEADER_PRESENT 1
#  endif
#endif
#ifndef TM_MOCK_HEADER_PRESENT
extern bool tm_mock_active(void);
extern uint64_t tm_mock_get_icon(uint32_t slot, uint8_t *out, uint64_t cap);
extern uint32_t tm_mock_icon_rev(uint32_t slot);
#endif

// ============================================================================
// Constants / types
// ============================================================================

#define TM_ICON_DIM        24
#define TM_ICON_PIXELS     (TM_ICON_DIM * TM_ICON_DIM)
#define TM_ICON_BYTES      (TM_ICON_PIXELS * 4)
#define TM_HICON_MAX       64
#define TM_WAKE_MS         33u

#define TM_META_CAP        1024u
#define TM_META_QUEUE_CAP  512u
#define TM_VER_CACHE_CAP   128u
#define TM_ICON_FAIL_CAP   256u
#define TM_ICON_FAIL_TTL_MS 30000ULL

typedef struct {
    _Atomic uint32_t rev;
    uint32_t reserved;
    uint64_t path_hash;
    _Atomic uint64_t last_used;
    uint8_t px[TM_ICON_BYTES];
} TmIconSlot;

// Compact process metadata entry (~1.3 KB) stored in a heap-allocated,
// lazily-allocated open-addressed hash table instead of a large static BSS.
typedef struct {
    uint32_t pid;
    uint32_t icon_slot;
    uint32_t exe_icon_slot;
    uint32_t gen;
    uint8_t used;
    uint8_t ready;
    uint8_t queued;
    uint8_t cmd_state; // 0 = command line not fetched, 1 = fetched
    uint64_t last_touch; // insertion/reclaim age (g_meta_clock tick)
    char desc[96];
    char pub[64];
    wchar_t path_w[520];
    char path[260];
    char cmd[1024];
    char arch[12];
    char exe[96];
    char pkg[96];
    char pkg_desc[96];
} TmProcMeta;

typedef struct {
    uint32_t pid;
    uint32_t gen;
} TmQueueItem;

typedef struct {
    uint64_t hash;
    bool valid;
    char desc[96];
    char pub[64];
} TmVerCacheEntry;

static TmIconSlot g_icon_slots[TM_ICON_SLOTS];
static SRWLOCK g_icon_lock = SRWLOCK_INIT;
static uint32_t g_icon_next = TM_ICON_FIRST_PROC;
static _Atomic uint64_t g_lru_clock = 0;
// Global monotonic icon generation. Any write/eviction/update to any icon slot
// (including the built-in slots 1 and 2) increments this. Slot 0 of
// tm_meta_icon_rev() returns this value so the UI can poll one atomic instead
// of all 200 slots every frame.
static _Atomic uint32_t g_icon_gen = 1;
// Negative cache of path hashes whose icon extraction failed (0 = empty).
// Entries expire after TM_ICON_FAIL_TTL_MS so transient failures retry.
typedef struct {
    uint64_t hash;
    uint64_t ts_ms;
} TmIconFailEntry;
static TmIconFailEntry g_icon_fail[TM_ICON_FAIL_CAP];

static TmProcMeta *g_meta = NULL;
static SRWLOCK g_meta_lock = SRWLOCK_INIT;
static TmQueueItem g_queue[TM_META_QUEUE_CAP];
static uint32_t g_q_head = 0;
static uint32_t g_q_tail = 0;
static uint32_t g_q_count = 0;
static uint64_t g_meta_clock = 0; // protected by g_meta_lock

static TmVerCacheEntry *g_ver_cache = NULL;

static atomic_int g_started = 0;
static atomic_bool g_stop = false;
static HANDLE g_meta_thread = NULL;
static HANDLE g_meta_event = NULL;

typedef struct TmUwpEntry { char name[128]; wchar_t aumid[256]; uint32_t icon_slot; } TmUwpEntry;
static SRWLOCK g_uwp_lock = SRWLOCK_INIT;
static TmUwpEntry g_uwp_list[160];
static uint32_t g_uwp_count = 0;
static uint32_t g_uwp_icon_cursor = 0;
static atomic_bool g_uwp_enum_done = false;
static atomic_bool g_uwp_priority = false;

// ============================================================================
// Small math / string helpers
// ============================================================================

static float clampf(float v, float lo, float hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

static float lerpf(float a, float b, float t) {
    return a + (b - a) * t;
}

static double dmin(double a, double b) { return a < b ? a : b; }
static double dmax(double a, double b) { return a > b ? a : b; }
static double clampd(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}

#define C255(v) ((float)(v) / 255.0f)

static void copy_z(char *dst, size_t cap, const char *src) {
    if (!dst || cap == 0) return;
    if (!src) {
        dst[0] = 0;
        return;
    }
    size_t n = strlen(src);
    if (n >= cap) n = cap - 1;
    memcpy(dst, src, n);
    dst[n] = 0;
}

static size_t wlen_bounded(const wchar_t *s, size_t max) {
    size_t n = 0;
    if (!s) return 0;
    while (n < max && s[n]) n++;
    return n;
}

static bool weq(const wchar_t *a, const wchar_t *b) {
    if (!a || !b) return a == b;
    while (*a && *b) {
        if (*a != *b) return false;
        a++;
        b++;
    }
    return *a == *b;
}

static bool ascii_ieq(const char *a, const char *b) {
    if (!a || !b) return a == b;
    while (*a && *b) {
        char ca = *a++;
        char cb = *b++;
        if (ca >= 'A' && ca <= 'Z') ca += 32;
        if (cb >= 'A' && cb <= 'Z') cb += 32;
        if (ca != cb) return false;
    }
    return *a == *b;
}

static void trim_inplace(char *s) {
    if (!s) return;
    size_t n = strlen(s);
    while (n > 0 && (unsigned char)s[n - 1] <= ' ') s[--n] = 0;
    size_t start = 0;
    while (s[start] && (unsigned char)s[start] <= ' ') start++;
    if (start > 0) memmove(s, s + start, n - start + 1);
}

// UTF-16 -> UTF-8 (NUL-terminated, truncated on a code point boundary when needed).
static void w2u(const wchar_t *ws, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (!ws) return;
    int wlen = (int)wlen_bounded(ws, 65536);
    if (wlen <= 0) return;
    int n = WideCharToMultiByte(CP_UTF8, 0, ws, wlen, out, (int)(cap - 1), NULL, NULL);
    while (n <= 0 && wlen > 1) {
        wlen--;
        n = WideCharToMultiByte(CP_UTF8, 0, ws, wlen, out, (int)(cap - 1), NULL, NULL);
    }
    if (n <= 0) {
        out[0] = 0;
        return;
    }
    if ((size_t)n > cap - 1) n = (int)(cap - 1);
    out[n] = 0;
}

static void *load_proc_once(_Atomic(void *) *slot, HMODULE mod, const char *name) {
    void *p = atomic_load(slot);
    if (p) return p == (void *)(intptr_t)-1 ? NULL : p;
    void *q = NULL;
    if (mod) q = (void *)GetProcAddress(mod, name);
    atomic_store(slot, q ? q : (void *)(intptr_t)-1);
    return q;
}

// Case-insensitive FNV-1a 64-bit hash over the normalized wide path.
static uint64_t hash_path_w(const wchar_t *path) {
    uint64_t h = 14695981039346656037ULL;
    if (!path) return h;
    for (const wchar_t *p = path; *p; p++) {
        uint32_t c = (uint32_t)*p;
        if (c >= 'A' && c <= 'Z') c += 32;
        else if (c == '/') c = '\\';
        h ^= (uint64_t)(c & 0xFFu);
        h *= 1099511628211ULL;
        h ^= (uint64_t)((c >> 8) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

// Bump the global icon generation (monotonic, never 0).
static void icon_gen_bump(void) {
    uint32_t g = atomic_fetch_add_explicit(&g_icon_gen, 1u, memory_order_acq_rel) + 1u;
    if (g == 0u) atomic_fetch_add_explicit(&g_icon_gen, 1u, memory_order_acq_rel);
}

// Case-insensitive (ASCII) substring search in a wide string.
static const wchar_t *find_ci_w(const wchar_t *hay, const wchar_t *needle) {
    if (!hay || !needle || !needle[0]) return NULL;
    size_t nl = wlen_bounded(needle, 4096);
    for (const wchar_t *p = hay; *p; p++) {
        size_t i = 0;
        while (i < nl && p[i]) {
            wchar_t a = p[i];
            wchar_t b = needle[i];
            if (a >= L'A' && a <= L'Z') a += 32;
            if (b >= L'A' && b <= L'Z') b += 32;
            if (a != b) break;
            i++;
        }
        if (i == nl) return p;
    }
    return NULL;
}

static void lower_copy_ascii(char *dst, size_t cap, const wchar_t *src) {
    if (!dst || cap == 0) return;
    size_t j = 0;
    if (src) {
        for (size_t i = 0; src[i] && j + 1 < cap; i++) {
            wchar_t c = src[i];
            if (c >= L'A' && c <= L'Z') c += 32;
            dst[j++] = (c > 0 && c < 128) ? (char)c : '?';
        }
    }
    dst[j] = 0;
}

// Negative icon cache lookup/insert (caller holds g_icon_lock).
static bool icon_fail_has_locked(uint64_t hash) {
    if (hash == 0) hash = 1;
    uint64_t now = GetTickCount64();
    size_t idx = (size_t)(hash ^ (hash >> 32)) & (TM_ICON_FAIL_CAP - 1u);
    for (size_t i = 0; i < TM_ICON_FAIL_CAP; i++) {
        const TmIconFailEntry *e = &g_icon_fail[(idx + i) & (TM_ICON_FAIL_CAP - 1u)];
        if (e->hash == 0) return false;
        if (e->hash == hash) {
            if (now - e->ts_ms >= TM_ICON_FAIL_TTL_MS) return false; // expired: retry
            return true;
        }
    }
    return false;
}

static void icon_fail_add_locked(uint64_t hash) {
    if (hash == 0) hash = 1;
    uint64_t now = GetTickCount64();
    size_t idx = (size_t)(hash ^ (hash >> 32)) & (TM_ICON_FAIL_CAP - 1u);
    size_t best_idx = idx;
    uint64_t best_ts = UINT64_MAX;
    for (size_t i = 0; i < TM_ICON_FAIL_CAP; i++) {
        size_t k = (idx + i) & (TM_ICON_FAIL_CAP - 1u);
        TmIconFailEntry *e = &g_icon_fail[k];
        if (e->hash == 0 || e->hash == hash || now - e->ts_ms >= TM_ICON_FAIL_TTL_MS) {
            e->hash = hash;
            e->ts_ms = now;
            return;
        }
        if (e->ts_ms < best_ts) { best_ts = e->ts_ms; best_idx = k; }
    }
    g_icon_fail[best_idx].hash = hash; // table full: overwrite oldest entry
    g_icon_fail[best_idx].ts_ms = now;
}

// ============================================================================
// Built-in procedural icons (straight RGBA8, 24x24)
// ============================================================================

static float sd_round_box(float px, float py, float hw, float hh, float rad) {
    float qx = fabsf(px) - (hw - rad);
    float qy = fabsf(py) - (hh - rad);
    float ox = qx > 0.0f ? qx : 0.0f;
    float oy = qy > 0.0f ? qy : 0.0f;
    float inner = qx > qy ? qx : qy;
    if (inner > 0.0f) inner = 0.0f;
    return sqrtf(ox * ox + oy * oy) + inner - rad;
}

// Heartbeat polyline in 24x24 pixel coordinates.
static const float TM_LOGO_WAVE[][2] = {
    {  2.5f, 13.0f },
    {  6.5f, 13.0f },
    {  8.3f, 15.0f },
    { 12.2f,  7.0f },
    { 16.0f, 16.0f },
    { 18.5f, 11.0f },
    { 19.6f, 13.0f },
    { 21.5f, 13.0f },
};
#define TM_LOGO_WAVE_N (sizeof(TM_LOGO_WAVE) / sizeof(TM_LOGO_WAVE[0]))

static float logo_wave_y(float x) {
    if (x <= TM_LOGO_WAVE[0][0] || x >= TM_LOGO_WAVE[TM_LOGO_WAVE_N - 1][0]) return 13.0f;
    for (size_t i = 0; i + 1 < TM_LOGO_WAVE_N; i++) {
        float ax = TM_LOGO_WAVE[i][0], ay = TM_LOGO_WAVE[i][1];
        float bx = TM_LOGO_WAVE[i + 1][0], by = TM_LOGO_WAVE[i + 1][1];
        if (x <= bx) {
            float t = (x - ax) / (bx - ax);
            return ay + (by - ay) * t;
        }
    }
    return 13.0f;
}

static float logo_dist_to_wave(float x, float y) {
    float best = 1e9f;
    for (size_t i = 0; i + 1 < TM_LOGO_WAVE_N; i++) {
        float ax = TM_LOGO_WAVE[i][0], ay = TM_LOGO_WAVE[i][1];
        float bx = TM_LOGO_WAVE[i + 1][0], by = TM_LOGO_WAVE[i + 1][1];
        float dx = bx - ax, dy = by - ay;
        float len2 = dx * dx + dy * dy;
        float t = len2 > 0.0f ? ((x - ax) * dx + (y - ay) * dy) / len2 : 0.0f;
        if (t < 0.0f) t = 0.0f;
        else if (t > 1.0f) t = 1.0f;
        float qx = ax + dx * t - x;
        float qy = ay + dy * t - y;
        float d2 = qx * qx + qy * qy;
        if (d2 < best) best = d2;
    }
    return sqrtf(best);
}

// Returns premultiplied RGBA for one sample in pixel coordinates (0..24).
static void app_logo_sample(float x, float y, float *out_r, float *out_g, float *out_b, float *out_a) {
    float sd = sd_round_box(x - 12.0f, y - 12.0f, 11.0f, 9.0f, 3.0f);
    float cov = clampf(0.5f - sd, 0.0f, 1.0f);
    if (cov <= 0.0f) {
        *out_r = 0.0f; *out_g = 0.0f; *out_b = 0.0f; *out_a = 0.0f;
        return;
    }

    // Rich vertical Windows 11 blue gradient: #0078D4 (top) -> #005A9E (bottom).
    float tg = clampf((y - 3.0f) / 18.0f, 0.0f, 1.0f);
    float cr = 0.0f;
    float cg = lerpf(C255(120), C255(90), tg);
    float cb = lerpf(C255(212), C255(158), tg);

    // Gentle gloss near the top edge.
    float gloss = clampf((8.0f - y) / 8.0f, 0.0f, 1.0f) * 0.06f;
    cr = lerpf(cr, 1.0f, gloss);
    cg = lerpf(cg, 1.0f, gloss);
    cb = lerpf(cb, 1.0f, gloss);

    // Subtle 1px rim: #2899F5.
    float inner = clampf(0.5f - (sd + 1.05f), 0.0f, 1.0f);
    float rim = (1.0f - inner) * 0.82f;
    cr = lerpf(cr, C255(40), rim);
    cg = lerpf(cg, C255(153), rim);
    cb = lerpf(cb, C255(245), rim);

    // Soft semi-transparent #4CC2FF fill below the waveform.
    float wy = logo_wave_y(x);
    if (y > wy) {
        float depth = clampf(1.0f - (y - wy) / 20.0f, 0.35f, 1.0f);
        float fa = 0.34f * depth;
        cr = lerpf(cr, C255(76), fa);
        cg = lerpf(cg, C255(194), fa);
        cb = lerpf(cb, C255(255), fa);
    }

    // Crisp lighter-blue heartbeat stroke (#50E6FF) with a soft glow.
    float d = logo_dist_to_wave(x, y);
    float half_w = 0.80f;
    float gap = d - half_w;
    if (gap < 0.0f) gap = 0.0f;
    if (gap < 3.0f) {
        float u = 1.0f - gap / 3.0f;
        float glow = u * u * u * 0.45f;
        cr = lerpf(cr, C255(76), glow);
        cg = lerpf(cg, C255(194), glow);
        cb = lerpf(cb, C255(255), glow);
    }
    float stroke = clampf(0.5f + half_w - d, 0.0f, 1.0f);
    if (stroke > 0.0f) {
        float core = clampf(1.0f - d / half_w, 0.0f, 1.0f);
        float sr = lerpf(C255(80), C255(176), core * 0.55f);
        float sg = lerpf(C255(230), C255(247), core * 0.55f);
        float sb = 1.0f;
        cr = lerpf(cr, sr, stroke);
        cg = lerpf(cg, sg, stroke);
        cb = lerpf(cb, sb, stroke);
    }

    *out_r = clampf(cr, 0.0f, 1.0f) * cov;
    *out_g = clampf(cg, 0.0f, 1.0f) * cov;
    *out_b = clampf(cb, 0.0f, 1.0f) * cov;
    *out_a = cov;
}

static void render_app_logo(uint8_t *out) {
    enum { SS = 4 };
    const float inv_ss = 1.0f / (float)SS;
    const float inv_n = 1.0f / (float)(SS * SS);
    for (int py = 0; py < TM_ICON_DIM; py++) {
        for (int px = 0; px < TM_ICON_DIM; px++) {
            float ar = 0.0f, ag = 0.0f, ab = 0.0f, aa = 0.0f;
            for (int sy = 0; sy < SS; sy++) {
                for (int sx = 0; sx < SS; sx++) {
                    float x = (float)px + ((float)sx + 0.5f) * inv_ss;
                    float y = (float)py + ((float)sy + 0.5f) * inv_ss;
                    float r, g, b, a;
                    app_logo_sample(x, y, &r, &g, &b, &a);
                    ar += r; ag += g; ab += b; aa += a;
                }
            }
            uint8_t *p = out + ((size_t)py * TM_ICON_DIM + px) * 4;
            float a = aa * inv_n;
            if (a <= 0.0001f) {
                p[0] = 0; p[1] = 0; p[2] = 0; p[3] = 0;
                continue;
            }
            float r = (ar * inv_n) / a;
            float g = (ag * inv_n) / a;
            float b = (ab * inv_n) / a;
            p[0] = (uint8_t)(clampf(r * 255.0f + 0.5f, 0.0f, 255.0f));
            p[1] = (uint8_t)(clampf(g * 255.0f + 0.5f, 0.0f, 255.0f));
            p[2] = (uint8_t)(clampf(b * 255.0f + 0.5f, 0.0f, 255.0f));
            p[3] = (uint8_t)(clampf(a * 255.0f + 0.5f, 0.0f, 255.0f));
        }
    }
}

static void put_px(uint8_t *rgba, int x, int y, uint8_t r, uint8_t g, uint8_t b, uint8_t a) {
    if (x < 0 || y < 0 || x >= TM_ICON_DIM || y >= TM_ICON_DIM) return;
    uint8_t *p = rgba + ((size_t)y * TM_ICON_DIM + x) * 4;
    p[0] = r; p[1] = g; p[2] = b; p[3] = a;
}

// Exact Windows 11 default miniature application window (16x16 @ 1x = 24x24 @ 1.5x):
// sharp 1px #8B959E frame (x=2..21, y=4..20), bright #0078D4 titlebar (y=5..8)
// with tiny white titlebar pixels, #FFFFFF interior with #F0F0F0 bottom edge.
static void render_default_exe(uint8_t *out) {
    memset(out, 0, TM_ICON_BYTES);
    const int x0 = 2, x1 = 21, y0 = 4, y1 = 20;
    for (int y = y0; y <= y1; y++) {
        for (int x = x0; x <= x1; x++) {
            uint8_t r, g, b;
            if (x == x0 || x == x1 || y == y0 || y == y1) {
                // Crisp 1px frame #8B959E.
                r = 0x8B; g = 0x95; b = 0x9E;
            } else if (y <= y0 + 4) {
                // Bright blue titlebar #0078D4 (y=5..8).
                r = 0x00; g = 0x78; b = 0xD4;
                if (y == y0 + 4) { r = 0x00; g = 0x70; b = 0xCC; }
            } else if (y >= y1 - 1) {
                r = 0xF0; g = 0xF0; b = 0xF0;
            } else {
                r = 0xFF; g = 0xFF; b = 0xFF;
            }
            put_px(out, x, y, r, g, b, 0xFF);
        }
    }
    // Tiny white titlebar pixels (minimize / maximize / close glyph hints).
    put_px(out, 14, 6, 0xFF, 0xFF, 0xFF, 0xFF);
    put_px(out, 17, 6, 0xFF, 0xFF, 0xFF, 0xFF);
    put_px(out, 20, 6, 0xFF, 0xFF, 0xFF, 0xFF);
}

// ============================================================================
// HICON -> 24x24 straight RGBA8 extraction
// ============================================================================

static bool read_mask_bits(HBITMAP hbm_mask, int size, uint8_t *out_mask) {
    // out_mask[y * size + x] = 1 when the AND mask bit is set (transparent).
    HDC dc = CreateCompatibleDC(NULL);
    if (!dc) return false;
    BITMAPINFO bmi;
    memset(&bmi, 0, sizeof bmi);
    bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth = size;
    bmi.bmiHeader.biHeight = size; // bottom-up from GetDIBits
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;
    uint8_t buf[TM_HICON_MAX * TM_HICON_MAX * 4];
    memset(buf, 0, sizeof buf);
    int rows = GetDIBits(dc, hbm_mask, 0, (UINT)size, buf, &bmi, DIB_RGB_COLORS);
    DeleteDC(dc);
    if (rows == 0) return false;
    for (int y = 0; y < size; y++) {
        int sy = size - 1 - y;
        for (int x = 0; x < size; x++) {
            const uint8_t *p = buf + ((size_t)sy * size + x) * 4;
            out_mask[(size_t)y * size + x] = (p[0] | p[1] | p[2] | p[3]) ? 1 : 0;
        }
    }
    return true;
}

// Draws hicon into a cleared top-down 32-bit DIB of size x size, fixes up legacy
// alpha-less icons via the monochrome mask, un-premultiplies, and writes straight RGBA8.
static bool hicon_to_straight_rgba(HICON hicon, int size, uint8_t *rgba) {
    if (!hicon || size <= 0 || size > TM_HICON_MAX) return false;
    bool ok = false;
    HDC hdc = CreateCompatibleDC(NULL);
    if (!hdc) return false;

    BITMAPINFO bmi;
    memset(&bmi, 0, sizeof bmi);
    bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth = size;
    bmi.bmiHeader.biHeight = -size; // top-down
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;

    void *bits = NULL;
    HBITMAP hbm = CreateDIBSection(hdc, &bmi, DIB_RGB_COLORS, &bits, NULL, 0);
    if (!hbm || !bits) {
        if (hbm) DeleteObject(hbm);
        DeleteDC(hdc);
        return false;
    }

    const size_t nbytes = (size_t)size * (size_t)size * 4;
    memset(bits, 0, nbytes);
    HGDIOBJ old = SelectObject(hdc, hbm);
    BOOL drew = DrawIconEx(hdc, 0, 0, hicon, size, size, 0, NULL, DI_NORMAL);
    GdiFlush();
    SelectObject(hdc, old);

    if (drew) {
        uint8_t bgra[TM_HICON_MAX * TM_HICON_MAX * 4];
        memcpy(bgra, bits, nbytes);

        bool any_alpha = false;
        for (size_t i = 0; i + 3 < nbytes; i += 4) {
            if (bgra[i + 3] != 0) { any_alpha = true; break; }
        }

        if (!any_alpha) {
            // Legacy icon: synthesize alpha from the AND mask.
            uint8_t mask[TM_HICON_MAX * TM_HICON_MAX];
            bool mask_ok = false;
            ICONINFO ii;
            if (GetIconInfo(hicon, &ii)) {
                bool has_color = ii.hbmColor != NULL;
                if (ii.hbmColor) DeleteObject(ii.hbmColor);
                if (ii.hbmMask) {
                    if (has_color) mask_ok = read_mask_bits(ii.hbmMask, size, mask);
                    DeleteObject(ii.hbmMask);
                }
            }
            for (int i = 0; i < size * size; i++) {
                uint8_t *p = bgra + (size_t)i * 4;
                bool has_rgb = (p[0] | p[1] | p[2]) != 0;
                if (mask_ok) p[3] = (mask[i] == 0 || has_rgb) ? 255 : 0;
                else p[3] = has_rgb ? 255 : 0;
            }
        } else {
            // DrawIconEx leaves premultiplied alpha on a cleared black DIB -> un-premultiply.
            for (int i = 0; i < size * size; i++) {
                uint8_t *p = bgra + (size_t)i * 4;
                unsigned a = p[3];
                if (a == 0) {
                    p[0] = 0; p[1] = 0; p[2] = 0;
                } else if (a < 255) {
                    p[0] = (uint8_t)((unsigned)p[0] * 255u + a / 2u > 255u * a ? 255u : ((unsigned)p[0] * 255u + a / 2u) / a);
                    p[1] = (uint8_t)((unsigned)p[1] * 255u + a / 2u > 255u * a ? 255u : ((unsigned)p[1] * 255u + a / 2u) / a);
                    p[2] = (uint8_t)((unsigned)p[2] * 255u + a / 2u > 255u * a ? 255u : ((unsigned)p[2] * 255u + a / 2u) / a);
                }
            }
        }

        bool any_pixel = false;
        for (int i = 0; i < size * size; i++) {
            const uint8_t *p = bgra + (size_t)i * 4;
            uint8_t a = p[3];
            if (a != 0) any_pixel = true;
            rgba[(size_t)i * 4 + 0] = a ? p[2] : 0;
            rgba[(size_t)i * 4 + 1] = a ? p[1] : 0;
            rgba[(size_t)i * 4 + 2] = a ? p[0] : 0;
            rgba[(size_t)i * 4 + 3] = a;
        }
        ok = any_pixel;
    }

    DeleteObject(hbm);
    DeleteDC(hdc);
    return ok;
}

static bool icon_has_pixels(const uint8_t *rgba, int n) {
    int count = n * n;
    for (int i = 0; i < count; i++) {
        if (rgba[(size_t)i * 4 + 3] != 0) return true;
    }
    return false;
}

// Area-average downscale in premultiplied space, written back as straight RGBA8.
static void area_downsample_rgba(const uint8_t *src, int sn, uint8_t *dst, int dn) {
    const double sc = (double)sn / (double)dn;
    for (int dy = 0; dy < dn; dy++) {
        double sy0 = dy * sc, sy1 = (dy + 1) * sc;
        int iy0 = (int)sy0;
        int iy1 = (int)ceil(sy1);
        if (iy0 < 0) iy0 = 0;
        if (iy1 > sn) iy1 = sn;
        for (int dx = 0; dx < dn; dx++) {
            double sx0 = dx * sc, sx1 = (dx + 1) * sc;
            int ix0 = (int)sx0;
            int ix1 = (int)ceil(sx1);
            if (ix0 < 0) ix0 = 0;
            if (ix1 > sn) ix1 = sn;
            double ar = 0.0, ag = 0.0, ab = 0.0, aa = 0.0, ws = 0.0;
            for (int sy = iy0; sy < iy1; sy++) {
                double wy = dmin(sy1, (double)sy + 1.0) - dmax(sy0, (double)sy);
                if (wy <= 0.0) continue;
                for (int sx = ix0; sx < ix1; sx++) {
                    double wx = dmin(sx1, (double)sx + 1.0) - dmax(sx0, (double)sx);
                    if (wx <= 0.0) continue;
                    double w = wx * wy;
                    const uint8_t *p = src + ((size_t)sy * sn + sx) * 4;
                    double a = (double)p[3] / 255.0;
                    ar += (double)p[0] * a * w;
                    ag += (double)p[1] * a * w;
                    ab += (double)p[2] * a * w;
                    aa += a * w;
                    ws += w;
                }
            }
            uint8_t *q = dst + ((size_t)dy * dn + dx) * 4;
            if (ws > 0.0 && aa > 0.0) {
                q[0] = (uint8_t)clampd(ar / aa + 0.5, 0.0, 255.0);
                q[1] = (uint8_t)clampd(ag / aa + 0.5, 0.0, 255.0);
                q[2] = (uint8_t)clampd(ab / aa + 0.5, 0.0, 255.0);
                q[3] = (uint8_t)clampd(aa / ws * 255.0 + 0.5, 0.0, 255.0);
            } else {
                q[0] = 0; q[1] = 0; q[2] = 0; q[3] = 0;
            }
        }
    }
}

// Bilinear upscale in premultiplied space, written back as straight RGBA8.
static void bilinear_upsample_rgba(const uint8_t *src, int sn, uint8_t *dst, int dn) {
    const double sc = (double)sn / (double)dn;
    for (int dy = 0; dy < dn; dy++) {
        double fy = ((double)dy + 0.5) * sc - 0.5;
        if (fy < 0.0) fy = 0.0;
        int y0 = (int)fy;
        int y1;
        double ty;
        if (y0 >= sn - 1) { y0 = sn - 1; y1 = sn - 1; ty = 0.0; }
        else { y1 = y0 + 1; ty = fy - (double)y0; }
        for (int dx = 0; dx < dn; dx++) {
            double fx = ((double)dx + 0.5) * sc - 0.5;
            if (fx < 0.0) fx = 0.0;
            int x0 = (int)fx;
            int x1;
            double tx;
            if (x0 >= sn - 1) { x0 = sn - 1; x1 = sn - 1; tx = 0.0; }
            else { x1 = x0 + 1; tx = fx - (double)x0; }

            const uint8_t *p00 = src + ((size_t)y0 * sn + x0) * 4;
            const uint8_t *p10 = src + ((size_t)y0 * sn + x1) * 4;
            const uint8_t *p01 = src + ((size_t)y1 * sn + x0) * 4;
            const uint8_t *p11 = src + ((size_t)y1 * sn + x1) * 4;
            double w00 = (1.0 - ty) * (1.0 - tx);
            double w10 = (1.0 - ty) * tx;
            double w01 = ty * (1.0 - tx);
            double w11 = ty * tx;

            double am = (p00[3] * w00 + p10[3] * w10 + p01[3] * w01 + p11[3] * w11);
            double rm = ((double)p00[0] * p00[3] * w00 + (double)p10[0] * p10[3] * w10 +
                         (double)p01[0] * p01[3] * w01 + (double)p11[0] * p11[3] * w11);
            double gm = ((double)p00[1] * p00[3] * w00 + (double)p10[1] * p10[3] * w10 +
                         (double)p01[1] * p01[3] * w01 + (double)p11[1] * p11[3] * w11);
            double bm = ((double)p00[2] * p00[3] * w00 + (double)p10[2] * p10[3] * w10 +
                         (double)p01[2] * p01[3] * w01 + (double)p11[2] * p11[3] * w11);

            uint8_t *q = dst + ((size_t)dy * dn + dx) * 4;
            if (am > 0.0) {
                q[0] = (uint8_t)clampd(rm / am + 0.5, 0.0, 255.0);
                q[1] = (uint8_t)clampd(gm / am + 0.5, 0.0, 255.0);
                q[2] = (uint8_t)clampd(bm / am + 0.5, 0.0, 255.0);
                q[3] = (uint8_t)clampd(am + 0.5, 0.0, 255.0);
            } else {
                q[0] = 0; q[1] = 0; q[2] = 0; q[3] = 0;
            }
        }
    }
}

static void icon_resample(const uint8_t *src, int sn, uint8_t *dst, int dn) {
    if (sn == dn) {
        memcpy(dst, src, (size_t)dn * dn * 4);
    } else if (sn > dn) {
        area_downsample_rgba(src, sn, dst, dn);
    } else {
        bilinear_upsample_rgba(src, sn, dst, dn);
    }
}

static int hicon_native_size(HICON hicon, int fallback) {
    ICONINFO ii;
    if (!GetIconInfo(hicon, &ii)) return fallback;
    int size = 0;
    bool has_color = ii.hbmColor != NULL;
    if (ii.hbmColor) {
        BITMAP bm;
        if (GetObjectW(ii.hbmColor, sizeof bm, &bm) && bm.bmWidth > 0) size = bm.bmWidth;
        DeleteObject(ii.hbmColor);
    }
    if (ii.hbmMask) {
        if (size == 0 && !has_color) {
            BITMAP bm;
            if (GetObjectW(ii.hbmMask, sizeof bm, &bm) && bm.bmWidth > 0) size = bm.bmWidth;
        }
        DeleteObject(ii.hbmMask);
    }
    if (size < 8) size = fallback;
    if (size > TM_HICON_MAX) size = TM_HICON_MAX;
    return size;
}

// ============================================================================
// Shell image factory + packaged (WindowsApps/UWP) logo extraction
// ============================================================================

// {BCC18B79-BA16-442F-80C4-8A59C30C463B} (IID_IShellItemImageFactory).
// Defined locally so no uuid.lib link dependency is needed.
static const GUID k_iid_shell_item_image_factory = {
    0xbcc18b79u, 0xba16u, 0x442fu, { 0x80, 0xc4, 0x8a, 0x59, 0xc3, 0x0c, 0x46, 0x3b }
};
// CLSID_ShellLink / IID_IShellLinkW / IID_IPersistFile (for .lnk resolution).
static const GUID k_clsid_shell_link = {
    0x00021401u, 0x0000u, 0x0000u, { 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x46 }
};
static const GUID k_iid_shell_link_w = {
    0x000214f9u, 0x0000u, 0x0000u, { 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x46 }
};
static const GUID k_iid_persist_file = {
    0x0000010bu, 0x0000u, 0x0000u, { 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x46 }
};

#define TM_UWP_PATH_MAX 640
#define TM_AUMID_MAX    256

typedef struct {
    wchar_t path[TM_UWP_PATH_MAX];
    int score;
} UwpAssetCand;

// ---- wide-string helpers ----

static bool starts_with_ci_w(const wchar_t *s, const wchar_t *prefix) {
    if (!s || !prefix) return false;
    while (*prefix) {
        wchar_t a = *s;
        wchar_t b = *prefix;
        if (!a) return false;
        if (a >= L'A' && a <= L'Z') a += 32;
        if (b >= L'A' && b <= L'Z') b += 32;
        if (a != b) return false;
        s++;
        prefix++;
    }
    return true;
}

static bool weq_ci_w(const wchar_t *a, const wchar_t *b) {
    if (!a || !b) return a == b;
    while (*a && *b) {
        wchar_t ca = *a++;
        wchar_t cb = *b++;
        if (ca >= L'A' && ca <= L'Z') ca += 32;
        if (cb >= L'A' && cb <= L'Z') cb += 32;
        if (ca != cb) return false;
    }
    return *a == *b;
}

static bool has_ext_ci_w(const wchar_t *path, const wchar_t *ext) {
    if (!path || !ext) return false;
    size_t pl = wlen_bounded(path, 4096);
    size_t el = wlen_bounded(ext, 16);
    if (pl < el || el == 0) return false;
    return starts_with_ci_w(path + (pl - el), ext);
}

static bool utf8_to_wide_n(const char *s, wchar_t *out, size_t cap) {
    if (!s || !out || cap == 0) return false;
    out[0] = 0;
    if (!s[0]) return false;
    int n = MultiByteToWideChar(CP_UTF8, 0, s, -1, out, (int)cap);
    if (n <= 0) {
        n = MultiByteToWideChar(CP_ACP, 0, s, -1, out, (int)cap);
        if (n <= 0) { out[0] = 0; return false; }
    }
    return out[0] != 0;
}

// ---- generic OS executable icon probe ----
// SHGetFileInfoW / IShellItemImageFactory return the generic "application"
// fallback icon when a protected EXE has no readable icon. Built-in slot 2
// replaces that generic icon, so capture it once and reject results that match.

static uint8_t g_generic_probe[TM_ICON_BYTES];
static _Atomic int g_generic_probe_state = 0; // 0 = pending, 2 = ready
static SRWLOCK g_generic_probe_lock = SRWLOCK_INIT;

static bool hicon_to_icon24(HICON hi, int fallback, uint8_t *out24) {
    if (!hi || !out24) return false;
    uint8_t src[TM_HICON_MAX * TM_HICON_MAX * 4];
    uint8_t tmp[TM_ICON_BYTES];
    int sz = hicon_native_size(hi, fallback);
    bool ok = hicon_to_straight_rgba(hi, sz, src);
    if (!ok && sz != fallback) {
        sz = fallback;
        ok = hicon_to_straight_rgba(hi, sz, src);
    }
    if (!ok) return false;
    icon_resample(src, sz, tmp, TM_ICON_DIM);
    if (!icon_has_pixels(tmp, TM_ICON_DIM)) return false;
    memcpy(out24, tmp, TM_ICON_BYTES);
    return true;
}

static void ensure_generic_probe(void) {
    if (atomic_load_explicit(&g_generic_probe_state, memory_order_acquire) == 2) return;
    AcquireSRWLockExclusive(&g_generic_probe_lock);
    if (atomic_load_explicit(&g_generic_probe_state, memory_order_relaxed) != 2) {
        memset(g_generic_probe, 0, sizeof g_generic_probe);
        SHFILEINFOW sfi;
        memset(&sfi, 0, sizeof sfi);
        if (SHGetFileInfoW(L"tm_generic_probe.exe", FILE_ATTRIBUTE_NORMAL, &sfi, sizeof sfi,
                           SHGFI_ICON | SHGFI_LARGEICON | SHGFI_USEFILEATTRIBUTES) &&
            sfi.hIcon) {
            hicon_to_icon24(sfi.hIcon, 32, g_generic_probe);
            DestroyIcon(sfi.hIcon);
        }
        atomic_store_explicit(&g_generic_probe_state, 2, memory_order_release);
    }
    ReleaseSRWLockExclusive(&g_generic_probe_lock);
}

static bool icon_is_generic_probe(const uint8_t *rgba) {
    ensure_generic_probe();
    bool probe_ok = false;
    for (int i = 0; i < TM_ICON_PIXELS; i++) {
        if (g_generic_probe[(size_t)i * 4 + 3] != 0) { probe_ok = true; break; }
    }
    if (!probe_ok) return false;
    double sum = 0.0;
    const size_t n = (size_t)TM_ICON_PIXELS * 4u;
    for (size_t i = 0; i < n; i++) {
        sum += fabs((double)rgba[i] - (double)g_generic_probe[i]);
    }
    return (sum / (double)n) < 2.0;
}

// Converts a shell-supplied 32bpp HBITMAP to a 24x24 straight RGBA8 icon.
// Handles top-down extraction, premultiplied or straight alpha, and alpha-less
// bitmaps. The HBITMAP remains owned by the caller.
static bool hbmp_to_rgba24(HBITMAP hbmp, uint8_t *out_rgba) {
    if (!hbmp) return false;
    BITMAP bm;
    if (!GetObjectW(hbmp, (int)sizeof bm, &bm)) return false;
    int w = bm.bmWidth;
    int h = bm.bmHeight;
    if (w <= 0 || h <= 0 || w > 1024 || h > 1024) return false;

    HDC dc = CreateCompatibleDC(NULL);
    if (!dc) return false;

    BITMAPINFO bmi;
    memset(&bmi, 0, sizeof bmi);
    bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth = w;
    bmi.bmiHeader.biHeight = -h; // top-down rows
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;

    size_t npix = (size_t)w * (size_t)h;
    uint8_t *px = (uint8_t *)malloc(npix * 4u);
    if (!px) {
        DeleteDC(dc);
        return false;
    }
    int rows = GetDIBits(dc, hbmp, 0, (UINT)h, px, &bmi, DIB_RGB_COLORS);
    DeleteDC(dc);
    if (rows == 0) {
        free(px);
        return false;
    }

    bool any_semi_alpha = false;
    bool any_rgb_gt_alpha = false;
    bool any_rgb = false;
    bool any_nonzero_alpha = false;
    for (size_t i = 0; i < npix; i++) {
        const uint8_t *p = px + i * 4u;
        uint8_t a = p[3];
        if (p[0] | p[1] | p[2]) any_rgb = true;
        if (a != 0) any_nonzero_alpha = true;
        if (a != 0 && a != 255) any_semi_alpha = true;
        if (p[0] > a || p[1] > a || p[2] > a) any_rgb_gt_alpha = true;
    }
    // Alpha entirely zero with RGB present => 24bpp/alpha-less bitmap: opaque.
    bool force_opaque = !any_semi_alpha && !any_nonzero_alpha && any_rgb;
    // Semi-transparent pixels never exceed alpha unless the data is straight.
    bool premul = any_semi_alpha && !any_rgb_gt_alpha;

    // BGRA -> straight RGBA in place.
    for (size_t i = 0; i < npix; i++) {
        uint8_t *p = px + i * 4u;
        uint8_t b = p[0], g = p[1], r = p[2];
        uint8_t a = force_opaque ? 255u : p[3];
        if (a == 0) {
            p[0] = 0; p[1] = 0; p[2] = 0; p[3] = 0;
            continue;
        }
        if (premul && a < 255) {
            r = (uint8_t)(((unsigned)r * 255u + a / 2u) / a);
            g = (uint8_t)(((unsigned)g * 255u + a / 2u) / a);
            b = (uint8_t)(((unsigned)b * 255u + a / 2u) / a);
        }
        p[0] = r; p[1] = g; p[2] = b; p[3] = a;
    }

    const uint8_t *src = px;
    int sn = w;
    uint8_t *crop = NULL;
    if (w != h) {
        // Center-crop non-square thumbnails to a square before resampling.
        int side = w < h ? w : h;
        crop = (uint8_t *)malloc((size_t)side * (size_t)side * 4u);
        if (!crop) {
            free(px);
            return false;
        }
        int ox = (w - side) / 2;
        int oy = (h - side) / 2;
        for (int y = 0; y < side; y++) {
            memcpy(crop + (size_t)y * (size_t)side * 4u,
                   px + ((size_t)(y + oy) * (size_t)w + (size_t)ox) * 4u,
                   (size_t)side * 4u);
        }
        src = crop;
        sn = side;
    }

    uint8_t tmp[TM_ICON_BYTES];
    icon_resample(src, sn, tmp, TM_ICON_DIM);
    free(crop);
    free(px);
    if (!icon_has_pixels(tmp, TM_ICON_DIM)) return false;
    memcpy(out_rgba, tmp, TM_ICON_BYTES);
    return true;
}

// Decodes/renders any shell item (exe, png, etc.) through the Windows Shell's
// built-in IShellItemImageFactory (WIC thumbnailer). No extra DLLs needed.
static bool extract_via_image_factory(const wchar_t *path, int cx, int cy, int flags,
                                      uint8_t *out_rgba) {
    if (!path || !path[0]) return false;
    IShellItemImageFactory *factory = NULL;
    HRESULT hr = SHCreateItemFromParsingName(path, NULL, &k_iid_shell_item_image_factory,
                                             (void **)&factory);
    if (FAILED(hr) || !factory) return false;
    HBITMAP hbmp = NULL;
    SIZE sz;
    sz.cx = cx;
    sz.cy = cy;
    hr = factory->lpVtbl->GetImage(factory, sz, (SIIGBF)flags, &hbmp);
    factory->lpVtbl->Release(factory);
    if (FAILED(hr) || !hbmp) return false;
    bool ok = hbmp_to_rgba24(hbmp, out_rgba);
    DeleteObject(hbmp);
    return ok;
}

// Draws a shell item (EXE, shortcut, AppsFolder AUMID, ...) via
// IShellItemImageFactory at 32x32 and rejects the generic OS fallback icon.
static bool extract_shell_factory_checked(const wchar_t *path, uint8_t *out_rgba) {
    uint8_t tmp[TM_ICON_BYTES];
    if (!extract_via_image_factory(path, 32, 32, SIIGBF_ICONONLY | SIIGBF_BIGGERSIZEOK, tmp)) {
        return false;
    }
    if (icon_is_generic_probe(tmp)) return false;
    memcpy(out_rgba, tmp, TM_ICON_BYTES);
    return true;
}

// shell:AppsFolder\<AUMID>: asks Windows for the exact unplated dark-mode icon
// that Windows 11 Start / Task Manager display.
static bool extract_aumid_icon(const wchar_t *aumid, uint8_t *out_rgba) {
    if (!aumid || !aumid[0]) return false;
    static const wchar_t k_prefix[] = L"shell:AppsFolder\\";
    const size_t pl = (sizeof(k_prefix) / sizeof(k_prefix[0])) - 1u;
    size_t al = wlen_bounded(aumid, TM_AUMID_MAX - 1);
    wchar_t path[TM_AUMID_MAX + 64];
    if (al == 0 || pl + al + 1u > (sizeof(path) / sizeof(path[0]))) return false;
    memcpy(path, k_prefix, pl * sizeof(wchar_t));
    memcpy(path + pl, aumid, (al + 1u) * sizeof(wchar_t));
    return extract_shell_factory_checked(path, out_rgba);
}

// Resolve exact Windows 11 Start/Task Manager display name for shell:AppsFolder\<AUMID>.
static bool query_aumid_display_name(const wchar_t *aumid, char *out, size_t cap) {
    if (!aumid || !aumid[0] || !out || cap == 0) return false;
    out[0] = 0;
    static const GUID k_iid_shell_item = { 0x43826d1eu, 0xe718u, 0x42eeu, { 0xbcu, 0x55u, 0xa1u, 0xe2u, 0x61u, 0xc3u, 0x7bu, 0xfeu } };
    static const wchar_t k_prefix[] = L"shell:AppsFolder\\";
    const size_t pl = (sizeof(k_prefix) / sizeof(k_prefix[0])) - 1u;
    size_t al = wlen_bounded(aumid, TM_AUMID_MAX - 1);
    wchar_t path[TM_AUMID_MAX + 64];
    if (al == 0 || pl + al + 1u > (sizeof(path) / sizeof(path[0]))) return false;
    memcpy(path, k_prefix, pl * sizeof(wchar_t));
    memcpy(path + pl, aumid, (al + 1u) * sizeof(wchar_t));
    IShellItem *si = NULL;
    HRESULT hr = SHCreateItemFromParsingName(path, NULL, &k_iid_shell_item, (void **)&si);
    if (FAILED(hr) || !si) return false;
    PWSTR dn = NULL;
    bool ok = false;
    if (SUCCEEDED(si->lpVtbl->GetDisplayName(si, SIGDN_NORMALDISPLAY, &dn)) && dn) {
        w2u(dn, out, cap);
        CoTaskMemFree(dn);
        ok = out[0] != 0 && out[1] != 0;
        if (!ok) out[0] = 0;
    }
    si->lpVtbl->Release(si);
    return ok;
}

// GetPackageFamilyName (kernel32, Win8+): fallback when AUMID is absent on a packaged child process.
typedef LONG (WINAPI *FnGetPackageFamilyName)(HANDLE, UINT32 *, PWSTR);
static _Atomic(void *) g_fn_get_pfn = NULL;

static void query_pkg_family(HANDLE h, const wchar_t *aumid, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (aumid && aumid[0]) {
        size_t i = 0;
        while (aumid[i] && aumid[i] != L'!') i++;
        if (i > 0) {
            wchar_t tmp[128];
            if (i >= 127) i = 127;
            memcpy(tmp, aumid, i * sizeof(wchar_t));
            tmp[i] = 0;
            w2u(tmp, out, cap);
            return;
        }
    }
    if (!h) return;
    FnGetPackageFamilyName fn = (FnGetPackageFamilyName)load_proc_once(&g_fn_get_pfn, GetModuleHandleW(L"kernel32.dll"), "GetPackageFamilyName");
    if (!fn) return;
    wchar_t buf[160];
    UINT32 len = 160;
    if (fn(h, &len, buf) == 0 && len > 1 && len < 160) {
        buf[len - 1] = 0;
        w2u(buf, out, cap);
    }
}

// GetApplicationUserModelId (kernel32, Win8+): AUMID of a packaged process.
typedef LONG (WINAPI *FnGetApplicationUserModelId)(HANDLE, UINT32 *, PWSTR);
static _Atomic(void *) g_fn_get_aumid = NULL;

static bool query_aumid(HANDLE h, wchar_t *out, size_t cap) {
    if (!out || cap == 0) return false;
    out[0] = 0;
    if (!h) return false;
    FnGetApplicationUserModelId fn = (FnGetApplicationUserModelId)load_proc_once(
        &g_fn_get_aumid, GetModuleHandleW(L"kernel32.dll"), "GetApplicationUserModelId");
    if (!fn) return false;
    wchar_t buf[TM_AUMID_MAX];
    memset(buf, 0, sizeof buf);
    UINT32 len = (UINT32)TM_AUMID_MAX;
    LONG rc = fn(h, &len, buf);
    if (rc == ERROR_INSUFFICIENT_BUFFER) {
        if (len == 0 || len > TM_AUMID_MAX) return false;
        memset(buf, 0, sizeof buf);
        len = (UINT32)TM_AUMID_MAX;
        rc = fn(h, &len, buf);
    }
    if (rc != ERROR_SUCCESS) return false;
    buf[TM_AUMID_MAX - 1] = 0;
    size_t n = wlen_bounded(buf, TM_AUMID_MAX - 1);
    if (n == 0) return false;
    if (n >= cap) n = cap - 1;
    memcpy(out, buf, n * sizeof(wchar_t));
    out[n] = 0;
    return true;
}

// Classic SHGetFileInfoW icon extraction (large 32x32 preferred, small fallback);
// rejects the generic OS executable icon so callers can try ExtractIconExW.
static bool extract_shell_icon_small(const wchar_t *path, uint8_t *out_rgba) {
    if (!path || !path[0]) return false;
    {
        HICON hi16 = NULL;
        UINT icon_id = 0;
        if (PrivateExtractIconsW(path, 0, 16, 16, &hi16, &icon_id, 1, 0) >= 1 && hi16) {
            uint8_t tmp[TM_ICON_BYTES];
            bool ok = hicon_to_icon24(hi16, 16, tmp);
            DestroyIcon(hi16);
            if (ok && icon_has_pixels(tmp, TM_ICON_DIM) && !icon_is_generic_probe(tmp)) { memcpy(out_rgba, tmp, TM_ICON_BYTES); return true; }
        }
    }
    SHFILEINFOW sfi;
    memset(&sfi, 0, sizeof sfi);
    if (SHGetFileInfoW(path, 0, &sfi, sizeof sfi, SHGFI_ICON | SHGFI_SMALLICON) && sfi.hIcon) {
        uint8_t tmp[TM_ICON_BYTES];
        bool ok = hicon_to_icon24(sfi.hIcon, 16, tmp);
        DestroyIcon(sfi.hIcon);
        if (ok && !icon_is_generic_probe(tmp)) { memcpy(out_rgba, tmp, TM_ICON_BYTES); return true; }
    }
    memset(&sfi, 0, sizeof sfi);
    if (SHGetFileInfoW(path, 0, &sfi, sizeof sfi, SHGFI_ICON | SHGFI_LARGEICON) && sfi.hIcon) {
        uint8_t tmp[TM_ICON_BYTES];
        bool ok = hicon_to_icon24(sfi.hIcon, 32, tmp);
        DestroyIcon(sfi.hIcon);
        if (ok && !icon_is_generic_probe(tmp)) { memcpy(out_rgba, tmp, TM_ICON_BYTES); return true; }
    }
    return false;
}

static bool extract_shell_icon(const wchar_t *path, uint8_t *out_rgba) {
    if (!path || !path[0]) return false;

    SHFILEINFOW sfi;
    memset(&sfi, 0, sizeof sfi);
    if (SHGetFileInfoW(path, 0, &sfi, sizeof sfi, SHGFI_ICON | SHGFI_LARGEICON) && sfi.hIcon) {
        uint8_t tmp[TM_ICON_BYTES];
        bool ok = hicon_to_icon24(sfi.hIcon, 32, tmp);
        DestroyIcon(sfi.hIcon);
        if (ok && !icon_is_generic_probe(tmp)) {
            memcpy(out_rgba, tmp, TM_ICON_BYTES);
            return true;
        }
    }

    memset(&sfi, 0, sizeof sfi);
    if (SHGetFileInfoW(path, 0, &sfi, sizeof sfi, SHGFI_ICON | SHGFI_SMALLICON) && sfi.hIcon) {
        uint8_t tmp[TM_ICON_BYTES];
        bool ok = hicon_to_icon24(sfi.hIcon, 16, tmp);
        DestroyIcon(sfi.hIcon);
        if (ok && !icon_is_generic_probe(tmp)) {
            memcpy(out_rgba, tmp, TM_ICON_BYTES);
            return true;
        }
    }
    return false;
}

// Direct icon-resource extraction: works for protected/service EXEs
// (msedgewebview2.exe, nvcontainer.exe, MsMpEng.exe, ...) whose shell lookup
// returns only the generic executable icon.
static bool extract_with_extract_icon_ex(const wchar_t *path, uint8_t *out_rgba) {
    if (!path || !path[0]) return false;
    HICON hLarge = NULL;
    HICON hSmall = NULL;
    UINT n = ExtractIconExW(path, 0, &hLarge, &hSmall, 1);
    bool ok = false;
    if (n > 0 && hLarge) {
        uint8_t tmp[TM_ICON_BYTES];
        if (hicon_to_icon24(hLarge, 32, tmp) && !icon_is_generic_probe(tmp)) {
            memcpy(out_rgba, tmp, TM_ICON_BYTES);
            ok = true;
        }
    }
    if (!ok && n > 0 && hSmall) {
        uint8_t tmp[TM_ICON_BYTES];
        if (hicon_to_icon24(hSmall, 16, tmp) && !icon_is_generic_probe(tmp)) {
            memcpy(out_rgba, tmp, TM_ICON_BYTES);
            ok = true;
        }
    }
    if (hLarge) DestroyIcon(hLarge);
    if (hSmall) DestroyIcon(hSmall);
    return ok;
}

typedef HRESULT (WINAPI *FnSHDefExtractIconW)(PCWSTR, int, UINT, HICON *, HICON *, UINT);
static _Atomic(void *) g_fn_shdef_icon = NULL;

static bool extract_with_shdef_icon(const wchar_t *path, uint8_t *out_rgba) {
    if (!path || !path[0]) return false;
    FnSHDefExtractIconW fn = (FnSHDefExtractIconW)load_proc_once(
        &g_fn_shdef_icon, GetModuleHandleW(L"shell32.dll"), "SHDefExtractIconW");
    if (!fn) return false;
    HICON hLarge = NULL;
    HRESULT hr = fn(path, 0, 0, &hLarge, NULL, (UINT)MAKELONG(16, 32));
    if (FAILED(hr) || !hLarge) return false;
    uint8_t tmp[TM_ICON_BYTES];
    bool ok = hicon_to_icon24(hLarge, 32, tmp) && !icon_is_generic_probe(tmp);
    DestroyIcon(hLarge);
    if (!ok) return false;
    memcpy(out_rgba, tmp, TM_ICON_BYTES);
    return true;
}

static bool resolve_lnk_target(const wchar_t *lnk, wchar_t *out, size_t cap) {
    if (!lnk || !lnk[0] || !out || cap == 0) return false;
    out[0] = 0;
    IShellLinkW *sl = NULL;
    HRESULT hr = CoCreateInstance(&k_clsid_shell_link, NULL, CLSCTX_INPROC_SERVER,
                                  &k_iid_shell_link_w, (void **)&sl);
    if (FAILED(hr) || !sl) return false;
    bool ok = false;
    IPersistFile *pf = NULL;
    hr = sl->lpVtbl->QueryInterface(sl, &k_iid_persist_file, (void **)&pf);
    if (SUCCEEDED(hr) && pf) {
        if (SUCCEEDED(pf->lpVtbl->Load(pf, lnk, STGM_READ))) {
            wchar_t buf[1024];
            buf[0] = 0;
            if (SUCCEEDED(sl->lpVtbl->GetPath(sl, buf, 1024, NULL, 0)) && buf[0]) {
                size_t n = wlen_bounded(buf, 1023);
                if (n >= cap) n = cap - 1;
                if (n > 0) {
                    memcpy(out, buf, n * sizeof(wchar_t));
                    out[n] = 0;
                    ok = true;
                }
            }
        }
        pf->lpVtbl->Release(pf);
    }
    sl->lpVtbl->Release(sl);
    return ok;
}

// ---- UWP / MSIX asset scoring ----
// Windows 11 dark mode prefers "altform-unplated" (light glyph on transparent).
// "lightunplated" (dark glyph for light theme) and "contrast-*" variants are
// heavily penalized so dark logos (ChatGPT, Claude, ...) never vanish on #191919.

#define TM_UWP_SCORE_REJECT (-1000000)

static int score_uwp_suffix_lower(const char *suf) {
    if (!suf || !strstr(suf, ".png")) return TM_UWP_SCORE_REJECT;
    int s = 0;
    bool light_unplated = strstr(suf, "lightunplated") != NULL;
    bool unplated = !light_unplated && strstr(suf, "unplated") != NULL;
    if (light_unplated) s -= 120;
    else if (unplated) s += 100;
    if (strstr(suf, "contrast")) s -= 90;
    if (strstr(suf, "altform-dark")) s -= 15;
    else if (strstr(suf, "altform-light")) s -= 20;
    else if (strstr(suf, "altform-colorful")) s += 4;
    if (strstr(suf, "targetsize-32")) s += 34;
    else if (strstr(suf, "targetsize-24")) s += 32;
    else if (strstr(suf, "targetsize-48")) s += 24;
    else if (strstr(suf, "targetsize-40")) s += 14;
    else if (strstr(suf, "targetsize-16")) s += 6;
    else if (strstr(suf, "targetsize-56")) s += 10;
    if (strstr(suf, "scale-100")) s += 26;
    else if (strstr(suf, "scale-150")) s += 25;
    else if (strstr(suf, "scale-200")) s += 22;
    else if (strstr(suf, "scale-125")) s += 20;
    else if (strstr(suf, "scale-400")) s += 4;
    if (!strstr(suf, "targetsize") && !strstr(suf, "scale") && !strstr(suf, "altform")) s += 20;
    return s + 8;
}

static int score_uwp_asset(const char *name_lower) {
    if (!name_lower) return -1;
    if (strstr(name_lower, "wide") || strstr(name_lower, "splash") ||
        strstr(name_lower, "badge")) return -1;
    int s = 0;
    if (strstr(name_lower, "44x44")) s += 100;
    else if (strstr(name_lower, "applist")) s += 80;
    else if (strstr(name_lower, "smalllogo")) s += 45;
    else if (strstr(name_lower, "logo")) s += 50;
    else return -1;
    int suf = score_uwp_suffix_lower(name_lower);
    if (suf <= TM_UWP_SCORE_REJECT / 2) return -1;
    return s + suf;
}

static void uwp_add_asset_dir(wchar_t dirs[][TM_UWP_PATH_MAX], int *n, int max_dirs,
                              const wchar_t *base, size_t blen, const wchar_t *sub) {
    if (*n >= max_dirs) return;
    size_t sl = wlen_bounded(sub, 32);
    if (blen == 0 || blen + sl + 1 > TM_UWP_PATH_MAX) return;
    wchar_t tmp[TM_UWP_PATH_MAX];
    memcpy(tmp, base, blen * sizeof(wchar_t));
    memcpy(tmp + blen, sub, (sl + 1) * sizeof(wchar_t));
    for (int i = 0; i < *n; i++) {
        if (weq(dirs[i], tmp)) return;
    }
    memcpy(dirs[*n], tmp, (blen + sl + 1) * sizeof(wchar_t));
    (*n)++;
}

// Builds candidate "<dir>\Assets" / "<dir>\Images" directories walking up from
// the EXE directory while inside a WindowsApps package tree (exe can live in
// app\, app-x.y.z\, WindowsTerminal\, ... while assets sit at the package root).
static int build_uwp_asset_dirs(const wchar_t *path, wchar_t dirs[][TM_UWP_PATH_MAX], int max_dirs) {
    int n = 0;
    if (!path || !path[0] || max_dirs <= 0) return 0;
    static const wchar_t k_wa1[] = L"\\WindowsApps\\";
    static const wchar_t k_wa2[] = L"/WindowsApps/";

    wchar_t cur[TM_UWP_PATH_MAX];
    size_t pl = wlen_bounded(path, TM_UWP_PATH_MAX - 1);
    if (pl == 0) return 0;
    memcpy(cur, path, (pl + 1) * sizeof(wchar_t));
    wchar_t *last_sep = NULL;
    for (wchar_t *p = cur; *p; p++) {
        if (*p == L'\\' || *p == L'/') last_sep = p;
    }
    if (!last_sep) return 0;
    *last_sep = 0;

    for (int depth = 0; depth < 4; depth++) {
        if (!find_ci_w(cur, k_wa1) && !find_ci_w(cur, k_wa2)) break;
        size_t dl = wlen_bounded(cur, TM_UWP_PATH_MAX - 1);
        if (dl == 0) break;
        uwp_add_asset_dir(dirs, &n, max_dirs, cur, dl, L"\\Assets");
        uwp_add_asset_dir(dirs, &n, max_dirs, cur, dl, L"\\Images");
        if (n >= max_dirs) break;
        wchar_t *sep = NULL;
        for (wchar_t *p = cur; *p; p++) {
            if (*p == L'\\' || *p == L'/') sep = p;
        }
        if (!sep || sep == cur) break;
        *sep = 0;
    }
    return n;
}

static void uwp_cand_insert(UwpAssetCand *cands, int *count, int max_cands,
                            const wchar_t *full, int score) {
    if (max_cands <= 0) return;
    for (int i = 0; i < *count; i++) {
        if (weq(cands[i].path, full)) {
            if (score > cands[i].score) {
                cands[i].score = score;
                while (i > 0 && cands[i - 1].score < cands[i].score) {
                    UwpAssetCand tmp = cands[i - 1];
                    cands[i - 1] = cands[i];
                    cands[i] = tmp;
                    i--;
                }
            }
            return;
        }
    }
    int n = *count;
    if (n >= max_cands) {
        if (score <= cands[max_cands - 1].score) return;
        n = max_cands - 1;
    } else {
        (*count)++;
    }
    int pos = n;
    while (pos > 0 && cands[pos - 1].score < score) {
        cands[pos] = cands[pos - 1];
        pos--;
    }
    size_t fl = wlen_bounded(full, TM_UWP_PATH_MAX - 1);
    memcpy(cands[pos].path, full, (fl + 1) * sizeof(wchar_t));
    cands[pos].score = score;
}

// ---- AppxManifest.xml parsing ----

static bool xml_ci_prefix(const char *s, size_t avail, const char *lit) {
    if (!s || !lit) return false;
    size_t i = 0;
    for (; lit[i]; i++) {
        if (i >= avail) return false;
        char a = s[i];
        char b = lit[i];
        if (a >= 'A' && a <= 'Z') a += 32;
        if (b >= 'A' && b <= 'Z') b += 32;
        if (a != b) return false;
    }
    return true;
}

static size_t xml_find_sub_ci(const char *xml, size_t len, size_t from, const char *needle) {
    if (!xml || !needle || !needle[0]) return SIZE_MAX;
    size_t nl = strlen(needle);
    if (len < nl || from > len - nl) return SIZE_MAX;
    for (size_t i = from; i + nl <= len; i++) {
        if (xml_ci_prefix(xml + i, len - i, needle)) return i;
    }
    return SIZE_MAX;
}

// Finds attribute="value" (single or double quoted, entity-decoded) in xml[start..end).
static bool xml_find_attr(const char *xml, size_t start, size_t end, const char *attr,
                          char *out, size_t cap) {
    if (!xml || !attr || !out || cap == 0) return false;
    out[0] = 0;
    size_t alen = strlen(attr);
    if (alen == 0 || end <= start) return false;
    for (size_t i = start; i + alen < end; i++) {
        unsigned char prev = (i == 0) ? (unsigned char)' ' : (unsigned char)xml[i - 1];
        if (!(prev == ' ' || prev == '\t' || prev == '\r' || prev == '\n' || prev == '<' || prev == '/')) continue;
        if (!xml_ci_prefix(xml + i, end - i, attr)) continue;
        size_t j = i + alen;
        char c = xml[j];
        if (!(c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '=')) continue;
        while (j < end && (xml[j] == ' ' || xml[j] == '\t' || xml[j] == '\r' || xml[j] == '\n')) j++;
        if (j >= end || xml[j] != '=') continue;
        j++;
        while (j < end && (xml[j] == ' ' || xml[j] == '\t' || xml[j] == '\r' || xml[j] == '\n')) j++;
        if (j >= end || (xml[j] != '"' && xml[j] != '\'')) continue;
        char q = xml[j++];
        size_t vstart = j;
        while (j < end && xml[j] != q) j++;
        if (j >= end) continue;
        size_t vlen = j - vstart;
        size_t o = 0;
        for (size_t k = 0; k < vlen && o + 1 < cap; k++) {
            char ch = xml[vstart + k];
            if (ch == '&') {
                size_t rem = vlen - k;
                if (rem >= 5 && xml_ci_prefix(xml + vstart + k, rem, "&amp;")) { ch = '&'; k += 4; }
                else if (rem >= 6 && xml_ci_prefix(xml + vstart + k, rem, "&quot;")) { ch = '"'; k += 5; }
                else if (rem >= 6 && xml_ci_prefix(xml + vstart + k, rem, "&apos;")) { ch = '\''; k += 5; }
                else if (rem >= 4 && xml_ci_prefix(xml + vstart + k, rem, "&lt;")) { ch = '<'; k += 3; }
                else if (rem >= 4 && xml_ci_prefix(xml + vstart + k, rem, "&gt;")) { ch = '>'; k += 3; }
            }
            out[o++] = ch;
        }
        out[o] = 0;
        return o > 0;
    }
    return false;
}

static bool read_small_file(const wchar_t *path, char **out_buf, size_t *out_len) {
    if (out_buf) *out_buf = NULL;
    if (out_len) *out_len = 0;
    if (!path || !out_buf || !out_len) return false;
    HANDLE h = CreateFileW(path, GENERIC_READ,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h == INVALID_HANDLE_VALUE) return false;
    LARGE_INTEGER li;
    if (!GetFileSizeEx(h, &li) || li.QuadPart <= 0 || li.QuadPart > 4LL * 1024LL * 1024LL) {
        CloseHandle(h);
        return false;
    }
    size_t n = (size_t)li.QuadPart;
    char *buf = (char *)malloc(n + 1);
    if (!buf) {
        CloseHandle(h);
        return false;
    }
    DWORD got = 0;
    BOOL ok = ReadFile(h, buf, (DWORD)n, &got, NULL);
    CloseHandle(h);
    if (!ok || got == 0) {
        free(buf);
        return false;
    }
    buf[got] = 0;
    *out_buf = buf;
    *out_len = (size_t)got;
    return true;
}

// Walks up from exe_path's directory (up to 4 parents while inside
// WindowsApps) looking for AppxManifest.xml at the package root.
static bool find_appx_manifest(const wchar_t *exe_path, wchar_t *manifest_path, size_t mcap,
                               wchar_t *manifest_dir, size_t dcap) {
    if (manifest_path && mcap) manifest_path[0] = 0;
    if (manifest_dir && dcap) manifest_dir[0] = 0;
    if (!exe_path || !exe_path[0]) return false;
    wchar_t cur[TM_UWP_PATH_MAX];
    size_t pl = wlen_bounded(exe_path, TM_UWP_PATH_MAX - 1);
    if (pl == 0) return false;
    memcpy(cur, exe_path, (pl + 1) * sizeof(wchar_t));
    wchar_t *last_sep = NULL;
    for (wchar_t *p = cur; *p; p++) {
        if (*p == L'\\' || *p == L'/') last_sep = p;
    }
    if (!last_sep) return false;
    *last_sep = 0;

    static const wchar_t k_wa1[] = L"\\WindowsApps\\";
    static const wchar_t k_wa2[] = L"/WindowsApps/";
    static const wchar_t k_manifest[] = L"\\AppxManifest.xml";
    const size_t ml = (sizeof(k_manifest) / sizeof(k_manifest[0])) - 1u;

    for (int depth = 0; depth < 5; depth++) {
        if (!find_ci_w(cur, k_wa1) && !find_ci_w(cur, k_wa2)) break;
        size_t dl = wlen_bounded(cur, TM_UWP_PATH_MAX - 1);
        if (dl > 0 && dl + ml < TM_UWP_PATH_MAX) {
            wchar_t cand[TM_UWP_PATH_MAX];
            memcpy(cand, cur, dl * sizeof(wchar_t));
            memcpy(cand + dl, k_manifest, (ml + 1u) * sizeof(wchar_t));
            DWORD attr = GetFileAttributesW(cand);
            if (attr != INVALID_FILE_ATTRIBUTES && !(attr & FILE_ATTRIBUTE_DIRECTORY)) {
                if (manifest_path && mcap) {
                    size_t n = wlen_bounded(cand, mcap - 1);
                    memcpy(manifest_path, cand, n * sizeof(wchar_t));
                    manifest_path[n] = 0;
                }
                if (manifest_dir && dcap) {
                    size_t n = wlen_bounded(cur, dcap - 1);
                    memcpy(manifest_dir, cur, n * sizeof(wchar_t));
                    manifest_dir[n] = 0;
                }
                return true;
            }
        }
        wchar_t *sep = NULL;
        for (wchar_t *p = cur; *p; p++) {
            if (*p == L'\\' || *p == L'/') sep = p;
        }
        if (!sep || sep == cur) break;
        *sep = 0;
    }
    return false;
}

// Resolves one manifest logo path (e.g. "Assets\Square44x44Logo.png") against
// its directory: enumerates "<stem>*.png" variants via FindFirstFileW and
// scores them (unplated > plated, targetsize-32/24 > scale-* > bare).
static void collect_manifest_assets(const wchar_t *manifest_dir, const wchar_t *rel_value,
                                    int base_score, UwpAssetCand *cands, int *count,
                                    int max_cands) {
    if (!manifest_dir || !manifest_dir[0] || !rel_value || !rel_value[0]) return;
    wchar_t rel[512];
    size_t rl = wlen_bounded(rel_value, 511);
    if (rl == 0) return;
    memcpy(rel, rel_value, rl * sizeof(wchar_t));
    rel[rl] = 0;
    for (wchar_t *p = rel; *p; p++) {
        if (*p == L'/') *p = L'\\';
    }
    const wchar_t *rp = rel;
    while (*rp == L'\\') rp++;
    if (!*rp) return;
    for (const wchar_t *p = rp; p[0] && p[1]; p++) {
        if (p[0] == L'.' && p[1] == L'.') return; // reject traversal
    }

    size_t ml = wlen_bounded(manifest_dir, TM_UWP_PATH_MAX - 1);
    size_t vl = wlen_bounded(rp, TM_UWP_PATH_MAX - 1);
    if (ml == 0 || ml + 1u + vl >= TM_UWP_PATH_MAX) return;

    wchar_t stem[TM_UWP_PATH_MAX];
    memcpy(stem, manifest_dir, ml * sizeof(wchar_t));
    stem[ml] = L'\\';
    memcpy(stem + ml + 1u, rp, (vl + 1u) * sizeof(wchar_t));

    wchar_t *bsep = NULL;
    for (wchar_t *p = stem; *p; p++) {
        if (*p == L'\\') bsep = p;
    }
    if (!bsep) return;
    wchar_t *last_dot = NULL;
    for (wchar_t *p = bsep + 1; *p; p++) {
        if (*p == L'.') last_dot = p;
    }
    if (last_dot) *last_dot = 0;

    size_t dir_len = (size_t)(bsep - stem);
    size_t fbase_len = wlen_bounded(bsep + 1, 259);
    if (fbase_len == 0) return;
    size_t stem_len = dir_len + 1u + fbase_len;
    if (stem_len + 6u >= TM_UWP_PATH_MAX) return;

    wchar_t pat[TM_UWP_PATH_MAX];
    memcpy(pat, stem, stem_len * sizeof(wchar_t));
    memcpy(pat + stem_len, L"*.png", 6u * sizeof(wchar_t));

    WIN32_FIND_DATAW fd;
    HANDLE hf = FindFirstFileW(pat, &fd);
    if (hf == INVALID_HANDLE_VALUE) return;
    int guard = 0;
    do {
        if (++guard > 256) break;
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
        if (!starts_with_ci_w(fd.cFileName, bsep + 1)) continue;
        char fname_lower[260];
        lower_copy_ascii(fname_lower, sizeof fname_lower, fd.cFileName);
        size_t fl = strlen(fname_lower);
        if (fbase_len > fl) continue;
        int sc = base_score + score_uwp_suffix_lower(fname_lower + fbase_len);
        if (sc <= TM_UWP_SCORE_REJECT / 2) continue;
        size_t nl = wlen_bounded(fd.cFileName, 259);
        if (dir_len + 1u + nl >= TM_UWP_PATH_MAX) continue;
        wchar_t cand[TM_UWP_PATH_MAX];
        memcpy(cand, stem, dir_len * sizeof(wchar_t));
        cand[dir_len] = L'\\';
        memcpy(cand + dir_len + 1u, fd.cFileName, (nl + 1u) * sizeof(wchar_t));
        uwp_cand_insert(cands, count, max_cands, cand, sc);
    } while (FindNextFileW(hf, &fd));
    FindClose(hf);
}

static void manifest_add_logos_from_element(const char *xml, size_t start, size_t end,
                                            const wchar_t *manifest_dir,
                                            UwpAssetCand *cands, int *count, int max_cands) {
    static const struct { const char *attr; int score; } k_attrs[] = {
        { "Square44x44Logo", 300 },
        { "Logo", 280 },
        { "Square150x150Logo", 240 },
        { "SmallLogo", 200 },
    };
    for (size_t k = 0; k < sizeof(k_attrs) / sizeof(k_attrs[0]); k++) {
        char val[512];
        if (!xml_find_attr(xml, start, end, k_attrs[k].attr, val, sizeof val)) continue;
        wchar_t wval[512];
        if (!utf8_to_wide_n(val, wval, 512)) continue;
        collect_manifest_assets(manifest_dir, wval, k_attrs[k].score, cands, count, max_cands);
    }
}

static int collect_manifest_uwp_candidates(const wchar_t *exe_path, UwpAssetCand *cands,
                                           int *count, int max_cands) {
    wchar_t mpath[TM_UWP_PATH_MAX];
    wchar_t mdir[TM_UWP_PATH_MAX];
    if (!find_appx_manifest(exe_path, mpath, TM_UWP_PATH_MAX, mdir, TM_UWP_PATH_MAX)) return 0;
    char *xml = NULL;
    size_t len = 0;
    if (!read_small_file(mpath, &xml, &len)) return 0;
    int before = *count;

    // Executable basename from exe_path (for matching its <Application> element).
    wchar_t exe_base[128];
    exe_base[0] = 0;
    const wchar_t *bn = exe_path;
    for (const wchar_t *p = exe_path; *p; p++) {
        if (*p == L'\\' || *p == L'/') bn = p + 1;
    }
    size_t bl = wlen_bounded(bn, 127);
    memcpy(exe_base, bn, bl * sizeof(wchar_t));
    exe_base[bl] = 0;

    // Collect <Application>...</Application> element ranges.
    typedef struct { size_t start; size_t end; } TmXmlRange;
    TmXmlRange apps[16];
    int n_apps = 0;
    for (size_t i = 0; i + 12u < len && n_apps < 16; i++) {
        if (xml[i] != '<') continue;
        if (!xml_ci_prefix(xml + i + 1u, len - i - 1u, "Application")) continue;
        char c = xml[i + 12u];
        if (!(c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '/' || c == '>')) continue;
        size_t open_end = i;
        while (open_end < len && xml[open_end] != '>') open_end++;
        if (open_end >= len) break;
        size_t range_end = len;
        bool self_close = (open_end > i && xml[open_end - 1u] == '/');
        if (self_close) {
            range_end = open_end + 1u;
        } else {
            size_t close = xml_find_sub_ci(xml, len, open_end + 1u, "</Application");
            size_t next_app = xml_find_sub_ci(xml, len, open_end + 1u, "<Application");
            if (close != SIZE_MAX && (next_app == SIZE_MAX || close < next_app)) {
                size_t ce = close;
                while (ce < len && xml[ce] != '>') ce++;
                range_end = ce < len ? ce + 1u : len;
            } else if (next_app != SIZE_MAX) {
                range_end = next_app;
            }
        }
        apps[n_apps].start = i;
        apps[n_apps].end = range_end;
        n_apps++;
        i = range_end - 1u;
    }

    // Pass 1: applications whose Executable matches this EXE.
    int matched = 0;
    for (int a = 0; a < n_apps; a++) {
        char exe8[256];
        if (!xml_find_attr(xml, apps[a].start, apps[a].end, "Executable", exe8, sizeof exe8)) continue;
        wchar_t exew[256];
        if (!utf8_to_wide_n(exe8, exew, 256)) continue;
        const wchar_t *eb = exew;
        for (const wchar_t *p = exew; *p; p++) {
            if (*p == L'\\' || *p == L'/') eb = p + 1;
        }
        if (exe_base[0] && !weq_ci_w(eb, exe_base)) continue;
        manifest_add_logos_from_element(xml, apps[a].start, apps[a].end, mdir, cands, count, max_cands);
        matched++;
    }
    // Pass 2: no Executable match (or none declared): use every application.
    if (matched == 0) {
        for (int a = 0; a < n_apps; a++) {
            manifest_add_logos_from_element(xml, apps[a].start, apps[a].end, mdir, cands, count, max_cands);
        }
    }
    // Fallback for non-standard manifests: scan the whole document.
    if (*count == before) {
        manifest_add_logos_from_element(xml, 0, len, mdir, cands, count, max_cands);
    }
    free(xml);
    return *count - before;
}

static int collect_uwp_asset_candidates(const wchar_t *exe_path, UwpAssetCand *cands,
                                        int max_cands) {
    int count = 0;
    // 1. AppxManifest.xml-driven logo variants (package root or parent dirs).
    collect_manifest_uwp_candidates(exe_path, cands, &count, max_cands);
    // 2. Generic Assets/Images directory scan (fallback for unusual layouts).
    wchar_t dirs[8][TM_UWP_PATH_MAX];
    int ndirs = build_uwp_asset_dirs(exe_path, dirs, 8);
    static const wchar_t k_png_suf[] = L"\\*.png";
    for (int d = 0; d < ndirs; d++) {
        wchar_t pat[TM_UWP_PATH_MAX];
        size_t dl = wlen_bounded(dirs[d], TM_UWP_PATH_MAX - 1);
        if (dl == 0 || dl + 7u >= TM_UWP_PATH_MAX) continue;
        memcpy(pat, dirs[d], dl * sizeof(wchar_t));
        memcpy(pat + dl, k_png_suf, sizeof(k_png_suf));
        WIN32_FIND_DATAW fd;
        HANDLE hf = FindFirstFileW(pat, &fd);
        if (hf == INVALID_HANDLE_VALUE) continue;
        int guard = 0;
        do {
            if (++guard > 2048) break;
            if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
            char lower[260];
            lower_copy_ascii(lower, sizeof lower, fd.cFileName);
            int sc = score_uwp_asset(lower);
            if (sc < 0) continue;
            size_t nl = wlen_bounded(fd.cFileName, 259);
            if (dl + 1u + nl >= TM_UWP_PATH_MAX) continue;
            wchar_t full[TM_UWP_PATH_MAX];
            memcpy(full, dirs[d], dl * sizeof(wchar_t));
            full[dl] = L'\\';
            memcpy(full + dl + 1u, fd.cFileName, (nl + 1u) * sizeof(wchar_t));
            uwp_cand_insert(cands, &count, max_cands, full, sc);
        } while (FindNextFileW(hf, &fd));
        FindClose(hf);
    }
    return count;
}

static bool extract_uwp_asset_icon(const wchar_t *exe_path, uint8_t *out_rgba) {
    UwpAssetCand cands[12];
    int n = collect_uwp_asset_candidates(exe_path, cands, 12);
    for (int i = 0; i < n; i++) {
        if (extract_via_image_factory(cands[i].path, 48, 48, SIIGBF_RESIZETOFIT, out_rgba)) {
            return true;
        }
    }
    return false;
}

static bool extract_icon_rgba_core(const wchar_t *path, const wchar_t *aumid, int depth,
                                   bool skip_uwp_asset, uint8_t *out_rgba) {
    bool has_path = path && path[0];

    // 1. Packaged / MSIX app: shell:AppsFolder\<AUMID> gives the exact unplated
    //    dark-mode icon Windows 11 Task Manager shows.
    if (aumid && aumid[0]) {
        if (extract_aumid_icon(aumid, out_rgba)) return true;
    }
    if (!has_path) return false;

    // 2. Direct shell:AppsFolder\AUMID path.
    if (starts_with_ci_w(path, L"shell:AppsFolder\\")) {
        return extract_shell_factory_checked(path, out_rgba);
    }

    // 3. Shortcuts (.lnk): shell resolves the target icon; else load target path.
    if (has_ext_ci_w(path, L".lnk") && depth < 2) {
        if (extract_shell_factory_checked(path, out_rgba)) return true;
        wchar_t target[1024];
        if (resolve_lnk_target(path, target, sizeof(target) / sizeof(target[0])) &&
            target[0] && !weq(target, path)) {
            if (extract_icon_rgba_core(target, NULL, depth + 1, skip_uwp_asset, out_rgba)) return true;
        }
    }

    // 4. Packaged app (WindowsApps): manifest-driven logo PNG assets first.
    bool uwp = find_ci_w(path, L"\\WindowsApps\\") != NULL ||
               find_ci_w(path, L"/WindowsApps/") != NULL;
    if (uwp && !skip_uwp_asset) {
        if (extract_uwp_asset_icon(path, out_rgba)) return true;
        if (extract_shell_factory_checked(path, out_rgba)) return true;
    }

    // 5. Win32 EXE extraction chain (generic OS fallback icon is rejected):
    //    SHGetFileInfoW -> ExtractIconExW -> SHDefExtractIconW -> shell factory.
    if (extract_shell_icon(path, out_rgba)) return true;
    if (extract_with_extract_icon_ex(path, out_rgba)) return true;
    if (extract_with_shdef_icon(path, out_rgba)) return true;
    if (extract_shell_factory_checked(path, out_rgba)) return true;
    return false;
}

// Convert an NT device path (\Device\HarddiskVolume3\...) into a DOS drive
// path (C:\...) so the shell icon helpers accept it.
static bool normalize_nt_device_path(const wchar_t *in, wchar_t *out, size_t cap) {
    if (!in || !out || cap < 4) return false;
    out[0] = 0;
    if (_wcsnicmp(in, L"\\Device\\", 8) != 0) return false;
    for (wchar_t letter = L'A'; letter <= L'Z'; letter++) {
        wchar_t drive[3] = { letter, L':', 0 };
        wchar_t dev[1024];
        DWORD n = QueryDosDeviceW(drive, dev, (DWORD)(sizeof(dev) / sizeof(dev[0])));
        if (n == 0) continue;
        size_t dl = wlen_bounded(dev, 1023);
        if (dl == 0) continue;
        if (_wcsnicmp(in, dev, dl) != 0) continue;
        const wchar_t *rest = in + dl;
        if (*rest != L'\\' && *rest != 0) continue;
        size_t rl = wlen_bounded(rest, 4096);
        if (2u + rl + 1u > cap) continue;
        out[0] = letter;
        out[1] = L':';
        memcpy(out + 2, rest, (rl + 1u) * sizeof(wchar_t));
        return true;
    }
    return false;
}

// Main icon extraction entry point. Runs on the tm-meta worker thread (or a
// cache-miss caller such as startup resolution). COM is initialized for the
// call and balanced before returning.
static bool extract_icon_rgba_ex(const wchar_t *path, const wchar_t *aumid, bool skip_uwp_asset, uint8_t *out_rgba) {
    if ((!path || !path[0]) && (!aumid || !aumid[0])) return false;
    wchar_t norm[1024];
    const wchar_t *use_path = path;
    if (path && path[0] && starts_with_ci_w(path, L"\\Device\\") &&
        normalize_nt_device_path(path, norm, sizeof(norm) / sizeof(norm[0]))) {
        use_path = norm;
    }
    HRESULT co = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE);
    bool co_ok = SUCCEEDED(co);
    bool ok = extract_icon_rgba_core(use_path, aumid, 0, skip_uwp_asset, out_rgba);
    if (co_ok) CoUninitialize();
    return ok;
}

// ============================================================================
// Icon slot table
// ============================================================================

static uint32_t icon_find_locked(uint64_t hash) {
    uint32_t limit = g_icon_next < TM_ICON_SERVICE ? g_icon_next : TM_ICON_SERVICE;
    for (uint32_t s = TM_ICON_FIRST_PROC; s < limit; s++) {
        if (atomic_load_explicit(&g_icon_slots[s].rev, memory_order_relaxed) != 0 &&
            g_icon_slots[s].path_hash == hash) return s;
    }
    return 0;
}

static void icon_bump_lru_locked(uint32_t slot) {
    uint64_t ck = atomic_fetch_add_explicit(&g_lru_clock, 1u, memory_order_relaxed) + 1u;
    atomic_store_explicit(&g_icon_slots[slot].last_used, ck, memory_order_relaxed);
}

// Hash key for the icon slot cache. Processes with an AUMID use an AUMID-mixed
// namespace so a path-only failure can never mask a working shell AUMID icon.
static uint64_t hash_key_w(const wchar_t *path, const wchar_t *aumid) {
    uint64_t h = hash_path_w(path ? path : L"");
    if (aumid && aumid[0]) {
        h ^= 0x9E3779B97F4A7C15ULL;
        h *= 1099511628211ULL;
        h ^= hash_path_w(aumid);
        h *= 1099511628211ULL;
    }
    return h ? h : 1;
}

static uint32_t icon_lookup_common_ex(const wchar_t *path, const wchar_t *aumid, bool skip_uwp_asset) {
    bool has_path = path && path[0];
    bool has_aumid = aumid && aumid[0];
    if (!has_path && !has_aumid) return TM_ICON_DEFAULT_EXE;
    uint64_t hash = hash_key_w(path, aumid);
    if (skip_uwp_asset) hash ^= 0xD6E8FEB86659FD93ULL;

    // Fast hit path: shared lock only, no disk access. Also checks the negative
    // cache so an unextractable path is never rescanned.
    AcquireSRWLockShared(&g_icon_lock);
    uint32_t found = icon_find_locked(hash);
    if (found) {
        icon_bump_lru_locked(found);
        ReleaseSRWLockShared(&g_icon_lock);
        return found;
    }
    bool failed_before = icon_fail_has_locked(hash);
    ReleaseSRWLockShared(&g_icon_lock);
    if (failed_before) return TM_ICON_DEFAULT_EXE;

    uint8_t rgba[TM_ICON_BYTES];
    bool extracted = extract_icon_rgba_ex(path, aumid, skip_uwp_asset, rgba);
    if (extracted && !icon_has_pixels(rgba, TM_ICON_DIM)) extracted = false;

    uint32_t slot = 0;
    AcquireSRWLockExclusive(&g_icon_lock);
    found = icon_find_locked(hash);
    if (found) {
        icon_bump_lru_locked(found);
        ReleaseSRWLockExclusive(&g_icon_lock);
        return found;
    }
    if (icon_fail_has_locked(hash)) {
        ReleaseSRWLockExclusive(&g_icon_lock);
        return TM_ICON_DEFAULT_EXE;
    }
    if (!extracted) {
        icon_fail_add_locked(hash);
        ReleaseSRWLockExclusive(&g_icon_lock);
        return TM_ICON_DEFAULT_EXE;
    }
    if (g_icon_next < TM_ICON_SERVICE) {
        slot = g_icon_next++;
    } else {
        // LRU eviction among dynamic slots [TM_ICON_FIRST_PROC..TM_ICON_SLOTS-1].
        slot = TM_ICON_FIRST_PROC;
        uint64_t oldest = UINT64_MAX;
        for (uint32_t s = TM_ICON_FIRST_PROC; s < TM_ICON_SERVICE; s++) {
            uint64_t lu = atomic_load_explicit(&g_icon_slots[s].last_used, memory_order_relaxed);
            if (lu < oldest) { oldest = lu; slot = s; }
        }
    }
    TmIconSlot *e = &g_icon_slots[slot];
    e->path_hash = hash;
    memcpy(e->px, rgba, TM_ICON_BYTES);
    uint64_t ck = atomic_fetch_add_explicit(&g_lru_clock, 1u, memory_order_relaxed) + 1u;
    atomic_store_explicit(&e->last_used, ck, memory_order_relaxed);
    uint32_t rev = atomic_load_explicit(&e->rev, memory_order_relaxed) + 1u;
    if (rev == 0u) rev = 1u;
    // Bump slot rev (release) then the global icon generation so the UI sees
    // the replaced/new icon on both its global check and per-slot check.
    atomic_store_explicit(&e->rev, rev, memory_order_release);
    icon_gen_bump();
    ReleaseSRWLockExclusive(&g_icon_lock);
    return slot;
}

uint32_t tm_meta_icon_for_path(const wchar_t *path) {
    return icon_lookup_common_ex(path, NULL, false);
}

uint32_t tm_meta_icon_for_aumid(const wchar_t *aumid) {
    if (!aumid || !aumid[0]) return TM_ICON_DEFAULT_EXE;
    return icon_lookup_common_ex(NULL, aumid, false);
}

// Internal worker variant that also supplies the process's Application User
// Model ID so packaged apps resolve via shell:AppsFolder<AUMID>.
static uint32_t icon_lookup_common(const wchar_t *path, const wchar_t *aumid) {
    return icon_lookup_common_ex(path, aumid, false);
}

static uint32_t tm_meta_icon_for_exe_only(const wchar_t *path) {
    return icon_lookup_common_ex(path, NULL, true);
}

uint32_t tm_meta_icon_for_path_small(const wchar_t *path) {
    if (!path || !path[0]) return TM_ICON_DEFAULT_EXE;
    uint64_t hash = hash_path_w(path) ^ 0xA24BAED4963EE407ULL;
    AcquireSRWLockShared(&g_icon_lock);
    uint32_t found = icon_find_locked(hash);
    if (found) { icon_bump_lru_locked(found); ReleaseSRWLockShared(&g_icon_lock); return found; }
    bool fb = icon_fail_has_locked(hash);
    ReleaseSRWLockShared(&g_icon_lock);
    if (fb) return TM_ICON_DEFAULT_EXE;
    uint8_t rgba[TM_ICON_BYTES];
    HRESULT co = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE);
    bool ok = extract_shell_icon_small(path, rgba) && icon_has_pixels(rgba, TM_ICON_DIM);
    if (SUCCEEDED(co)) CoUninitialize();
    AcquireSRWLockExclusive(&g_icon_lock);
    found = icon_find_locked(hash);
    if (found) { icon_bump_lru_locked(found); ReleaseSRWLockExclusive(&g_icon_lock); return found; }
    if (!ok) { icon_fail_add_locked(hash); ReleaseSRWLockExclusive(&g_icon_lock); return TM_ICON_DEFAULT_EXE; }
    uint32_t slot = (g_icon_next < TM_ICON_SERVICE) ? g_icon_next++ : TM_ICON_FIRST_PROC;
    memcpy(g_icon_slots[slot].px, rgba, TM_ICON_BYTES);
    g_icon_slots[slot].path_hash = hash;
    atomic_fetch_add_explicit(&g_icon_slots[slot].rev, 1u, memory_order_release);
    icon_bump_lru_locked(slot);
    icon_gen_bump();
    ReleaseSRWLockExclusive(&g_icon_lock);
    return slot;
}

uint32_t tm_meta_icon_blank_doc(void) {
    const uint64_t hash = 0x517CC1B727220A95ULL;
    AcquireSRWLockShared(&g_icon_lock);
    uint32_t found = icon_find_locked(hash);
    if (found) { icon_bump_lru_locked(found); ReleaseSRWLockShared(&g_icon_lock); return found; }
    ReleaseSRWLockShared(&g_icon_lock);
    SHFILEINFOW sfi; memset(&sfi, 0, sizeof sfi);
    uint8_t rgba[TM_ICON_BYTES]; bool ok = false;
    if (SHGetFileInfoW(L"Program", FILE_ATTRIBUTE_NORMAL, &sfi, sizeof sfi, SHGFI_ICON | SHGFI_SMALLICON | SHGFI_USEFILEATTRIBUTES) && sfi.hIcon) {
        ok = hicon_to_icon24(sfi.hIcon, 16, rgba) && icon_has_pixels(rgba, TM_ICON_DIM);
        DestroyIcon(sfi.hIcon);
    }
    if (!ok) return TM_ICON_DEFAULT_EXE;
    AcquireSRWLockExclusive(&g_icon_lock);
    uint32_t slot = (g_icon_next < TM_ICON_SERVICE) ? g_icon_next++ : TM_ICON_FIRST_PROC;
    memcpy(g_icon_slots[slot].px, rgba, TM_ICON_BYTES);
    g_icon_slots[slot].path_hash = hash;
    atomic_fetch_add_explicit(&g_icon_slots[slot].rev, 1u, memory_order_release);
    icon_bump_lru_locked(slot); icon_gen_bump();
    ReleaseSRWLockExclusive(&g_icon_lock);
    return slot;
}

static uint32_t tm_meta_icon_for_path_aumid(const wchar_t *path, const wchar_t *aumid) {
    return icon_lookup_common_ex(path, aumid, false);
}

uint32_t tm_meta_icon_rev(uint32_t slot) {
    if (tm_mock_active()) {
        uint32_t r = tm_mock_icon_rev(slot);
        if (r != 0) return r;
    }
    // Slot 0 is not an icon: it returns the global monotonic icon generation.
    // The UI polls this single value instead of scanning all 200 slots.
    if (slot == 0u) return atomic_load_explicit(&g_icon_gen, memory_order_acquire);
    if (slot >= TM_ICON_SLOTS) return 0;
    return atomic_load_explicit(&g_icon_slots[slot].rev, memory_order_acquire);
}

uint64_t tm_get_icon(uint32_t slot, uint8_t *out, uint64_t cap) {
    if (tm_mock_active()) {
        uint64_t r = tm_mock_get_icon(slot, out, cap);
        if (r != 0) return r;
    }
    if (slot >= TM_ICON_SLOTS) return 0;
    AcquireSRWLockShared(&g_icon_lock);
    TmIconSlot *e = &g_icon_slots[slot];
    uint32_t rev = atomic_load_explicit(&e->rev, memory_order_relaxed);
    if (rev == 0) {
        ReleaseSRWLockShared(&g_icon_lock);
        return 0;
    }
    if (out && cap >= TM_ICON_BYTES) memcpy(out, e->px, TM_ICON_BYTES);
    ReleaseSRWLockShared(&g_icon_lock);
    return (uint64_t)TM_ICON_DIM | ((uint64_t)TM_ICON_DIM << 16) | ((uint64_t)rev << 32);
}

// ============================================================================
// Process metadata cache
// ============================================================================

static TmProcMeta *meta_find_locked(uint32_t pid) {
    if (!g_meta) return NULL;
    uint32_t idx = (pid * 2654435761u) % TM_META_CAP;
    for (uint32_t i = 0; i < TM_META_CAP; i++) {
        TmProcMeta *e = &g_meta[(idx + i) % TM_META_CAP];
        if (!e->used) return NULL;
        if (e->pid == pid) return e;
    }
    return NULL;
}

static bool meta_pid_alive(uint32_t pid) {
    if (pid == 0 || pid == 4) return true;
    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION | SYNCHRONIZE, FALSE, pid);
    if (!h) {
        DWORD err = GetLastError();
        if (err == ERROR_INVALID_PARAMETER) return false; // PID does not exist
        return true; // access denied / protected: assume still alive
    }
    DWORD wr = WaitForSingleObject(h, 0);
    CloseHandle(h);
    return wr != WAIT_OBJECT_0; // signaled = process exited
}

// Rebuild the open-addressed table without victim_pid so every surviving entry
// keeps a valid probe chain, then g_meta has at least one empty slot again.
static void meta_reclaim_pid_locked(uint32_t victim_pid) {
    TmProcMeta *tmp = (TmProcMeta *)calloc(TM_META_CAP, sizeof(TmProcMeta));
    if (!tmp) return;
    for (uint32_t i = 0; i < TM_META_CAP; i++) {
        const TmProcMeta *src = &g_meta[i];
        if (!src->used || src->pid == victim_pid) continue;
        uint32_t idx = (src->pid * 2654435761u) % TM_META_CAP;
        for (uint32_t j = 0; j < TM_META_CAP; j++) {
            TmProcMeta *dst = &tmp[(idx + j) % TM_META_CAP];
            if (!dst->used) {
                *dst = *src;
                break;
            }
        }
    }
    memcpy(g_meta, tmp, (size_t)TM_META_CAP * sizeof(TmProcMeta));
    free(tmp);
}

static TmProcMeta *meta_insert_locked(uint32_t pid) {
    if (!g_meta) {
        g_meta = (TmProcMeta *)calloc(TM_META_CAP, sizeof(TmProcMeta));
        if (!g_meta) return NULL;
    }
    uint32_t idx = (pid * 2654435761u) % TM_META_CAP;
    for (uint32_t i = 0; i < TM_META_CAP; i++) {
        TmProcMeta *e = &g_meta[(idx + i) % TM_META_CAP];
        if (!e->used) {
            memset(e, 0, sizeof *e);
            e->used = 1;
            e->pid = pid;
            e->last_touch = ++g_meta_clock;
            return e;
        }
        if (e->pid == pid) return e;
    }
    // Table full: prefer reclaiming the oldest entry whose PID is gone; only
    // evict a live PID if every entry belongs to a running process.
    TmProcMeta *victim = NULL;
    uint64_t best = UINT64_MAX;
    for (int pass = 0; pass < 2 && !victim; pass++) {
        for (uint32_t i = 0; i < TM_META_CAP; i++) {
            TmProcMeta *e = &g_meta[i];
            if (!e->used) continue;
            if (pass == 0 && meta_pid_alive(e->pid)) continue;
            if (!victim || e->last_touch < best) {
                victim = e;
                best = e->last_touch;
            }
        }
    }
    uint32_t victim_pid = victim ? victim->pid : g_meta[idx].pid;
    if (victim_pid != pid) meta_reclaim_pid_locked(victim_pid);
    for (uint32_t i = 0; i < TM_META_CAP; i++) {
        TmProcMeta *e = &g_meta[(idx + i) % TM_META_CAP];
        if (!e->used) {
            memset(e, 0, sizeof *e);
            e->used = 1;
            e->pid = pid;
            e->last_touch = ++g_meta_clock;
            return e;
        }
    }
    // Defensive fallback (allocation failed during reclaim): overwrite home.
    TmProcMeta *e = &g_meta[idx];
    memset(e, 0, sizeof *e);
    e->used = 1;
    e->pid = pid;
    e->last_touch = ++g_meta_clock;
    return e;
}

static void fallback_desc_from_exe(const char *name, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (!name || !name[0]) return;
    size_t n = strlen(name);
    /* Keep .exe suffix when PE has no FileDescription (matches Windows 11 Task Manager). */
    if (n >= cap) n = cap - 1;
    memcpy(out, name, n);
    out[n] = 0;
}

static void meta_request_reset_locked(TmProcMeta *e, uint32_t pid, const char *name) {
    e->icon_slot = TM_ICON_DEFAULT_EXE;
    e->exe_icon_slot = TM_ICON_DEFAULT_EXE;
    e->ready = 0;
    e->queued = 0;
    e->cmd_state = 0;
    e->gen++;
    e->last_touch = ++g_meta_clock;
    e->path_w[0] = 0;
    e->path[0] = 0;
    e->cmd[0] = 0;
    e->arch[0] = 0;
    e->pub[0] = 0;
    e->pkg[0] = 0;
    e->pkg_desc[0] = 0;
    copy_z(e->exe, sizeof e->exe, name);
    fallback_desc_from_exe(name, e->desc, sizeof e->desc);
    if (g_q_count < TM_META_QUEUE_CAP) {
        TmQueueItem it;
        it.pid = pid;
        it.gen = e->gen;
        g_queue[g_q_tail] = it;
        g_q_tail = (g_q_tail + 1u) % TM_META_QUEUE_CAP;
        g_q_count++;
        e->queued = 1;
    }
}

bool tm_meta_try_request(uint32_t pid, const wchar_t *exe_name) {
    if (!atomic_load(&g_started)) return false;

    if (pid == 0 || pid == 4) {
        AcquireSRWLockExclusive(&g_meta_lock);
        TmProcMeta *e = meta_find_locked(pid);
        if (!e) e = meta_insert_locked(pid);
        if (e && !e->ready) {
            e->ready = 1;
            e->queued = 0;
            e->cmd_state = 0;
            e->icon_slot = TM_ICON_DEFAULT_EXE;
    e->exe_icon_slot = TM_ICON_DEFAULT_EXE;
            e->gen++;
            e->path_w[0] = 0;
            e->path[0] = 0;
            e->cmd[0] = 0;
            e->arch[0] = 0;
            e->exe[0] = 0;
            copy_z(e->desc, sizeof e->desc, pid == 0 ? "System Idle Process" : "System");
            copy_z(e->pub, sizeof e->pub, "Microsoft Windows");
        }
        bool ok = (e != NULL);
        ReleaseSRWLockExclusive(&g_meta_lock);
        return ok;
    }

    char name[128];
    w2u(exe_name ? exe_name : L"", name, sizeof name);

    bool signal = false;
    bool ok = false;
    AcquireSRWLockExclusive(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    bool need = false;
    if (!e) {
        e = meta_insert_locked(pid);
        need = true;
    } else {
        bool mismatch = (e->exe[0] && name[0] && !ascii_ieq(e->exe, name));
        if (mismatch) need = true;                     // PID was reused by another executable
        else if (e->ready || e->queued) ok = true;     // already ready or queued
        else need = true;                              // never queued (ring was full)
    }
    if (need && e) {
        meta_request_reset_locked(e, pid, name);
        ok = (e->queued != 0);
        signal = ok;
    }
    ReleaseSRWLockExclusive(&g_meta_lock);
    if (signal && g_meta_event) SetEvent(g_meta_event);
    return ok;
}

void tm_meta_request(uint32_t pid, const wchar_t *exe_name) {
    (void)tm_meta_try_request(pid, exe_name);
}

static void fetch_command_line_pid(uint32_t pid, char *out, size_t cap);

uint32_t tm_meta_get_info(uint32_t pid, char *desc_out, size_t desc_cap,
                          char *pub_out, size_t pub_cap,
                          char *path_out, size_t path_cap,
                          char *cmd_out, size_t cmd_cap,
                          char *arch_out, size_t arch_cap) {
    if (desc_out && desc_cap) desc_out[0] = 0;
    if (pub_out && pub_cap) pub_out[0] = 0;
    if (path_out && path_cap) path_out[0] = 0;
    if (cmd_out && cmd_cap) cmd_out[0] = 0;
    if (arch_out && arch_cap) arch_out[0] = 0;

    if (pid == 0 || pid == 4) {
        copy_z(desc_out, desc_cap, pid == 0 ? "System Idle Process" : "System");
        copy_z(pub_out, pub_cap, "Microsoft Windows");
        return TM_ICON_DEFAULT_EXE;
    }

    uint32_t slot = TM_ICON_DEFAULT_EXE;
    uint32_t pid_fetch = 0;
    uint32_t fetch_gen = 0;
    AcquireSRWLockShared(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e) {
        if (e->ready && e->icon_slot > 0 && e->icon_slot < TM_ICON_SLOTS) slot = e->icon_slot;
        copy_z(desc_out, desc_cap, e->desc);
        copy_z(pub_out, pub_cap, e->pub);
        copy_z(path_out, path_cap, e->path);
        copy_z(cmd_out, cmd_cap, e->cmd);
        copy_z(arch_out, arch_cap, e->arch);
        // Command line is fetched only when the caller asks for it (cmd_out != NULL)
        // and only once per process; the background scan never reads it.
        if (cmd_out && cmd_cap > 0 && e->ready && e->cmd[0] == 0 && e->cmd_state == 0) {
            pid_fetch = pid;
            fetch_gen = e->gen;
        }
    }
    ReleaseSRWLockShared(&g_meta_lock);

    if (pid_fetch != 0) {
        char cmd[1024];
        cmd[0] = 0;
        fetch_command_line_pid(pid_fetch, cmd, sizeof cmd);
        AcquireSRWLockExclusive(&g_meta_lock);
        TmProcMeta *e2 = meta_find_locked(pid_fetch);
        // Only latch cmd_state when a command line was actually retrieved so
        // transient failures (access denied, process starting) retry later.
        if (e2 && e2->gen == fetch_gen && cmd[0]) {
            e2->cmd_state = 1;
            copy_z(e2->cmd, sizeof e2->cmd, cmd);
            copy_z(cmd_out, cmd_cap, cmd);
        }
        ReleaseSRWLockExclusive(&g_meta_lock);
    }
    return slot;
}

void tm_meta_get_path_w(uint32_t pid, wchar_t *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (pid == 0 || pid == 4) return;

    AcquireSRWLockShared(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e && (e->path_w[0] || e->ready)) {
        if (e->path_w[0]) {
            size_t n = wlen_bounded(e->path_w, 519);
            if (n >= cap) n = cap - 1;
            memcpy(out, e->path_w, n * sizeof(wchar_t));
            out[n] = 0;
        }
        ReleaseSRWLockShared(&g_meta_lock);
        return;
    }
    ReleaseSRWLockShared(&g_meta_lock);

    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!h) return;
    wchar_t buf[1024];
    DWORD len = 1024;
    if (QueryFullProcessImageNameW(h, 0, buf, &len) && len > 0) {
        size_t n = len < 1023 ? (size_t)len : 1023;
        buf[n] = 0;
        if (n >= cap) n = cap - 1;
        memcpy(out, buf, n * sizeof(wchar_t));
        out[n] = 0;
    }
    CloseHandle(h);
}

void tm_meta_get_cmd_w(uint32_t pid, wchar_t *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (pid == 0 || pid == 4) return;
    char cmd[1024];
    cmd[0] = 0;
    AcquireSRWLockShared(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e && e->cmd[0]) copy_z(cmd, sizeof cmd, e->cmd);
    ReleaseSRWLockShared(&g_meta_lock);
    if (!cmd[0]) return;
    (void)tm_utf8_to_wstr(cmd, strlen(cmd), out, cap);
}

// ============================================================================
// Worker: architecture, command line, version info
// ============================================================================

typedef BOOL (WINAPI *FnIsWow64Process2)(HANDLE, USHORT *, USHORT *);
typedef LONG (WINAPI *FnNtQueryInformationProcess)(HANDLE, ULONG, PVOID, ULONG, PULONG);

static _Atomic(void *) g_fn_wow64_2 = NULL;
static _Atomic(void *) g_fn_nt_query = NULL;

static void query_arch(HANDLE h, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    FnIsWow64Process2 fn2 = (FnIsWow64Process2)load_proc_once(&g_fn_wow64_2,
                                                               GetModuleHandleW(L"kernel32.dll"),
                                                               "IsWow64Process2");
    if (fn2) {
        USHORT pm = 0, nm = 0;
        if (fn2(h, &pm, &nm)) {
            USHORT m = pm ? pm : nm;
            const char *a = "";
            switch (m) {
                case 0x8664: a = "x64"; break;
                case 0x014c: a = "x86"; break;
                case 0xaa64: a = "ARM64"; break;
                default: a = (pm == 0) ? "x64" : ""; break;
            }
            if (a[0]) {
                copy_z(out, cap, a);
                return;
            }
        }
    }
    BOOL wow = FALSE;
    if (IsWow64Process(h, &wow)) {
        if (wow) {
            copy_z(out, cap, "x86");
            return;
        }
        SYSTEM_INFO si;
        GetNativeSystemInfo(&si);
        switch (si.wProcessorArchitecture) {
            case PROCESSOR_ARCHITECTURE_ARM64: copy_z(out, cap, "ARM64"); break;
            case PROCESSOR_ARCHITECTURE_INTEL: copy_z(out, cap, "x86"); break;
            default: copy_z(out, cap, "x64"); break;
        }
    }
}

static void query_command_line(HANDLE h, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    FnNtQueryInformationProcess fn = (FnNtQueryInformationProcess)load_proc_once(
        &g_fn_nt_query, GetModuleHandleW(L"ntdll.dll"), "NtQueryInformationProcess");
    if (!fn) return;

    uint64_t buf[512]; // 4096 bytes
    memset(buf, 0, sizeof buf);
    ULONG ret = 0;
    LONG status = fn(h, 60u /* ProcessCommandLineInformation */, buf, (ULONG)sizeof buf, &ret);
    if (status < 0) return;

    struct {
        USHORT Length;
        USHORT MaximumLength;
        PWSTR Buffer;
    } us;
    memcpy(&us, buf, sizeof us);
    if (!us.Buffer || us.Length == 0) return;
    const uint8_t *base = (const uint8_t *)buf;
    const uint8_t *bp = (const uint8_t *)us.Buffer;
    if (bp < base || bp >= base + sizeof buf) return;
    size_t avail_chars = (size_t)((base + sizeof buf - bp) / sizeof(wchar_t));
    size_t chars = (size_t)us.Length / sizeof(wchar_t);
    if (chars > avail_chars) chars = avail_chars;
    if (chars > 511) chars = 511;
    if (chars == 0) return;
    wchar_t wtmp[512];
    memcpy(wtmp, bp, chars * sizeof(wchar_t));
    wtmp[chars] = 0;
    w2u(wtmp, out, cap);
}

// On-demand command-line fetch (only called from tm_meta_get_info when the
// caller provides cmd_out). Uses PROCESS_QUERY_LIMITED_INFORMATION only.
static void fetch_command_line_pid(uint32_t pid, char *out, size_t cap) {
    if (!out || cap == 0) return;
    out[0] = 0;
    if (pid == 0 || pid == 4) return;
    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!h) return;
    query_command_line(h, out, cap);
    CloseHandle(h);
}

typedef struct {
    wchar_t tag[16];
    bool unicode;
} TmLang;

static void make_lang_tag(wchar_t *tag, unsigned lang, unsigned cp) {
    static const wchar_t hex[] = L"0123456789abcdef";
    tag[0] = hex[(lang >> 12) & 0xFu];
    tag[1] = hex[(lang >> 8) & 0xFu];
    tag[2] = hex[(lang >> 4) & 0xFu];
    tag[3] = hex[lang & 0xFu];
    tag[4] = hex[(cp >> 12) & 0xFu];
    tag[5] = hex[(cp >> 8) & 0xFu];
    tag[6] = hex[(cp >> 4) & 0xFu];
    tag[7] = hex[cp & 0xFu];
    tag[8] = 0;
}

static bool add_lang(TmLang *langs, int *count, int max_count, unsigned lang, unsigned cp) {
    wchar_t tag[16];
    make_lang_tag(tag, lang, cp);
    for (int i = 0; i < *count; i++) {
        if (weq(langs[i].tag, tag)) return false;
    }
    if (*count >= max_count) return false;
    TmLang *l = &langs[*count];
    memcpy(l->tag, tag, sizeof tag);
    l->unicode = (cp == 1200u);
    (*count)++;
    return true;
}

static bool build_ver_path(wchar_t *out, size_t cap, const wchar_t *lang_tag, const wchar_t *key) {
    const wchar_t *prefix = L"\\StringFileInfo\\";
    size_t pos = 0;
    for (const wchar_t *p = prefix; *p; p++) {
        if (pos + 1 >= cap) return false;
        out[pos++] = *p;
    }
    for (const wchar_t *p = lang_tag; *p; p++) {
        if (pos + 1 >= cap) return false;
        out[pos++] = *p;
    }
    if (pos + 1 >= cap) return false;
    out[pos++] = L'\\';
    for (const wchar_t *p = key; *p; p++) {
        if (pos + 1 >= cap) return false;
        out[pos++] = *p;
    }
    out[pos] = 0;
    return true;
}

static bool query_ver_string(const void *data, const TmLang *lang, const wchar_t *key,
                             char *out, size_t cap) {
    if (!out || cap == 0) return false;
    out[0] = 0;
    wchar_t sub[128];
    if (!build_ver_path(sub, 128, lang->tag, key)) return false;
    LPVOID ptr = NULL;
    UINT len = 0;
    if (!VerQueryValueW(data, sub, &ptr, &len) || !ptr || len == 0) return false;

    wchar_t wtmp[256];
    if (lang->unicode) {
        size_t chars = (size_t)len;
        if (chars > 0 && ((const wchar_t *)ptr)[chars - 1] == 0) chars--;
        if (chars > 255) chars = 255;
        memcpy(wtmp, ptr, chars * sizeof(wchar_t));
        wtmp[chars] = 0;
    } else {
        const char *cs = (const char *)ptr;
        size_t n = (size_t)len;
        if (n > 0 && cs[n - 1] == 0) n--;
        if (n > 255) n = 255;
        if (n == 0) return false;
        int wn = MultiByteToWideChar(CP_ACP, 0, cs, (int)n, wtmp, 255);
        if (wn <= 0) return false;
        wtmp[wn] = 0;
    }
    w2u(wtmp, out, cap);
    trim_inplace(out);
    return out[0] != 0;
}

static void query_version_info(const wchar_t *path, char *desc, size_t desc_cap,
                               char *pub, size_t pub_cap) {
    if (desc && desc_cap) desc[0] = 0;
    if (pub && pub_cap) pub[0] = 0;
    if (!path || !path[0]) return;

    DWORD handle = 0;
    DWORD sz = GetFileVersionInfoSizeW(path, &handle);
    if (sz == 0 || sz > 8u * 1024u * 1024u) return;
    void *data = malloc(sz);
    if (!data) return;
    if (!GetFileVersionInfoW(path, 0, sz, data)) {
        free(data);
        return;
    }

    TmLang langs[6];
    int nlangs = 0;
    struct {
        WORD lang;
        WORD cp;
    } *tr = NULL;
    UINT tr_len = 0;
    if (VerQueryValueW(data, L"\\VarFileInfo\\Translation", (LPVOID *)&tr, &tr_len) &&
        tr && tr_len >= 4) {
        UINT count = tr_len / (UINT)sizeof(*tr);
        if (count > 3) count = 3;
        for (UINT i = 0; i < count; i++) {
            add_lang(langs, &nlangs, 4, tr[i].lang, tr[i].cp);
        }
    }
    add_lang(langs, &nlangs, 6, 0x0409u, 0x04b0u); // 040904b0 (Unicode)
    add_lang(langs, &nlangs, 6, 0x0409u, 0x04e4u); // 040904e4 (ANSI)

    for (int i = 0; i < nlangs && desc && desc_cap; i++) {
        if (query_ver_string(data, &langs[i], L"FileDescription", desc, desc_cap) && desc[0]) break;
    }
    for (int i = 0; i < nlangs && pub && pub_cap; i++) {
        if (query_ver_string(data, &langs[i], L"CompanyName", pub, pub_cap) && pub[0]) break;
    }
    free(data);
}

static void meta_process_item(TmQueueItem item) {
    uint32_t pid = item.pid;
    wchar_t path_w[1024];
    path_w[0] = 0;
    wchar_t aumid[TM_AUMID_MAX];
    aumid[0] = 0;
    bool have_path = false;
    char arch[16] = {0};
    char pkg_fam[96] = {0};
    char pkg_desc[96] = {0};

    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (h) {
        DWORD len = 1024;
        if (QueryFullProcessImageNameW(h, 0, path_w, &len) && len > 0 && len < 1024) {
            path_w[len] = 0;
            have_path = true;
        }
        query_arch(h, arch, sizeof arch);
        // Packaged (UWP/MSIX) processes carry an Application User Model ID;
        // the icon worker uses it for shell:AppsFolder<AUMID> resolution.
        query_aumid(h, aumid, TM_AUMID_MAX);
        query_pkg_family(h, aumid, pkg_fam, sizeof pkg_fam);
        // Command line is NOT read here: it is fetched on demand by
        // tm_meta_get_info() only when the caller passes a cmd_out buffer.
        CloseHandle(h);
    }

    char desc[128] = {0};
    char pub[128] = {0};
    uint32_t icon = TM_ICON_DEFAULT_EXE;
    bool from_icon_fallback = false;
    if (!have_path) {
        char req_name[96] = {0};
        AcquireSRWLockShared(&g_meta_lock);
        TmProcMeta *me = meta_find_locked(pid);
        if (me && me->gen == item.gen && me->desc[0]) copy_z(req_name, sizeof req_name, me->desc);
        ReleaseSRWLockShared(&g_meta_lock);
        if (_stricmp(req_name, "MsMpEng.exe") == 0 || _stricmp(req_name, "NisSrv.exe") == 0) {
            const wchar_t *dp = L"C:\\Windows\\System32\\SecurityHealthSystray.exe";
            if (GetFileAttributesW(dp) != INVALID_FILE_ATTRIBUTES) { wcsncpy(path_w, dp, 1023); path_w[1023] = 0; have_path = true; from_icon_fallback = true; }
        } else if (_stricmp(req_name, "conhost.exe") == 0) {
            const wchar_t *cp = L"C:\\Windows\\System32\\conhost.exe";
            if (GetFileAttributesW(cp) != INVALID_FILE_ATTRIBUTES) { wcsncpy(path_w, cp, 1023); path_w[1023] = 0; have_path = true; }
        } else if (_stricmp(req_name, "WmiPrvSE.exe") == 0) {
            const wchar_t *wp = L"C:\\Windows\\System32\\wbem\\WmiPrvSE.exe";
            if (GetFileAttributesW(wp) != INVALID_FILE_ATTRIBUTES) { wcsncpy(path_w, wp, 1023); path_w[1023] = 0; have_path = true; }
        } else if (_stricmp(req_name, "NVDisplay.Container.exe") == 0) {
            wchar_t ip[1024] = L""; DWORD ips = sizeof(ip);
            if (RegGetValueW(HKEY_LOCAL_MACHINE, L"SYSTEM\\CurrentControlSet\\Services\\NVDisplay.ContainerLocalSystem", L"ImagePath", RRF_RT_REG_SZ | RRF_RT_REG_EXPAND_SZ, NULL, ip, &ips) == ERROR_SUCCESS && ip[0]) {
                wchar_t *s = ip; if (*s == L'"') { s++; wchar_t *q = wcschr(s, L'"'); if (q) *q = 0; } else { wchar_t *sp = wcsstr(s, L".exe"); if (sp) sp[4] = 0; }
                if (GetFileAttributesW(s) != INVALID_FILE_ATTRIBUTES) { wcsncpy(path_w, s, 1023); path_w[1023] = 0; have_path = true; }
            }
        }
    }
    if (have_path && !from_icon_fallback) {
        // Version info cache keyed by normalized path hash (worker thread only).
        uint64_t ph = hash_path_w(path_w);
        if (g_ver_cache) {
            TmVerCacheEntry *vc = &g_ver_cache[(size_t)((ph ^ (ph >> 32)) & (TM_VER_CACHE_CAP - 1u))];
            if (vc->valid && vc->hash == ph) {
                copy_z(desc, sizeof desc, vc->desc);
                copy_z(pub, sizeof pub, vc->pub);
            } else {
                query_version_info(path_w, desc, sizeof desc, pub, sizeof pub);
                vc->valid = true;
                vc->hash = ph;
                copy_z(vc->desc, sizeof vc->desc, desc);
                copy_z(vc->pub, sizeof vc->pub, pub);
            }
        } else {
            query_version_info(path_w, desc, sizeof desc, pub, sizeof pub);
        }
    }
    if (desc[0] && !desc[1]) desc[0] = 0; // guard corrupt 1-char PE FileDescription (e.g. "C")
    if (aumid[0]) {
        (void)query_aumid_display_name(aumid, pkg_desc, sizeof pkg_desc);
    }
    uint32_t exe_icon = TM_ICON_DEFAULT_EXE;
    if (have_path) {
        exe_icon = tm_meta_icon_for_exe_only(path_w);
    }
    if (have_path || aumid[0]) {
        icon = aumid[0] ? tm_meta_icon_for_path_aumid(have_path ? path_w : NULL, aumid) : exe_icon;
    }

    AcquireSRWLockExclusive(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e && e->gen == item.gen) {
        if (!e->ready) {
            if (desc[0]) copy_z(e->desc, sizeof e->desc, desc);
            if (pub[0]) copy_z(e->pub, sizeof e->pub, pub);
            if (have_path) {
                size_t n = wlen_bounded(path_w, 1023);
                if (n > 519) n = 519;
                memcpy(e->path_w, path_w, n * sizeof(wchar_t));
                e->path_w[n] = 0;
                w2u(path_w, e->path, sizeof e->path);
            }
            if (arch[0]) copy_z(e->arch, sizeof e->arch, arch);
            if (pkg_fam[0]) copy_z(e->pkg, sizeof e->pkg, pkg_fam);
            if (pkg_desc[0]) copy_z(e->pkg_desc, sizeof e->pkg_desc, pkg_desc);
            e->icon_slot = icon;
            e->exe_icon_slot = exe_icon;
            e->ready = 1;
        }
        e->queued = 0;
    }
    ReleaseSRWLockExclusive(&g_meta_lock);
}

void tm_meta_get_pkg_desc(uint32_t pid, char *out, size_t cap) {
    if (out && cap) out[0] = 0;
    if (pid == 0 || pid == 4 || !out || cap == 0) return;
    AcquireSRWLockShared(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e && e->pkg_desc[0]) copy_z(out, cap, e->pkg_desc);
    ReleaseSRWLockShared(&g_meta_lock);
}

uint32_t tm_meta_get_exe_icon(uint32_t pid) {
    if (pid == 0 || pid == 4) return TM_ICON_DEFAULT_EXE;
    uint32_t slot = TM_ICON_DEFAULT_EXE;
    AcquireSRWLockShared(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e && e->ready && e->exe_icon_slot > 0 && e->exe_icon_slot < TM_ICON_SLOTS) slot = e->exe_icon_slot;
    ReleaseSRWLockShared(&g_meta_lock);
    return slot;
}

bool tm_meta_aumid_display(const wchar_t *aumid, char *out, size_t cap) {
    return query_aumid_display_name(aumid, out, cap);
}

static void uwp_ensure_enumerated(void) {
    if (atomic_load_explicit(&g_uwp_enum_done, memory_order_acquire)) return;
    static const GUID k_iid_si = { 0x43826d1eu, 0xe718u, 0x42eeu, { 0xbcu, 0x55u, 0xa1u, 0xe2u, 0x61u, 0xc3u, 0x7bu, 0xfeu } };
    static const GUID k_bhid_enum = { 0x94f60519u, 0x2850u, 0x4924u, { 0xaau, 0x5au, 0xd1u, 0x5eu, 0x84u, 0x86u, 0x80u, 0x39u } };
    static const GUID k_iid_enum = { 0x70629033u, 0xe363u, 0x4a28u, { 0xa5u, 0x67u, 0x0du, 0xb7u, 0x80u, 0x06u, 0xe6u, 0xd7u } };
    HRESULT hr_co = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE);
    TmUwpEntry tmp[160];
    uint32_t count = 0;
    IShellItem *folder = NULL;
    if (SUCCEEDED(SHCreateItemFromParsingName(L"shell:AppsFolder", NULL, &k_iid_si, (void **)&folder)) && folder) {
        IEnumShellItems *en = NULL;
        if (SUCCEEDED(folder->lpVtbl->BindToHandler(folder, NULL, &k_bhid_enum, &k_iid_enum, (void **)&en)) && en) {
            IShellItem *it = NULL;
            ULONG fetched = 0;
            while (count < 160u && en->lpVtbl->Next(en, 1, &it, &fetched) == S_OK && fetched == 1 && it) {
                PWSTR parse = NULL;
                if (SUCCEEDED(it->lpVtbl->GetDisplayName(it, SIGDN_PARENTRELATIVEPARSING, &parse)) && parse) {
                    if (wcschr(parse, L'!') != NULL) {
                        PWSTR disp = NULL;
                        if (SUCCEEDED(it->lpVtbl->GetDisplayName(it, SIGDN_NORMALDISPLAY, &disp)) && disp) {
                            char nm[128];
                            w2u(disp, nm, sizeof nm);
                            CoTaskMemFree(disp);
                            if (nm[0] && nm[1]) {
                                if (find_ci_w(parse, L"Microsoft.Getstarted") || find_ci_w(parse, L"MicrosoftWindows.Client.")) { CoTaskMemFree(parse); it->lpVtbl->Release(it); it = NULL; continue; }
                                const char *use_nm = nm;
                                if (wcsstr(parse, L"M365Companions")) use_nm = "Microsoft 365 companions";
                                else if (wcsstr(parse, L"windowscommunicationsapps")) use_nm = "Mail and Calendar";
                                bool dup_u = false;
                                for (uint32_t dk = 0; dk < count; dk++) if (_stricmp(tmp[dk].name, use_nm) == 0) { dup_u = true; break; }
                                if (!dup_u) {
                                    copy_z(tmp[count].name, sizeof tmp[count].name, use_nm);
                                    wcsncpy(tmp[count].aumid, parse, 255);
                                    tmp[count].aumid[255] = 0;
                                    tmp[count].icon_slot = TM_ICON_DEFAULT_EXE;
                                    count++;
                                }
                            }
                        }
                    }
                    CoTaskMemFree(parse);
                }
                it->lpVtbl->Release(it);
                it = NULL;
            }
            en->lpVtbl->Release(en);
        }
        folder->lpVtbl->Release(folder);
    }
    if (SUCCEEDED(hr_co)) CoUninitialize();
    AcquireSRWLockExclusive(&g_uwp_lock);
    if (!atomic_load_explicit(&g_uwp_enum_done, memory_order_relaxed)) {
        for (uint32_t i = 0; i < count; i++) g_uwp_list[i] = tmp[i];
        g_uwp_count = count;
        g_uwp_icon_cursor = 0;
        atomic_store_explicit(&g_uwp_enum_done, true, memory_order_release);
    }
    ReleaseSRWLockExclusive(&g_uwp_lock);
    if (g_meta_event) SetEvent(g_meta_event);
}

void tm_meta_uwp_enum_bg(void) {
    uwp_ensure_enumerated();
    if (g_meta_event) SetEvent(g_meta_event);
}

void tm_meta_uwp_prefetch_start(void) {
    atomic_store_explicit(&g_uwp_priority, true, memory_order_release);
    uwp_ensure_enumerated();
    if (g_meta_event) SetEvent(g_meta_event);
}

uint32_t tm_meta_uwp_icon_cached(const char *name) {
    if (!name || !name[0] || !atomic_load_explicit(&g_uwp_enum_done, memory_order_acquire)) return 0;
    uint32_t sl = 0;
    AcquireSRWLockShared(&g_uwp_lock);
    for (uint32_t i = 0; i < g_uwp_count; i++) {
        if (_stricmp(g_uwp_list[i].name, name) == 0 && g_uwp_list[i].icon_slot > TM_ICON_DEFAULT_EXE && g_uwp_list[i].icon_slot < TM_ICON_SLOTS) {
            sl = g_uwp_list[i].icon_slot; break;
        }
    }
    ReleaseSRWLockShared(&g_uwp_lock);
    return sl;
}

uint32_t tm_meta_uwp_icon_for_name(const char *name) {
    if (!name || !name[0] || !atomic_load_explicit(&g_uwp_enum_done, memory_order_acquire)) return 0;
    uint32_t sl = 0, idx = UINT32_MAX;
    wchar_t aumid[256] = L"";
    AcquireSRWLockShared(&g_uwp_lock);
    for (uint32_t i = 0; i < g_uwp_count; i++) {
        if (_stricmp(g_uwp_list[i].name, name) == 0) {
            if (g_uwp_list[i].icon_slot > TM_ICON_DEFAULT_EXE && g_uwp_list[i].icon_slot < TM_ICON_SLOTS) sl = g_uwp_list[i].icon_slot;
            else { idx = i; wcsncpy(aumid, g_uwp_list[i].aumid, 255); aumid[255] = 0; }
            break;
        }
    }
    ReleaseSRWLockShared(&g_uwp_lock);
    if (!sl && idx != UINT32_MAX && aumid[0]) {
        sl = tm_meta_icon_for_aumid(aumid);
        if (sl > TM_ICON_DEFAULT_EXE && sl < TM_ICON_SLOTS) {
            AcquireSRWLockExclusive(&g_uwp_lock);
            if (idx < g_uwp_count) g_uwp_list[idx].icon_slot = sl;
            ReleaseSRWLockExclusive(&g_uwp_lock);
        }
    }
    return sl;
}

void tm_meta_enum_uwp_apps(TmUwpAppCb cb, void *ctx) {
    if (!cb) return;
    uwp_ensure_enumerated();
    TmUwpEntry snap[160];
    uint32_t n = 0;
    AcquireSRWLockShared(&g_uwp_lock);
    n = g_uwp_count;
    for (uint32_t i = 0; i < n; i++) snap[i] = g_uwp_list[i];
    ReleaseSRWLockShared(&g_uwp_lock);
    for (uint32_t i = 0; i < n; i++) {
        uint32_t slot = (snap[i].icon_slot > 0 && snap[i].icon_slot < TM_ICON_SLOTS) ? snap[i].icon_slot : TM_ICON_DEFAULT_EXE;
        cb(snap[i].name, slot, ctx);
    }
}

bool tm_meta_find_aumid_by_pfn(const wchar_t *pfn, wchar_t *aumid_out, size_t acap, char *name_out, size_t ncap) {
    if (aumid_out && acap) aumid_out[0] = 0;
    if (name_out && ncap) name_out[0] = 0;
    if (!pfn || !pfn[0]) return false;
    uwp_ensure_enumerated();
    size_t plen = wcslen(pfn);
    bool found = false;
    AcquireSRWLockShared(&g_uwp_lock);
    for (uint32_t i = 0; i < g_uwp_count; i++) {
        if (_wcsnicmp(g_uwp_list[i].aumid, pfn, plen) == 0 && g_uwp_list[i].aumid[plen] == L'!') {
            if (aumid_out && acap) { wcsncpy(aumid_out, g_uwp_list[i].aumid, acap - 1); aumid_out[acap - 1] = 0; }
            if (name_out && ncap) copy_z(name_out, ncap, g_uwp_list[i].name);
            found = true;
            break;
        }
    }
    ReleaseSRWLockShared(&g_uwp_lock);
    return found;
}

void tm_meta_get_pkg(uint32_t pid, char *pkg_out, size_t pkg_cap) {
    if (pkg_out && pkg_cap) pkg_out[0] = 0;
    if (pid == 0 || pid == 4 || !pkg_out || pkg_cap == 0) return;
    AcquireSRWLockShared(&g_meta_lock);
    TmProcMeta *e = meta_find_locked(pid);
    if (e && e->pkg[0]) copy_z(pkg_out, pkg_cap, e->pkg);
    ReleaseSRWLockShared(&g_meta_lock);
}

void tm_meta_prioritize(uint32_t pid) {
    if (pid == 0 || pid == 4 || !atomic_load(&g_started)) return;
    AcquireSRWLockExclusive(&g_meta_lock);
    if (g_q_count > 1) {
        for (uint32_t k = 1; k < g_q_count; k++) {
            uint32_t idx = (g_q_head + k) % TM_META_QUEUE_CAP;
            if (g_queue[idx].pid == pid) {
                TmQueueItem it = g_queue[idx];
                for (uint32_t j = k; j > 0; j--) {
                    uint32_t dst = (g_q_head + j) % TM_META_QUEUE_CAP;
                    uint32_t src = (g_q_head + j - 1u) % TM_META_QUEUE_CAP;
                    g_queue[dst] = g_queue[src];
                }
                g_queue[g_q_head] = it;
                break;
            }
        }
    }
    ReleaseSRWLockExclusive(&g_meta_lock);
}

// ============================================================================
// Worker thread + lifecycle
// ============================================================================

static DWORD WINAPI meta_worker_proc(LPVOID param) {
    (void)param;
    typedef HRESULT (WINAPI *FnSetThreadDescription)(HANDLE, PCWSTR);
    FnSetThreadDescription fn_name = (FnSetThreadDescription)(void *)GetProcAddress(
        GetModuleHandleW(L"kernel32.dll"), "SetThreadDescription");
    if (fn_name) fn_name(GetCurrentThread(), L"tm-meta");

    HRESULT hr = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE);

    uint64_t last_wake = 0;
    bool pending_wake = false;

    for (;;) {
        if (atomic_load(&g_stop)) break;
        DWORD wait_ms = INFINITE;
        if (pending_wake) {
            uint64_t now = GetTickCount64();
            uint64_t elapsed = now - last_wake;
            wait_ms = (elapsed >= TM_WAKE_MS) ? 0u : (DWORD)(TM_WAKE_MS - elapsed);
            if (wait_ms == 0u) {
                tm_win_wake();
                last_wake = GetTickCount64();
                pending_wake = false;
                continue;
            }
        }
        DWORD wr = WaitForSingleObject(g_meta_event, wait_ms);
        if (atomic_load(&g_stop)) break;
        if (wr == WAIT_TIMEOUT) {
            if (pending_wake) {
                tm_win_wake();
                last_wake = GetTickCount64();
                pending_wake = false;
            }
            continue;
        }
        // Drain the queue; wake the UI at most once every TM_WAKE_MS during a burst.
        for (;;) {
            if (atomic_load(&g_stop)) break;
            TmQueueItem item;
            bool has = false;
            if (atomic_load_explicit(&g_uwp_priority, memory_order_acquire) && atomic_load_explicit(&g_uwp_enum_done, memory_order_acquire)) {
                wchar_t ua[256] = L""; uint32_t ui = 0; bool has_u = false;
                AcquireSRWLockExclusive(&g_uwp_lock);
                if (g_uwp_icon_cursor < g_uwp_count) {
                    ui = g_uwp_icon_cursor++;
                    wcsncpy(ua, g_uwp_list[ui].aumid, 255); ua[255] = 0;
                    has_u = true;
                } else {
                    atomic_store_explicit(&g_uwp_priority, false, memory_order_release);
                }
                ReleaseSRWLockExclusive(&g_uwp_lock);
                if (has_u && ua[0]) {
                    uint32_t sl = tm_meta_icon_for_aumid(ua);
                    if (sl > 0 && sl < TM_ICON_SLOTS) {
                        AcquireSRWLockExclusive(&g_uwp_lock);
                        if (ui < g_uwp_count) g_uwp_list[ui].icon_slot = sl;
                        ReleaseSRWLockExclusive(&g_uwp_lock);
                    }
                    uint64_t now_u = GetTickCount64();
                    if (now_u - last_wake >= TM_WAKE_MS) { tm_win_wake(); last_wake = now_u; pending_wake = false; }
                    else pending_wake = true;
                    continue;
                }
            }
            AcquireSRWLockExclusive(&g_meta_lock);
            if (g_q_count > 0) {
                item = g_queue[g_q_head];
                g_q_head = (g_q_head + 1u) % TM_META_QUEUE_CAP;
                g_q_count--;
                has = true;
            }
            ReleaseSRWLockExclusive(&g_meta_lock);
            if (!has) {
                if (atomic_load_explicit(&g_uwp_enum_done, memory_order_acquire)) {
                    wchar_t ua[256] = L"";
                    uint32_t ui = 0;
                    bool has_u = false;
                    AcquireSRWLockExclusive(&g_uwp_lock);
                    if (g_uwp_icon_cursor < g_uwp_count) {
                        ui = g_uwp_icon_cursor++;
                        wcsncpy(ua, g_uwp_list[ui].aumid, 255); ua[255] = 0;
                        has_u = true;
                    }
                    ReleaseSRWLockExclusive(&g_uwp_lock);
                    if (has_u && ua[0]) {
                        uint32_t sl = tm_meta_icon_for_aumid(ua);
                        if (sl > 0 && sl < TM_ICON_SLOTS) {
                            AcquireSRWLockExclusive(&g_uwp_lock);
                            if (ui < g_uwp_count) g_uwp_list[ui].icon_slot = sl;
                            ReleaseSRWLockExclusive(&g_uwp_lock);
                        }
                        pending_wake = true;
                        continue;
                    }
                }
                break;
            }
            meta_process_item(item);
            uint64_t now = GetTickCount64();
            if (now - last_wake >= TM_WAKE_MS) {
                tm_win_wake();
                last_wake = now;
                pending_wake = false;
            } else {
                pending_wake = true;
            }
        }
    }

    if (SUCCEEDED(hr)) CoUninitialize();
    return 0;
}

void tm_meta_init(void) {
    if (atomic_exchange(&g_started, 1)) return;

    AcquireSRWLockExclusive(&g_icon_lock);
    memset(g_icon_slots, 0, sizeof g_icon_slots);
    memset(g_icon_fail, 0, sizeof g_icon_fail);
    render_app_logo(g_icon_slots[TM_ICON_APP_LOGO].px);
    {
        HICON hlogo = NULL;
        if (ExtractIconExW(L"C:\\Windows\\System32\\Taskmgr.exe", 0, &hlogo, NULL, 1) > 0 && hlogo) {
            (void)hicon_to_icon24(hlogo, 24, g_icon_slots[TM_ICON_APP_LOGO].px);
            DestroyIcon(hlogo);
        }
    }
    atomic_store_explicit(&g_icon_slots[TM_ICON_APP_LOGO].rev, 1u, memory_order_relaxed);
    g_icon_slots[TM_ICON_APP_LOGO].path_hash = 0;
    atomic_store_explicit(&g_icon_slots[TM_ICON_APP_LOGO].last_used, 0, memory_order_relaxed);
    icon_gen_bump();
    render_default_exe(g_icon_slots[TM_ICON_DEFAULT_EXE].px);
    atomic_store_explicit(&g_icon_slots[TM_ICON_DEFAULT_EXE].rev, 1u, memory_order_relaxed);
    g_icon_slots[TM_ICON_DEFAULT_EXE].path_hash = 0;
    atomic_store_explicit(&g_icon_slots[TM_ICON_DEFAULT_EXE].last_used, 0, memory_order_relaxed);
    icon_gen_bump();
    {
        HICON hsvc = NULL;
        if (ExtractIconExW(L"C:\\Windows\\System32\\Taskmgr.exe", 2, NULL, &hsvc, 1) == 0 || !hsvc) {
            ExtractIconExW(L"C:\\Windows\\System32\\Taskmgr.exe", 2, &hsvc, NULL, 1);
        }
        if (!hsvc) ExtractIconExW(L"C:\\Windows\\System32\\filemgmt.dll", 0, NULL, &hsvc, 1);
        if (hsvc) {
            if (hicon_to_icon24(hsvc, 16, g_icon_slots[TM_ICON_SERVICE].px)) {
                atomic_store_explicit(&g_icon_slots[TM_ICON_SERVICE].rev, 1u, memory_order_relaxed);
                g_icon_slots[TM_ICON_SERVICE].path_hash = 0;
                atomic_store_explicit(&g_icon_slots[TM_ICON_SERVICE].last_used, 0, memory_order_relaxed);
                icon_gen_bump();
            }
            DestroyIcon(hsvc);
        }
    }
    g_icon_next = TM_ICON_FIRST_PROC;
    atomic_store(&g_lru_clock, 0);
    ReleaseSRWLockExclusive(&g_icon_lock);

    // Heap-allocate the metadata table and version cache lazily on init
    // instead of reserving large static BSS arrays.
    AcquireSRWLockExclusive(&g_meta_lock);
    if (!g_meta) g_meta = (TmProcMeta *)calloc(TM_META_CAP, sizeof(TmProcMeta));
    if (g_meta) memset(g_meta, 0, (size_t)TM_META_CAP * sizeof(TmProcMeta));
    if (!g_ver_cache) g_ver_cache = (TmVerCacheEntry *)calloc(TM_VER_CACHE_CAP, sizeof(TmVerCacheEntry));
    if (g_ver_cache) memset(g_ver_cache, 0, (size_t)TM_VER_CACHE_CAP * sizeof(TmVerCacheEntry));
    g_q_head = 0;
    g_q_tail = 0;
    g_q_count = 0;
    g_meta_clock = 0;
    ReleaseSRWLockExclusive(&g_meta_lock);

    atomic_store(&g_stop, false);
    g_meta_event = CreateEventW(NULL, FALSE, FALSE, NULL);
    if (!g_meta_event) {
        atomic_store(&g_started, 0);
        return;
    }
    g_meta_thread = CreateThread(NULL, 0, meta_worker_proc, NULL, 0, NULL);
    if (!g_meta_thread) {
        CloseHandle(g_meta_event);
        g_meta_event = NULL;
        atomic_store(&g_started, 0);
        return;
    }
    SetThreadPriority(g_meta_thread, THREAD_PRIORITY_BELOW_NORMAL);
}

void tm_meta_stop(void) {
    if (!atomic_load(&g_started)) return;
    atomic_store(&g_stop, true);
    if (g_meta_event) SetEvent(g_meta_event);

    bool exited = false;
    if (g_meta_thread) {
        DWORD wr = WaitForSingleObject(g_meta_thread, 2000);
        exited = (wr == WAIT_OBJECT_0);
    } else {
        exited = true;
    }
    if (exited) {
        if (g_meta_thread) CloseHandle(g_meta_thread);
        if (g_meta_event) CloseHandle(g_meta_event);
        g_meta_thread = NULL;
        g_meta_event = NULL;
        atomic_store(&g_started, 0);
    } else {
        // Worker is still running (e.g. a hung shell icon call). Keep g_started
        // and both handles alive: the worker may still touch g_meta_event and
        // g_meta, so freeing them here would be a use-after-free. A later
        // tm_meta_init() sees g_started == 1 and returns without reinitializing
        // the tables underneath the live worker.
    }
}

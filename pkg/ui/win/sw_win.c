// Bare-metal CPU software UiGpu backend for Blood on Windows (pkg/ui/sw/sw_win.c).
// Drop-in replacement for d3d12_win.c with zero GPU DLLs (user32 + gdi32 + dwrite only):
// - Top-down 32-bit DIB section / GDI memory DC present path (BitBlt) or plain malloc headless.
// - Exact linear-light blending on opaque pixels (matching B8G8R8A8_UNORM_SRGB) and
//   sRGB-space premultiplied blending over transparent Mica pixels (DWM redirection bitmap).
// - Faithful CPU ports of shaders.hlsl: Quads (sharp/rounded/shadow/glass/glow/gradient/vibrancy),
//   analytical AA Triangles, Strokes (line/bezier/arc, dashes, caps, trims, feather), bilinear
//   Images, and DirectWrite R8 atlas Glyphs with polarity-aware coverage transfer.
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef UNICODE
#define UNICODE
#endif
#ifndef _UNICODE
#define _UNICODE
#endif
#ifndef COBJMACROS
#define COBJMACROS
#endif
#include "ui_win.h"
#include "../ui_clips.h"

#include <windows.h>
#include <malloc.h>
#if defined(__SSE2__) || defined(_M_X64) || (defined(_M_IX86_FP) && _M_IX86_FP >= 2)
#include <emmintrin.h>
#define SW_HAVE_SSE2 1
#endif
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef UI_CLIP_CAP
#define UI_CLIP_CAP 16384u
#endif

#define SW_MAX_QUADS       2048u
#define SW_MAX_TRIS        2048u
#define SW_MAX_GLYPHS      8192u
#define SW_MAX_CLIPS       UI_CLIP_CAP
#define SW_MAX_STROKES     2048u
#define SW_MAX_IMAGE_INSTS 512u
#define SW_MAX_IMAGES      224u
#define SW_MAX_IMAGE_DIM   16384u
#define SW_GLYPH_LUTS      128u

// -----------------------------------------------------------------------------
// Time + environment helpers
// -----------------------------------------------------------------------------
static uint64_t sw_now_us(void) {
    static LARGE_INTEGER freq = { 0 };
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER ctr;
    QueryPerformanceCounter(&ctr);
    return (uint64_t)((ctr.QuadPart * 1000000LL) / (freq.QuadPart > 0 ? freq.QuadPart : 1LL));
}

// -----------------------------------------------------------------------------
// Static sRGB tables + fast IEEE-754 binary16 unpack (no compiler-rt libcalls)
// -----------------------------------------------------------------------------
static bool    g_sw_tables_ready = false;
static float   g_srgb_to_lin[256];
static uint8_t g_lin_to_srgb[4096];
static float   g_lin_to_srgb_f[4097];
static float   g_mica_cov[256];
static float   g_cmd_cov[256];

static inline float sw_srgb_encode_d(double v) {
    if (v <= 0.0031308) return (float)(12.92 * v);
    if (v >= 1.0) return 1.0f;
    return (float)(1.055 * pow(v, 1.0 / 2.4) - 0.055);
}

static void sw_init_tables(void) {
    if (g_sw_tables_ready) return;
    for (int i = 0; i < 256; i++) {
        double s = (double)i / 255.0;
        g_srgb_to_lin[i] = (float)(s <= 0.04045 ? s / 12.92 : pow((s + 0.055) / 1.055, 2.4));
    }
    for (int i = 0; i < 4096; i++) {
        float s = sw_srgb_encode_d((double)i / 4095.0);
        g_lin_to_srgb_f[i] = s;
        int b = (int)(s * 255.0f + 0.5f);
        if (b < 0) b = 0;
        if (b > 255) b = 255;
        g_lin_to_srgb[i] = (uint8_t)b;
    }
    g_lin_to_srgb_f[4096] = 1.0f;
    for (int i = 0; i < 256; i++) {
        double a = (double)i / 255.0;
        g_mica_cov[i] = (float)pow(a, 0.62);
        // Linear coverage matching gamma-1.8 perceptual text blend over dark opaque #191919:
        double tgt = pow(a, 1.0 / 1.8);
        g_cmd_cov[i] = (float)(tgt <= 0.04045 ? tgt / 12.92 : pow((tgt + 0.055) / 1.055, 2.4));
    }
    g_sw_tables_ready = true;
}

__attribute__((always_inline)) static inline float sw_f16_to_f32(uint16_t h) {
    uint32_t u = (uint32_t)h;
    uint32_t sign = (u & 0x8000u) << 16;
    uint32_t exp = (u >> 10) & 0x1Fu;
    uint32_t mant = u & 0x3FFu;
    uint32_t normal = sign | ((exp + 112u) << 23) | (mant << 13);
    float sub = (float)mant * 5.9604644775390625e-8f;
    uint32_t sub_u;
    memcpy(&sub_u, &sub, 4u);
    sub_u |= sign;
    uint32_t infnan = sign | 0x7F800000u | (mant << 13);
    uint32_t out = (exp == 0u) ? sub_u : ((exp == 31u) ? infnan : normal);
    float f;
    memcpy(&f, &out, 4u);
    return f;
}

__attribute__((always_inline)) static inline void sw_f16x4_load(const void *vp, float out[4]) {
    uint16_t h[4];
    memcpy(h, vp, 8u);
    out[0] = sw_f16_to_f32(h[0]);
    out[1] = sw_f16_to_f32(h[1]);
    out[2] = sw_f16_to_f32(h[2]);
    out[3] = sw_f16_to_f32(h[3]);
}

__attribute__((always_inline)) static inline void sw_f16x2_load(const void *vp, float out[2]) {
    uint16_t h[2];
    memcpy(h, vp, 4u);
    out[0] = sw_f16_to_f32(h[0]);
    out[1] = sw_f16_to_f32(h[1]);
}

__attribute__((always_inline)) static inline int sw_lin_idx(float v) {
    v = fminf(fmaxf(v, 0.0f), 1.0f);
    return (int)(v * 4095.0f + 0.5f);
}

__attribute__((always_inline)) static inline int sw_floor_i(float x) {
    if (fabsf(x) < 1.0e7f) {
        int i = (int)x;
        if ((float)i > x) i--;
        return i;
    }
    return (int)floorf(x);
}

__attribute__((always_inline)) static inline int sw_ceil_i(float x) {
    if (fabsf(x) < 1.0e7f) {
        int i = (int)x;
        if ((float)i < x) i++;
        return i;
    }
    return (int)ceilf(x);
}


__attribute__((always_inline)) static inline uint8_t sw_lin_to_srgb_byte(float v) {
    return g_lin_to_srgb[sw_lin_idx(v)];
}

__attribute__((always_inline)) static inline float sw_lin_to_srgb_f(float v) {
    if (!(v > 0.0f)) return 0.0f;
    if (v >= 1.0f) return 1.0f;
    float idxf = v * 4095.0f;
    int i = (int)idxf;
    if (i >= 4095) return g_lin_to_srgb_f[4095];
    float f = idxf - (float)i;
    float a = g_lin_to_srgb_f[i];
    float b = g_lin_to_srgb_f[i + 1];
    return a + (b - a) * f;
}

__attribute__((always_inline)) static inline uint32_t sw_pack_srgb(float r, float g, float b) {
    uint32_t bb = (uint32_t)sw_lin_to_srgb_byte(b);
    uint32_t gg = (uint32_t)sw_lin_to_srgb_byte(g);
    uint32_t rr = (uint32_t)sw_lin_to_srgb_byte(r);
    return bb | (gg << 8) | (rr << 16) | 0xFF000000u;
}

// HLSL scalar helpers.
__attribute__((always_inline)) static inline float hl_saturate(float x) { return x < 0.0f ? 0.0f : (x > 1.0f ? 1.0f : x); }
__attribute__((always_inline)) static inline float hl_lerp(float a, float b, float t) { return a + (b - a) * t; }
__attribute__((always_inline)) static inline float hl_clamp(float x, float lo, float hi) { return fminf(fmaxf(x, lo), hi); }
__attribute__((always_inline)) static inline float hl_frac(float x) { return x - floorf(x); }
static inline float hl_smoothstep(float e0, float e1, float x) {
    float t = hl_saturate((x - e0) / (e1 - e0));
    return t * t * (3.0f - 2.0f * t);
}
static inline float hl_sign(float x) { return (x > 0.0f) ? 1.0f : ((x < 0.0f) ? -1.0f : 0.0f); }

// -----------------------------------------------------------------------------
// Renderer state
// -----------------------------------------------------------------------------
typedef struct SwTex {
    float   *lin;
    uint32_t w, h;
} SwTex;

typedef struct SwGlyphLut {
    uint16_t h[4];
    uint32_t pol;
    bool     valid;
    uint8_t  keep[256];
    float    pr[256], pg[256], pb[256], pa[256], inv[256];
} SwGlyphLut;

struct UiGpu {
    UiWinSurface surf;
    bool         headless;
    uint32_t     width_pt, height_pt;
    uint32_t     px_w, px_h;
    float        scale;
    double       kx, ky;
    float        inv_kx, inv_ky;

    HDC      mem_dc;
    HBITMAP  dib;
    HGDIOBJ  dib_old;
    uint32_t *bits;
    bool     owns_bits;

    UiText       *text;
    QuadInst     *quads;
    TriInst      *tris;
    GlyphInst    *glyphs;
    ClipRect     *clips;
    StrokeInst   *strokes;
    ImageInst    *imgs;
    SwTex         images[SW_MAX_IMAGES];
    SwTex         externals[UI_MAX_EXTERNAL];

    uint32_t   frame_ix;
    uint32_t   icon_run_prefix;
    uint32_t   lut_next;
    uint32_t   lut_last;
    bool       lut_readonly;
    SwGlyphLut *luts;
    uint32_t   band_y0, band_y1;
    void      *sw_pool;
    uint32_t   sw_pool_n;
    uint8_t   *band_scratch;
    size_t     band_scratch_cap;

    // Per-image column precompute scratch (resized with the surface).
    int32_t   *img_off0;
    int32_t   *img_off1;
    float     *img_tx;
    uint32_t   img_col_cap;
};

typedef struct SwClipPlan {
    int      x0, y0, x1, y1; // inclusive pixel bounds
    bool     rounded;
    ClipRect cr;
} SwClipPlan;

// -----------------------------------------------------------------------------
// Blending (linear-light over opaque pixels; sRGB-premultiplied over Mica)
// -----------------------------------------------------------------------------
typedef struct SwConstSrc {
    float sr, sg, sb, sa;
    bool opaque;
    uint32_t opaque_px;
    float inv;
    float sa255;
    float pm_b, pm_g, pm_r;
    bool lut_ready;
    uint8_t luts[3][256]; // 0 = B, 1 = G, 2 = R
} SwConstSrc;

static void sw_constsrc_init(SwConstSrc *c, float sr, float sg, float sb, float sa) {
    c->sr = sr; c->sg = sg; c->sb = sb; c->sa = sa;
    c->lut_ready = false;
    if (sa >= 1.0f) {
        c->opaque = true;
        c->opaque_px = sw_pack_srgb(sr, sg, sb);
        c->inv = 0.0f; c->sa255 = 255.0f; c->pm_b = c->pm_g = c->pm_r = 0.0f;
        return;
    }
    c->opaque = false;
    c->inv = 1.0f - sa;
    c->sa255 = sa * 255.0f;
    float inva = 1.0f / fmaxf(sa, 1e-5f);
    c->pm_r = sw_lin_to_srgb_f(sr * inva) * c->sa255;
    c->pm_g = sw_lin_to_srgb_f(sg * inva) * c->sa255;
    c->pm_b = sw_lin_to_srgb_f(sb * inva) * c->sa255;
}

static void sw_constsrc_lut(SwConstSrc *c) {
    if (c->lut_ready || c->opaque) return;
    for (int i = 0; i < 256; i++) {
        float d = g_srgb_to_lin[i] * c->inv;
        c->luts[0][i] = sw_lin_to_srgb_byte(c->sb + d);
        c->luts[1][i] = sw_lin_to_srgb_byte(c->sg + d);
        c->luts[2][i] = sw_lin_to_srgb_byte(c->sr + d);
    }
    c->lut_ready = true;
}

__attribute__((always_inline)) static inline uint32_t sw_mica_pack_pre(float pm_b, float pm_g, float pm_r, float sa255, float inv, uint32_t d) {
    uint32_t da = d >> 24;
    float oa_f = sa255 + (float)da * inv;
    int oa = (int)(oa_f + 0.5f);
    if (oa < 0) oa = 0;
    if (oa > 255) oa = 255;
    int ob = (int)(pm_b + (float)(d & 255u) * inv + 0.5f);
    if (ob < 0) ob = 0;
    if (ob > oa) ob = oa;
    int og = (int)(pm_g + (float)((d >> 8) & 255u) * inv + 0.5f);
    if (og < 0) og = 0;
    if (og > oa) og = oa;
    int orr = (int)(pm_r + (float)((d >> 16) & 255u) * inv + 0.5f);
    if (orr < 0) orr = 0;
    if (orr > oa) orr = oa;
    return (uint32_t)ob | ((uint32_t)og << 8) | ((uint32_t)orr << 16) | ((uint32_t)oa << 24);
}

__attribute__((noinline)) static void sw_blend_px_mica(uint32_t *p, uint32_t d, float sr, float sg, float sb, float sa) {
    float inv = 1.0f - sa;
    float inva = 1.0f / fmaxf(sa, 1e-5f);
    float sa255 = sa * 255.0f;
    float pm_b = sw_lin_to_srgb_f(sb * inva) * sa255;
    float pm_g = sw_lin_to_srgb_f(sg * inva) * sa255;
    float pm_r = sw_lin_to_srgb_f(sr * inva) * sa255;
    *p = sw_mica_pack_pre(pm_b, pm_g, pm_r, sa255, inv, d);
}

__attribute__((always_inline)) static inline void sw_blend_px_var(uint32_t *p, float sr, float sg, float sb, float sa) {
    if (sa >= 1.0f) {
        *p = sw_pack_srgb(sr, sg, sb);
        return;
    }
    uint32_t d = *p;
    float inv = 1.0f - sa;
    if ((d >> 24) == 255u) {
        float r = sr + g_srgb_to_lin[(d >> 16) & 255u] * inv;
        float g = sg + g_srgb_to_lin[(d >> 8) & 255u] * inv;
        float b = sb + g_srgb_to_lin[d & 255u] * inv;
        *p = (uint32_t)sw_lin_to_srgb_byte(b) | ((uint32_t)sw_lin_to_srgb_byte(g) << 8) |
             ((uint32_t)sw_lin_to_srgb_byte(r) << 16) | 0xFF000000u;
    } else {
        sw_blend_px_mica(p, d, sr, sg, sb, sa);
    }
}

__attribute__((always_inline)) static inline void sw_blend_px_pre(uint32_t *p, float sr, float sg, float sb, float sa, float inv) {
    if (sa >= 1.0f) {
        *p = sw_pack_srgb(sr, sg, sb);
        return;
    }
    uint32_t d = *p;
    if ((d >> 24) == 255u) {
        float r = sr + g_srgb_to_lin[(d >> 16) & 255u] * inv;
        float g = sg + g_srgb_to_lin[(d >> 8) & 255u] * inv;
        float b = sb + g_srgb_to_lin[d & 255u] * inv;
        *p = (uint32_t)sw_lin_to_srgb_byte(b) | ((uint32_t)sw_lin_to_srgb_byte(g) << 8) |
             ((uint32_t)sw_lin_to_srgb_byte(r) << 16) | 0xFF000000u;
    } else {
        sw_blend_px_mica(p, d, sr, sg, sb, sa);
    }
}

__attribute__((always_inline)) static inline uint32_t sw_lut_one(uint32_t d, const uint8_t *lb, const uint8_t *lg, const uint8_t *lr, const SwConstSrc *c) {
    if ((d >> 24) == 255u) {
        return (uint32_t)lb[d & 255u] | ((uint32_t)lg[(d >> 8) & 255u] << 8) |
               ((uint32_t)lr[(d >> 16) & 255u] << 16) | 0xFF000000u;
    }
    return sw_mica_pack_pre(c->pm_b, c->pm_g, c->pm_r, c->sa255, c->inv, d);
}

__attribute__((always_inline)) static inline void sw_blend_lut_span(uint32_t *row, int x0, int x1ex, const SwConstSrc *c) {
    const uint8_t *lb = c->luts[0], *lg = c->luts[1], *lr = c->luts[2];
    int x = x0;
    for (; x + 4 <= x1ex; x += 4) {
        uint32_t d0 = row[x], d1 = row[x + 1], d2 = row[x + 2], d3 = row[x + 3];
        if (((d0 & d1 & d2 & d3) >> 24) == 255u) {
            row[x] = sw_lut_one(d0, lb, lg, lr, c);
            row[x + 1] = sw_lut_one(d1, lb, lg, lr, c);
            row[x + 2] = sw_lut_one(d2, lb, lg, lr, c);
            row[x + 3] = sw_lut_one(d3, lb, lg, lr, c);
        } else {
            row[x] = sw_lut_one(d0, lb, lg, lr, c);
            row[x + 1] = sw_lut_one(d1, lb, lg, lr, c);
            row[x + 2] = sw_lut_one(d2, lb, lg, lr, c);
            row[x + 3] = sw_lut_one(d3, lb, lg, lr, c);
        }
    }
    for (; x < x1ex; x++) row[x] = sw_lut_one(row[x], lb, lg, lr, c);
}

__attribute__((always_inline)) static inline void sw_blend_span_const(UiGpu *g, int y, int x0, int x1ex, SwConstSrc *c, bool allow_lut) {
    if (x1ex <= x0) return;
    uint32_t *row = g->bits + (size_t)y * (size_t)g->px_w;
    if (c->opaque) {
        uint32_t px = c->opaque_px;
        for (int x = x0; x < x1ex; x++) row[x] = px;
        return;
    }
    float inv = c->inv;
    if (allow_lut && (x1ex - x0) >= 24) {
        if (!c->lut_ready) sw_constsrc_lut(c);
        sw_blend_lut_span(row, x0, x1ex, c);
        return;
    }
    for (int x = x0; x < x1ex; x++) {
        uint32_t d = row[x];
        if ((d >> 24) == 255u) {
            float r = c->sr + g_srgb_to_lin[(d >> 16) & 255u] * inv;
            float gg = c->sg + g_srgb_to_lin[(d >> 8) & 255u] * inv;
            float b = c->sb + g_srgb_to_lin[d & 255u] * inv;
            row[x] = (uint32_t)sw_lin_to_srgb_byte(b) | ((uint32_t)sw_lin_to_srgb_byte(gg) << 8) |
                     ((uint32_t)sw_lin_to_srgb_byte(r) << 16) | 0xFF000000u;
        } else {
            row[x] = sw_mica_pack_pre(c->pm_b, c->pm_g, c->pm_r, c->sa255, inv, d);
        }
    }
}

__attribute__((always_inline)) static inline void sw_blend_span_const_lut(UiGpu *g, int y, int x0, int x1ex, SwConstSrc *c) {
    if (x1ex <= x0) return;
    uint32_t *row = g->bits + (size_t)y * (size_t)g->px_w;
    if (c->opaque) {
        uint32_t px = c->opaque_px;
        for (int x = x0; x < x1ex; x++) row[x] = px;
        return;
    }
    if (!c->lut_ready) sw_constsrc_lut(c);
    sw_blend_lut_span(row, x0, x1ex, c);
}

// -----------------------------------------------------------------------------
// Shader math ports (clip_coverage, poly_erf, shadow, sdf_rrect, dither)
// -----------------------------------------------------------------------------
static inline bool sw_rect_zero(const ClipRect *cr) {
    return cr->rect[0] == 0.0f && cr->rect[1] == 0.0f && cr->rect[2] == 0.0f && cr->rect[3] == 0.0f;
}

static float sw_clip_coverage(const ClipRect *cr, float ptx, float pty, float aa) {
    float c0 = cr->rect[0], c1 = cr->rect[1], cz = cr->rect[2], cw = cr->rect[3];
    if (c0 == 0.0f && c1 == 0.0f && cz == 0.0f && cw == 0.0f) return 1.0f;
    float x0 = c0, y0 = c1, x1 = c0 + cz, y1 = c1 + cw;
    if (!(cz > 0.0f && cw > 0.0f && cz < 1e9f && cw < 1e9f) ||
        !(ptx >= x0 && ptx <= x1 && pty >= y0 && pty <= y1)) {
        return 0.0f;
    }
    float tl = (cr->radii[0] > 0.01f && cr->radii[0] < 1e9f) ? cr->radii[0] : 0.0f;
    float tr = (cr->radii[1] > 0.01f && cr->radii[1] < 1e9f) ? cr->radii[1] : 0.0f;
    float br = (cr->radii[2] > 0.01f && cr->radii[2] < 1e9f) ? cr->radii[2] : 0.0f;
    float bl = (cr->radii[3] > 0.01f && cr->radii[3] < 1e9f) ? cr->radii[3] : 0.0f;
    float max_r = fmaxf(fmaxf(tl, tr), fmaxf(br, bl));
    if (max_r <= 0.01f) return 1.0f;
    float qx = fmaxf(x0 - ptx, ptx - x1);
    float qy = fmaxf(y0 - pty, pty - y1);
    float qpx = fmaxf(qx, 0.0f), qpy = fmaxf(qy, 0.0f);
    float d = sqrtf(qpx * qpx + qpy * qpy) + fminf(fmaxf(qx, qy), 0.0f);
    if (tl > 0.0f && ptx < x0 + tl && pty < y0 + tl) {
        float dx = ptx - (x0 + tl), dy = pty - (y0 + tl);
        d = fmaxf(d, sqrtf(dx * dx + dy * dy) - tl);
    }
    if (tr > 0.0f && ptx > x1 - tr && pty < y0 + tr) {
        float dx = ptx - (x1 - tr), dy = pty - (y0 + tr);
        d = fmaxf(d, sqrtf(dx * dx + dy * dy) - tr);
    }
    if (br > 0.0f && ptx > x1 - br && pty > y1 - br) {
        float dx = ptx - (x1 - br), dy = pty - (y1 - br);
        d = fmaxf(d, sqrtf(dx * dx + dy * dy) - br);
    }
    if (bl > 0.0f && ptx < x0 + bl && pty > y1 - bl) {
        float dx = ptx - (x0 + bl), dy = pty - (y1 - bl);
        d = fmaxf(d, sqrtf(dx * dx + dy * dy) - bl);
    }
    return hl_saturate(0.5f - d / (2.0f * aa));
}

static float sw_poly_erf(float x) {
    float s = hl_sign(x);
    float a = fabsf(x);
    if (a > 4.0f) return s;
    float t = 1.0f / (1.0f + 0.3275911f * a);
    float y = 1.0f - (((((1.061405429f * t - 1.453152027f) * t) + 1.421413741f) * t - 0.284496736f) * t + 0.254829592f) * t * expf(-a * a);
    return s * y;
}

static float sw_shadow_rounded_box(float px, float py, float hx, float hy, float r, float sigma, bool sharp) {
    float s = fmaxf(sigma * 0.5f, 0.5f);
    float inv_s = 1.0f / (1.41421356f * s);
    float qax = fabsf(px), qay = fabsf(py);
    if (sharp) {
        float gx = 0.5f * (sw_poly_erf((hx - qax) * inv_s) + sw_poly_erf((hx + qax) * inv_s));
        float gy = 0.5f * (sw_poly_erf((hy - qay) * inv_s) + sw_poly_erf((hy + qay) * inv_s));
        return hl_saturate(gx * gy);
    }
    float rad = hl_clamp(r, 0.0f, fminf(hx, hy));
    float qx = qax - (hx - rad), qy = qay - (hy - rad);
    float qpx = fmaxf(qx, 0.0f), qpy = fmaxf(qy, 0.0f);
    float d = sqrtf(qpx * qpx + qpy * qpy) + fminf(fmaxf(qx, qy), 0.0f) - rad;
    float base = 0.5f * (1.0f - sw_poly_erf(d * inv_s));
    float delta = 3.0f * s * s / (2.0f * fmaxf(rad, 1e-3f));
    float arc = 0.6666667f * base + 0.3333333f * (0.5f * (1.0f - sw_poly_erf((d + delta) * inv_s)));
    float corner_w = 0.0f;
    if (qx > 0.0f && qy > 0.0f) corner_w = 1.0f;
    else if (qy > 0.0f) corner_w = hl_saturate(0.5f + qx * (0.5f / s));
    else if (qx > 0.0f) corner_w = hl_saturate(0.5f + qy * (0.5f / s));
    return hl_saturate(hl_lerp(base, arc, corner_w));
}

static float sw_shadow_corner_radius(float spx, float spy, const float r[4], float sigma) {
    float s = fmaxf(sigma * 0.5f, 0.5f);
    float tx = hl_smoothstep(-s, s, spx);
    float ty = hl_smoothstep(-s, s, spy);
    float top_r = hl_lerp(fmaxf(r[0], 0.0f), fmaxf(r[1], 0.0f), tx);
    float bot_r = hl_lerp(fmaxf(r[3], 0.0f), fmaxf(r[2], 0.0f), tx);
    return hl_lerp(top_r, bot_r, ty);
}

static float sw_sdf_rrect(float px, float py, float hx, float hy, float r, bool squircle) {
    float min_half = fminf(hx, hy);
    float rad = fminf(r, min_half);
    float qx = fabsf(px) - (hx - rad);
    float qy = fabsf(py) - (hy - rad);
    float qpx = fmaxf(qx, 0.0f), qpy = fmaxf(qy, 0.0f);
    float outer;
    if (squircle && rad > 1.5f && rad < min_half * 0.95f && qpx > 0.0f && qpy > 0.0f) {
        float ratio = rad / fmaxf(min_half, 1e-4f);
        float exp_p = hl_lerp(2.7f, 2.0f, hl_smoothstep(0.55f, 0.95f, ratio));
        float nx = qpx / rad, ny = qpy / rad;
        outer = powf(powf(fmaxf(nx, 0.0f), exp_p) + powf(fmaxf(ny, 0.0f), exp_p), 1.0f / exp_p) * rad;
    } else {
        outer = sqrtf(qpx * qpx + qpy * qpy);
    }
    return outer + fminf(fmaxf(qx, qy), 0.0f) - rad;
}

static float sw_quad_corner_radius(float px, float py, const float r4[4]) {
    float v;
    if (px > 0.0f) v = (py > 0.0f) ? r4[2] : r4[1];
    else v = (py > 0.0f) ? r4[3] : r4[0];
    return fmaxf(v, 0.0f);
}

static void sw_ign_dither_srgb(float posx, float posy, float *rp, float *gp, float *bp, float a) {
    float n = hl_frac(52.9829189f * hl_frac(posx * 0.06711056f + posy * 0.00583715f));
    float d = (n - 0.5f) / 255.0f;
    float inva = 1.0f / fmaxf(a, 1e-6f);
    float ur = fmaxf(*rp * inva, 0.0031308f);
    float ug = fmaxf(*gp * inva, 0.0031308f);
    float ub = fmaxf(*bp * inva, 0.0031308f);
    float sl_r = hl_clamp(2.27488f * powf(ur, 7.0f / 12.0f), 1.0f / 12.92f, 1.0f);
    float sl_g = hl_clamp(2.27488f * powf(ug, 7.0f / 12.0f), 1.0f / 12.92f, 1.0f);
    float sl_b = hl_clamp(2.27488f * powf(ub, 7.0f / 12.0f), 1.0f / 12.92f, 1.0f);
    *rp = fmaxf(*rp + d * sl_r * a, 0.0f);
    *gp = fmaxf(*gp + d * sl_g * a, 0.0f);
    *bp = fmaxf(*bp + d * sl_b * a, 0.0f);
}

// Polarity-aware sRGB coverage transfer (text_win glyph coverage -> linear alpha).
static float sw_srgb_encode(float l) {
    return (l <= 0.0031308f) ? (l * 12.92f) : (1.055f * powf(fmaxf(l, 0.0031308f), 1.0f / 2.4f) - 0.055f);
}
static float sw_srgb_decode(float c) {
    return (c <= 0.04045f) ? (c / 12.92f) : powf(fmaxf(c + 0.055f, 0.09545f) / 1.055f, 2.4f);
}
static float sw_txb_srgb_cov(float a, float ink_lin, float ink_srgb, float bg_srgb) {
    float bg_lin = sw_srgb_decode(bg_srgb);
    float denom = ink_lin - bg_lin;
    if (fabsf(denom) < 0.02f) return a;
    float target_lin = sw_srgb_decode(hl_lerp(bg_srgb, ink_srgb, a));
    return hl_saturate((target_lin - bg_lin) / denom);
}
static float sw_txb_text_coverage(float cov, float luminance, uint32_t pol) {
    float a = hl_saturate(cov);
    float ink_lin = hl_saturate(luminance);
    float ink_srgb = sw_srgb_encode(ink_lin);
    if (pol == 1u) return sw_txb_srgb_cov(a, ink_lin, ink_srgb, 0.94f);
    if (pol == 2u) return sw_txb_srgb_cov(a, ink_lin, ink_srgb, 0.06f);
    float t = hl_smoothstep(0.35f, 0.65f, ink_srgb);
    return hl_lerp(sw_txb_srgb_cov(a, ink_lin, ink_srgb, 0.94f), sw_txb_srgb_cov(a, ink_lin, ink_srgb, 0.06f), t);
}

// Pixel range helpers matching pt = (ix + 0.5) * inv_k (D3D12 pixel-center interpolation).
static bool sw_range_x(const UiGpu *g, float p0, float p1, int *out_lo, int *out_hi) {
    double a = (double)p0 * g->kx - 0.5;
    double b = (double)p1 * g->kx - 0.5;
    double maxi = (double)g->px_w - 1.0;
    if (b < 0.0 || a > maxi) return false;
    int lo = a <= 0.0 ? 0 : (int)ceil(a);
    int hi = b >= maxi ? (int)g->px_w - 1 : (int)floor(b);
    if (lo > hi) return false;
    *out_lo = lo;
    *out_hi = hi;
    return true;
}

static bool sw_range_y(const UiGpu *g, float p0, float p1, int *out_lo, int *out_hi) {
    double a = (double)p0 * g->ky - 0.5;
    double b = (double)p1 * g->ky - 0.5;
    double maxi = (double)g->px_h - 1.0;
    if (b < 0.0 || a > maxi) return false;
    int lo = a <= 0.0 ? 0 : (int)ceil(a);
    int hi = b >= maxi ? (int)g->px_h - 1 : (int)floor(b);
    if (lo > hi) return false;
    *out_lo = lo;
    *out_hi = hi;
    return true;
}

// -----------------------------------------------------------------------------
// DIP -> physical pixel snapping (XAML layout rounding): crisp axis-aligned edges
// -----------------------------------------------------------------------------
__attribute__((always_inline)) static inline int sw_floor_to_i(float x) {
    float f = floorf(x);
    return (int)f;
}
__attribute__((always_inline)) static inline int sw_ceil_to_i(float x) {
    float f = ceilf(x);
    return (int)f;
}
__attribute__((always_inline)) static inline int sw_ceil_to_i_d(double x) {
    double f = ceil(x);
    return (int)f;
}
__attribute__((always_inline)) static inline int sw_floor_to_i_d(double x) {
    double f = floor(x);
    return (int)f;
}
__attribute__((always_inline)) static inline int sw_snap_px(float v, float scale) {
    return sw_floor_to_i(v * scale + 0.5f);
}

// Snap a stroke/border thickness in DIPs to physical pixels; hairlines stay >= 1 px.
__attribute__((always_inline)) static inline int sw_snap_thick(float w_dip, float scale) {
    float wp = w_dip * scale;
    if (wp < 1.35f) return 1;
    return sw_floor_to_i(wp + 0.5f);
}

// Snapped half-open physical pixel bounds [x0, x1) x [y0, y1) of an axis-aligned DIP rect.
// Thin rects (< 2 DIP) keep a stable snapped thickness independent of sub-pixel phase.
static bool sw_snap_rect(const UiGpu *g, float rx, float ry, float rw, float rh, int *ox0, int *oy0, int *ox1, int *oy1) {
    if (!(rw > 0.0f) || !(rh > 0.0f)) return false;
    const float s = g->scale;
    int x0 = sw_snap_px(rx, s);
    int y0 = sw_snap_px(ry, s);
    int wpx = (rw < 2.0f) ? sw_snap_thick(rw, s) : (sw_snap_px(rx + rw, s) - x0);
    int hpx = (rh < 2.0f) ? sw_snap_thick(rh, s) : (sw_snap_px(ry + rh, s) - y0);
    if (wpx < 1) wpx = 1;
    if (hpx < 1) hpx = 1;
    *ox0 = x0; *oy0 = y0; *ox1 = x0 + wpx; *oy1 = y0 + hpx;
    return true;
}

// Snapped inclusive pixel range for a flat DIP AABB clip rect (matches sw_snap_rect edges).
static bool sw_snap_range_x(const UiGpu *g, float p0, float p1, int *out_lo, int *out_hi) {
    int lo = sw_snap_px(p0, g->scale);
    int hi_ex = sw_snap_px(p1, g->scale);
    if (hi_ex <= lo) hi_ex = lo + 1;
    if (hi_ex <= 0 || lo >= (int)g->px_w) return false;
    if (lo < 0) lo = 0;
    if (hi_ex > (int)g->px_w) hi_ex = (int)g->px_w;
    *out_lo = lo;
    *out_hi = hi_ex - 1;
    return lo <= *out_hi;
}

static bool sw_snap_range_y(const UiGpu *g, float p0, float p1, int *out_lo, int *out_hi) {
    int lo = sw_snap_px(p0, g->scale);
    int hi_ex = sw_snap_px(p1, g->scale);
    if (hi_ex <= lo) hi_ex = lo + 1;
    if (hi_ex <= 0 || lo >= (int)g->px_h) return false;
    if (lo < 0) lo = 0;
    if (hi_ex > (int)g->px_h) hi_ex = (int)g->px_h;
    *out_lo = lo;
    *out_hi = hi_ex - 1;
    return lo <= *out_hi;
}

static bool sw_plan_inst_clip(UiGpu *g, uint32_t flags, const float clip[4], bool clip_zero, uint32_t cn, SwClipPlan *pl) {
    pl->rounded = false;
    pl->x0 = 0; pl->y0 = (int)g->band_y0; pl->x1 = (int)g->px_w - 1; pl->y1 = (int)g->band_y1;
    if ((flags & 32u) != 0u) {
        uint32_t cslot = flags >> 16u;
        if (cslot >= cn) return false;
        ClipRect cr = g->clips[cslot];
        if (sw_rect_zero(&cr)) return true;
        float z = cr.rect[2], w = cr.rect[3];
        if (!(z > 0.0f && w > 0.0f && z < 1e9f && w < 1e9f)) return false;
        float tl = (cr.radii[0] > 0.01f && cr.radii[0] < 1e9f) ? cr.radii[0] : 0.0f;
        float tr = (cr.radii[1] > 0.01f && cr.radii[1] < 1e9f) ? cr.radii[1] : 0.0f;
        float br = (cr.radii[2] > 0.01f && cr.radii[2] < 1e9f) ? cr.radii[2] : 0.0f;
        float bl = (cr.radii[3] > 0.01f && cr.radii[3] < 1e9f) ? cr.radii[3] : 0.0f;
        float maxr = fmaxf(fmaxf(tl, tr), fmaxf(br, bl));
        int rl, rh;
        if (maxr > 0.01f) {
            if (!sw_range_x(g, cr.rect[0], cr.rect[0] + z, &rl, &rh)) return false;
            if (rl > pl->x0) pl->x0 = rl;
            if (rh < pl->x1) pl->x1 = rh;
            if (!sw_range_y(g, cr.rect[1], cr.rect[1] + w, &rl, &rh)) return false;
            if (rl > pl->y0) pl->y0 = rl;
            if (rh < pl->y1) pl->y1 = rh;
            pl->rounded = true; pl->cr = cr;
        } else {
            if (!sw_snap_range_x(g, cr.rect[0], cr.rect[0] + z, &rl, &rh)) return false;
            if (rl > pl->x0) pl->x0 = rl;
            if (rh < pl->x1) pl->x1 = rh;
            if (!sw_snap_range_y(g, cr.rect[1], cr.rect[1] + w, &rl, &rh)) return false;
            if (rl > pl->y0) pl->y0 = rl;
            if (rh < pl->y1) pl->y1 = rh;
        }
        if (pl->x0 > pl->x1 || pl->y0 > pl->y1) return false;
        return true;
    }
    if (!clip_zero) {
        float z = clip[2], w = clip[3];
        if (!(z > 0.0f && w > 0.0f)) return false;
        int rl, rh;
        if (!sw_snap_range_x(g, clip[0], clip[0] + z, &rl, &rh)) return false;
        if (rl > pl->x0) pl->x0 = rl;
        if (rh < pl->x1) pl->x1 = rh;
        if (!sw_snap_range_y(g, clip[1], clip[1] + w, &rl, &rh)) return false;
        if (rl > pl->y0) pl->y0 = rl;
        if (rh < pl->y1) pl->y1 = rh;
        if (pl->x0 > pl->x1 || pl->y0 > pl->y1) return false;
    }
    return true;
}

static bool sw_plan_clip_index(UiGpu *g, uint32_t cix, uint32_t cn, SwClipPlan *pl) {
    pl->rounded = false;
    pl->x0 = 0; pl->y0 = (int)g->band_y0; pl->x1 = (int)g->px_w - 1; pl->y1 = (int)g->band_y1;
    if (cix != UI_NO_CLIP && cix < cn) {
        ClipRect cr = g->clips[cix];
        if (sw_rect_zero(&cr)) return true;
        float z = cr.rect[2], w = cr.rect[3];
        if (!(z > 0.0f && w > 0.0f && z < 1e9f && w < 1e9f)) return false;
        float tl = (cr.radii[0] > 0.01f && cr.radii[0] < 1e9f) ? cr.radii[0] : 0.0f;
        float tr = (cr.radii[1] > 0.01f && cr.radii[1] < 1e9f) ? cr.radii[1] : 0.0f;
        float br = (cr.radii[2] > 0.01f && cr.radii[2] < 1e9f) ? cr.radii[2] : 0.0f;
        float bl = (cr.radii[3] > 0.01f && cr.radii[3] < 1e9f) ? cr.radii[3] : 0.0f;
        float maxr = fmaxf(fmaxf(tl, tr), fmaxf(br, bl));
        int rl, rh;
        if (maxr > 0.01f) {
            if (!sw_range_x(g, cr.rect[0], cr.rect[0] + z, &rl, &rh)) return false;
            if (rl > pl->x0) pl->x0 = rl;
            if (rh < pl->x1) pl->x1 = rh;
            if (!sw_range_y(g, cr.rect[1], cr.rect[1] + w, &rl, &rh)) return false;
            if (rl > pl->y0) pl->y0 = rl;
            if (rh < pl->y1) pl->y1 = rh;
            pl->rounded = true; pl->cr = cr;
        } else {
            if (!sw_snap_range_x(g, cr.rect[0], cr.rect[0] + z, &rl, &rh)) return false;
            if (rl > pl->x0) pl->x0 = rl;
            if (rh < pl->x1) pl->x1 = rh;
            if (!sw_snap_range_y(g, cr.rect[1], cr.rect[1] + w, &rl, &rh)) return false;
            if (rl > pl->y0) pl->y0 = rl;
            if (rh < pl->y1) pl->y1 = rh;
        }
        if (pl->x0 > pl->x1 || pl->y0 > pl->y1) return false;
    }
    return true;
}

// -----------------------------------------------------------------------------
// Quads
// -----------------------------------------------------------------------------
typedef struct SwQuadCtx {
    float rx, ry, rw, rh;
    float halfx, halfy, cx, cy;
    float r4[4];
    float fill[4];
    float ink[4];
    float b4[4];
    float sh[4];
    float bw;
    float max_rad;
    uint32_t kind, flags;
    float clip_raw[4];
    bool clip_zero;
    bool border_active;
    bool has_shadow;
} SwQuadCtx;

static void sw_quad_parse(const QuadInst *q, SwQuadCtx *c) {
    c->rx = q->rect[0]; c->ry = q->rect[1]; c->rw = q->rect[2]; c->rh = q->rect[3];
    c->clip_raw[0] = q->clip[0]; c->clip_raw[1] = q->clip[1]; c->clip_raw[2] = q->clip[2]; c->clip_raw[3] = q->clip[3];
    c->clip_zero = c->clip_raw[0] == 0.0f && c->clip_raw[1] == 0.0f && c->clip_raw[2] == 0.0f && c->clip_raw[3] == 0.0f;
    c->kind = q->kind;
    c->flags = q->flags;
    sw_f16x4_load(&q->radii, c->r4);
    sw_f16x4_load(&q->border, c->b4);
    sw_f16x4_load(&q->fill, c->fill);
    sw_f16x4_load(&q->second_ink, c->ink);
    sw_f16x4_load(&q->shadow, c->sh);
    c->halfx = c->rw * 0.5f;
    c->halfy = c->rh * 0.5f;
    c->cx = c->rx + c->halfx;
    c->cy = c->ry + c->halfy;
    c->max_rad = fmaxf(fmaxf(c->r4[0], c->r4[1]), fmaxf(c->r4[2], c->r4[3]));
    c->bw = c->b4[0];
    c->border_active = c->bw > 0.01f && c->ink[3] > 0.001f;
    c->has_shadow = c->sh[0] > 0.01f && c->sh[3] > 0.001f;
}

static void sw_draw_sharp_solid(UiGpu *g, const SwQuadCtx *qc, const SwClipPlan *plan) {
    int sx0, sy0, sx1, sy1;
    if (!sw_snap_rect(g, qc->rx, qc->ry, qc->rw, qc->rh, &sx0, &sy0, &sx1, &sy1)) return;
    int x0 = sx0, x1 = sx1 - 1, y0 = sy0, y1 = sy1 - 1;
    if (x0 < plan->x0) x0 = plan->x0;
    if (x1 > plan->x1) x1 = plan->x1;
    if (y0 < plan->y0) y0 = plan->y0;
    if (y1 > plan->y1) y1 = plan->y1;
    if (x0 > x1 || y0 > y1) return;
    float sa = qc->fill[3];
    if (sa <= 0.0005f) return;
    SwConstSrc cs;
    sw_constsrc_init(&cs, qc->fill[0], qc->fill[1], qc->fill[2], sa);
    for (int y = y0; y <= y1; y++) sw_blend_span_const(g, y, x0, x1 + 1, &cs, true);
}

static void sw_draw_sharp_border(UiGpu *g, const SwQuadCtx *qc, const SwClipPlan *plan) {
    int sx0, sy0, sx1, sy1;
    if (!sw_snap_rect(g, qc->rx, qc->ry, qc->rw, qc->rh, &sx0, &sy0, &sx1, &sy1)) return;
    int x0 = sx0, x1 = sx1, y0 = sy0, y1 = sy1;
    if (x0 < plan->x0) x0 = plan->x0;
    if (x1 > plan->x1 + 1) x1 = plan->x1 + 1;
    if (y0 < plan->y0) y0 = plan->y0;
    if (y1 > plan->y1 + 1) y1 = plan->y1 + 1;
    if (x0 >= x1 || y0 >= y1) return;
    if (qc->fill[3] > 0.0005f) {
        SwConstSrc fcs;
        sw_constsrc_init(&fcs, qc->fill[0], qc->fill[1], qc->fill[2], qc->fill[3]);
        for (int y = y0; y < y1; y++) sw_blend_span_const(g, y, x0, x1, &fcs, true);
    }
    int bw = sw_snap_thick(qc->bw, g->scale);
    SwConstSrc bcs;
    sw_constsrc_init(&bcs, qc->ink[0], qc->ink[1], qc->ink[2], qc->ink[3]);
    // Crisp integer border strips strictly inside the snapped rect (top, bottom, left, right).
    int ty1 = sy0 + bw;
    if (ty1 > sy1) ty1 = sy1;
    int by0 = sy1 - bw;
    if (by0 < ty1) by0 = ty1;
    for (int y = y0; y < ty1 && y < y1; y++) sw_blend_span_const(g, y, x0, x1, &bcs, true);
    for (int y = (by0 > y0 ? by0 : y0); y < y1; y++) sw_blend_span_const(g, y, x0, x1, &bcs, true);
    int my0 = ty1 > y0 ? ty1 : y0;
    int my1 = by0 < y1 ? by0 : y1;
    if (my0 < my1) {
        int lx1 = sx0 + bw;
        if (lx1 > sx1) lx1 = sx1;
        int rx0 = sx1 - bw;
        if (rx0 < lx1) rx0 = lx1;
        int l_clip_end = lx1 < x1 ? lx1 : x1;
        int r_clip_start = rx0 > x0 ? rx0 : x0;
        for (int y = my0; y < my1; y++) {
            if (x0 < l_clip_end) sw_blend_span_const(g, y, x0, l_clip_end, &bcs, true);
            if (r_clip_start < x1) sw_blend_span_const(g, y, r_clip_start, x1, &bcs, true);
        }
    }
}

// All rounded-rect math below runs in physical pixel units against the snapped outer
// bounds: outer edges and border thickness snap to whole pixels while corners stay AA.
__attribute__((always_inline)) static inline void sw_rounded_shade_m(const SwQuadCtx *qc, float bw, float m, float out[4]) {
    float fill_cov = hl_saturate(0.5f + m);
    float bc[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
    if (qc->border_active) {
        float inner_cov = hl_saturate(0.5f + m - bw);
        float ring = hl_saturate(fill_cov - inner_cov);
        bc[0] = qc->ink[0] * ring; bc[1] = qc->ink[1] * ring;
        bc[2] = qc->ink[2] * ring; bc[3] = qc->ink[3] * ring;
    }
    float fm = fill_cov - bc[3];
    if (fm < 0.0f) fm = 0.0f;
    out[0] = bc[0] + qc->fill[0] * fm;
    out[1] = bc[1] + qc->fill[1] * fm;
    out[2] = bc[2] + qc->fill[2] * fm;
    out[3] = bc[3] + qc->fill[3] * fm;
}

__attribute__((always_inline)) static inline void sw_rounded_corner_px_fast(
    UiGpu *g, const SwQuadCtx *qc, bool border_active, float bw,
    float rad, bool sq, float expp, float qx, float qy, int ix, int iy
) {
    float outer;
    if (!sq) {
        outer = sqrtf(qx * qx + qy * qy);
    } else {
        float nx = qx / rad, ny = qy / rad;
        outer = rad * powf(powf(nx, expp) + powf(ny, expp), 1.0f / expp);
    }
    float sdf = outer - rad;
    float fill_cov = hl_saturate(0.5f - sdf);
    float sr, sg, sb, sa;
    if (border_active) {
        float inner_cov = hl_saturate(0.5f - (sdf + bw));
        float ring = hl_saturate(fill_cov - inner_cov);
        float bc0 = qc->ink[0] * ring, bc1 = qc->ink[1] * ring, bc2 = qc->ink[2] * ring, bc3 = qc->ink[3] * ring;
        float fm = fill_cov - bc3;
        if (fm < 0.0f) fm = 0.0f;
        sr = bc0 + qc->fill[0] * fm;
        sg = bc1 + qc->fill[1] * fm;
        sb = bc2 + qc->fill[2] * fm;
        sa = bc3 + qc->fill[3] * fm;
    } else {
        sr = qc->fill[0] * fill_cov;
        sg = qc->fill[1] * fill_cov;
        sb = qc->fill[2] * fill_cov;
        sa = qc->fill[3] * fill_cov;
    }
    if (sa <= 0.0005f) return;
    sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], sr, sg, sb, sa);
}

static inline void sw_rounded_mid_px(UiGpu *g, const SwQuadCtx *qc, float bw, int ix, int iy, float m) {
    float col[4];
    sw_rounded_shade_m(qc, bw, m, col);
    if (col[3] <= 0.0005f) return;
    sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], col[0], col[1], col[2], col[3]);
}

// Solves horizontal offset qpx where the corner outer boundary equals target_outer.
static inline float sw_corner_qpx(float rad, bool sq, float expp, float qpy, float target_outer) {
    if (!(target_outer > 0.0f)) return 0.0f;
    if (qpy >= target_outer) return 0.0f;
    if (!sq) {
        float v = target_outer * target_outer - qpy * qpy;
        return v > 0.0f ? sqrtf(v) : 0.0f;
    }
    float a = target_outer / rad, b = qpy / rad;
    float v = powf(a, expp) - powf(b, expp);
    if (!(v > 0.0f)) return 0.0f;
    return rad * powf(v, 1.0f / expp);
}

static void sw_draw_rounded(UiGpu *g, const SwQuadCtx *qc, const SwClipPlan *plan) {
    int sx0, sy0, sx1, sy1;
    if (!sw_snap_rect(g, qc->rx, qc->ry, qc->rw, qc->rh, &sx0, &sy0, &sx1, &sy1)) return;
    const float x0f = (float)sx0, y0f = (float)sy0, x1f = (float)sx1, y1f = (float)sy1;
    const float halfh = 0.5f * (float)(sy1 - sy0);
    const float minhalf = fminf(0.5f * (float)(sx1 - sx0), halfh);
    const bool squircle_flag = (qc->flags & 1u) != 0u;
    const bool border_active = qc->border_active;
    int bwi = sw_snap_thick(qc->bw, g->scale);
    const float bw = (float)bwi;
    float r4c[4], expp[4];
    bool sq[4];
    for (int i = 0; i < 4; i++) {
        float v = qc->r4[i];
        if (!(v > 0.0f)) v = 0.0f;
        v = floorf(v * g->scale + 0.5f);
        if (v > minhalf) v = minhalf;
        r4c[i] = v;
        sq[i] = squircle_flag && v > 1.5f && v < minhalf * 0.95f;
        float ratio = v / fmaxf(minhalf, 1e-4f);
        expp[i] = hl_lerp(2.7f, 2.0f, hl_smoothstep(0.55f, 0.95f, ratio));
    }
    int col_lo = plan->x0, col_hi = plan->x1;
    if (col_lo < sx0 - 1) col_lo = sx0 - 1;
    if (col_hi > sx1) col_hi = sx1;
    if (col_lo > col_hi) return;
    int row_lo = plan->y0, row_hi = plan->y1;
    if (row_lo < sy0 - 1) row_lo = sy0 - 1;
    if (row_hi > sy1) row_hi = sy1;
    if (row_lo > row_hi) return;

    const float T0 = border_active ? (bw + 0.5f) : 0.5f;
    const float mm = 0.4995f;
    SwConstSrc fill_cs;
    bool fill_ready = false;
    const bool has_fill = qc->fill[3] > 0.0005f;

    int c_lo0 = sx0 + (border_active ? (int)bw : 0);
    int c_hi0 = sx1 - 1 - (border_active ? (int)bw : 0);
    bool has_c0 = c_lo0 <= c_hi0;
    if (has_c0) {
        if (c_lo0 < col_lo) c_lo0 = col_lo;
        if (c_hi0 > col_hi) c_hi0 = col_hi;
        if (c_lo0 > c_hi0) has_c0 = false;
    }
    typedef struct { float sr, sg, sb, sa, inv; } SwPreBand;
    enum { SW_MAX_PRE_BAND = 16 };
    SwPreBand preL[SW_MAX_PRE_BAND], preR[SW_MAX_PRE_BAND];
    int preL_lo = col_lo, nL = 0, preR_lo = 0, nR = 0;
    if (has_c0) {
        int le = c_lo0 - 1;
        if (le > col_hi) le = col_hi;
        if (le >= col_lo && (le - col_lo + 1) <= SW_MAX_PRE_BAND) {
            nL = le - col_lo + 1;
            for (int j = 0; j < nL; j++) {
                int ix = col_lo + j;
                float px = (float)ix + 0.5f;
                float col4[4];
                sw_rounded_shade_m(qc, bw, px - x0f, col4);
                preL[j].sr = col4[0]; preL[j].sg = col4[1]; preL[j].sb = col4[2]; preL[j].sa = col4[3];
                preL[j].inv = 1.0f - col4[3];
            }
        }
        int rs = c_hi0 + 1;
        if (rs < col_lo) rs = col_lo;
        if (rs <= col_hi && (col_hi - rs + 1) <= SW_MAX_PRE_BAND) {
            nR = col_hi - rs + 1;
            preR_lo = rs;
            for (int j = 0; j < nR; j++) {
                int ix = rs + j;
                float px = (float)ix + 0.5f;
                float col4[4];
                sw_rounded_shade_m(qc, bw, x1f - px, col4);
                preR[j].sr = col4[0]; preR[j].sg = col4[1]; preR[j].sb = col4[2]; preR[j].sa = col4[3];
                preR[j].inv = 1.0f - col4[3];
            }
        }
    }

    for (int iy = row_lo; iy <= row_hi; iy++) {
        float py = (float)iy + 0.5f;
        float dy = fminf(py - y0f, y1f - py);
        bool topq = py <= y0f + halfh;
        float radL = topq ? r4c[0] : r4c[3];
        float radR = topq ? r4c[1] : r4c[2];
        bool lcorner = topq ? (py < y0f + r4c[0]) : (py > y1f - r4c[3]);
        bool rcorner = topq ? (py < y0f + r4c[1]) : (py > y1f - r4c[2]);
        int lsplit = sw_ceil_to_i(x0f + radL - 0.5f);
        int rsplit = sw_floor_to_i(x1f - radR - 0.5f);

        int sp_s[4], sp_e[4], nsp = 0;
        if (lcorner) {
            int ci = topq ? 0 : 3;
            int lc_lo = col_lo;
            int lc_hi = lsplit - 1;
            if (lc_hi > col_hi) lc_hi = col_hi;
            if (lc_lo <= lc_hi) {
                float cx_c = x0f + radL;
                float dyEdge = topq ? (py - y0f) : (y1f - py);
                float qpy = radL - dyEdge;
                float qpx_out = sw_corner_qpx(radL, sq[ci], expp[ci], qpy, radL + mm);
                float qpx_in = (radL > T0) ? sw_corner_qpx(radL, sq[ci], expp[ci], qpy, radL - T0) : 0.0f;
                double x_out = (double)cx_c - (double)qpx_out;
                int bs = sw_ceil_to_i_d(x_out - 0.5);
                if (bs < lc_lo) bs = lc_lo;
                int in_s = (qpx_in > 0.0f) ? sw_ceil_to_i_d((double)cx_c - (double)qpx_in - 0.5) : lc_hi + 1;
                if (in_s < lc_lo) in_s = lc_lo;
                if (in_s > lc_hi + 1) in_s = lc_hi + 1;
                int band_end = in_s - 1;
                if (band_end > lc_hi) band_end = lc_hi;
                for (int ix = bs; ix <= band_end; ix++) {
                    float px = (float)ix + 0.5f;
                    sw_rounded_corner_px_fast(g, qc, border_active, bw, radL, sq[ci], expp[ci], cx_c - px, qpy, ix, iy);
                }
                int pstart = in_s > lc_lo ? in_s : lc_lo;
                if (has_fill && qpx_in > 0.0f && pstart <= lc_hi) {
                    sp_s[nsp] = pstart; sp_e[nsp] = lc_hi; nsp++;
                }
            }
        }
        int mid_lo = lcorner ? (lsplit > col_lo ? lsplit : col_lo) : col_lo;
        int mid_hi = rcorner ? (rsplit < col_hi ? rsplit : col_hi) : col_hi;
        if (mid_lo <= mid_hi) {
            if (dy >= T0) {
                int c_lo = c_lo0, c_hi = c_hi0;
                bool has_c = has_c0;
                if (has_c) {
                    if (c_lo < mid_lo) c_lo = mid_lo;
                    if (c_hi > mid_hi) c_hi = mid_hi;
                    if (c_lo > c_hi) has_c = false;
                }
                if (!has_c) {
                    for (int ix = mid_lo; ix <= mid_hi; ix++) {
                        float px = (float)ix + 0.5f;
                        sw_rounded_mid_px(g, qc, bw, ix, iy, fminf(fminf(px - x0f, x1f - px), dy));
                    }
                } else {
                    if (nL > 0 && mid_lo >= preL_lo && c_lo - 1 < preL_lo + nL) {
                        for (int ix = mid_lo; ix < c_lo; ix++) {
                            const SwPreBand *pr = &preL[ix - preL_lo];
                            if (pr->sa <= 0.0005f) continue;
                            sw_blend_px_pre(&g->bits[(size_t)iy * (size_t)g->px_w + ix], pr->sr, pr->sg, pr->sb, pr->sa, pr->inv);
                        }
                    } else {
                        for (int ix = mid_lo; ix < c_lo; ix++) {
                            float px = (float)ix + 0.5f;
                            sw_rounded_mid_px(g, qc, bw, ix, iy, fminf(fminf(px - x0f, x1f - px), dy));
                        }
                    }
                    if (has_fill) { sp_s[nsp] = c_lo; sp_e[nsp] = c_hi; nsp++; }
                    if (nR > 0 && c_hi + 1 >= preR_lo && mid_hi < preR_lo + nR) {
                        for (int ix = c_hi + 1; ix <= mid_hi; ix++) {
                            const SwPreBand *pr = &preR[ix - preR_lo];
                            if (pr->sa <= 0.0005f) continue;
                            sw_blend_px_pre(&g->bits[(size_t)iy * (size_t)g->px_w + ix], pr->sr, pr->sg, pr->sb, pr->sa, pr->inv);
                        }
                    } else {
                        for (int ix = c_hi + 1; ix <= mid_hi; ix++) {
                            float px = (float)ix + 0.5f;
                            sw_rounded_mid_px(g, qc, bw, ix, iy, fminf(fminf(px - x0f, x1f - px), dy));
                        }
                    }
                }
            } else {
                int c_lo = sw_ceil_to_i(x0f + dy - 0.5f);
                int c_hi = sw_floor_to_i(x1f - dy - 0.5f);
                if (c_lo < mid_lo) c_lo = mid_lo;
                if (c_hi > mid_hi) c_hi = mid_hi;
                if (c_lo > c_hi) {
                    for (int ix = mid_lo; ix <= mid_hi; ix++) {
                        float px = (float)ix + 0.5f;
                        sw_rounded_mid_px(g, qc, bw, ix, iy, fminf(fminf(px - x0f, x1f - px), dy));
                    }
                } else {
                    for (int ix = mid_lo; ix < c_lo; ix++) {
                        float px = (float)ix + 0.5f;
                        sw_rounded_mid_px(g, qc, bw, ix, iy, fminf(fminf(px - x0f, x1f - px), dy));
                    }
                    float sh[4];
                    sw_rounded_shade_m(qc, bw, dy, sh);
                    if (sh[3] > 0.0005f) {
                        SwConstSrc tmp;
                        sw_constsrc_init(&tmp, sh[0], sh[1], sh[2], sh[3]);
                        sw_blend_span_const(g, iy, c_lo, c_hi + 1, &tmp, true);
                    }
                    for (int ix = c_hi + 1; ix <= mid_hi; ix++) {
                        float px = (float)ix + 0.5f;
                        sw_rounded_mid_px(g, qc, bw, ix, iy, fminf(fminf(px - x0f, x1f - px), dy));
                    }
                }
            }
        }
        if (rcorner) {
            int ci = topq ? 1 : 2;
            int rc_lo = rsplit + 1;
            if (rc_lo < col_lo) rc_lo = col_lo;
            int rc_hi = col_hi;
            if (rc_lo <= rc_hi) {
                float cx_c = x1f - radR;
                float dyEdge = topq ? (py - y0f) : (y1f - py);
                float qpy = radR - dyEdge;
                float qpx_out = sw_corner_qpx(radR, sq[ci], expp[ci], qpy, radR + mm);
                float qpx_in = (radR > T0) ? sw_corner_qpx(radR, sq[ci], expp[ci], qpy, radR - T0) : 0.0f;
                int in_e = (qpx_in > 0.0f) ? sw_floor_to_i_d((double)cx_c + (double)qpx_in - 0.5) : rc_lo - 1;
                if (in_e > rc_hi) in_e = rc_hi;
                if (in_e < rc_lo - 1) in_e = rc_lo - 1;
                int p_end = in_e < rc_hi ? in_e : rc_hi;
                if (has_fill && qpx_in > 0.0f && p_end >= rc_lo) { sp_s[nsp] = rc_lo; sp_e[nsp] = p_end; nsp++; }
                int band_s = in_e + 1;
                if (band_s < rc_lo) band_s = rc_lo;
                int out_e = sw_floor_to_i_d((double)cx_c + (double)qpx_out - 0.5);
                if (out_e > rc_hi) out_e = rc_hi;
                for (int ix = band_s; ix <= out_e; ix++) {
                    float px = (float)ix + 0.5f;
                    sw_rounded_corner_px_fast(g, qc, border_active, bw, radR, sq[ci], expp[ci], px - cx_c, qpy, ix, iy);
                }
            }
        }
        if (nsp > 0) {
            // sort (at most 3) and merge adjacent pure-fill spans.
            for (int i = 1; i < nsp; i++) {
                int s = sp_s[i], e = sp_e[i], j = i - 1;
                while (j >= 0 && sp_s[j] > s) { sp_s[j + 1] = sp_s[j]; sp_e[j + 1] = sp_e[j]; j--; }
                sp_s[j + 1] = s; sp_e[j + 1] = e;
            }
            if (!fill_ready) {
                sw_constsrc_init(&fill_cs, qc->fill[0], qc->fill[1], qc->fill[2], qc->fill[3]);
                fill_ready = true;
            }
            int cs = sp_s[0], ce = sp_e[0];
            for (int i = 1; i < nsp; i++) {
                if (sp_s[i] <= ce + 1) {
                    if (sp_e[i] > ce) ce = sp_e[i];
                } else {
                    sw_blend_span_const(g, iy, cs, ce + 1, &fill_cs, true);
                    cs = sp_s[i]; ce = sp_e[i];
                }
            }
            sw_blend_span_const(g, iy, cs, ce + 1, &fill_cs, true);
        }
    }
}

static void sw_quad_general_shade(UiGpu *g, const SwQuadCtx *qc, int ix, int iy, float ptx, float pty, float aa, float clip_cov) {
    float px = ptx - qc->cx, py = pty - qc->cy;
    float rad = sw_quad_corner_radius(px, py, qc->r4);
    float max_rad = qc->max_rad;
    float d = sw_sdf_rrect(px, py, qc->halfx, qc->halfy, rad, (qc->flags & 1u) != 0u);
    float fill_cov = hl_saturate(0.5f - d / (2.0f * aa));
    if (max_rad <= 0.01f) {
        fill_cov = (fabsf(px) <= qc->halfx && fabsf(py) <= qc->halfy) ? 1.0f : 0.0f;
    }
    float out[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
    uint32_t kind = qc->kind;
    if (kind == 1u) {
        float vc = fill_cov * clip_cov;
        if (vc <= 0.0005f) return;
        uint32_t *p = &g->bits[(size_t)iy * (size_t)g->px_w + ix];
        uint32_t dd = *p;
        float inv = 1.0f - vc;
        int ob = (int)((float)(dd & 255u) * inv + 0.5f);
        int og = (int)((float)((dd >> 8) & 255u) * inv + 0.5f);
        int orr = (int)((float)((dd >> 16) & 255u) * inv + 0.5f);
        int oa = (int)((float)(dd >> 24) * inv + 0.5f);
        if (ob > oa) ob = oa;
        if (og > oa) og = oa;
        if (orr > oa) orr = oa;
        *p = (uint32_t)ob | ((uint32_t)og << 8) | ((uint32_t)orr << 16) | ((uint32_t)oa << 24);
        return;
    }
    if (kind == 4u) {
        float hxm = fmaxf(qc->halfx, 1e-4f), hym = fmaxf(qc->halfy, 1e-4f);
        float urx = px / hxm, ury = py / hym;
        float d2 = urx * urx + ury * ury;
        if (d2 >= 1.0f) return;
        float s0 = qc->sh[0];
        float sigma = (s0 > 0.01f) ? s0 : 0.45f;
        float k = 0.5f / (sigma * sigma);
        float edge = expf(-k);
        float fall = hl_saturate((expf(-k * d2) - edge) / fmaxf(1.0f - edge, 1e-5f)) * (1.0f - d2);
        for (int i = 0; i < 4; i++) out[i] = qc->fill[i] * (fall * clip_cov);
        if (out[3] <= 0.0005f) return;
        sw_ign_dither_srgb((float)ix + 0.5f, (float)iy + 0.5f, &out[0], &out[1], &out[2], out[3]);
        sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], out[0], out[1], out[2], out[3]);
        return;
    }
    if (kind == 2u || kind == 3u) {
        if (fill_cov <= 0.0005f) return;
        const float *rim = qc->b4;
        const float *lit = qc->sh;
        const float *rim_ink = qc->ink;
        bool pill = (kind == 3u);
        float kx = fminf(fmaxf(max_rad * 1.25f, 12.0f), fmaxf(qc->halfx * 0.85f, 2.0f));
        float ky = fminf(fmaxf(max_rad * 1.25f, 12.0f), fmaxf(qc->halfy * 0.85f, 2.0f));
        float dpx = fmaxf(qc->halfx - px, 0.0f), dpy = fmaxf(qc->halfy - py, 0.0f);
        float dnx = fmaxf(qc->halfx + px, 0.0f), dny = fmaxf(qc->halfy + py, 0.0f);
        float rnx = expf(-dpx / kx) - expf(-dnx / kx);
        float rny = expf(-dpy / ky) - expf(-dny / ky);
        float nl = sqrtf(rnx * rnx + rny * rny + 0.015f);
        float nx = rnx / nl, ny = rny / nl;
        float top_light = hl_saturate(-ny), bot_bounce = hl_saturate(ny);
        const float invn = 0.99995000375f; // 1 / sqrt(1.0001)
        float dtl = powf(hl_saturate(nx * (-0.65f * invn) + ny * (-0.76f * invn)), 2.1f);
        float dbr = powf(hl_saturate(nx * (0.65f * invn) + ny * (0.76f * invn)), 2.4f);
        float hi[3] = { 1.0f, 1.0f, 1.0f };
        if (rim_ink[3] > 0.0005f) {
            float ra = fmaxf(rim_ink[3], 0.0005f);
            float ur = hl_saturate(rim_ink[0] / ra);
            float ug = hl_saturate(rim_ink[1] / ra);
            float ub = hl_saturate(rim_ink[2] / ra);
            float m = fmaxf(fmaxf(ur, ug), fmaxf(ub, 0.001f));
            hi[0] = ur / m; hi[1] = ug / m; hi[2] = ub / m;
        }
        float col[4] = { qc->fill[0] * fill_cov, qc->fill[1] * fill_cov, qc->fill[2] * fill_cov, qc->fill[3] * fill_cov };
        if (lit[2] > 0.0005f) {
            float nyv = hl_saturate((pty - qc->ry) / fmaxf(qc->rh, 1.0f));
            float sheen = expf(-nyv * 5.2f) * lit[2] * fill_cov;
            for (int i = 0; i < 3; i++) col[i] += hi[i] * sheen;
            col[3] = hl_saturate(col[3] + sheen * 0.4f);
        }
        if (rim[2] > 0.0005f) {
            float fresnel = expf(-fmaxf(-d, 0.0f) / (fmaxf(rim[1], 1.0f) * 0.36f)) * fill_cov;
            float dir_w = pill ? (0.45f + 0.65f * top_light)
                               : (0.72f + 0.28f * top_light + 0.14f * bot_bounce + lit[1] * (0.25f * dtl + 0.18f * dbr));
            float gg = fresnel * rim[2] * dir_w;
            float gc[4] = { hi[0] * gg, hi[1] * gg, hi[2] * gg, hl_clamp(gg * 0.82f, 0.0f, 0.88f) };
            float invg = 1.0f - gc[3];
            for (int i = 0; i < 4; i++) col[i] = gc[i] + col[i] * invg;
        }
        float ring = hl_saturate(fill_cov - hl_saturate(0.5f - (d + fmaxf(rim[0], 0.5f)) / (2.0f * aa)));
        if (ring > 0.0005f && rim_ink[3] > 0.0005f) {
            float rim_w = pill ? (0.30f + 0.85f * top_light)
                               : (0.45f + 0.55f * top_light + 0.25f * bot_bounce + lit[0] * (0.35f * dtl + 0.22f * dbr));
            float rw = ring * rim_w;
            float bc[4] = { rim_ink[0] * rw, rim_ink[1] * rw, rim_ink[2] * rw, rim_ink[3] * rw };
            if ((qc->flags & 16u) == 0u && rim[3] > 0.0005f) {
                float prism = rim[3] * ring * (0.35f + 0.65f * (dtl + dbr));
                bc[0] += hl_saturate(-nx) * (prism * 0.35f);
                bc[1] += hl_saturate(fabsf(ny)) * 0.5f * (prism * 0.35f);
                bc[2] += hl_saturate(nx) * (prism * 0.35f);
            }
            float invb = 1.0f - hl_saturate(bc[3]);
            for (int i = 0; i < 4; i++) col[i] = bc[i] + col[i] * invb;
        }
        for (int i = 0; i < 4; i++) col[i] *= clip_cov;
        if (col[3] <= 0.0005f) return;
        sw_ign_dither_srgb((float)ix + 0.5f, (float)iy + 0.5f, &col[0], &col[1], &col[2], col[3]);
        sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], col[0], col[1], col[2], col[3]);
        return;
    }
    if (kind == 5u) {
        if (fill_cov <= 0.0005f) return;
        float gsh0 = qc->sh[0], gsh1 = qc->sh[1], gb0 = qc->b4[0];
        float tx = hl_saturate((ptx - qc->rx) / fmaxf(qc->rw, 1.0f));
        float ty = hl_saturate((pty - qc->ry) / fmaxf(qc->rh, 1.0f));
        float t = (gsh0 > 0.5f) ? ty : tx;
        float grad[4];
        for (int i = 0; i < 4; i++) grad[i] = hl_lerp(qc->fill[i], qc->ink[i], t);
        float ra = 0.0f;
        if (gb0 > 0.01f && gsh1 > 0.001f) {
            float ring = hl_saturate(fill_cov - hl_saturate(0.5f - (d + gb0) / (2.0f * aa)));
            ra = hl_saturate(gsh1 * ring);
        }
        float fm = fill_cov - ra;
        if (fm < 0.0f) fm = 0.0f;
        for (int i = 0; i < 4; i++) out[i] = (ra + grad[i] * fm) * clip_cov;
        if (out[3] <= 0.0005f) return;
        sw_ign_dither_srgb((float)ix + 0.5f, (float)iy + 0.5f, &out[0], &out[1], &out[2], out[3]);
        sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], out[0], out[1], out[2], out[3]);
        return;
    }
    // Default (kind 0 or unknown): shadow + border + fill.
    float bc[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
    float bw = qc->b4[0];
    if (bw > 0.01f && qc->ink[3] > 0.001f) {
        float inner_cov = hl_saturate(0.5f - (d + bw) / (2.0f * aa));
        float ring = hl_saturate(fill_cov - inner_cov);
        bc[0] = qc->ink[0] * ring; bc[1] = qc->ink[1] * ring;
        bc[2] = qc->ink[2] * ring; bc[3] = qc->ink[3] * ring;
    }
    float fm = fill_cov - bc[3];
    if (fm < 0.0f) fm = 0.0f;
    float qcol[4] = { bc[0] + qc->fill[0] * fm, bc[1] + qc->fill[1] * fm, bc[2] + qc->fill[2] * fm, bc[3] + qc->fill[3] * fm };
    bool has_shadow = qc->sh[0] > 0.01f && qc->sh[3] > 0.001f;
    out[0] = qcol[0]; out[1] = qcol[1]; out[2] = qcol[2]; out[3] = qcol[3];
    if (has_shadow && qcol[3] < 1.0f) {
        float spx = px, spy = py - qc->sh[1];
        float sr = sw_shadow_corner_radius(spx, spy, qc->r4, qc->sh[0]);
        float sa = sw_shadow_rounded_box(spx, spy, qc->halfx, qc->halfy, sr, qc->sh[0], qc->max_rad <= 0.01f) * qc->sh[3];
        out[3] = qcol[3] + sa * (1.0f - hl_saturate(qcol[3]));
    }
    for (int i = 0; i < 4; i++) out[i] *= clip_cov;
    if (out[3] <= 0.0005f) return;
    if (has_shadow && qcol[3] < 1.0f) {
        sw_ign_dither_srgb((float)ix + 0.5f, (float)iy + 0.5f, &out[0], &out[1], &out[2], out[3]);
    }
    sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], out[0], out[1], out[2], out[3]);
}

static void sw_draw_quad_general(UiGpu *g, const SwQuadCtx *qc, const SwClipPlan *plan) {
    float pad = (qc->kind == 0u && qc->sh[0] > 0.01f && qc->sh[3] > 0.001f)
        ? (qc->sh[0] * 2.4f + fabsf(qc->sh[1]) + 2.0f) : 1.5f;
    int x0, x1, y0, y1;
    if (!sw_range_x(g, qc->rx - pad, qc->rx + qc->rw + pad, &x0, &x1)) return;
    if (!sw_range_y(g, qc->ry - pad, qc->ry + qc->rh + pad, &y0, &y1)) return;
    if (x0 < plan->x0) x0 = plan->x0;
    if (x1 > plan->x1) x1 = plan->x1;
    if (y0 < plan->y0) y0 = plan->y0;
    if (y1 > plan->y1) y1 = plan->y1;
    if (x0 > x1 || y0 > y1) return;
    if (qc->kind == 0u && qc->fill[3] <= 0.0005f && !qc->border_active && !qc->has_shadow) return;
    // Fast flat-middle horizontal span fill for unbordered solid/rounded quads inside a rounded clip
    // (e.g., 1440x1270 card_bg/proc_root inside card_in with a single 8pt top-left rounded corner).
    if (qc->kind == 0u && !qc->border_active && !qc->has_shadow && qc->fill[3] > 0.0005f) {
        float qr = (qc->max_rad > 0.01f && qc->max_rad < 1e9f) ? qc->max_rad : 0.0f;
        float top_r = qr, bot_r = qr;
        float qx0f = qc->rx, qx1f = qc->rx + qc->rw, qy0f = qc->ry, qy1f = qc->ry + qc->rh;
        float flat_y0 = qy0f + top_r + 1.0f;
        float flat_y1 = qy1f - bot_r - 1.0f;
        float flat_x0 = qx0f + 1.0f;
        float flat_x1 = qx1f - 1.0f;
        if (plan->rounded) {
            const float cx = plan->cr.rect[0], cy = plan->cr.rect[1], cw = plan->cr.rect[2], ch = plan->cr.rect[3];
            const float ctl = (plan->cr.radii[0] > 0.01f && plan->cr.radii[0] < 1e9f) ? plan->cr.radii[0] : 0.0f;
            const float ctr = (plan->cr.radii[1] > 0.01f && plan->cr.radii[1] < 1e9f) ? plan->cr.radii[1] : 0.0f;
            const float cbr = (plan->cr.radii[2] > 0.01f && plan->cr.radii[2] < 1e9f) ? plan->cr.radii[2] : 0.0f;
            const float cbl = (plan->cr.radii[3] > 0.01f && plan->cr.radii[3] < 1e9f) ? plan->cr.radii[3] : 0.0f;
            float cty = cy + fmaxf(ctl, ctr) + 1.0f;
            float cby = cy + ch - fmaxf(cbl, cbr) - 1.0f;
            if (cty > flat_y0) flat_y0 = cty;
            if (cby < flat_y1) flat_y1 = cby;
            if (cx + 1.0f > flat_x0) flat_x0 = cx + 1.0f;
            if (cx + cw - 1.0f < flat_x1) flat_x1 = cx + cw - 1.0f;
        }
        int fy0 = (int)ceilf(flat_y0 * (float)g->ky);
        int fy1 = (int)floorf(flat_y1 * (float)g->ky) - 1;
        int fx0 = (int)ceilf(flat_x0 * (float)g->kx);
        int fx1 = (int)floorf(flat_x1 * (float)g->kx) - 1;
        if (fy0 < y0) fy0 = y0;
        if (fy1 > y1) fy1 = y1;
        if (fx0 < x0) fx0 = x0;
        if (fx1 > x1) fx1 = x1;
        if (fy1 > fy0 + 2 && fx1 > fx0 + 4) {
            float aa = 0.5f / fmaxf(g->scale, 1.0f);
            SwConstSrc cs;
            sw_constsrc_init(&cs, qc->fill[0], qc->fill[1], qc->fill[2], qc->fill[3]);
            for (int iy = y0; iy < fy0; iy++) {
                float pty = ((float)iy + 0.5f) * g->inv_ky;
                for (int ix = x0; ix <= x1; ix++) {
                    float ptx = ((float)ix + 0.5f) * g->inv_kx;
                    float cc = plan->rounded ? sw_clip_coverage(&plan->cr, ptx, pty, aa) : 1.0f;
                    if (cc > 0.0005f) sw_quad_general_shade(g, qc, ix, iy, ptx, pty, aa, cc);
                }
            }
            for (int iy = fy0; iy <= fy1; iy++) {
                float pty = ((float)iy + 0.5f) * g->inv_ky;
                for (int ix = x0; ix < fx0; ix++) {
                    float ptx = ((float)ix + 0.5f) * g->inv_kx;
                    float cc = plan->rounded ? sw_clip_coverage(&plan->cr, ptx, pty, aa) : 1.0f;
                    if (cc > 0.0005f) sw_quad_general_shade(g, qc, ix, iy, ptx, pty, aa, cc);
                }
                sw_blend_span_const(g, iy, fx0, fx1 + 1, &cs, true);
                for (int ix = fx1 + 1; ix <= x1; ix++) {
                    float ptx = ((float)ix + 0.5f) * g->inv_kx;
                    float cc = plan->rounded ? sw_clip_coverage(&plan->cr, ptx, pty, aa) : 1.0f;
                    if (cc > 0.0005f) sw_quad_general_shade(g, qc, ix, iy, ptx, pty, aa, cc);
                }
            }
            for (int iy = fy1 + 1; iy <= y1; iy++) {
                float pty = ((float)iy + 0.5f) * g->inv_ky;
                for (int ix = x0; ix <= x1; ix++) {
                    float ptx = ((float)ix + 0.5f) * g->inv_kx;
                    float cc = plan->rounded ? sw_clip_coverage(&plan->cr, ptx, pty, aa) : 1.0f;
                    if (cc > 0.0005f) sw_quad_general_shade(g, qc, ix, iy, ptx, pty, aa, cc);
                }
            }
            return;
        }
    }
    float aa = 0.5f / fmaxf(g->scale, 1.0f);
    for (int iy = y0; iy <= y1; iy++) {
        float pty = ((float)iy + 0.5f) * g->inv_ky;
        for (int ix = x0; ix <= x1; ix++) {
            float ptx = ((float)ix + 0.5f) * g->inv_kx;
            float clip_cov = 1.0f;
            if (plan->rounded) {
                clip_cov = sw_clip_coverage(&plan->cr, ptx, pty, aa);
                if (clip_cov <= 0.0005f) continue;
            }
            sw_quad_general_shade(g, qc, ix, iy, ptx, pty, aa, clip_cov);
        }
    }
}

static void sw_draw_quads(UiGpu *g, uint32_t first, uint32_t count, uint32_t cn) {
    uint32_t end = first + count;
    for (uint32_t qi = first; qi < end; qi++) {
        const QuadInst *q = &g->quads[qi];
        SwQuadCtx qc;
        sw_quad_parse(q, &qc);
        if (qc.kind == 0u && qc.fill[3] <= 0.0005f && !qc.border_active && !qc.has_shadow) continue;
        SwClipPlan plan;
        if (!sw_plan_inst_clip(g, qc.flags, qc.clip_raw, qc.clip_zero, cn, &plan)) continue;
        if (plan.rounded && !qc.has_shadow) {
            const float cx = plan.cr.rect[0], cy = plan.cr.rect[1], cw = plan.cr.rect[2], ch = plan.cr.rect[3];
            const float qx0 = qc.rx, qy0 = qc.ry, qx1 = qc.rx + qc.rw, qy1 = qc.ry + qc.rh;
            const float tl = (plan.cr.radii[0] > 0.01f && plan.cr.radii[0] < 1e9f) ? plan.cr.radii[0] : 0.0f;
            const float tr = (plan.cr.radii[1] > 0.01f && plan.cr.radii[1] < 1e9f) ? plan.cr.radii[1] : 0.0f;
            const float br = (plan.cr.radii[2] > 0.01f && plan.cr.radii[2] < 1e9f) ? plan.cr.radii[2] : 0.0f;
            const float bl = (plan.cr.radii[3] > 0.01f && plan.cr.radii[3] < 1e9f) ? plan.cr.radii[3] : 0.0f;
            bool hit_corner =
                (tl > 0.0f && qx0 < cx + tl && qy0 < cy + tl) ||
                (tr > 0.0f && qx1 > cx + cw - tr && qy0 < cy + tr) ||
                (br > 0.0f && qx1 > cx + cw - br && qy1 > cy + ch - br) ||
                (bl > 0.0f && qx0 < cx + bl && qy1 > cy + ch - bl);
            if (!hit_corner) {
                int rl, rh;
                if (!sw_snap_range_x(g, cx, cx + cw, &rl, &rh)) continue;
                plan.x0 = rl; plan.x1 = rh;
                if (!sw_snap_range_y(g, cy, cy + ch, &rl, &rh)) continue;
                if (rl < (int)g->band_y0) rl = (int)g->band_y0;
                if (rh > (int)g->band_y1) rh = (int)g->band_y1;
                if (rl > rh) continue;
                plan.y0 = rl; plan.y1 = rh;
                plan.rounded = false;
            }
        }
        if (qc.kind == 0u && !plan.rounded && !qc.has_shadow) {
            if (qc.max_rad <= 0.01f) {
                if (!qc.border_active) sw_draw_sharp_solid(g, &qc, &plan);
                else sw_draw_sharp_border(g, &qc, &plan);
                continue;
            }
            sw_draw_rounded(g, &qc, &plan);
            continue;
        }
        sw_draw_quad_general(g, &qc, &plan);
    }
}

// -----------------------------------------------------------------------------
// Triangles
// -----------------------------------------------------------------------------
typedef struct SwTriEdge {
    float ex, ey, vx, vy, len;
    bool  sharp, tl;
} SwTriEdge;

static void sw_tri_px(
    UiGpu *g, const SwTriEdge e[3], float area2, float sgn,
    const float inkA[4], const float inkB[4], const float inkC[4], bool flat,
    int ix, int iy, float ptx, float pty, const SwClipPlan *plan, float K
) {
    float d0 = sgn * (e[0].ex * (pty - e[0].vy) - e[0].ey * (ptx - e[0].vx));
    float d1 = sgn * (e[1].ex * (pty - e[1].vy) - e[1].ey * (ptx - e[1].vx));
    float d2 = sgn * (e[2].ex * (pty - e[2].vy) - e[2].ey * (ptx - e[2].vx));
    float c0 = e[0].sharp ? ((d0 > 0.0f || (d0 == 0.0f && e[0].tl)) ? 1.0f : 0.0f)
                          : hl_saturate(0.5f + d0 * (K / fmaxf(e[0].len, 1e-5f)));
    float c1 = e[1].sharp ? ((d1 > 0.0f || (d1 == 0.0f && e[1].tl)) ? 1.0f : 0.0f)
                          : hl_saturate(0.5f + d1 * (K / fmaxf(e[1].len, 1e-5f)));
    float c2 = e[2].sharp ? ((d2 > 0.0f || (d2 == 0.0f && e[2].tl)) ? 1.0f : 0.0f)
                          : hl_saturate(0.5f + d2 * (K / fmaxf(e[2].len, 1e-5f)));
    float cov = fminf(c0, fminf(c1, c2));
    if (cov <= 0.0005f) return;
    if (plan->rounded) {
        float cc = sw_clip_coverage(&plan->cr, ptx, pty, 0.5f / fmaxf(g->scale, 1.0f));
        if (cc <= 0.0005f) return;
        cov *= cc;
        if (cov <= 0.0005f) return;
    }
    float col[4];
    if (flat) {
        for (int i = 0; i < 4; i++) col[i] = inkA[i] * cov;
    } else {
        float wa = (e[1].ex * (pty - e[1].vy) - e[1].ey * (ptx - e[1].vx)) / area2;
        float wc = (e[0].ex * (pty - e[0].vy) - e[0].ey * (ptx - e[0].vx)) / area2;
        float wx = fmaxf(wa, 0.0f), wy = fmaxf(1.0f - wa - wc, 0.0f), wz = fmaxf(wc, 0.0f);
        float ws = fmaxf(wx + wy + wz, 1e-6f);
        wx /= ws; wy /= ws; wz /= ws;
        for (int i = 0; i < 4; i++) col[i] = (inkA[i] * wx + inkB[i] * wy + inkC[i] * wz) * cov;
    }
    if (col[3] <= 0.0005f) return;
    if (!flat) sw_ign_dither_srgb((float)ix + 0.5f, (float)iy + 0.5f, &col[0], &col[1], &col[2], col[3]);
    sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], col[0], col[1], col[2], col[3]);
}


typedef struct SwTriRowBound {
    float x0[2], dx[2];
    float thr[2];
    int8_t kind[2]; // +1 lower ix bound, -1 upper ix bound, 0 row-constant check
} SwTriRowBound;

__attribute__((always_inline)) static inline bool sw_row_bound_apply(int *lo, int *hi, int kind, float x) {
    if (kind > 0) {
        if (x > (float)(*hi)) return false;
        if (x > (float)(*lo)) {
            int s = sw_ceil_i(x);
            if (s > *lo) *lo = s;
        }
    } else if (kind < 0) {
        if (x < (float)(*lo)) return false;
        if (x < (float)(*hi)) {
            int e = sw_floor_i(x);
            if (e < *hi) *hi = e;
        }
    }
    return *lo <= *hi;
}

__attribute__((always_inline)) static inline bool sw_rb_apply(const SwTriRowBound *r, int p, int *lo, int *hi, float fiy) {
    float x = r->x0[p] + r->dx[p] * fiy;
    if (r->kind[p] == 0) return x >= r->thr[p];
    return sw_row_bound_apply(lo, hi, r->kind[p], x);
}

typedef struct SwTriFast {
    float ex[3], ey[3], vx[3], vy[3], f[3];
    bool sharp[3], tl[3];
} SwTriFast;

__attribute__((always_inline)) static inline void sw_tri_px_fast(UiGpu *g, const SwTriFast *tf, const float ink[4], int ix, int iy, float ptx, float pty) {
    float d0 = tf->ex[0] * (pty - tf->vy[0]) - tf->ey[0] * (ptx - tf->vx[0]);
    float d1 = tf->ex[1] * (pty - tf->vy[1]) - tf->ey[1] * (ptx - tf->vx[1]);
    float d2 = tf->ex[2] * (pty - tf->vy[2]) - tf->ey[2] * (ptx - tf->vx[2]);
    float c0 = tf->sharp[0] ? ((d0 > 0.0f || (d0 == 0.0f && tf->tl[0])) ? 1.0f : 0.0f) : hl_saturate(0.5f + d0 * tf->f[0]);
    float c1 = tf->sharp[1] ? ((d1 > 0.0f || (d1 == 0.0f && tf->tl[1])) ? 1.0f : 0.0f) : hl_saturate(0.5f + d1 * tf->f[1]);
    float c2 = tf->sharp[2] ? ((d2 > 0.0f || (d2 == 0.0f && tf->tl[2])) ? 1.0f : 0.0f) : hl_saturate(0.5f + d2 * tf->f[2]);
    float cov = fminf(c0, fminf(c1, c2));
    if (cov <= 0.0005f) return;
    float a = ink[3] * cov;
    if (a <= 0.0005f) return;
    sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], ink[0] * cov, ink[1] * cov, ink[2] * cov, a);
}

static void sw_draw_tris(UiGpu *g, uint32_t first, uint32_t count, uint32_t cn) {
    const float K = g->scale > 1.0f ? g->scale : 1.0f;
    const float inv_kx = g->inv_kx, inv_ky = g->inv_ky;
    const float ptx0 = 0.5f * inv_kx, pty0 = 0.5f * inv_ky;
    uint32_t end = first + count;
    for (uint32_t qi = first; qi < end; qi++) {
        const TriInst *t = &g->tris[qi];
        SwClipPlan plan;
        if (!sw_plan_clip_index(g, t->meta[0], cn, &plan)) continue;
        if (plan.x0 > plan.x1 || plan.y0 > plan.y1) continue;
        float ax = t->a[0], ay = t->a[1], bx = t->b[0], by = t->b[1], cx = t->c[0], cy = t->c[1];
        SwTriEdge e[3];
        e[0].ex = bx - ax; e[0].ey = by - ay; e[0].vx = ax; e[0].vy = ay;
        e[1].ex = cx - bx; e[1].ey = cy - by; e[1].vx = bx; e[1].vy = by;
        e[2].ex = ax - cx; e[2].ey = ay - cy; e[2].vx = cx; e[2].vy = cy;
        float area2 = e[0].ex * (cy - ay) - e[0].ey * (cx - ax);
        if (fabsf(area2) < 1e-5f) continue;
        float sgn = area2 >= 0.0f ? 1.0f : -1.0f;
        uint32_t fl = t->meta[1];
        SwTriRowBound rb[3];
        SwTriFast tf;
        for (int k = 0; k < 3; k++) {
            e[k].len = fmaxf(sqrtf(e[k].ex * e[k].ex + e[k].ey * e[k].ey), 1e-5f);
            e[k].sharp = (fl & (8u << k)) != 0u;
            float dirx = e[k].ex * sgn, diry = e[k].ey * sgn;
            e[k].tl = (diry < 0.0f) || (diry == 0.0f && dirx > 0.0f);
            float sl = sgn * (-e[k].ey) * inv_kx;
            float dr0 = sgn * (e[k].ex * (pty0 - e[k].vy) - e[k].ey * (ptx0 - e[k].vx));
            float rstep = sgn * e[k].ex * inv_ky;
            float thr_out = e[k].sharp ? -1e-5f : (-0.501f * e[k].len / K);
            float thr_in = e[k].sharp ? 1e-5f : (0.5f * e[k].len / K);
            rb[k].thr[0] = thr_out; rb[k].thr[1] = thr_in;
            for (int p = 0; p < 2; p++) {
                float thr = p == 0 ? thr_out : thr_in;
                if (sl != 0.0f) {
                    rb[k].kind[p] = sl > 0.0f ? 1 : -1;
                    float invsl = 1.0f / sl;
                    rb[k].x0[p] = (thr - dr0) * invsl;
                    rb[k].dx[p] = -rstep * invsl;
                } else {
                    rb[k].kind[p] = 0;
                    rb[k].x0[p] = dr0;
                    rb[k].dx[p] = rstep;
                }
            }
            tf.ex[k] = sgn * e[k].ex; tf.ey[k] = sgn * e[k].ey;
            tf.vx[k] = e[k].vx; tf.vy[k] = e[k].vy;
            tf.f[k] = K / e[k].len;
            tf.sharp[k] = e[k].sharp; tf.tl[k] = e[k].tl;
        }
        uint16_t ha[4], hb[4], hc[4];
        memcpy(ha, &t->ink_a, 8u); memcpy(hb, &t->ink_b, 8u); memcpy(hc, &t->ink_c, 8u);
        bool flat = memcmp(ha, hb, 8u) == 0 && memcmp(ha, hc, 8u) == 0;
        float inkA[4], inkB[4], inkC[4];
        sw_f16x4_load(&t->ink_a, inkA);
        sw_f16x4_load(&t->ink_b, inkB);
        sw_f16x4_load(&t->ink_c, inkC);
        if (flat && inkA[3] <= 0.0005f) continue;
        float minx = fminf(ax, fminf(bx, cx)), maxx = fmaxf(ax, fmaxf(bx, cx));
        float miny = fminf(ay, fminf(by, cy)), maxy = fmaxf(ay, fmaxf(by, cy));
        int bx0, bx1, by0, by1;
        if (!sw_range_x(g, minx - 1.0f, maxx + 1.0f, &bx0, &bx1)) continue;
        if (!sw_range_y(g, miny - 1.0f, maxy + 1.0f, &by0, &by1)) continue;
        if (bx0 < plan.x0) bx0 = plan.x0;
        if (bx1 > plan.x1) bx1 = plan.x1;
        if (by0 < plan.y0) by0 = plan.y0;
        if (by1 > plan.y1) by1 = plan.y1;
        if (bx0 > bx1 || by0 > by1) continue;

        SwConstSrc flat_cs;
        bool flat_ready = false;
        if (flat) {
            sw_constsrc_init(&flat_cs, inkA[0], inkA[1], inkA[2], inkA[3]);
            flat_ready = true;
            if (!flat_cs.opaque) sw_constsrc_lut(&flat_cs);
        }
        bool use_spans = flat && !plan.rounded;
        for (int iy = by0; iy <= by1; iy++) {
            float pty = ((float)iy + 0.5f) * inv_ky;
            float fiy = (float)iy;
            int ox0 = bx0, ox1 = bx1;
            bool ok = sw_rb_apply(&rb[0], 0, &ox0, &ox1, fiy);
            if (ok) ok = sw_rb_apply(&rb[1], 0, &ox0, &ox1, fiy);
            if (ok) ok = sw_rb_apply(&rb[2], 0, &ox0, &ox1, fiy);
            if (!ok) continue;
            if (ox0 < bx0) ox0 = bx0;
            if (ox1 > bx1) ox1 = bx1;
            if (ox0 > ox1) continue;
            if (use_spans) {
                int ix0 = ox0, ix1 = ox1;
                bool inner_ok = sw_rb_apply(&rb[0], 1, &ix0, &ix1, fiy);
                if (inner_ok) inner_ok = sw_rb_apply(&rb[1], 1, &ix0, &ix1, fiy);
                if (inner_ok) inner_ok = sw_rb_apply(&rb[2], 1, &ix0, &ix1, fiy);
                if (inner_ok && ix0 <= ix1) {
                    for (int ix = ox0; ix < ix0; ix++) {
                        float ptx = ((float)ix + 0.5f) * inv_kx;
                        sw_tri_px_fast(g, &tf, inkA, ix, iy, ptx, pty);
                    }
                    sw_blend_span_const_lut(g, iy, ix0, ix1 + 1, &flat_cs);
                    for (int ix = ix1 + 1; ix <= ox1; ix++) {
                        float ptx = ((float)ix + 0.5f) * inv_kx;
                        sw_tri_px_fast(g, &tf, inkA, ix, iy, ptx, pty);
                    }
                    continue;
                }
                for (int ix = ox0; ix <= ox1; ix++) {
                    float ptx = ((float)ix + 0.5f) * inv_kx;
                    sw_tri_px_fast(g, &tf, inkA, ix, iy, ptx, pty);
                }
                continue;
            }
            (void)flat_ready;
            for (int ix = ox0; ix <= ox1; ix++) {
                float ptx = ((float)ix + 0.5f) * inv_kx;
                sw_tri_px(g, e, area2, sgn, inkA, inkB, inkC, flat, ix, iy, ptx, pty, &plan, K);
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Strokes
// -----------------------------------------------------------------------------
typedef struct SwStrokeCtx {
    float p0x, p0y, p1x, p1y, p2x, p2y;
    float hw, len, s0, s1, feather, period;
    float ink[4];
    uint32_t duty, flags;
    bool dashed, is_arc, round_cap;
    float aa;
    SwClipPlan plan;
} SwStrokeCtx;

static inline void sw_atlas_clamp(int *x, int *y) {
    if (*x < 0) *x = 0; else if (*x > 1023) *x = 1023;
    if (*y < 0) *y = 0; else if (*y > 1023) *y = 1023;
}

static inline void sw_stroke_finish(UiGpu *g, const SwStrokeCtx *st, int ix, int iy, float ptx, float pty, float d, float t) {
    float cov = hl_saturate((st->hw + 0.5f * st->aa - d) / fmaxf(st->aa, 1e-4f));
    if (st->plan.rounded) {
        float cc = sw_clip_coverage(&st->plan.cr, ptx, pty, 0.5f / fmaxf(g->scale, 1.0f));
        if (cc <= 0.0005f) return;
        cov *= cc;
    }
    if (cov <= 0.002f) return;
    float fade = 1.0f;
    if (st->feather > 0.01f) {
        float span = fmaxf(st->len * g->scale, 1e-3f);
        fade = hl_saturate((t - st->s0) * span / st->feather);
        fade = fade * fade;
    }
    if (st->dashed) {
        float duty = (float)st->duty / 255.0f;
        if (hl_frac(t * st->len / st->period) > duty) return;
    }
    float a = st->ink[3] * cov * fade;
    if (a <= 0.0005f) return;
    float out[4];
    out[0] = st->ink[0] * cov * fade;
    out[1] = st->ink[1] * cov * fade;
    out[2] = st->ink[2] * cov * fade;
    out[3] = a;
    if (st->feather > 0.01f) sw_ign_dither_srgb((float)ix + 0.5f, (float)iy + 0.5f, &out[0], &out[1], &out[2], out[3]);
    sw_blend_px_var(&g->bits[(size_t)iy * (size_t)g->px_w + ix], out[0], out[1], out[2], out[3]);
}

static bool sw_lin_range(int *lo, int *hi, double A, double B, double vmin, double vmax) {
    // Require vmin <= A*ix + B <= vmax for integer ix in [*lo, *hi].
    if (A == 0.0) return B >= vmin && B <= vmax;
    double x1 = (vmin - B) / A, x2 = (vmax - B) / A;
    double xa = x1 < x2 ? x1 : x2;
    double xb = x1 < x2 ? x2 : x1;
    if (xb < (double)(*lo) || xa > (double)(*hi)) return false;
    if (xa > (double)(*lo)) {
        double c = ceil(xa);
        if (c > (double)(*hi)) return false;
        *lo = (int)c;
    }
    if (xb < (double)(*hi)) {
        double f = floor(xb);
        if (f < (double)(*lo)) return false;
        *hi = (int)f;
    }
    return *lo <= *hi;
}

static float sw_bezier_at_x(float p0, float p1, float p2, float t) {
    float m = 1.0f - t;
    return m * m * p0 + 2.0f * m * t * p1 + t * t * p2;
}
static float sw_bezier_at_y(float p0, float p1, float p2, float t) {
    float m = 1.0f - t;
    return m * m * p0 + 2.0f * m * t * p1 + t * t * p2;
}

static float sw_poly_arc_to_param(const float *cum, const float *segl, int n, float target, float total) {
    float dist = target * total;
    if (dist <= 0.0f) return 0.0f;
    if (dist >= total) return 1.0f;
    int k = 0;
    while (k < n - 1 && cum[k + 1] < dist) k++;
    float sl = segl[k];
    float u = sl > 1e-9f ? (dist - cum[k]) / sl : 0.0f;
    if (u < 0.0f) u = 0.0f;
    if (u > 1.0f) u = 1.0f;
    return ((float)k + u) / (float)n;
}

static void sw_draw_strokes(UiGpu *g, uint32_t first, uint32_t count, uint32_t cn) {
    uint32_t end = first + count;
    for (uint32_t si = first; si < end; si++) {
        const StrokeInst *s = &g->strokes[si];
        SwStrokeCtx st;
        memset(&st, 0, sizeof(st));
        st.p0x = s->ctrl[0]; st.p0y = s->ctrl[1]; st.p1x = s->ctrl[2]; st.p1y = s->ctrl[3];
        st.p2x = s->end_w[0]; st.p2y = s->end_w[1];
        st.hw = s->end_w[2]; st.len = s->end_w[3];
        float arc[4];
        sw_f16x4_load(&s->arc, arc);
        st.s0 = arc[0]; st.s1 = arc[1]; st.feather = arc[2]; st.period = arc[3];
        sw_f16x4_load(&s->ink, st.ink);
        st.duty = s->meta[1];
        st.flags = s->meta[2];
        uint32_t mode = s->meta[3];
        st.is_arc = (mode == 2u);
        st.dashed = (st.flags & 16u) != 0u && st.period > 0.01f;
        st.round_cap = (st.flags & 1u) != 0u;
        st.aa = 0.75f / fmaxf(g->scale, 1.0f);
        if (!(st.ink[3] > 0.0005f)) continue;
        if (!sw_plan_clip_index(g, s->meta[0], cn, &st.plan)) continue;
        if (st.plan.x0 > st.plan.x1 || st.plan.y0 > st.plan.y1) continue;

        float margin = st.hw + 0.5f * st.aa + 1.0f;
        int x0, x1, y0, y1;
        if (st.is_arc) {
            float cx = st.p0x, cy = st.p0y;
            float r = st.p2x;
            float a0 = s->ctrl[2], a1 = s->ctrl[3], sweep = a1 - a0;
            float ext = r + margin;
            if (!sw_range_x(g, cx - ext, cx + ext, &x0, &x1)) continue;
            if (!sw_range_y(g, cy - ext, cy + ext, &y0, &y1)) continue;
            if (x0 < st.plan.x0) x0 = st.plan.x0;
            if (x1 > st.plan.x1) x1 = st.plan.x1;
            if (y0 < st.plan.y0) y0 = st.plan.y0;
            if (y1 > st.plan.y1) y1 = st.plan.y1;
            if (x0 > x1 || y0 > y1) continue;
            float e0x = 0.0f, e0y = 0.0f, e1x = 0.0f, e1y = 0.0f;
            if (st.round_cap) {
                float t0 = a0 + sweep * st.s0, t1 = a0 + sweep * st.s1;
                e0x = cx + r * cosf(t0); e0y = cy + r * sinf(t0);
                e1x = cx + r * cosf(t1); e1y = cy + r * sinf(t1);
            }
            for (int iy = y0; iy <= y1; iy++) {
                float pty = ((float)iy + 0.5f) * g->inv_ky;
                for (int ix = x0; ix <= x1; ix++) {
                    float ptx = ((float)ix + 0.5f) * g->inv_kx;
                    float vx = ptx - cx, vy = pty - cy;
                    float v2 = vx * vx + vy * vy;
                    float d = fabsf(sqrtf(v2) - r);
                    float ang = (v2 >= 1e-12f) ? atan2f(vy, vx) : a0;
                    float rel = fmodf(ang - a0, 6.2831853f);
                    if (sweep >= 0.0f) { if (rel < 0.0f) rel += 6.2831853f; }
                    else if (rel > 0.0f) { rel -= 6.2831853f; }
                    float t = (sweep == 0.0f) ? 0.0f : (rel / sweep);
                    if (st.round_cap) {
                        float d0x = ptx - e0x, d0y = pty - e0y;
                        float d1x = ptx - e1x, d1y = pty - e1y;
                        float d0 = sqrtf(d0x * d0x + d0y * d0y);
                        float d1 = sqrtf(d1x * d1x + d1y * d1y);
                        float cap_d = fminf(d0, d1);
                        if (t < st.s0 || t > st.s1) {
                            if (cap_d > st.hw + st.aa) continue;
                            d = cap_d;
                            t = (d0 <= d1) ? st.s0 : st.s1;
                        } else {
                            d = fminf(d, cap_d);
                        }
                    } else {
                        if (t < st.s0 || t > st.s1) continue;
                    }
                    sw_stroke_finish(g, &st, ix, iy, ptx, pty, d, t);
                }
            }
            continue;
        }

        // Non-arc: quadratic Bezier (a straight line is a special case).
        float p0x = st.p0x, p0y = st.p0y, p1x = st.p1x, p1y = st.p1y, p2x = st.p2x, p2y = st.p2y;
        float bax = p1x - p0x, bay = p1y - p0y;
        float bbx = p0x - 2.0f * p1x + p2x, bby = p0y - 2.0f * p1y + p2y;
        float c2 = bax * bax + bay * bay;
        float a2 = bbx * bbx + bby * bby;
        float c1x = p2x - p1x, c1y = p2y - p1y;
        float crossv = bax * c1y - bay * c1x;
        float lba = sqrtf(c2), lc1 = sqrtf(c1x * c1x + c1y * c1y);
        float collinear_tol = 1e-5f * (lba * lc1 + 1e-12f);
        float middot = bax * c1x + bay * c1y;
        bool straight = (lba <= 1e-9f || lc1 <= 1e-9f || (fabsf(crossv) <= collinear_tol && middot >= -1e-6f));

        if (straight) {
            float dx = p2x - p0x, dy = p2y - p0y;
            float len2 = dx * dx + dy * dy;
            float inv_len2 = len2 > 1e-12f ? 1.0f / len2 : 0.0f;
            float inv_len = len2 > 1e-12f ? 1.0f / sqrtf(len2) : 0.0f;
            if (!sw_range_x(g, fminf(p0x, p2x) - margin, fmaxf(p0x, p2x) + margin, &x0, &x1)) continue;
            if (!sw_range_y(g, fminf(p0y, p2y) - margin, fmaxf(p0y, p2y) + margin, &y0, &y1)) continue;
            if (x0 < st.plan.x0) x0 = st.plan.x0;
            if (x1 > st.plan.x1) x1 = st.plan.x1;
            if (y0 < st.plan.y0) y0 = st.plan.y0;
            if (y1 > st.plan.y1) y1 = st.plan.y1;
            if (x0 > x1 || y0 > y1) continue;
            if (!st.round_cap && !st.dashed && st.feather <= 0.01f && st.s0 <= 0.0f && st.s1 >= 1.0f && !st.plan.rounded && len2 > 1e-12f) {
                const float ink0 = st.ink[0], ink1 = st.ink[1], ink2 = st.ink[2], ink3 = st.ink[3];
                if (fabsf(dx) < 0.01f || fabsf(dy) < 0.01f) {
                    // Axis-aligned solid line: snap center, thickness and butt ends to crisp physical pixels.
                    const float sc = g->scale;
                    int wpx = sw_snap_thick(2.0f * st.hw, sc);
                    int rx0, rx1, ry0, ry1;
                    if (fabsf(dx) < 0.01f) {
                        int e0 = sw_floor_to_i(p0x * sc - 0.5f * (float)wpx + 0.5f);
                        rx0 = e0; rx1 = e0 + wpx;
                        ry0 = sw_snap_px(fminf(p0y, p2y), sc);
                        ry1 = sw_snap_px(fmaxf(p0y, p2y), sc);
                    } else {
                        int e0 = sw_floor_to_i(p0y * sc - 0.5f * (float)wpx + 0.5f);
                        ry0 = e0; ry1 = e0 + wpx;
                        rx0 = sw_snap_px(fminf(p0x, p2x), sc);
                        rx1 = sw_snap_px(fmaxf(p0x, p2x), sc);
                    }
                    if (rx1 <= rx0) rx1 = rx0 + 1;
                    if (ry1 <= ry0) ry1 = ry0 + 1;
                    if (rx0 < x0) rx0 = x0;
                    if (rx1 > x1 + 1) rx1 = x1 + 1;
                    if (ry0 < y0) ry0 = y0;
                    if (ry1 > y1 + 1) ry1 = y1 + 1;
                    if (rx0 < rx1 && ry0 < ry1) {
                        SwConstSrc cs;
                        sw_constsrc_init(&cs, ink0, ink1, ink2, ink3);
                        for (int yy = ry0; yy < ry1; yy++) sw_blend_span_const(g, yy, rx0, rx1, &cs, true);
                    }
                    continue;
                }
                // Fast solid butt-cap line: tight per-row slab/AA interval, constant cov along horizontal rows.
                const float inv_kx = g->inv_kx, inv_ky = g->inv_ky;
                const float inv_aa = 1.0f / fmaxf(st.aa, 1e-4f);
                const float R = st.hw + 0.5f * st.aa;
                const double R_len = (double)R * sqrt((double)len2);
                const double At = (double)dx * (double)inv_kx;
                const double Ac = -(double)dy * (double)inv_kx;
                const double bx_t = (double)dx * ((0.5 * (double)inv_kx) - (double)p0x);
                const double bx_c = -(double)dy * ((0.5 * (double)inv_kx) - (double)p0x);
                const float hw_aa = st.hw + 0.5f * st.aa;
                for (int iy = y0; iy <= y1; iy++) {
                    double pty = ((double)iy + 0.5) * (double)inv_ky;
                    int lo = x0, hi = x1;
                    double Bt = bx_t + (double)dy * (pty - (double)p0y);
                    if (!sw_lin_range(&lo, &hi, At, Bt, 0.0, (double)len2)) continue;
                    double Bc = (double)dx * (pty - (double)p0y) + bx_c;
                    if (!sw_lin_range(&lo, &hi, Ac, Bc, -R_len, R_len)) continue;
                    float ptyf = (float)pty;
                    uint32_t *drow = g->bits + (size_t)iy * (size_t)g->px_w;
                    for (int ix = lo; ix <= hi; ix++) {
                        float ptx = ((float)ix + 0.5f) * inv_kx;
                        float vx = ptx - p0x, vy = ptyf - p0y;
                        float cross = dx * vy - dy * vx;
                        float d = fabsf(cross) * inv_len;
                        float cov = hl_saturate((hw_aa - d) * inv_aa);
                        if (cov <= 0.002f) continue;
                        float a = ink3 * cov;
                        if (a <= 0.0005f) continue;
                        sw_blend_px_var(&drow[ix], ink0 * cov, ink1 * cov, ink2 * cov, a);
                    }
                }
                continue;
            }
            for (int iy = y0; iy <= y1; iy++) {
                float pty = ((float)iy + 0.5f) * g->inv_ky;
                for (int ix = x0; ix <= x1; ix++) {
                    float ptx = ((float)ix + 0.5f) * g->inv_kx;
                    float vx = ptx - p0x, vy = pty - p0y;
                    float t_raw = len2 > 1e-12f ? (vx * dx + vy * dy) * inv_len2 : 0.0f;
                    if (t_raw < 0.0f) t_raw = 0.0f;
                    else if (t_raw > 1.0f) t_raw = 1.0f;
                    float d, t;
                    if (st.round_cap) {
                        t = t_raw < st.s0 ? st.s0 : (t_raw > st.s1 ? st.s1 : t_raw);
                        float qx = p0x + dx * t - ptx, qy = p0y + dy * t - pty;
                        d = sqrtf(qx * qx + qy * qy);
                    } else {
                        if (t_raw < st.s0 || t_raw > st.s1) continue;
                        if (st.s0 <= 0.0f && t_raw <= 0.0f && vx * dx + vy * dy < 0.0f) continue;
                        if (st.s1 >= 1.0f && t_raw >= 1.0f && (ptx - p2x) * dx + (pty - p2y) * dy > 0.0f) continue;
                        if (len2 > 1e-12f) {
                            d = fabsf(dx * vy - dy * vx) * inv_len;
                        } else {
                            d = sqrtf(vx * vx + vy * vy);
                        }
                        t = t_raw;
                    }
                    sw_stroke_finish(g, &st, ix, iy, ptx, pty, d, t);
                }
            }
            continue;
        }

        // Flatten non-linear quadratic Bezier into capsule segments.
        enum { SW_BEZ_MAX_SEG = 48 };
        float maxdev_px = sqrtf(a2) * 0.25f * g->scale;
        int nseg = (int)ceilf(sqrtf(maxdev_px * 8.0f));
        if (nseg < 4) nseg = 4;
        if (nseg > SW_BEZ_MAX_SEG) nseg = SW_BEZ_MAX_SEG;
        float ptsx[SW_BEZ_MAX_SEG + 1], ptsy[SW_BEZ_MAX_SEG + 1];
        float segl[SW_BEZ_MAX_SEG], seg_inv2[SW_BEZ_MAX_SEG];
        float cum[SW_BEZ_MAX_SEG + 1];
        cum[0] = 0.0f;
        for (int k = 0; k <= nseg; k++) {
            float tk = (float)k / (float)nseg;
            float m = 1.0f - tk;
            ptsx[k] = m * m * p0x + 2.0f * m * tk * p1x + tk * tk * p2x;
            ptsy[k] = m * m * p0y + 2.0f * m * tk * p1y + tk * tk * p2y;
            if (k > 0) {
                float sx = ptsx[k] - ptsx[k - 1], sy = ptsy[k] - ptsy[k - 1];
                float l = sqrtf(sx * sx + sy * sy);
                segl[k - 1] = l;
                seg_inv2[k - 1] = l > 1e-12f ? 1.0f / (l * l) : 0.0f;
                cum[k] = cum[k - 1] + l;
            }
        }
        float total_len = cum[nseg];
        float mnx = ptsx[0], mxx = ptsx[0], mny = ptsy[0], mxy = ptsy[0];
        for (int k = 1; k <= nseg; k++) {
            if (ptsx[k] < mnx) mnx = ptsx[k];
            if (ptsx[k] > mxx) mxx = ptsx[k];
            if (ptsy[k] < mny) mny = ptsy[k];
            if (ptsy[k] > mxy) mxy = ptsy[k];
        }
        if (!sw_range_x(g, mnx - margin, mxx + margin, &x0, &x1)) continue;
        if (!sw_range_y(g, mny - margin, mxy + margin, &y0, &y1)) continue;
        if (x0 < st.plan.x0) x0 = st.plan.x0;
        if (x1 > st.plan.x1) x1 = st.plan.x1;
        if (y0 < st.plan.y0) y0 = st.plan.y0;
        if (y1 > st.plan.y1) y1 = st.plan.y1;
        if (x0 > x1 || y0 > y1) continue;
        bool need_arclen = (st.s0 > 0.0f || st.s1 < 1.0f || st.feather > 0.01f || st.dashed)
                           && (a2 > 1e-4f * c2) && (total_len > 1e-6f);
        float e0x = 0.0f, e0y = 0.0f, e1x = 0.0f, e1y = 0.0f;
        float tg0x = p1x - p0x, tg0y = p1y - p0y;
        if (tg0x * tg0x + tg0y * tg0y < 1e-8f) { tg0x = p2x - p0x; tg0y = p2y - p0y; }
        float tg1x = p2x - p1x, tg1y = p2y - p1y;
        if (tg1x * tg1x + tg1y * tg1y < 1e-8f) { tg1x = p2x - p0x; tg1y = p2y - p0y; }
        if (st.round_cap) {
            float t0e = need_arclen ? sw_poly_arc_to_param(cum, segl, nseg, st.s0, total_len) : st.s0;
            float t1e = need_arclen ? sw_poly_arc_to_param(cum, segl, nseg, st.s1, total_len) : st.s1;
            e0x = sw_bezier_at_x(p0x, p1x, p2x, t0e); e0y = sw_bezier_at_y(p0y, p1y, p2y, t0e);
            e1x = sw_bezier_at_x(p0x, p1x, p2x, t1e); e1y = sw_bezier_at_y(p0y, p1y, p2y, t1e);
        }
        float invN = 1.0f / (float)nseg;
        for (int iy = y0; iy <= y1; iy++) {
            float pty = ((float)iy + 0.5f) * g->inv_ky;
            for (int ix = x0; ix <= x1; ix++) {
                float ptx = ((float)ix + 0.5f) * g->inv_kx;
                float best_d2 = 1e30f;
                int best_k = 0;
                float best_u = 0.0f;
                for (int k = 0; k < nseg; k++) {
                    float ax = ptsx[k], ay = ptsy[k];
                    float abx = ptsx[k + 1] - ax, aby = ptsy[k + 1] - ay;
                    float u = ((ptx - ax) * abx + (pty - ay) * aby) * seg_inv2[k];
                    if (u < 0.0f) u = 0.0f;
                    else if (u > 1.0f) u = 1.0f;
                    float qx = ax + abx * u - ptx, qy = ay + aby * u - pty;
                    float dist2 = qx * qx + qy * qy;
                    if (dist2 < best_d2) { best_d2 = dist2; best_k = k; best_u = u; }
                }
                float d = sqrtf(best_d2);
                float t_raw = ((float)best_k + best_u) * invN;
                float t = t_raw;
                if (need_arclen) {
                    float arc_t = (cum[best_k] + best_u * segl[best_k]) / total_len;
                    t = hl_saturate(arc_t);
                }
                if (st.round_cap) {
                    float d0x = ptx - e0x, d0y = pty - e0y;
                    float d1x = ptx - e1x, d1y = pty - e1y;
                    float d0 = sqrtf(d0x * d0x + d0y * d0y);
                    float d1 = sqrtf(d1x * d1x + d1y * d1y);
                    float cap_d = fminf(d0, d1);
                    if (t < st.s0 || t > st.s1) {
                        if (cap_d > st.hw + st.aa) continue;
                        d = cap_d;
                        t = (d0 <= d1) ? st.s0 : st.s1;
                    } else {
                        d = fminf(d, cap_d);
                    }
                } else {
                    if (t < st.s0 || t > st.s1) continue;
                    if (st.s0 <= 0.0f && t_raw <= 0.0f) {
                        if ((ptx - p0x) * tg0x + (pty - p0y) * tg0y < 0.0f) continue;
                    }
                    if (st.s1 >= 1.0f && t_raw >= 1.0f) {
                        if ((ptx - p2x) * tg1x + (pty - p2y) * tg1y > 0.0f) continue;
                    }
                }
                sw_stroke_finish(g, &st, ix, iy, ptx, pty, d, t);
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Images
// -----------------------------------------------------------------------------
static void sw_draw_images(UiGpu *g, uint32_t first, uint32_t count, uint32_t cn) {
    uint32_t end = first + count;
    const float inv_kx = g->inv_kx, inv_ky = g->inv_ky;
    const float ccaa = 0.5f / fmaxf(g->scale, 1.0f);
    const bool have_cols = (g->img_off0 && g->img_off1 && g->img_tx && g->img_col_cap >= g->px_w);
    for (uint32_t ii = first; ii < end; ii++) {
        const ImageInst *m = &g->imgs[ii];
        uint32_t raw = m->image;
        SwTex *tex = NULL;
        if ((raw & UI_IMAGE_EXTERNAL) != 0u) {
            uint32_t es = raw & ~UI_IMAGE_EXTERNAL;
            if (es >= 1u && es <= UI_MAX_EXTERNAL && g->externals[es - 1u].lin) tex = &g->externals[es - 1u];
        } else if (raw >= 1u && raw <= SW_MAX_IMAGES && g->images[raw - 1u].lin) {
            tex = &g->images[raw - 1u];
        }
        if (!tex) continue;
        float rx = m->rect[0], ry = m->rect[1], rw = m->rect[2], rh = m->rect[3];
        if (!(rw > 0.0f) || !(rh > 0.0f)) continue;
        if (m->uv[0] == 0.0f && m->uv[1] == 0.0f && m->uv[2] == 1.0f && m->uv[3] == 1.0f &&
            fabsf(rw / inv_kx - (float)tex->w) < 0.2f && fabsf(rh / inv_ky - (float)tex->h) < 0.2f) {
            rx = floorf(rx / inv_kx + 0.5f) * inv_kx;
            ry = floorf(ry / inv_ky + 0.5f) * inv_ky;
            rw = (float)tex->w * inv_kx;
            rh = (float)tex->h * inv_ky;
        }
        float mclip[4] = { m->clip[0], m->clip[1], m->clip[2], m->clip[3] };
        bool mclip_zero = mclip[0] == 0.0f && mclip[1] == 0.0f && mclip[2] == 0.0f && mclip[3] == 0.0f;
        SwClipPlan plan;
        if (!sw_plan_inst_clip(g, m->flags, mclip, mclip_zero, cn, &plan)) continue;
        if (plan.x0 > plan.x1 || plan.y0 > plan.y1) continue;
        int x0, x1, y0, y1;
        if (!sw_range_x(g, rx, rx + rw, &x0, &x1)) continue;
        if (!sw_range_y(g, ry, ry + rh, &y0, &y1)) continue;
        if (x0 < plan.x0) x0 = plan.x0;
        if (x1 > plan.x1) x1 = plan.x1;
        if (y0 < plan.y0) y0 = plan.y0;
        if (y1 > plan.y1) y1 = plan.y1;
        if (x0 > x1 || y0 > y1) continue;
        float tint[4];
        sw_f16x4_load(&m->tint, tint);
        float ti0 = tint[0], ti1 = tint[1], ti2 = tint[2], ti3 = tint[3];
        bool white_tint = ti0 == 1.0f && ti1 == 1.0f && ti2 == 1.0f && ti3 == 1.0f;
        float u0 = m->uv[0], v0 = m->uv[1], u1 = m->uv[2], v1 = m->uv[3];
        float du = (u1 - u0) / rw, dv = (v1 - v0) / rh;
        const uint32_t tw = tex->w, th = tex->h;
        const float fw = (float)tw, fh = (float)th;
        const float *tl = tex->lin;
        const int twi = (int)tw, thi = (int)th;
        const bool rounded = plan.rounded;
        const int wcols = x1 - x0 + 1;
        int32_t *off0 = g->img_off0, *off1 = g->img_off1;
        float *ptx_arr = g->img_tx;
        if (have_cols) {
            // Precompute horizontal sampling for every column once (identical for all rows).
            for (int k = 0; k < wcols; k++) {
                float ptx = ((float)(x0 + k) + 0.5f) * inv_kx;
                float u = u0 + (ptx - rx) * du;
                float fx = u * fw - 0.5f;
                int x0i = sw_floor_i(fx);
                float tx = fx - (float)x0i;
                int x1i = x0i + 1;
                int cx0 = x0i < 0 ? 0 : (x0i >= twi ? twi - 1 : x0i);
                int cx1 = x1i < 0 ? 0 : (x1i >= twi ? twi - 1 : x1i);
                off0[k] = cx0 * 4;
                off1[k] = cx1 * 4;
                ptx_arr[k] = tx;
            }
        }
        for (int iy = y0; iy <= y1; iy++) {
            float pty = ((float)iy + 0.5f) * inv_ky;
            float v = v0 + (pty - ry) * dv;
            float fy = v * fh - 0.5f;
            int y0i = sw_floor_i(fy);
            float ty = fy - (float)y0i;
            int y1i = y0i + 1;
            int cy0 = y0i < 0 ? 0 : (y0i >= thi ? thi - 1 : y0i);
            int cy1 = y1i < 0 ? 0 : (y1i >= thi ? thi - 1 : y1i);
            const float *row0 = tl + (size_t)cy0 * tw * 4u;
            const float *row1 = tl + (size_t)cy1 * tw * 4u;
            uint32_t *drow = g->bits + (size_t)iy * (size_t)g->px_w + x0;
            if (!rounded && white_tint && have_cols) {
#if defined(SW_HAVE_SSE2)
                __m128 tyv = _mm_set1_ps(ty);
                for (int k = 0; k < wcols; k++) {
                    int32_t o0 = off0[k], o1 = off1[k];
                    __m128 txv = _mm_set1_ps(ptx_arr[k]);
                    __m128 c00 = _mm_loadu_ps(row0 + o0);
                    __m128 c10 = _mm_loadu_ps(row0 + o1);
                    __m128 c01 = _mm_loadu_ps(row1 + o0);
                    __m128 c11 = _mm_loadu_ps(row1 + o1);
                    __m128 top = _mm_add_ps(c00, _mm_mul_ps(_mm_sub_ps(c10, c00), txv));
                    __m128 bot = _mm_add_ps(c01, _mm_mul_ps(_mm_sub_ps(c11, c01), txv));
                    __m128 c = _mm_add_ps(top, _mm_mul_ps(_mm_sub_ps(bot, top), tyv));
                    float cf[4];
                    _mm_storeu_ps(cf, c);
                    float ca = cf[3];
                    if (ca >= 1.0f) {
                        drow[k] = sw_pack_srgb(cf[0], cf[1], cf[2]);
                    } else if (ca > 0.0005f) {
                        sw_blend_px_var(&drow[k], cf[0] * ca, cf[1] * ca, cf[2] * ca, ca);
                    }
                }
                continue;
#endif
            }
            for (int k = 0; k < wcols; k++) {
                int ix = x0 + k;
                float ccov = 1.0f;
                if (rounded) {
                    float ptx = ((float)ix + 0.5f) * inv_kx;
                    ccov = sw_clip_coverage(&plan.cr, ptx, pty, ccaa);
                    if (ccov <= 0.0005f) continue;
                }
                int32_t o0, o1;
                float tx;
                if (have_cols) {
                    o0 = off0[k]; o1 = off1[k]; tx = ptx_arr[k];
                } else {
                    float ptx = ((float)ix + 0.5f) * inv_kx;
                    float u = u0 + (ptx - rx) * du;
                    float fx = u * fw - 0.5f;
                    int x0i = sw_floor_i(fx);
                    tx = fx - (float)x0i;
                    int x1i = x0i + 1;
                    int cx0 = x0i < 0 ? 0 : (x0i >= twi ? twi - 1 : x0i);
                    int cx1 = x1i < 0 ? 0 : (x1i >= twi ? twi - 1 : x1i);
                    o0 = cx0 * 4; o1 = cx1 * 4;
                }
                const float *p00 = row0 + o0;
                const float *p10 = row0 + o1;
                const float *p01 = row1 + o0;
                const float *p11 = row1 + o1;
                float c[4];
#if defined(SW_HAVE_SSE2)
                __m128 c00 = _mm_loadu_ps(p00);
                __m128 c10 = _mm_loadu_ps(p10);
                __m128 c01 = _mm_loadu_ps(p01);
                __m128 c11 = _mm_loadu_ps(p11);
                __m128 txv = _mm_set1_ps(tx), tyv = _mm_set1_ps(ty);
                __m128 top = _mm_add_ps(c00, _mm_mul_ps(_mm_sub_ps(c10, c00), txv));
                __m128 bot = _mm_add_ps(c01, _mm_mul_ps(_mm_sub_ps(c11, c01), txv));
                __m128 cv = _mm_add_ps(top, _mm_mul_ps(_mm_sub_ps(bot, top), tyv));
                _mm_storeu_ps(c, cv);
#else
                for (int kk = 0; kk < 4; kk++) {
                    float a0 = p00[kk] + (p10[kk] - p00[kk]) * tx;
                    float a1 = p01[kk] + (p11[kk] - p01[kk]) * tx;
                    c[kk] = a0 + (a1 - a0) * ty;
                }
#endif
                float ca = c[3];
                float orr = c[0] * ca * ti0;
                float og = c[1] * ca * ti1;
                float ob = c[2] * ca * ti2;
                float oa = ca * ti3;
                if (rounded) { orr *= ccov; og *= ccov; ob *= ccov; oa *= ccov; }
                if (oa <= 0.0005f) continue;
                sw_blend_px_var(&drow[k], orr, og, ob, oa);
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Glyphs
// -----------------------------------------------------------------------------
static SwGlyphLut *sw_glyph_lut_get(UiGpu *g, const uint16_t h[4], uint32_t pol, const float lin[4]) {
    SwGlyphLut *last = &g->luts[g->lut_last % SW_GLYPH_LUTS];
    if (last->valid && last->pol == pol && memcmp(last->h, h, 8u) == 0) return last;
    for (uint32_t i = 0; i < SW_GLYPH_LUTS; i++) {
        SwGlyphLut *e = &g->luts[i];
        if (e->valid && e->pol == pol && memcmp(e->h, h, 8u) == 0) {
            g->lut_last = i;
            return e;
        }
    }
    if (g->lut_readonly) return NULL;
    uint32_t slot = g->lut_next;
    g->lut_next = (g->lut_next + 1u) % SW_GLYPH_LUTS;
    g->lut_last = slot;
    SwGlyphLut *e = &g->luts[slot];
    memcpy(e->h, h, 8u);
    e->pol = pol;
    e->valid = true;
    float alpha = fmaxf(lin[3], 1e-6f);
    float lum = hl_saturate((lin[0] / alpha) * 0.2126f + (lin[1] / alpha) * 0.7152f + (lin[2] / alpha) * 0.0722f);
    for (int b = 0; b < 256; b++) {
        float boost = sw_txb_text_coverage((float)b / 255.0f, lum, pol);
        e->keep[b] = boost > 0.002f ? 1u : 0u;
        e->pr[b] = lin[0] * boost;
        e->pg[b] = lin[1] * boost;
        e->pb[b] = lin[2] * boost;
        e->pa[b] = lin[3] * boost;
        e->inv[b] = 1.0f - e->pa[b];
    }
    return e;
}

static void sw_draw_glyphs(UiGpu *g, uint32_t first, uint32_t count, const uint8_t *atlas, uint32_t cn) {
    if (!atlas || count == 0u) return;
    const int ct_y_min = (int)(103.333f * g->scale + 0.5f);
    const float aa_clip = 0.5f / fmaxf(g->scale, 1.0f);
    uint32_t end = first + count;
    for (uint32_t gi = first; gi < end; gi++) {
        const GlyphInst *gl = &g->glyphs[gi];
        float pos0 = gl->pos[0], pos1 = gl->pos[1];
        if (!isfinite(pos0) || !isfinite(pos1)) continue;
        float szv[2], uvp[2];
        sw_f16x2_load(&gl->size, szv);
        sw_f16x2_load(&gl->uv_pos, uvp);
        uint16_t hcol[4];
        memcpy(hcol, &gl->color, 8u);
        float lin[4] = { sw_f16_to_f32(hcol[0]), sw_f16_to_f32(hcol[1]), sw_f16_to_f32(hcol[2]), sw_f16_to_f32(hcol[3]) };
        float szx = szv[0], szy = szv[1];
        if (!(szx > 0.0f) || !(szy > 0.0f)) continue;
        float fa = fmaxf(lin[3], 0.0f);
        int sr = 0, sg = 0, sb = 0;
        if (fa > 0.0f) {
            sr = (int)sw_lin_to_srgb_byte(lin[0] / fa);
            sg = (int)sw_lin_to_srgb_byte(lin[1] / fa);
            sb = (int)sw_lin_to_srgb_byte(lin[2] / fa);
        }
        float px0f = (float)sw_floor_i(pos0), py0f = (float)sw_floor_i(pos1);
        float frac_x = pos0 - px0f, frac_y = pos1 - py0f;
        int grow_x = frac_x > 0.0f ? 1 : 0;
        int grow_y = frac_y > 0.0f ? 1 : 0;
        int ix0 = (int)px0f, iy0 = (int)py0f;
        int iw = (int)szx, ih = (int)szy;
        int ix1 = ix0 + iw + grow_x, iy1 = iy0 + ih + grow_y;
        if (ix1 <= ix0 || iy1 <= iy0) continue;
        int ex = (int)(uvp[0] * (float)UI_ATLAS_DIM + 0.5f);
        int ey = (int)(uvp[1] * (float)UI_ATLAS_DIM + 0.5f);
        uint32_t clip_ix = gl->clip_ix;
        uint32_t slot = clip_ix & 0xFFFFu;
        uint32_t pol = clip_ix >> 30u;
        uint32_t feather = (clip_ix >> 16u) & 0x3FFFu;
        bool has_clip_slot = slot < cn;
        if (!has_clip_slot) feather = 0u;
        int mode = 0; // 0 = no restriction (zero rect or no clip), 1 = hard AABB, 2 = rounded
        ClipRect cr;
        memset(&cr, 0, sizeof(cr));
        int cx0 = 0, cy0 = 0, cx1 = (int)g->px_w - 1, cy1 = (int)g->px_h - 1;
        if (slot < cn) {
            cr = g->clips[slot];
            if (!sw_rect_zero(&cr)) {
                float z = cr.rect[2], w = cr.rect[3];
                if (!(z > 0.0f && w > 0.0f && z < 1e9f && w < 1e9f)) continue;
                float tl = (cr.radii[0] > 0.01f && cr.radii[0] < 1e9f) ? cr.radii[0] : 0.0f;
                float tr = (cr.radii[1] > 0.01f && cr.radii[1] < 1e9f) ? cr.radii[1] : 0.0f;
                float br = (cr.radii[2] > 0.01f && cr.radii[2] < 1e9f) ? cr.radii[2] : 0.0f;
                float bl = (cr.radii[3] > 0.01f && cr.radii[3] < 1e9f) ? cr.radii[3] : 0.0f;
                float maxr = fmaxf(fmaxf(tl, tr), fmaxf(br, bl));
                int rl, rh;
                if (maxr > 0.01f) {
                    if (!sw_range_x(g, cr.rect[0], cr.rect[0] + z, &rl, &rh)) continue;
                    cx0 = rl; cx1 = rh;
                    if (!sw_range_y(g, cr.rect[1], cr.rect[1] + w, &rl, &rh)) continue;
                    cy0 = rl; cy1 = rh;
                    mode = 2;
                } else {
                    if (!sw_snap_range_x(g, cr.rect[0], cr.rect[0] + z, &rl, &rh)) continue;
                    cx0 = rl; cx1 = rh;
                    if (!sw_snap_range_y(g, cr.rect[1], cr.rect[1] + w, &rl, &rh)) continue;
                    cy0 = rl; cy1 = rh;
                    mode = 1;
                }
            }
        }
        int bx0 = ix0, bx1 = ix1 - 1, by0 = iy0, by1 = iy1 - 1;
        if (bx0 < 0) bx0 = 0;
        if (by0 < 0) by0 = 0;
        if (bx1 > (int)g->px_w - 1) bx1 = (int)g->px_w - 1;
        if (by1 > (int)g->px_h - 1) by1 = (int)g->px_h - 1;
        if (by0 < (int)g->band_y0) by0 = (int)g->band_y0;
        if (by1 > (int)g->band_y1) by1 = (int)g->band_y1;
        if (mode != 0) {
            if (bx0 < cx0) bx0 = cx0;
            if (bx1 > cx1) bx1 = cx1;
            if (by0 < cy0) by0 = cy0;
            if (by1 > cy1) by1 = cy1;
        }
        if (bx0 > bx1 || by0 > by1) continue;
        SwGlyphLut *lut = sw_glyph_lut_get(g, hcol, pol, lin);
        float lum_fast = hl_saturate((lin[0] * 0.2126f + lin[1] * 0.7152f + lin[2] * 0.0722f) / fmaxf(fa, 1e-6f));
        if (lut && mode != 2 && feather == 0u && frac_x == 0.0f && frac_y == 0.0f && ex >= 0 && ey >= 0 && ex + iw <= (int)UI_ATLAS_DIM && ey + ih <= (int)UI_ATLAS_DIM) {
            for (int iy = by0; iy <= by1; iy++) {
                int jy = iy - iy0;
                const uint8_t *rowp = atlas + (size_t)(ey + jy) * UI_ATLAS_DIM + (size_t)ex;
                uint32_t *drow = g->bits + (size_t)iy * (size_t)g->px_w;
                for (int ix = bx0; ix <= bx1; ix++) {
                    int jx = ix - ix0;
                    uint8_t cov = rowp[jx];
                    if (cov == 0u) continue;
                    uint32_t dcur = drow[ix];
                    if ((dcur >> 24) < 255u) {
                        float ma = g_mica_cov[cov] * fa;
                        if (ma > 0.002f) {
                            float inva_src = 1.0f / fmaxf(fa, 1e-6f);
                            sw_blend_px_mica(&drow[ix], dcur, lin[0] * inva_src * ma, lin[1] * inva_src * ma, lin[2] * inva_src * ma, ma);
                        }
                    } else if (iy < ct_y_min && lum_fast > 0.25f) {
                        float ca = g_cmd_cov[cov] * fa;
                        if (ca > 0.002f) {
                            float inva_src = 1.0f / fmaxf(fa, 1e-6f);
                            sw_blend_px_pre(&drow[ix], lin[0] * inva_src * ca, lin[1] * inva_src * ca, lin[2] * inva_src * ca, ca, 1.0f - ca);
                        }
                    } else if (lut->keep[cov]) {
                        sw_blend_px_pre(&drow[ix], lut->pr[cov], lut->pg[cov], lut->pb[cov], lut->pa[cov], lut->inv[cov]);
                    }
                }
            }
            continue;
        }
        for (int iy = by0; iy <= by1; iy++) {
            float pty = ((float)iy + 0.5f) * g->inv_ky;
            int jy = iy - iy0;
            float celly = (float)jy + 0.5f;
            for (int ix = bx0; ix <= bx1; ix++) {
                float ptx = ((float)ix + 0.5f) * g->inv_kx;
                float coverage_scale = 1.0f;
                if (mode == 2) {
                    float cc = sw_clip_coverage(&cr, ptx, pty, aa_clip);
                    if (cc <= 0.0005f) continue;
                    coverage_scale = cc;
                }
                if (feather != 0u) {
                    float boxy = cr.rect[1], boxh = cr.rect[3];
                    float edge = fminf(pty - boxy, boxy + boxh - pty);
                    coverage_scale *= hl_saturate(edge * (64.0f / (float)feather));
                }
                int jx = ix - ix0;
                float cov;
                if (frac_x == 0.0f && frac_y == 0.0f) {
                    int ax = ex + jx, ay = ey + jy;
                    sw_atlas_clamp(&ax, &ay);
                    cov = (float)atlas[(size_t)ay * UI_ATLAS_DIM + (size_t)ax] / 255.0f;
                } else {
                    float cellx = (float)jx + 0.5f;
                    bool here_x = cellx <= szx, here_y = celly <= szy;
                    bool back_x = cellx >= 1.0f, back_y = celly >= 1.0f;
                    float c00 = 0.0f, c10 = 0.0f, c01 = 0.0f, c11 = 0.0f;
                    if (here_x && here_y) { int ax = ex + jx, ay = ey + jy; sw_atlas_clamp(&ax, &ay); c00 = (float)atlas[(size_t)ay * UI_ATLAS_DIM + (size_t)ax] / 255.0f; }
                    if (back_x && here_y) { int ax = ex + jx - 1, ay = ey + jy; sw_atlas_clamp(&ax, &ay); c10 = (float)atlas[(size_t)ay * UI_ATLAS_DIM + (size_t)ax] / 255.0f; }
                    if (here_x && back_y) { int ax = ex + jx, ay = ey + jy - 1; sw_atlas_clamp(&ax, &ay); c01 = (float)atlas[(size_t)ay * UI_ATLAS_DIM + (size_t)ax] / 255.0f; }
                    if (back_x && back_y) { int ax = ex + jx - 1, ay = ey + jy - 1; sw_atlas_clamp(&ax, &ay); c11 = (float)atlas[(size_t)ay * UI_ATLAS_DIM + (size_t)ax] / 255.0f; }
                    cov = hl_lerp(hl_lerp(c00, c10, frac_x), hl_lerp(c01, c11, frac_x), frac_y);
                }
                if (cov <= 0.002f) continue;
                float alpha = fmaxf(lin[3], 1e-6f);
                float lum = hl_saturate((lin[0] / alpha) * 0.2126f + (lin[1] / alpha) * 0.7152f + (lin[2] / alpha) * 0.0722f);
                uint32_t *dp = &g->bits[(size_t)iy * (size_t)g->px_w + ix];
                uint32_t dv = *dp;
                if ((dv >> 24) < 255u) {
                    int ci = (int)(cov * 255.0f + 0.5f);
                    if (ci < 0) ci = 0; else if (ci > 255) ci = 255;
                    float ma = g_mica_cov[ci] * coverage_scale * alpha;
                    if (ma > 0.002f) sw_blend_px_mica(dp, dv, (lin[0] / alpha) * ma, (lin[1] / alpha) * ma, (lin[2] / alpha) * ma, ma);
                } else {
                    float boosted = (iy < ct_y_min && lum > 0.25f)
                        ? (g_cmd_cov[(int)(fminf(fmaxf(cov * 255.0f + 0.5f, 0.0f), 255.0f))] * coverage_scale)
                        : (sw_txb_text_coverage(cov, lum, pol) * coverage_scale);
                    if (boosted > 0.002f) sw_blend_px_var(dp, lin[0] * boosted, lin[1] * boosted, lin[2] * boosted, lin[3] * boosted);
                }
            }
        }
    }
}

// -----------------------------------------------------------------------------
// PNG writer (minimal stored-deflate, zero external deps)
// -----------------------------------------------------------------------------
static uint32_t sw_crc32_of(uint32_t crc, const uint8_t *p, size_t n) {
    crc = ~crc;
    for (size_t i = 0u; i < n; i++) {
        crc ^= p[i];
        for (int k = 0; k < 8; k++) crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1u)));
    }
    return ~crc;
}

static void sw_put_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16); p[2] = (uint8_t)(v >> 8); p[3] = (uint8_t)v;
}

static bool sw_write_chunk(FILE *fp, const char *type, const uint8_t *data, uint32_t len) {
    uint8_t head[8];
    sw_put_be32(head, len);
    memcpy(head + 4, type, 4u);
    uint32_t crc = sw_crc32_of(sw_crc32_of(0u, head + 4, 4u), data, len);
    uint8_t tail[4];
    sw_put_be32(tail, crc);
    return fwrite(head, 1u, 8u, fp) == 8u && (len == 0u || fwrite(data, 1u, len, fp) == len) && fwrite(tail, 1u, 4u, fp) == 4u;
}

static bool sw_write_png_rgba(const char *path, const uint8_t *rgba, uint32_t w, uint32_t h) {
    if (!path || !rgba || w == 0u || h == 0u) return false;
    size_t row = (size_t)w * 4u + 1u, raw_len = row * h;
    size_t blocks = (raw_len + 65534u) / 65535u;
    size_t z_len = 2u + raw_len + blocks * 5u + 4u;
    if (z_len > 0x7FFFFFFFu) return false;
    uint8_t *z = malloc(z_len);
    if (!z) return false;
    size_t o = 0u;
    z[o++] = 0x78u; z[o++] = 0x01u;
    uint32_t a = 1u, b = 0u;
    size_t left = raw_len, pos = 0u;
    while (left > 0u) {
        uint16_t n = (uint16_t)(left > 65535u ? 65535u : left);
        z[o++] = left <= 65535u ? 1u : 0u;
        uint16_t nn = (uint16_t)~n;
        z[o++] = (uint8_t)n; z[o++] = (uint8_t)(n >> 8);
        z[o++] = (uint8_t)nn; z[o++] = (uint8_t)(nn >> 8);
        for (uint16_t i = 0u; i < n; i++, pos++) {
            size_t y = pos / row, x = pos % row;
            uint8_t v = x == 0u ? 0u : rgba[y * (size_t)w * 4u + (x - 1u)];
            z[o++] = v;
            a = (a + v) % 65521u;
            b = (b + a) % 65521u;
        }
        left -= n;
    }
    sw_put_be32(z + o, (b << 16) | a);
    o += 4u;
    int wlen = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, NULL, 0);
    if (wlen <= 0) {
        free(z);
        return false;
    }
    wchar_t *wpath = malloc((size_t)wlen * sizeof(wchar_t));
    if (!wpath) {
        free(z);
        return false;
    }
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, wpath, wlen) <= 0) {
        free(wpath);
        free(z);
        return false;
    }
    FILE *fp = NULL;
    (void)_wfopen_s(&fp, wpath, L"wb");
    free(wpath);
    bool ok = fp != NULL;
    if (ok) {
        static const uint8_t sig[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1A, '\n' };
        uint8_t ihdr[13];
        sw_put_be32(ihdr, w);
        sw_put_be32(ihdr + 4, h);
        ihdr[8] = 8u; ihdr[9] = 6u; ihdr[10] = 0u; ihdr[11] = 0u; ihdr[12] = 0u;
        static const uint8_t srgb_intent[1] = { 0u };
        ok = fwrite(sig, 1u, 8u, fp) == 8u && sw_write_chunk(fp, "IHDR", ihdr, 13u) &&
             sw_write_chunk(fp, "sRGB", srgb_intent, 1u) &&
             sw_write_chunk(fp, "IDAT", z, (uint32_t)o) && sw_write_chunk(fp, "IEND", NULL, 0u);
        ok = fclose(fp) == 0 && ok;
    }
    free(z);
    return ok;
}

static void *sw_alloc16(size_t bytes) {
    void *p = _aligned_malloc(bytes, 16u);
    if (p) memset(p, 0, bytes);
    return p;
}

// -----------------------------------------------------------------------------
// Surface lifecycle
// -----------------------------------------------------------------------------
static void sw_destroy_surface(UiGpu *g) {
    if (g->mem_dc) {
        if (g->dib_old) SelectObject(g->mem_dc, g->dib_old);
        DeleteDC(g->mem_dc);
        g->mem_dc = NULL;
        g->dib_old = NULL;
    }
    if (g->dib) {
        DeleteObject(g->dib);
        g->dib = NULL;
    }
    if (g->owns_bits && g->bits) free(g->bits);
    g->bits = NULL;
    g->owns_bits = false;
}

static void sw_restore_surface_bits(UiGpu *g, uint32_t *old_copy, uint32_t old_w, uint32_t old_h) {
    if (!g->bits) {
        free(old_copy);
        return;
    }
    size_t total = (size_t)g->px_w * (size_t)g->px_h;
    memset(g->bits, 0, total * 4u);
    if (old_copy && old_w > 0u && old_h > 0u) {
        uint32_t cw = old_w < g->px_w ? old_w : g->px_w;
        uint32_t ch = old_h < g->px_h ? old_h : g->px_h;
        for (uint32_t y = 0u; y < ch; y++) {
            memcpy(g->bits + (size_t)y * g->px_w, old_copy + (size_t)y * old_w, (size_t)cw * 4u);
        }
    }
    free(old_copy);
}

static bool sw_configure_surface(UiGpu *g) {
    uint32_t pw = (uint32_t)lroundf((float)g->width_pt * g->scale);
    uint32_t ph = (uint32_t)lroundf((float)g->height_pt * g->scale);
    if (pw == 0u) pw = 1u;
    if (ph == 0u) ph = 1u;
    if (pw > SW_MAX_IMAGE_DIM) pw = SW_MAX_IMAGE_DIM;
    if (ph > SW_MAX_IMAGE_DIM) ph = SW_MAX_IMAGE_DIM;
    if (g->bits && g->px_w == pw && g->px_h == ph) return true;
    uint32_t old_w = g->bits ? g->px_w : 0u;
    uint32_t old_h = g->bits ? g->px_h : 0u;
    uint32_t *old_copy = NULL;
    if (old_w > 0u && old_h > 0u && old_w <= SW_MAX_IMAGE_DIM && old_h <= SW_MAX_IMAGE_DIM) {
        size_t old_bytes = (size_t)old_w * (size_t)old_h * 4u;
        if (old_bytes / 4u / (size_t)old_w == (size_t)old_h) {
            old_copy = (uint32_t *)malloc(old_bytes);
            if (old_copy) memcpy(old_copy, g->bits, old_bytes);
        }
    }
    sw_destroy_surface(g);
    g->px_w = pw;
    g->px_h = ph;
    g->band_y0 = 0u;
    g->band_y1 = ph - 1u;
    g->kx = (double)pw / (double)g->width_pt;
    g->ky = (double)ph / (double)g->height_pt;
    g->inv_kx = (float)((double)g->width_pt / (double)pw);
    g->inv_ky = (float)((double)g->height_pt / (double)ph);
    if (g->img_col_cap < pw) {
        int32_t *n0 = (int32_t *)realloc(g->img_off0, (size_t)pw * sizeof(int32_t));
        int32_t *n1 = (int32_t *)realloc(g->img_off1, (size_t)pw * sizeof(int32_t));
        float *nt = (float *)realloc(g->img_tx, (size_t)pw * sizeof(float));
        if (n0 && n1 && nt) {
            g->img_off0 = n0; g->img_off1 = n1; g->img_tx = nt; g->img_col_cap = pw;
        } else {
            if (n0) g->img_off0 = n0;
            if (n1) g->img_off1 = n1;
            if (nt) g->img_tx = nt;
        }
    }
    bool want_dib = (!g->headless) && g->surf.hwnd != NULL;
    if (want_dib) {
        BITMAPINFO bi;
        memset(&bi, 0, sizeof(bi));
        bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
        bi.bmiHeader.biWidth = (LONG)pw;
        bi.bmiHeader.biHeight = -(LONG)ph;
        bi.bmiHeader.biPlanes = 1;
        bi.bmiHeader.biBitCount = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        void *bits = NULL;
        HBITMAP dib = CreateDIBSection(NULL, &bi, DIB_RGB_COLORS, &bits, NULL, 0);
        if (dib && bits) {
            HDC dc = CreateCompatibleDC(NULL);
            if (dc) {
                g->dib = dib;
                g->bits = (uint32_t *)bits;
                g->owns_bits = false;
                g->dib_old = SelectObject(dc, dib);
                g->mem_dc = dc;
                sw_restore_surface_bits(g, old_copy, old_w, old_h);
                return true;
            }
            DeleteObject(dib);
        }
    }
    size_t total = (size_t)pw * (size_t)ph;
    if (total > SIZE_MAX / 4u) {
        free(old_copy);
        return false;
    }
    g->bits = (uint32_t *)malloc(total * 4u);
    if (!g->bits) {
        free(old_copy);
        return false;
    }
    g->owns_bits = true;
    sw_restore_surface_bits(g, old_copy, old_w, old_h);
    return true;
}

static void sw_free_textures(UiGpu *g) {
    for (uint32_t i = 0; i < SW_MAX_IMAGES; i++) {
        free(g->images[i].lin);
        g->images[i].lin = NULL;
        g->images[i].w = g->images[i].h = 0u;
    }
    for (uint32_t i = 0; i < UI_MAX_EXTERNAL; i++) {
        free(g->externals[i].lin);
        g->externals[i].lin = NULL;
        g->externals[i].w = g->externals[i].h = 0u;
    }
}

// -----------------------------------------------------------------------------
// Public UiGpu API
// -----------------------------------------------------------------------------
UiGpu *ui_gpu_create(const UiWinSurface *surf, uint32_t width_pt, uint32_t height_pt, float scale) {
    sw_init_tables();
    UiGpu *g = calloc(1, sizeof(UiGpu));
    if (!g) return NULL;
    if (surf) g->surf = *surf;
    g->headless = (!surf || surf->kind == UI_WIN_SURFACE_HEADLESS);
    g->width_pt = width_pt > 0u ? width_pt : 1u;
    g->height_pt = height_pt > 0u ? height_pt : 1u;
    g->scale = (isfinite(scale) && scale >= 0.5f) ? scale : 1.0f;
    // 16-byte aligned scratch (all inst structs carry 16-byte SIMD alignment on x86/x64).
    g->quads = (QuadInst *)sw_alloc16((size_t)SW_MAX_QUADS * sizeof(QuadInst));
    g->tris = (TriInst *)sw_alloc16((size_t)SW_MAX_TRIS * sizeof(TriInst));
    g->glyphs = (GlyphInst *)sw_alloc16((size_t)SW_MAX_GLYPHS * sizeof(GlyphInst));
    g->clips = (ClipRect *)sw_alloc16((size_t)SW_MAX_CLIPS * sizeof(ClipRect));
    g->strokes = (StrokeInst *)sw_alloc16((size_t)SW_MAX_STROKES * sizeof(StrokeInst));
    g->imgs = (ImageInst *)sw_alloc16((size_t)SW_MAX_IMAGE_INSTS * sizeof(ImageInst));
    g->luts = (SwGlyphLut *)calloc(SW_GLYPH_LUTS, sizeof(SwGlyphLut));
    g->text = ui_text_create(g->scale);
    if (!g->quads || !g->tris || !g->glyphs || !g->clips || !g->strokes || !g->imgs || !g->luts || !g->text) {
        ui_gpu_destroy(g);
        return NULL;
    }
    if (!sw_configure_surface(g)) {
        ui_gpu_destroy(g);
        return NULL;
    }
    return g;
}

static void sw_pool_destroy(UiGpu *g);

void ui_gpu_destroy(UiGpu *g) {
    if (!g) return;
    sw_pool_destroy(g);
    sw_destroy_surface(g);
    sw_free_textures(g);
    if (g->text) {
        ui_text_destroy(g->text);
        g->text = NULL;
    }
    free(g->img_off0);
    free(g->img_off1);
    free(g->img_tx);
    free(g->band_scratch);
    free(g->luts);
    _aligned_free(g->strokes);
    _aligned_free(g->imgs);
    _aligned_free(g->clips);
    _aligned_free(g->glyphs);
    _aligned_free(g->tris);
    _aligned_free(g->quads);
    free(g);
}

bool ui_gpu_resize(UiGpu *g, uint32_t width_pt, uint32_t height_pt, float scale) {
    if (!g) return false;
    g->width_pt = width_pt > 0u ? width_pt : 1u;
    g->height_pt = height_pt > 0u ? height_pt : 1u;
    if (isfinite(scale) && scale >= 0.5f) {
        g->scale = scale;
        ui_text_set_scale(g->text, scale);
    }
    return sw_configure_surface(g);
}

uint64_t ui_gpu_pending_fence(UiGpu *g, uint64_t token) {
    (void)g; (void)token;
    return 0uLL;
}

// Draw order helpers ///////////////////////////////////////////////////////////
static void sw_glyph_prewarm(UiGpu *g, uint32_t total) {
    for (uint32_t gi = 0; gi < total; gi++) {
        const GlyphInst *gl = &g->glyphs[gi];
        uint16_t hcol[4];
        memcpy(hcol, &gl->color, 8u);
        float lin[4] = {
            sw_f16_to_f32(hcol[0]), sw_f16_to_f32(hcol[1]),
            sw_f16_to_f32(hcol[2]), sw_f16_to_f32(hcol[3])
        };
        uint32_t pol = gl->clip_ix >> 30u;
        (void)sw_glyph_lut_get(g, hcol, pol, lin);
    }
}

typedef struct SwGlyphBand { uint32_t band, first, count; } SwGlyphBand;

// One layer's instances: [first, end) per kind, plus its shaped glyph spans per band.
typedef struct SwLayer {
    uint32_t q0, q1, t0, t1, i0, i1, s0, s1;
    uint32_t max_band;
    uint32_t mask[UI_BAND_MASK_WORDS];
    SwGlyphBand icons[UI_MAX_DRAW_BAND + 1u], text[UI_MAX_DRAW_BAND + 1u];
    uint32_t icon_n, text_n;
} SwLayer;

typedef struct SwFrame {
    SwLayer base, ov;
    uint32_t cn;
    const uint8_t *atlas;
} SwFrame;

static void sw_draw_layer(UiGpu *g, const SwFrame *fr, const SwLayer *l) {
    uint32_t qi = l->q0, ti = l->t0, ii = l->i0, si = l->s0, ig = 0u, gi = 0u;
    for (uint32_t b = ui_band_mask_next(l->mask, 0u); b <= l->max_band; b = ui_band_mask_next(l->mask, b + 1u)) {
        uint32_t qe = ui_quad_band_end(g->quads, qi, l->q1, b);
        uint32_t te = ui_tri_band_end(g->tris, ti, l->t1, b);
        uint32_t ie = ui_image_band_end(g->imgs, ii, l->i1, b);
        uint32_t se = ui_stroke_band_end(g->strokes, si, l->s1, b);
        sw_draw_quads(g, qi, qe - qi, fr->cn);
        sw_draw_tris(g, ti, te - ti, fr->cn);
        sw_draw_images(g, ii, ie - ii, fr->cn);
        sw_draw_strokes(g, si, se - si, fr->cn);
        qi = qe; ti = te; ii = ie; si = se;
        if (ig < l->icon_n && l->icons[ig].band == b) {
            sw_draw_glyphs(g, l->icons[ig].first, l->icons[ig].count, fr->atlas, fr->cn);
            ig++;
        }
        if (gi < l->text_n && l->text[gi].band == b) {
            sw_draw_glyphs(g, l->text[gi].first, l->text[gi].count, fr->atlas, fr->cn);
            gi++;
        }
    }
}

static void sw_draw_layers(UiGpu *g, const SwFrame *fr) {
    sw_draw_layer(g, fr, &fr->base);
    sw_draw_layer(g, fr, &fr->ov);
}

// Shapes one layer's runs band by band into g->glyphs from `start`; returns glyphs written.
static uint32_t sw_shape_layer(
    UiGpu *g, const TextRun *runs, uint32_t run_count, const uint8_t *text_bytes, uint64_t text_len,
    bool overlay, const SwLayer *l, const uint32_t run_mask[UI_BAND_MASK_WORDS],
    uint32_t start, uint32_t *cn, uint32_t fb_cn, SwGlyphBand *bands, uint32_t *band_n
) {
    uint32_t cur = start;
    *band_n = 0u;
    for (uint32_t b = ui_band_mask_next(run_mask, 0u); b <= l->max_band && cur < SW_MAX_GLYPHS;
         b = ui_band_mask_next(run_mask, b + 1u)) {
        uint32_t n = ui_text_shape_band(
            g->text, runs, run_count, text_bytes, text_len, overlay, b,
            g->glyphs, cur, SW_MAX_GLYPHS, g->clips, cn, SW_MAX_CLIPS, fb_cn
        );
        if (n > 0u) {
            bands[(*band_n)++] = (SwGlyphBand){ .band = b, .first = cur, .count = n };
            cur += n;
        }
    }
    return cur - start;
}

#define SW_MAX_THREADS 3u
typedef struct SwBandJob {
    UiGpu g;
    const SwFrame *fr;
} SwBandJob;

typedef struct SwWorker {
    SwBandJob job;
    HANDLE start_ev;
    HANDLE done_ev;
    HANDLE thread;
    volatile LONG quit;
} SwWorker;

static DWORD WINAPI sw_pool_worker(LPVOID arg) {
    SwWorker *w = (SwWorker *)arg;
    for (;;) {
        DWORD r = WaitForSingleObject(w->start_ev, INFINITE);
        if (r != WAIT_OBJECT_0 || w->quit) break;
        sw_draw_layers(&w->job.g, w->job.fr);
        SetEvent(w->done_ev);
    }
    return 0u;
}

static void sw_pool_destroy(UiGpu *g) {
    if (!g || !g->sw_pool) return;
    SwWorker *ws = (SwWorker *)g->sw_pool;
    uint32_t n = g->sw_pool_n;
    for (uint32_t i = 0u; i < n; i++) {
        if (ws[i].thread) {
            ws[i].quit = 1;
            SetEvent(ws[i].start_ev);
        }
    }
    for (uint32_t i = 0u; i < n; i++) {
        if (ws[i].thread) {
            WaitForSingleObject(ws[i].thread, INFINITE);
            CloseHandle(ws[i].thread);
        }
        if (ws[i].start_ev) CloseHandle(ws[i].start_ev);
        if (ws[i].done_ev) CloseHandle(ws[i].done_ev);
    }
    free(ws);
    g->sw_pool = NULL;
    g->sw_pool_n = 0u;
}

static SwWorker *sw_pool_ensure(UiGpu *g, uint32_t want_workers) {
    if (g->sw_pool) return (SwWorker *)g->sw_pool;
    if (want_workers == 0u) return NULL;
    if (want_workers > SW_MAX_THREADS - 1u) want_workers = SW_MAX_THREADS - 1u;
    SwWorker *ws = (SwWorker *)calloc(want_workers, sizeof(SwWorker));
    if (!ws) return NULL;
    uint32_t made = 0u;
    for (uint32_t i = 0u; i < want_workers; i++) {
        ws[i].start_ev = CreateEventW(NULL, FALSE, FALSE, NULL);
        ws[i].done_ev = CreateEventW(NULL, FALSE, FALSE, NULL);
        if (!ws[i].start_ev || !ws[i].done_ev) break;
        ws[i].thread = CreateThread(NULL, 0u, sw_pool_worker, &ws[i], 0u, NULL);
        if (!ws[i].thread) break;
        made++;
    }
    if (made == 0u) {
        for (uint32_t i = 0u; i < want_workers; i++) {
            if (ws[i].start_ev) CloseHandle(ws[i].start_ev);
            if (ws[i].done_ev) CloseHandle(ws[i].done_ev);
        }
        free(ws);
        return NULL;
    }
    g->sw_pool = ws;
    g->sw_pool_n = made;
    return ws;
}

uint64_t ui_gpu_render(
    UiGpu *g,
    const QuadInst *quads, uint32_t quad_count,
    const TriInst *tris, uint32_t tri_count,
    const TextRun *runs, uint32_t run_count,
    const uint8_t *text_bytes, uint64_t text_len,
    const StrokeInst *strokes, uint32_t stroke_count,
    const ImageInst *images, uint32_t image_count,
    const ClipRect *clips, uint32_t clip_count,
    float sidebar_w_pt,
    uint64_t flags
) {
    if (!g || !g->bits) return 0uLL;
    uint64_t t0 = sw_now_us();

    ui_text_begin_frame(g->text);
    uint32_t ic_prefix = g->icon_run_prefix < run_count ? g->icon_run_prefix : run_count;
    g->icon_run_prefix = 0u;

    // 1. Partition every instance kind into base then overlay, each stably sorted by draw band.
    SwFrame fr;
    memset(&fr, 0, sizeof(fr));
    SwLayer *base = &fr.base, *ov = &fr.ov;
    uint32_t qn = 0u;
    if (isfinite(sidebar_w_pt) && sidebar_w_pt > 0.0f) {
        QuadInst bg;
        memset(&bg, 0, sizeof(bg));
        bg.rect = (blood_f32x4){ 0.0f, 0.0f, sidebar_w_pt, (float)g->height_pt };
        bg.fill = ui_f16x4(ui_win_srgb_to_lin(24u), ui_win_srgb_to_lin(24u), ui_win_srgb_to_lin(26u), 1.0f);
        g->quads[qn++] = bg;
    }
    uint32_t fb_cn = clips ? (clip_count < SW_MAX_CLIPS ? clip_count : SW_MAX_CLIPS) : 0u;
    if (fb_cn > 0u) memcpy(g->clips, clips, (size_t)fb_cn * sizeof(ClipRect));

    uint32_t bm[UI_BAND_MASK_WORDS], om[UI_BAND_MASK_WORDS];
    uint32_t bn = 0u, on = 0u, bmax = 0u, omax = 0u;
#define SW_ADD_LAYER(field0, field1, first)                                          \
    do {                                                                             \
        base->field0 = (first); base->field1 = (first) + bn;                          \
        ov->field0 = base->field1; ov->field1 = ov->field0 + on;                      \
        ui_band_mask_or(base->mask, bm); ui_band_mask_or(ov->mask, om);               \
        if (bmax > base->max_band) base->max_band = bmax;                            \
        if (omax > ov->max_band) ov->max_band = omax;                                \
    } while (0)
    ui_partition_quads_banded(quads, quad_count, fb_cn, g->quads + qn, SW_MAX_QUADS - qn,
                              &bn, &bmax, bm, &on, &omax, om);
    SW_ADD_LAYER(q0, q1, qn);
    if (qn > 0u) { base->q0 = 0u; ui_band_mask_set(base->mask, 0u); }
    ui_partition_images_banded(images, image_count, fb_cn, g->imgs, SW_MAX_IMAGE_INSTS,
                               &bn, &bmax, bm, &on, &omax, om);
    SW_ADD_LAYER(i0, i1, 0u);
    ui_partition_tris_banded(tris, tri_count, fb_cn, g->tris, SW_MAX_TRIS,
                             &bn, &bmax, bm, &on, &omax, om);
    SW_ADD_LAYER(t0, t1, 0u);
    ui_partition_strokes_banded(strokes, stroke_count, fb_cn, g->strokes, SW_MAX_STROKES,
                                &bn, &bmax, bm, &on, &omax, om);
    SW_ADD_LAYER(s0, s1, 0u);
#undef SW_ADD_LAYER

    // 2. Find the bands text runs use, then shape them with DirectWrite, appending their clips.
    uint32_t base_r[UI_BAND_MASK_WORDS] = { 0 }, ov_r[UI_BAND_MASK_WORDS] = { 0 };
    for (uint32_t i = 0u; runs && text_bytes && i < run_count; i++) {
        const TextRun *tr = &runs[i];
        if (tr->size_milli == 0u || tr->byte_len == 0u || tr->rgba[3] == 0u) continue;
        uint32_t rb = ui_run_band(tr);
        SwLayer *l = (tr->align & UI_RUN_OVERLAY) != 0u ? ov : base;
        ui_band_mask_set(l == ov ? ov_r : base_r, rb);
        if (rb > l->max_band) l->max_band = rb;
    }
    ui_band_mask_or(base->mask, base_r);
    ui_band_mask_or(ov->mask, ov_r);

    uint32_t cn = fb_cn;
    uint32_t gn = 0u;
    const TextRun *caller = runs ? runs + ic_prefix : NULL;
    gn += sw_shape_layer(g, caller, run_count - ic_prefix, text_bytes, text_len, false, base, base_r,
                         gn, &cn, fb_cn, base->text, &base->text_n);
    gn += sw_shape_layer(g, caller, run_count - ic_prefix, text_bytes, text_len, true, ov, ov_r,
                         gn, &cn, fb_cn, ov->text, &ov->text_n);
    if (ic_prefix > 0u && runs) {
        gn += sw_shape_layer(g, runs, ic_prefix, text_bytes, text_len, false, base, base_r,
                             gn, &cn, fb_cn, base->icons, &base->icon_n);
        gn += sw_shape_layer(g, runs, ic_prefix, text_bytes, text_len, true, ov, ov_r,
                             gn, &cn, fb_cn, ov->icons, &ov->icon_n);
    }
    (void)ui_text_take_dirty(g->text, &(uint32_t){0}, &(uint32_t){0});
    fr.cn = cn;
    fr.atlas = ui_text_atlas(g->text);

    // 3. Clear: opaque dark backing when headless/offscreen, transparent for live Mica HWND.
    bool use_offscreen = g->headless || ((flags & UI_PRESENT_OFFSCREEN) != 0u);
    uint32_t clear_px = (g->headless || use_offscreen) ? 0xFF161618u : 0x00000000u;
    size_t total_px = (size_t)g->px_w * (size_t)g->px_h;
    if (clear_px == 0u) {
        memset(g->bits, 0, total_px * 4u);
    } else {
        uint32_t *bp = g->bits;
        for (size_t i = 0; i < total_px; i++) bp[i] = clear_px;
    }
    {
        size_t totpx = total_px;
        uint32_t nthreads = 1u;
        if (totpx >= 300000u) {
            static uint32_t cpu_cached = 0u;
            if (cpu_cached == 0u) {
                SYSTEM_INFO si;
                GetSystemInfo(&si);
                cpu_cached = si.dwNumberOfProcessors > 0u ? si.dwNumberOfProcessors : 1u;
            }
            nthreads = cpu_cached;
            if (nthreads > SW_MAX_THREADS) nthreads = SW_MAX_THREADS;
            if (nthreads > g->px_h / 32u) nthreads = g->px_h / 32u;
            if (nthreads < 1u) nthreads = 1u;
        }
        if (nthreads > 1u) {
            SwWorker *ws = sw_pool_ensure(g, nthreads - 1u);
            uint32_t active = ws ? g->sw_pool_n : 0u;
            if (active > nthreads - 1u) active = nthreads - 1u;
            if (active > 0u) {
                if (gn > 0u) sw_glyph_prewarm(g, gn);
                size_t per = (size_t)g->px_w * (sizeof(int32_t) * 2u + sizeof(float));
                size_t need = per * (size_t)(active + 1u);
                if (g->band_scratch_cap < need) {
                    uint8_t *ns = (uint8_t *)realloc(g->band_scratch, need);
                    if (ns) { g->band_scratch = ns; g->band_scratch_cap = need; }
                }
                uint32_t nbands = active + 1u;
                uint32_t base_rows = g->px_h / nbands, rem = g->px_h % nbands, y = 0u;
                SwBandJob main_job;
                for (uint32_t t = 0u; t < nbands; t++) {
                    SwBandJob *jb = (t == 0u) ? &main_job : &ws[t - 1u].job;
                    jb->g = *g;
                    jb->fr = &fr;
                    uint32_t rows = base_rows + (t < rem ? 1u : 0u);
                    jb->g.band_y0 = y;
                    jb->g.band_y1 = y + rows - 1u;
                    jb->g.lut_readonly = true;
                    jb->g.lut_last = 0u;
                    uint8_t *sp = g->band_scratch ? g->band_scratch + (size_t)t * per : NULL;
                    if (sp) {
                        jb->g.img_off0 = (int32_t *)sp;
                        jb->g.img_off1 = (int32_t *)(sp + (size_t)g->px_w * sizeof(int32_t));
                        jb->g.img_tx = (float *)(sp + (size_t)g->px_w * (sizeof(int32_t) * 2u));
                        jb->g.img_col_cap = g->px_w;
                    } else {
                        jb->g.img_off0 = NULL; jb->g.img_off1 = NULL; jb->g.img_tx = NULL;
                        jb->g.img_col_cap = 0u;
                    }
                    y += rows;
                }
                for (uint32_t t = 0u; t < active; t++) SetEvent(ws[t].start_ev);
                sw_draw_layers(&main_job.g, &fr);
                for (uint32_t t = 0u; t < active; t++) WaitForSingleObject(ws[t].done_ev, INFINITE);
            } else {
                g->band_y0 = 0u;
                g->band_y1 = g->px_h - 1u;
                sw_draw_layers(g, &fr);
            }
        } else {
            g->band_y0 = 0u;
            g->band_y1 = g->px_h - 1u;
            sw_draw_layers(g, &fr);
        }
    }

    // 9. Present to HWND via GDI BitBlt.
    if (!use_offscreen && g->mem_dc && g->surf.hwnd) {
        HWND hwnd = (HWND)g->surf.hwnd;
        HDC hdc = GetDC(hwnd);
        if (hdc) {
            BitBlt(hdc, 0, 0, (int)g->px_w, (int)g->px_h, g->mem_dc, 0, 0, SRCCOPY);
            ReleaseDC(hwnd, hdc);
        }
    }

    uint64_t t1 = sw_now_us();
    g->frame_ix++;
    return t1 >= t0 ? (t1 - t0) : 0uLL;
}

bool ui_gpu_register_face(UiGpu *g, uint32_t face, const uint8_t *spec, uint64_t spec_len, uint32_t weight) {
    return (g && g->text) ? ui_text_register_face(g->text, face, spec, spec_len, weight) : false;
}

uint32_t ui_gpu_upload_image(UiGpu *g, uint32_t image, const uint8_t *rgba, uint64_t len, uint32_t w, uint32_t h) {
    if (!g || !rgba || w == 0u || h == 0u || w > SW_MAX_IMAGE_DIM || h > SW_MAX_IMAGE_DIM) return 0u;
    uint64_t need = (uint64_t)w * (uint64_t)h * 4uLL;
    if (len < need) return 0u;
    uint32_t slot = 0u;
    if (image == 0u) {
        for (uint32_t i = 0u; i < SW_MAX_IMAGES; i++) {
            if (!g->images[i].lin) { slot = i + 1u; break; }
        }
        if (slot == 0u) return 0u;
    } else if (image <= SW_MAX_IMAGES) {
        slot = image;
    } else {
        return 0u;
    }
    size_t count = (size_t)w * (size_t)h * 4u;
    if (count > SIZE_MAX / sizeof(float)) return 0u;
    float *lin = (float *)malloc(count * sizeof(float));
    if (!lin) return 0u;
    for (size_t i = 0, n = (size_t)w * (size_t)h; i < n; i++) {
        const uint8_t *p = rgba + i * 4u;
        lin[i * 4u + 0u] = g_srgb_to_lin[p[0]];
        lin[i * 4u + 1u] = g_srgb_to_lin[p[1]];
        lin[i * 4u + 2u] = g_srgb_to_lin[p[2]];
        lin[i * 4u + 3u] = (float)p[3] / 255.0f;
    }
    SwTex *ts = &g->images[slot - 1u];
    free(ts->lin);
    ts->lin = lin;
    ts->w = w;
    ts->h = h;
    return slot;
}

void ui_gpu_release_image(UiGpu *g, uint32_t image) {
    if (!g || image == 0u || image > SW_MAX_IMAGES) return;
    SwTex *ts = &g->images[image - 1u];
    free(ts->lin);
    ts->lin = NULL;
    ts->w = ts->h = 0u;
}

bool ui_gpu_upload_external_pixels(
    UiGpu *g, uint32_t slot,
    const uint8_t *pixels, uint64_t pixels_len,
    uint32_t w, uint32_t h, uint32_t row_bytes, uint32_t order
) {
    if (!g || slot == 0u || slot > UI_MAX_EXTERNAL || !pixels || w == 0u || h == 0u || w > SW_MAX_IMAGE_DIM || h > SW_MAX_IMAGE_DIM) {
        return false;
    }
    uint32_t rb = row_bytes >= w * 4u ? row_bytes : w * 4u;
    if ((uint64_t)rb * (uint64_t)h > pixels_len) return false;
    size_t count = (size_t)w * (size_t)h * 4u;
    if (count > SIZE_MAX / sizeof(float)) return false;
    float *lin = (float *)malloc(count * sizeof(float));
    if (!lin) return false;
    bool bgra = (order == PixelOrder_Bgra8);
    for (uint32_t y = 0u; y < h; y++) {
        const uint8_t *row = pixels + (size_t)y * (size_t)rb;
        float *dst = lin + (size_t)y * (size_t)w * 4u;
        for (uint32_t x = 0u; x < w; x++) {
            const uint8_t *p = row + (size_t)x * 4u;
            uint8_t r = bgra ? p[2] : p[0];
            uint8_t gg = p[1];
            uint8_t b = bgra ? p[0] : p[2];
            dst[x * 4u + 0u] = g_srgb_to_lin[r];
            dst[x * 4u + 1u] = g_srgb_to_lin[gg];
            dst[x * 4u + 2u] = g_srgb_to_lin[b];
            dst[x * 4u + 3u] = (float)p[3] / 255.0f;
        }
    }
    SwTex *ts = &g->externals[slot - 1u];
    free(ts->lin);
    ts->lin = lin;
    ts->w = w;
    ts->h = h;
    return true;
}

bool ui_gpu_clear_external_texture(UiGpu *g, uint32_t slot) {
    if (!g || slot == 0u || slot > UI_MAX_EXTERNAL) return false;
    SwTex *ts = &g->externals[slot - 1u];
    free(ts->lin);
    ts->lin = NULL;
    ts->w = ts->h = 0u;
    return true;
}

UiText *ui_gpu_text(UiGpu *g) { return g ? g->text : NULL; }
void ui_gpu_set_icon_run_prefix(UiGpu *g, uint32_t count) { if (g) g->icon_run_prefix = count; }

uint64_t ui_gpu_read_pixels(UiGpu *g, uint8_t *dst, uint64_t dst_cap) {
    if (!g || g->px_w == 0u || g->px_h == 0u) return 0uLL;
    if (dst == NULL || dst_cap == 0uLL) {
        return ((uint64_t)g->px_w << 32) | (uint64_t)g->px_h;
    }
    if (!g->bits) return 0uLL;
    uint64_t tight_bpr = (uint64_t)g->px_w * 4uLL;
    if ((uint64_t)g->px_h > UINT64_MAX / tight_bpr) return 0uLL;
    uint64_t tight_total = tight_bpr * (uint64_t)g->px_h;
    if (dst_cap < tight_total || tight_total > (uint64_t)SIZE_MAX) return 0uLL;
    memcpy(dst, g->bits, (size_t)tight_total);
    return tight_total;
}

bool ui_gpu_save_png(UiGpu *g, const char *path) {
    if (!g || !path || !g->bits) return false;
    uint64_t dims = ui_gpu_read_pixels(g, NULL, 0uLL);
    uint32_t w = (uint32_t)(dims >> 32), h = (uint32_t)(dims & 0xFFFFFFFFuLL);
    if (w == 0u || h == 0u) return false;
    size_t total = (size_t)w * (size_t)h * 4u;
    uint8_t *px = malloc(total);
    if (!px) return false;
    bool ok = ui_gpu_read_pixels(g, px, total) == total;
    if (ok) {
        for (size_t i = 0u; i < total; i += 4u) {
            uint8_t b = px[i + 0u];
            px[i + 0u] = px[i + 2u];
            px[i + 2u] = b;
        }
        ok = sw_write_png_rgba(path, px, w, h);
    }
    free(px);
    return ok;
}

void *ui_gpu_swapchain(UiGpu *g) { (void)g; return NULL; }
uint64_t ui_gpu_swapchain_gen(const UiGpu *g) { (void)g; return 0uLL; }
bool ui_gpu_is_warp(const UiGpu *g) { (void)g; return false; }
uint64_t ui_gpu_device_removed_count(const UiGpu *g) { (void)g; return 0uLL; }
uint64_t ui_gpu_recover_backoff_us(const UiGpu *g) { (void)g; return 0uLL; }
bool ui_gpu_recover_device_removed(UiGpu *g) { (void)g; return false; }
uint64_t ui_gpu_debug_error_count(const UiGpu *g) { (void)g; return 0uLL; }

// BitBlt a sub-rectangle from the software backing surface to an external HDC.
void ui_gpu_paint_hwnd(UiGpu *g, void *hdc, int x, int y, int w, int h) {
    if (!g || !g->mem_dc || !hdc) return;
    if (w <= 0 || h <= 0) return;
    BitBlt((HDC)hdc, x, y, w, h, g->mem_dc, x, y, SRCCOPY);
}

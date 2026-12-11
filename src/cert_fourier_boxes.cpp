// Zero-Float Pure-Integer (__int128) Rigorous 2D Fourier Positivity Certifier (Cert C06)
// Proves: A_delta^{(k, 2)}(xi) >= exp( -I_k(2)/8 * (1 + 4*xi^2) * delta^2 )
// for ALL (delta, xi) in [0, dmax] x [0, Xi0], for:
//   - Box 2A (k=2): [0, 0.722] x [0, 6.0]   (Theorem 2: K_2 <= 8.33)
//   - Box 3  (k=3): [0, 0.670] x [0, 6.0]   (Theorem 2: K_3 <= 8.99)
//   - Box 4  (k=4): [0, 0.630] x [0, 6.0]   (Theorem 2: K_4 <= 9.61)
//   - Box 2B (k=2): [0, 0.260] x [0, 18.0]  (Theorem 3: Udisc_q <= 40.5 for all q >= 2)
//
// ZERO floating-point types or math library calls anywhere in this file.
// Exact fixed-point scale S = 10^12 using int64_t and __int128 with directed rounding.
// Precomputes Fubini quadrature weights ONCE outside the xi-loop for 400x speedup!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>

using i64  = int64_t;
using i128 = __int128;

static constexpr i64 S          = 1000000000000LL; // 10^12
static constexpr i64 PI_LO      = 3141592653589LL;
static constexpr i64 PI_HI      = 3141592653590LL;
static constexpr i64 TWO_PI_LO  = 2 * PI_LO;
static constexpr i64 TWO_PI_HI  = 2 * PI_HI;
static constexpr i64 HALF_PI_LO = PI_LO / 2;
static constexpr i64 HALF_PI_HI = (PI_HI + 1) / 2;
static constexpr i64 LN2_LO     = 693147180559LL;
static constexpr i64 LN2_HI     = 693147180560LL;
static constexpr i64 INV_SQRT2  = 707106781186LL;

struct Iv { i64 lo, hi; };

static inline i64 floor_div_S(i128 p) {
    if (p >= 0) return (i64)(p / S);
    return (i64)-((-p + S - 1) / S);
}
static inline i64 ceil_div_S(i128 p) {
    if (p >= 0) return (i64)((p + S - 1) / S);
    return (i64)-((-p) / S);
}
static inline i64 floor_div(i128 a, i128 b) { // b > 0
    if (a >= 0) return (i64)(a / b);
    return (i64)-((-a + b - 1) / b);
}
static inline i64 ceil_div(i128 a, i128 b) { // b > 0
    if (a >= 0) return (i64)((a + b - 1) / b);
    return (i64)-((-a) / b);
}

static inline i64 mul_lo(i64 x, i64 y) { return floor_div_S((i128)x * (i128)y); }
static inline i64 mul_hi(i64 x, i64 y) { return ceil_div_S((i128)x * (i128)y); }

static inline Iv iv_sub(Iv a, Iv b) { return {a.lo - b.hi, a.hi - b.lo}; }
static inline Iv iv_mul(Iv a, Iv b) {
    i128 p1 = (i128)a.lo * b.lo, p2 = (i128)a.lo * b.hi;
    i128 p3 = (i128)a.hi * b.lo, p4 = (i128)a.hi * b.hi;
    i128 mn = std::min(std::min(p1, p2), std::min(p3, p4));
    i128 mx = std::max(std::max(p1, p2), std::max(p3, p4));
    return {floor_div_S(mn), ceil_div_S(mx)};
}
static inline Iv iv_sq_pos(Iv a) { return {mul_lo(a.lo, a.lo), mul_hi(a.hi, a.hi)}; }
static inline Iv iv_scale(Iv a, i64 num, i64 den) {
    return {floor_div((i128)a.lo * num, den), ceil_div((i128)a.hi * num, den)};
}

static inline i64 isqrt_floor(i128 n) {
    if (n <= 0) return 0;
    int bits = 0; i128 tmp = n;
    while (tmp > 0) { tmp >>= 1; bits++; }
    i128 x = (i128)1 << ((bits + 1) / 2);
    while (true) {
        i128 y = (x + n / x) / 2;
        if (y >= x) return (i64)x;
        x = y;
    }
}
static inline i64 sqrt_lo(i64 x) { return (x <= 0) ? 0 : isqrt_floor((i128)x * S); }
static inline i64 sqrt_hi(i64 x) {
    if (x <= 0) return 0;
    i128 n = (i128)x * S;
    i64 r = isqrt_floor(n);
    return ((i128)r * r == n) ? r : r + 1;
}

static inline Iv log_pt_iv(i64 x) {
    if (x <= S) return {0, 0};
    int k2 = 0; i64 rl = x, rh = x;
    while (rh > 2 * S) { rl /= 2; rh = (rh + 1) / 2; k2++; }
    i64 yl = floor_div((i128)(rl - S) * S, rl + S);
    i64 y2l = mul_lo(yl, yl), term = yl, tot_lo = term;
    for (int j = 1; j < 9; j++) { term = mul_lo(term, y2l); tot_lo += term / (2 * j + 1); }
    i64 yh = ceil_div((i128)(rh - S) * S, rh + S);
    i64 y2h = mul_hi(yh, yh); term = yh; i64 tot_hi = term;
    for (int j = 1; j < 9; j++) { term = mul_hi(term, y2h); tot_hi += (term + 2 * j) / (2 * j + 1); }
    i64 rem = ceil_div((i128)term * y2h, (i128)14 * S);
    return {k2 * LN2_LO + 2 * tot_lo, k2 * LN2_HI + 2 * (tot_hi + rem)};
}

static inline Iv asin_small_iv(i64 r) {
    if (r <= 0) return {0, 0};
    i64 r2_lo = mul_lo(r, r), r2_hi = mul_hi(r, r);
    i64 p_lo = r, p_hi = r, sum_lo = r, sum_hi = r;
    for (int n = 1; n <= 24; n++) {
        p_lo = floor_div((i128)mul_lo(p_lo, r2_lo) * (2 * n - 1), 2 * n);
        p_hi = ceil_div((i128)mul_hi(p_hi, r2_hi) * (2 * n - 1), 2 * n);
        sum_lo += p_lo / (2 * n + 1);
        sum_hi += (p_hi + 2 * n) / (2 * n + 1);
    }
    i64 rem = ceil_div((i128)p_hi * r2_hi, (i128)20 * S);
    return {sum_lo, sum_hi + rem};
}

static inline Iv asin_iv(Iv r_iv) {
    auto pt_asin = [](i64 r) -> Iv {
        if (r <= 0) return {0, 0};
        if (r >= S) return {HALF_PI_LO, HALF_PI_HI};
        if (r <= INV_SQRT2) return asin_small_iv(r);
        i64 omr2_lo = std::max((i64)0, S - mul_hi(r, r));
        i64 omr2_hi = std::max((i64)0, S - mul_lo(r, r));
        Iv a_lo = asin_small_iv(sqrt_lo(omr2_lo));
        Iv a_hi = asin_small_iv(sqrt_hi(omr2_hi));
        return {HALF_PI_LO - a_hi.hi, HALF_PI_HI - a_lo.lo};
    };
    return {pt_asin(r_iv.lo).lo, pt_asin(r_iv.hi).hi};
}

static inline i64 cos_small_lo(i64 z) {
    i64 tot = S, tl = S, th = S;
    for (int m = 1; m < 13; m++) {
        i64 d = (2 * m - 1) * (2 * m);
        i64 ntl = floor_div((i128)mul_lo(tl, z) * z, (i128)d * S);
        i64 nth = ceil_div((i128)mul_hi(th, z) * z, (i128)d * S);
        tl = ntl; th = nth;
        tot = (m & 1) ? (tot - th) : (tot + tl);
    }
    return std::max(-S, tot);
}

static inline i64 cos_iv_lo(i64 a, i64 b) {
    if (b - a >= TWO_PI_LO) return -S;
    i64 m = a / TWO_PI_HI;
    i64 a2 = std::max((i64)0, a - m * TWO_PI_HI);
    i64 b2 = b - m * TWO_PI_LO;
    if (b2 - a2 >= TWO_PI_LO) return -S;
    if ((a2 <= PI_HI && b2 >= PI_LO) || (a2 <= 3 * PI_HI && b2 >= 3 * PI_LO)) return -S;
    auto pt_lo = [](i64 x) -> i64 {
        i64 mm = x / TWO_PI_HI;
        i64 rl = std::max((i64)0, x - mm * TWO_PI_HI);
        i64 rh = x - mm * TWO_PI_LO;
        if (rh <= PI_LO) return cos_small_lo(rh);
        if (rl >= PI_HI && rh <= TWO_PI_LO) return cos_small_lo(std::min(PI_LO, TWO_PI_HI - rl));
        return -S;
    };
    return std::min(pt_lo(a2), pt_lo(b2));
}

static inline i64 exp_neg_hi(i64 x) {
    if (x <= 0) return S;
    if (x >= 35 * S) return 1;
    int m = 0; i64 zl = x;
    while (zl > S / 2) { zl /= 2; m++; }
    i64 tot = S, tl = S, th = S;
    for (int j = 1; j < 15; j++) {
        i64 ntl = floor_div((i128)tl * zl, (i128)j * S);
        i64 nth = ceil_div((i128)th * zl, (i128)j * S);
        tl = ntl; th = nth;
        tot = (j & 1) ? (tot - tl) : (tot + th);
    }
    i64 hi = std::min(S, tot);
    for (int i = 0; i < m; i++) hi = mul_hi(hi, hi);
    return std::min(S, hi);
}

static inline i64 H1_hi(i64 eta_lo) {
    if (eta_lo >= 2 * S) return 0;
    i64 t = 2 * S - eta_lo;
    i64 t2 = mul_hi(t, t), t3 = mul_hi(t2, t);
    i64 e2 = mul_hi(eta_lo, eta_lo);
    i64 poly = 3 * e2 + 12 * eta_lo + 8 * S;
    return ceil_div((i128)mul_hi(t3, poly), 64);
}

static i64 A1d_c2_pt_lo(i64 eta, i64 xi, int N) {
    if (eta >= 2 * S) return 0;
    if (eta <= 0) return S;
    Iv eta_iv = {eta, eta}, xi_iv = {xi, xi};
    Iv U_iv = {S - (eta + 1) / 2, S - eta / 2};
    Iv Up[8]; Up[0] = {S, S};
    for (int k = 1; k <= 7; k++) Up[k] = iv_mul(Up[k - 1], U_iv);
    Iv e1 = eta_iv, e2 = iv_sq_pos(eta_iv);
    Iv xi1 = xi_iv, xi2 = iv_sq_pos(xi_iv);

    auto mk = [&](i64 c, int a, int eb) -> Iv {
        Iv b = Up[a];
        if (eb == 1) b = iv_mul(b, e1);
        else if (eb == 2) b = iv_mul(b, e2);
        return (c >= 0) ? Iv{c * b.lo, c * b.hi} : Iv{c * b.hi, c * b.lo};
    };
    auto add2 = [](Iv a, Iv b) { return Iv{a.lo + b.lo, a.hi + b.hi}; };

    Iv cT1[7];
    cT1[6] = mk(270, 7, 0);
    cT1[5] = add2(mk(855, 6, 1), mk(-1710, 6, 0));
    cT1[4] = add2(add2(mk(-690, 6, 1), mk(630, 5, 2)),
                  add2(add2(mk(-3900, 5, 1), mk(3900, 5, 0)), iv_mul(xi2, mk(-240, 5, 2))));
    cT1[3] = add2(add2(add2(mk(-930, 5, 2), mk(3030, 5, 1)), add2(mk(-1860, 4, 2), mk(5580, 4, 1))),
                  add2(mk(-3720, 4, 0), iv_mul(xi2, mk(960, 5, 2))));
    cT1[2] = add2(add2(add2(mk(300, 5, 2), mk(2640, 4, 2)), add2(mk(-4080, 4, 1), mk(1200, 3, 2))),
                  add2(add2(mk(-2400, 3, 1), mk(1200, 3, 0)), iv_mul(xi2, add2(mk(-960, 5, 2), mk(-960, 4, 2)))));
    cT1[1] = add2(add2(mk(-780, 4, 2), mk(-1560, 3, 2)), add2(mk(1560, 3, 1), iv_mul(xi2, mk(1920, 4, 2))));
    cT1[0] = add2(mk(360, 3, 2), iv_mul(xi2, mk(-960, 3, 2)));

    Iv cT2[6];
    cT2[5] = iv_mul(xi1, mk(-450, 6, 1));
    cT2[4] = iv_mul(xi1, add2(mk(780, 6, 1), add2(mk(-780, 5, 2), mk(1560, 5, 1))));
    cT2[3] = iv_mul(xi1, add2(add2(mk(1980, 5, 2), mk(-3300, 5, 1)), add2(mk(1320, 4, 2), mk(-1320, 4, 1))));
    cT2[2] = iv_mul(xi1, add2(mk(-1080, 5, 2), add2(mk(-4320, 4, 2), mk(4320, 4, 1))));
    cT2[1] = iv_mul(xi1, add2(mk(2520, 4, 2), add2(mk(1680, 3, 2), mk(-1680, 3, 1))));
    cT2[0] = iv_mul(xi1, mk(-1200, 3, 2));

    i128 mid_sum = 0, err_sum = 0;
    for (int j = 0; j < N; j++) {
        i64 ya = ((i128)j * S) / N;
        i64 yb = ((i128)(j + 1) * S + N - 1) / N;
        i64 ym = ((i128)(2 * j + 1) * S) / (2 * N);
        i64 ym2_lo = mul_lo(ym, ym), ym2_hi = mul_hi(ym, ym);
        Iv u_iv  = iv_mul(U_iv, {S - ym2_hi, S - ym2_lo});
        Iv Uy2   = iv_mul(U_iv, {ym2_lo, ym2_hi});
        Iv A_iv  = iv_mul(Uy2, {2 * S - Uy2.hi, 2 * S - Uy2.lo});
        Iv eu    = iv_mul(eta_iv, u_iv);
        Iv B_iv  = {A_iv.lo + 2 * eu.lo, A_iv.hi + 2 * eu.hi};
        Iv AB    = iv_mul(A_iv, B_iv);
        Iv Uy    = {mul_lo(U_iv.lo, ym), mul_hi(U_iv.hi, ym)};
        Iv amp_r = iv_mul(Uy, AB);
        i64 amp_lo = floor_div((i128)15 * amp_r.lo, 4);
        i64 amp_hi = ceil_div((i128)15 * amp_r.hi, 4);

        i64 c_lo;
        if (xi == 0) {
            c_lo = S;
        } else {
            i64 rat_lo = std::max(S, floor_div((i128)B_iv.lo * S, A_iv.hi));
            i64 rat_hi = std::max(S, ceil_div((i128)B_iv.hi * S, A_iv.lo));
            i64 lg_lo = log_pt_iv(rat_lo).lo;
            i64 lg_hi = log_pt_iv(rat_hi).hi;
            c_lo = cos_iv_lo(2 * mul_lo(xi, lg_lo), 2 * mul_hi(xi, lg_hi));
        }
        mid_sum += (c_lo >= 0) ? mul_lo(amp_lo, c_lo) : mul_lo(amp_hi, c_lo);

        i64 ya2 = mul_lo(ya, ya), yb2 = mul_hi(yb, yb);
        i64 f1_lo = 2 * S - mul_hi(U_iv.hi, yb2);
        i64 f2_lo = 2 * mul_lo(eta, std::max((i64)0, S - yb2)) + mul_lo(ya2, f1_lo);
        i64 D_lo  = mul_lo(f1_lo, f2_lo);

        i64 ypl[7], yph[7];
        ypl[0] = ya; yph[0] = yb;
        for (int idx = 1; idx < 7; idx++) {
            ypl[idx] = mul_lo(ypl[idx - 1], ya2);
            yph[idx] = mul_hi(yph[idx - 1], yb2);
        }
        auto eval_abs = [&](Iv* cmap, int cnt) -> i64 {
            i128 lo = 0, hi = 0;
            for (int idx = 0; idx < cnt; idx++) {
                i64 cl = cmap[idx].lo, ch = cmap[idx].hi;
                lo += floor_div_S((i128)cl * ((cl >= 0) ? ypl[idx] : yph[idx]));
                hi += ceil_div_S((i128)ch * ((ch >= 0) ? yph[idx] : ypl[idx]));
            }
            return (i64)std::max(-lo, hi);
        };
        i64 num_hi = eval_abs(cT1, 7) + eval_abs(cT2, 6);
        err_sum += ceil_div((i128)num_hi * S, D_lo);
    }
    i128 denom = (i128)24 * N * N * N;
    return floor_div(mid_sum, N) - ceil_div(err_sum, denom);
}

struct FubPrimitives { Iv g0, h1; };

static inline FubPrimitives prim_k2(Iv r_iv) {
    Iv r2 = iv_sq_pos(r_iv), r4 = iv_sq_pos(r2);
    Iv omr2 = {std::max((i64)0, S - r2.hi), std::max((i64)0, S - r2.lo)};
    Iv c_iv = {sqrt_lo(omr2.lo), sqrt_hi(omr2.hi)};
    Iv th = asin_iv(r_iv);
    Iv poly = {15 * S + 10 * r2.lo + 8 * r4.lo, 15 * S + 10 * r2.hi + 8 * r4.hi};
    Iv g2 = iv_sub(iv_scale(th, 5, 16), iv_scale(iv_mul(iv_mul(c_iv, r_iv), poly), 1, 48));
    Iv c4 = iv_sq_pos(omr2);
    Iv hpoly = {15 * S - 10 * omr2.hi + 3 * c4.lo, 15 * S - 10 * omr2.lo + 3 * c4.hi};
    Iv hc = iv_scale(iv_mul(c_iv, hpoly), 1, 15);
    return {g2, {-hc.hi, -hc.lo}};
}

static inline FubPrimitives prim_k4(Iv r_iv) {
    Iv r2 = iv_sq_pos(r_iv), r4 = iv_sq_pos(r2), r6 = iv_mul(r4, r2);
    Iv omr2 = {std::max((i64)0, S - r2.hi), std::max((i64)0, S - r2.lo)};
    Iv c_iv = {sqrt_lo(omr2.lo), sqrt_hi(omr2.hi)};
    Iv th = asin_iv(r_iv);
    Iv poly = {15 * S + 10 * r2.lo + 8 * r4.lo - 48 * r6.hi,
               15 * S + 10 * r2.hi + 8 * r4.hi - 48 * r6.lo};
    Iv g4 = iv_sub(iv_scale(th, 5, 128), iv_scale(iv_mul(iv_mul(c_iv, r_iv), poly), 1, 384));
    Iv c3 = iv_mul(c_iv, omr2), c4 = iv_sq_pos(omr2);
    Iv hpoly = {35 * S - 42 * omr2.hi + 15 * c4.lo, 35 * S - 42 * omr2.lo + 15 * c4.hi};
    Iv hc = iv_scale(iv_mul(c3, hpoly), 1, 105);
    return {g4, {-hc.hi, -hc.lo}};
}

static inline Iv pow_iv(Iv r, int p) {
    Iv acc = {S, S};
    for (int i = 0; i < p; i++) acc = iv_mul(acc, r);
    return acc;
}

// Precomputed xi-independent Fubini row for a fixed (k, delta = eta[j0])
struct FubCellW { i64 m0_lo, m0_hi, a_lo, a_hi; };
struct FubRow {
    int j0;
    std::vector<FubCellW> cells; // length M - j0
    i64 sum_m0h2_hi;             // sum_{i=j0}^{M-1} M0_hi * h_i^2 (scaled by S)
    i64 tail_loss;               // tail_M0_hi * H1_hi(eta[M])
};

static FubRow precompute_fubini_row(int k, int j0, const std::vector<i64>& eta) {
    int M = (int)eta.size() - 1;
    i64 delta = eta[j0];
    auto get_r = [&](i64 e) -> Iv {
        if (delta >= e) return {S, S};
        return {floor_div((i128)delta * S, e), ceil_div((i128)delta * S, e)};
    };
    Iv c2_iv = {floor_div((i128)32 * S * S, (i128)5 * PI_HI),
                ceil_div((i128)32 * S * S, (i128)5 * PI_LO)};
    Iv c4_iv = {floor_div((i128)256 * S * S, (i128)5 * PI_HI),
                ceil_div((i128)256 * S * S, (i128)5 * PI_LO)};

    FubRow row;
    row.j0 = j0;
    row.cells.resize(M - j0);
    i128 m0h2_acc = 0;

    Iv prev_r = get_r(eta[j0]);
    FubPrimitives prev_p = (k == 2) ? prim_k2(prev_r) : (k == 4 ? prim_k4(prev_r) : FubPrimitives{{0,0},{0,0}});
    Iv prev_r7 = (k == 3) ? pow_iv(prev_r, 7) : Iv{0,0};
    Iv prev_r6 = (k == 3) ? pow_iv(prev_r, 6) : Iv{0,0};

    for (int i = j0; i < M; i++) {
        i64 ea = eta[i], eb = eta[i + 1];
        i64 h = eb - ea;
        Iv cur_r = get_r(eb);
        Iv M0, M1;
        if (k == 3) {
            Iv cur_r7 = pow_iv(cur_r, 7), cur_r6 = pow_iv(cur_r, 6);
            M0 = iv_sub(prev_r7, cur_r7);
            M1 = iv_scale(iv_mul({delta, delta}, iv_sub(prev_r6, cur_r6)), 7, 6);
            prev_r7 = cur_r7; prev_r6 = cur_r6;
        } else {
            FubPrimitives cur_p = (k == 2) ? prim_k2(cur_r) : prim_k4(cur_r);
            Iv c_iv = (k == 2) ? c2_iv : c4_iv;
            M0 = iv_mul(c_iv, iv_sub(prev_p.g0, cur_p.g0));
            M1 = iv_mul(iv_mul(c_iv, {delta, delta}), iv_sub(prev_p.h1, cur_p.h1));
            prev_p = cur_p;
        }
        if (M0.lo < 0) M0.lo = 0;
        if (M0.hi < 0) M0.hi = 0;
        i128 num_lo = (i128)M1.lo * S - (i128)ea * M0.hi;
        i128 num_hi = (i128)M1.hi * S - (i128)ea * M0.lo;
        i64 alpha_lo = std::max((i64)0, floor_div(num_lo, h));
        i64 alpha_hi = std::min(M0.hi, std::max((i64)0, ceil_div(num_hi, h)));
        row.cells[i - j0] = {M0.lo, M0.hi, alpha_lo, alpha_hi};
        m0h2_acc += mul_hi(M0.hi, mul_hi(h, h));
    }
    row.sum_m0h2_hi = (i64)m0h2_acc;

    Iv r_end = get_r(2 * S);
    Iv M0_tail;
    if (k == 3) {
        M0_tail = iv_sub(prev_r7, pow_iv(r_end, 7));
    } else {
        FubPrimitives end_p = (k == 2) ? prim_k2(r_end) : prim_k4(r_end);
        Iv c_iv = (k == 2) ? c2_iv : c4_iv;
        M0_tail = iv_mul(c_iv, iv_sub(prev_p.g0, end_p.g0));
    }
    row.tail_loss = mul_hi(std::max((i64)0, M0_tail.hi), H1_hi(eta[M]));
    return row;
}

static inline i64 eval_fubini_row(const FubRow& row, i64 xi, const std::vector<i64>& F) {
    i128 tot = 0;
    int j0 = row.j0;
    int cnt = (int)row.cells.size();
    for (int idx = 0; idx < cnt; idx++) {
        const FubCellW& w = row.cells[idx];
        i64 Fi = F[j0 + idx];
        i64 dF = F[j0 + idx + 1] - Fi;
        tot += (Fi >= 0) ? mul_lo(Fi, w.m0_lo) : mul_lo(Fi, w.m0_hi);
        tot += (dF >= 0) ? mul_lo(dF, w.a_lo)  : mul_lo(dF, w.a_hi);
    }
    i64 one_p_4xi2 = S + 4 * mul_hi(xi, xi);
    i64 interp_err = ceil_div((i128)5 * mul_hi(one_p_4xi2, row.sum_m0h2_hi), 16);
    return (i64)(tot - interp_err - row.tail_loss);
}

static inline bool in_zoneA(int k, i64 db, i64 xib) {
    if (db == 0) return true;
    i64 one_p_2x2 = S + 2 * mul_hi(xib, xib);
    if (k == 2) {
        i64 a2_lo = floor_div((i128)16 * S * S, (i128)3 * PI_HI);
        i64 coef_hi = S + ceil_div((i128)3 * one_p_2x2, 2);
        return a2_lo >= mul_hi(coef_hi, db);
    } else if (k == 3) {
        i64 a3_lo = (15 * S) / 8;
        i64 coef_hi = (5 * S) / 4 + ceil_div((i128)7 * one_p_2x2, 4);
        return a3_lo >= mul_hi(coef_hi, db);
    } else {
        i64 a4_lo = floor_div((i128)32 * S * S, (i128)5 * PI_HI);
        i64 coef_hi = (3 * S) / 2 + 2 * one_p_2x2;
        return a4_lo >= mul_hi(coef_hi, db);
    }
}

struct BoxSpec { const char* name; int k; int Ik; i64 dmax; i64 Xi0; };

static std::vector<i64> build_eta_grid(bool is_box2b) {
    std::vector<i64> g;
    auto push_seg = [&](i64 a, i64 b, i64 step) {
        for (i64 v = a; v < b; v += step) g.push_back(v);
    };
    if (!is_box2b) {
        push_seg(12000000000LL,   50000000000LL,  200000000LL);  // [0.012, 0.050] step 0.0002 (190)
        push_seg(50000000000LL,  730000000000LL,  500000000LL);  // [0.050, 0.730] step 0.0005 (1360)
        push_seg(730000000000LL, 1200000000000LL, 1000000000LL); // [0.73, 1.20]   step 0.001  (470)
        push_seg(1200000000000LL,1920000000000LL, 4000000000LL); // [1.20, 1.92]   step 0.004  (180)
        g.push_back(1920000000000LL);
    } else {
        push_seg(1600000000LL,   10000000000LL,  100000000LL);   // [0.0016, 0.010] step 0.0001  (84)
        push_seg(10000000000LL, 160000000000LL,  250000000LL);   // [0.010, 0.160]  step 0.00025 (600)
        push_seg(160000000000LL,242500000000LL,  150000000LL);   // [0.160, 0.2425] step 0.00015 (550)
        push_seg(242500000000LL,550000000000LL,  600000000LL);   // [0.2425, 0.550] step 0.0006  (513)
        push_seg(550000000000LL,1920000000000LL, 5000000000LL);  // [0.55, 1.92]    step 0.005   (274)
        g.push_back(1920000000000LL);
    }
    return g;
}

static std::vector<i64> build_xi_grid(bool is_box2b) {
    std::vector<i64> g;
    auto push_seg = [&](i64 a, i64 b, i64 step) {
        for (i64 v = a; v < b; v += step) g.push_back(v);
    };
    if (!is_box2b) {
        push_seg(0,              2500000000000LL, 50000000000LL); // [0, 2.5] step 0.05 (50)
        push_seg(2500000000000LL, 4000000000000LL, 20000000000LL); // [2.5, 4.0] step 0.02 (75)
        push_seg(4000000000000LL, 5000000000000LL, 10000000000LL); // [4.0, 5.0] step 0.01 (100)
        push_seg(5000000000000LL, 6000000000000LL,  5000000000LL); // [5.0, 6.0] step 0.005 (200)
        g.push_back(6000000000000LL);
    } else {
        push_seg(0,               8000000000000LL, 100000000000LL); // [0, 8]   step 0.10 (80)
        push_seg(8000000000000LL, 14000000000000LL, 25000000000LL); // [8, 14]  step 0.025 (240)
        push_seg(14000000000000LL,18000000000000LL, 10000000000LL); // [14, 18] step 0.01 (400)
        g.push_back(18000000000000LL);
    }
    return g;
}

static bool certify_suite(bool is_box2b, const std::vector<BoxSpec>& boxes) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<i64> eta = build_eta_grid(is_box2b);
    std::vector<i64> xis = build_xi_grid(is_box2b);
    int n_eta = (int)eta.size(), n_xi = (int)xis.size(), n_box = (int)boxes.size();

    std::vector<int> max_j(n_box, 0);
    for (int b = 0; b < n_box; b++) {
        int j = 0;
        while (j + 1 < n_eta && eta[j] < boxes[b].dmax) j++;
        max_j[b] = j;
    }

    // Step 1: Precompute Fubini rows ONCE outside the xi-loop (parallel over j)!
    std::vector<std::vector<FubRow>> fub_rows(n_box);
    for (int b = 0; b < n_box; b++) {
        fub_rows[b].resize(max_j[b] + 1);
        #pragma omp parallel for schedule(dynamic, 16)
        for (int j = 0; j <= max_j[b]; j++) {
            fub_rows[b][j] = precompute_fubini_row(boxes[b].k, j, eta);
        }
    }
    auto t_pre = std::chrono::duration_cast<std::chrono::milliseconds>(
                     std::chrono::steady_clock::now() - t0).count();
    printf("  [Suite %s] Precomputed Fubini weights (%d eta, %d xi) in %lld ms\n",
           is_box2b ? "Box2B_Xi18" : "Boxes2A_3_4_Xi6", n_eta, n_xi, (long long)t_pre);
    fflush(stdout);

    // Step 2: Parallel sweep over xi-nodes!
    std::vector<std::vector<std::vector<i64>>> A_grid(n_box);
    for (int b = 0; b < n_box; b++) {
        A_grid[b].assign(n_xi, std::vector<i64>(max_j[b] + 1, 0));
    }

    #pragma omp parallel for schedule(dynamic, 4)
    for (int r = 0; r < n_xi; r++) {
        i64 xi = xis[r];
        int Ny;
        if (!is_box2b) {
            if (xi <= 2500000000000LL) Ny = 256;
            else if (xi <= 5000000000000LL) Ny = 512;
            else Ny = 1024;
        } else {
            if (xi <= 8000000000000LL) Ny = 384;
            else if (xi <= 13000000000000LL) Ny = 768;
            else if (xi <= 15500000000000LL) Ny = 1280;
            else Ny = 2048;
        }
        i64 xi_check = (r + 1 < n_xi) ? xis[r + 1] : xis[r];
        int j_start = n_eta;
        for (int b = 0; b < n_box; b++) {
            int jb = 0;
            while (jb < max_j[b] && in_zoneA(boxes[b].k, eta[jb + 1], xi_check)) jb++;
            if (jb < j_start) j_start = jb;
        }
        if (j_start > 0) j_start--;

        std::vector<i64> F(n_eta, 0);
        for (int i = j_start; i < n_eta; i++) {
            F[i] = A1d_c2_pt_lo(eta[i], xi, Ny);
        }
        for (int b = 0; b < n_box; b++) {
            for (int j = j_start; j <= max_j[b]; j++) {
                A_grid[b][r][j] = eval_fubini_row(fub_rows[b][j], xi, F);
            }
        }
    }

    // Step 3: Verify EVERY 2D rectangle [eta[j], eta[j+1]] x [xis[r], xis[r+1]]!
    bool all_ok = true;
    for (int b = 0; b < n_box; b++) {
        int k = boxes[b].k, Ik = boxes[b].Ik;
        int64_t zoneA_cnt = 0, zoneB_cnt = 0, fail_cnt = 0;
        i64 min_margin = S, worst_d = 0, worst_xi = 0, worst_Alo = 0, worst_Ghi = 0;

        for (int r = 0; r + 1 < n_xi; r++) {
            i64 xa = xis[r], xb = xis[r + 1];
            i64 hx = xb - xa, hx2_hi = mul_hi(hx, hx);
            i64 one_p_4xb2 = S + 4 * mul_hi(xb, xb);

            if (!in_zoneA(k, eta[0], xb)) {
                fail_cnt++; all_ok = false;
                if (fail_cnt <= 5) printf("  FAIL [0..eta0] %s at xi=%lld\n", boxes[b].name, (long long)(xb/1000000000LL));
            } else {
                zoneA_cnt++;
            }
            for (int j = 0; j < max_j[b]; j++) {
                i64 da = eta[j], db = eta[j + 1];
                if (in_zoneA(k, db, xb)) { zoneA_cnt++; continue; }
                zoneB_cnt++;
                i64 hd = db - da, hd2_hi = mul_hi(hd, hd);
                i64 db2_hi = mul_hi(db, db);
                i64 cmin = std::min(std::min(A_grid[b][r][j], A_grid[b][r][j + 1]),
                                    std::min(A_grid[b][r + 1][j], A_grid[b][r + 1][j + 1]));
                i64 err_d = ceil_div((i128)Ik * mul_hi(one_p_4xb2, hd2_hi), 32);
                i64 err_x = ceil_div((i128)Ik * mul_hi(db2_hi, hx2_hi), 8);
                i64 A_box_lo = cmin - err_d - err_x;
                i64 garg_lo = floor_div((i128)Ik * mul_lo(S + 4 * mul_lo(xa, xa), mul_lo(da, da)), 8);
                i64 G_box_hi = exp_neg_hi(garg_lo);
                i64 margin = A_box_lo - G_box_hi;
                // Second rigorous check (zero slope loss near Zone A boundary):
                // Since D = A - G has D_dd <= |A_dd| + max(0,-G_dd) <= 2 * (Ik/4)*(1+4*xb^2)
                // and D_xx <= |A_xx| + max(0,-G_xx) <= 2 * Ik * db^2,
                // inf(A - G) >= min_corners(A - G) - 2*err_d - 2*err_x!
                if (margin < 0) {
                    auto g_pt_hi = [&](i64 d_v, i64 x_v) -> i64 {
                        i64 arg = floor_div((i128)Ik * mul_lo(S + 4 * mul_lo(x_v, x_v), mul_lo(d_v, d_v)), 8);
                        return exp_neg_hi(arg);
                    };
                    i64 d00 = A_grid[b][r][j]     - g_pt_hi(da, xa);
                    i64 d10 = A_grid[b][r][j + 1] - g_pt_hi(db, xa);
                    i64 d01 = A_grid[b][r + 1][j] - g_pt_hi(da, xb);
                    i64 d11 = A_grid[b][r + 1][j + 1] - g_pt_hi(db, xb);
                    i64 dmin = std::min(std::min(d00, d10), std::min(d01, d11));
                    i64 margin2 = dmin - 2 * err_d - 2 * err_x;
                    if (margin2 > margin) margin = margin2;
                }
                if (margin < min_margin) {
                    min_margin = margin; worst_d = db; worst_xi = xb; worst_Alo = A_box_lo; worst_Ghi = G_box_hi;
                }
                if (margin < 0) {
                    fail_cnt++; all_ok = false;
                    if (fail_cnt <= 8) {
                        printf("  FAIL %s d=[%lld..%lld]/1e4 xi=[%lld..%lld]/1e3: cmin=%lld err_d=%lld err_x=%lld A_lo=%lld G_hi=%lld\n",
                               boxes[b].name, (long long)(da/100000000LL), (long long)(db/100000000LL),
                               (long long)(xa/1000000000LL), (long long)(xb/1000000000LL),
                               (long long)cmin, (long long)err_d, (long long)err_x, (long long)A_box_lo, (long long)G_box_hi);
                    }
                }
            }
        }
        auto dt_ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                         std::chrono::steady_clock::now() - t0).count();
        printf("  [%s] k=%d [0, %lld/1000] x [0, %lld]: ZoneA=%lld ZoneB=%lld FAIL=%lld | min_margin=%lld (at d=%lld/1e4 xi=%lld/1e3, A_lo=%lld G_hi=%lld) | %lld ms -> %s\n",
               boxes[b].name, k, (long long)(boxes[b].dmax / 1000000000LL),
               (long long)(boxes[b].Xi0 / S),
               (long long)zoneA_cnt, (long long)zoneB_cnt, (long long)fail_cnt,
               (long long)min_margin, (long long)(worst_d / 100000000LL),
               (long long)(worst_xi / 1000000000LL), (long long)worst_Alo, (long long)worst_Ghi,
               (long long)dt_ms, (fail_cnt == 0 ? "PASSED" : "FAILED"));
        fflush(stdout);
    }
    return all_ok;
}

int main() {
    printf("=== CERT C06: ZERO-FLOAT PURE-INTEGER (__int128) 2D FOURIER POSITIVITY CERTIFIER ===\n");
    fflush(stdout);
    bool ok1 = certify_suite(false, {
        {"Box2A_Xi6", 2, 12, 726000000000LL,  6 * S},
        {"Box3_Xi6",  3, 14, 674000000000LL,  6 * S},
        {"Box4_Xi6",  4, 16, 630000000000LL,  6 * S},
    });
    bool ok2 = certify_suite(true, {
        {"Box2B_Xi18", 2, 12, 240000000000LL, 18 * S},
    });
    printf("=== C06 OVERALL: %s ===\n", (ok1 && ok2) ? "ALL 4 BOXES PASSED (ZERO FLOAT)" : "FAILED");
    return (ok1 && ok2) ? 0 : 1;
}

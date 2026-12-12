#!/usr/bin/env python3
# Based on the Apache-2.0 verifier by laurilehtinen, PR 242178, commit
# 116b867a5a83454e2e495741a45b31132a164ce6. The exact dyadic finisher,
# longer-period calculation and seam verification are changes by wtho704.
"""
Computed exclusion of attracting periodic orbits (sinks) of the classical
Henon map H(x, y) = (1 + y - (7/5) x^2, (3/10) x) in Henon's trapping quadrilateral Q
for all periods 1 <= p <= P_MAX.

Method overview:
1. Delay coordinates: any period-p orbit in Q satisfies x_i in [-133/100, 132/100]
   and 10*x_{i+1} = 10 + 3*x_{i-1} - 14*x_i^2. Cover [-133/100, 132/100] by the two
   closed half-intervals [-133/100, 0] (bit 0, sign -1) and [0, 132/100] (bit 1, sign +1).
2. Marked-phase 2-band tangent theorem: any sink has spectral radius rho(P) = r^p
   with r in [sqrt(3/10), 1). Shifting to the phase maximizing r^{-i} |u_i| of a
   dominant eigenvector, normalizing u_0 = 1, and taking real parts gives a real
   tangent solution with u_0 = 1, |u_i| <= r^i for all i in Z. Partitioning
   [sqrt(3/10), 1) into two exact rational bands:
     - Band A (r in [sqrt(3/10), 3/4]): alpha_L = 11/6 (121/36 > 10/3), alpha_R = 3/4
     - Band B (r in [3/4, 1)):          alpha_L = 4/3,                  alpha_R = 1
   yields scaled tangent variables t_0 = 1, |t_i| <= 1 everywhere.
3. Phase 1 (exact int64, D = 2^22): exhaustively build W=18 and W=20 admissible
   delay-coordinate tables via bit-exact int64 interval relaxation + bidirectional
   affine edge contraction (arc), then construct the exhaustive length M_R = 49
   (L_S = 11 past, R_tot = 37 future) marked-phase box union across Band A and Band B
   using bit-exact int64 homogeneous tangent strips.
4. Phase 2 (rigorous outward float64 + 144-bit dyadic finisher):
   - For 1 <= p <= 49: fold M_R = 49 boxes modulo p (intersecting overlapping coords
     and checking cyclic W=20 admissibility).
   - For 50 <= p <= P_MAX: pure-bitmask W=20 meet-in-the-middle extension on the
     left (|U| = 21) joined with the M_R = 49 union boxes, checking all W=20 seam
     windows and initializing gap coordinates from the W=20 table.
   - Intersect ten shared coordinates at each end of the gap using two ordinary 20-symbol windows.
   - Eliminate every candidate period-p cycle via Higham-certified outward float64
     cyclic bidirectional affine contraction, cyclic relaxation, cyclic tangent
     strips (single-band covering filter followed by band-specific Band A / Band B
     filtering and bisection), followed by the 144-bit integer secant and trace tests.
5. Assert ZERO surviving boxes for every 1 <= p <= P_MAX, certifying theta = 1/p*
   in [0, 1/(P_MAX + 1)].
"""

import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

# Target maximum excluded period (certifies theta in [0, 1/(P_MAX + 1)])
P_MAX = 68

# Exact int64 coordinate grid D = 2^22 (resolution 2.384e-7)
D = 1 << 22
X_MIN = -((133 * D + 99) // 100)   # -5578425 <= -1.33 * D
X_MAX =  ((132 * D + 99) // 100)   #  5536482 >=  1.32 * D
assert X_MIN * 100 <= -133 * D and X_MAX * 100 >= 132 * D
SENT_LO = X_MIN - 1
SENT_HI = X_MAX + 1

# Conservative Higham-certified IEEE-754 outward rounding constants (u = 2^-53 ~ 1.11e-16)
# Every margin below is >= 1000x the worst-case IEEE-754 rounding error for |x| <= 1.4.
UP = 1.0 + 1e-12
PAD_F = 1e-13
SQRT_PRE = 1e-12
SQRT_POST = 1e-13
BOX_CLIP = 1.4


def exact_isqrt_floor(v: np.ndarray) -> np.ndarray:
    """Bit-exact floor(sqrt(v)) for nonnegative int64 array v (< 2^62), verified by squaring."""
    r = np.sqrt(v.astype(np.float64)).astype(np.int64)
    r = np.maximum(r, 0)
    while True:
        over = (r * r) > v
        if not np.any(over):
            break
        r[over] -= 1
    while True:
        under = ((r + 1) * (r + 1)) <= v
        if not np.any(under):
            break
        r[under] += 1
    return r


def relax_int(xl: np.ndarray, xh: np.ndarray, signs: np.ndarray, n_sweeps: int = 2) -> np.ndarray:
    """Bit-exact int64 interval relaxation on 10*D*X_{k+1} = 10*D^2 + 3*D*X_{k-1} - 14*X_k^2."""
    N, M = xl.shape
    if N == 0:
        return np.ones(0, dtype=bool)
    alive = np.all(xl <= xh, axis=1)
    D10 = 10 * D
    D3 = 3 * D
    D10_2 = 10 * D * D
    for _ in range(n_sweeps):
        for k in range(1, M - 1):
            l = xl[:, k]
            h = xh[:, k]
            s = np.where(alive, np.maximum(0, np.maximum(l, -h)), 0)
            f = np.where(alive, np.maximum(-l, h), 0)
            nl = (D10_2 + D3 * xl[:, k - 1] - 14 * (f * f)) // D10
            nh = (D10_2 + D3 * xh[:, k - 1] - 14 * (s * s) + D10 - 1) // D10
            xl[:, k + 1] = np.maximum(xl[:, k + 1], np.maximum(nl, SENT_LO))
            xh[:, k + 1] = np.minimum(xh[:, k + 1], np.minimum(nh, SENT_HI))
            alive &= (xl[:, k + 1] <= xh[:, k + 1])
        for k in range(M - 2, 0, -1):
            l = xl[:, k]
            h = xh[:, k]
            s = np.where(alive, np.maximum(0, np.maximum(l, -h)), 0)
            f = np.where(alive, np.maximum(-l, h), 0)
            nl = (D10 * xl[:, k + 1] - D10_2 + 14 * (s * s)) // D3
            nh = (D10 * xh[:, k + 1] - D10_2 + 14 * (f * f) + D3 - 1) // D3
            xl[:, k - 1] = np.maximum(xl[:, k - 1], np.maximum(nl, SENT_LO))
            xh[:, k - 1] = np.minimum(xh[:, k - 1], np.minimum(nh, SENT_HI))
            alive &= (xl[:, k - 1] <= xh[:, k - 1])
        for k in range(1, M - 1):
            sg = signs[:, k]
            if not np.any(sg != 0):
                continue
            a = D10 + 3 * xl[:, k - 1] - 10 * xh[:, k + 1]
            b = D10 + 3 * xh[:, k - 1] - 10 * xl[:, k + 1]
            alive &= (b >= 0)
            va = np.where(alive & (a > 0), (a * D) // 14, 0)
            vb = np.where(alive & (b > 0), (b * D) // 14, 0)
            rl = exact_isqrt_floor(va)
            rh = exact_isqrt_floor(vb) + 1
            pos = (sg == 1)
            neg = (sg == -1)
            xl[:, k] = np.where(pos, np.maximum(xl[:, k], rl), np.where(neg, np.maximum(xl[:, k], -rh), xl[:, k]))
            xh[:, k] = np.where(pos, np.minimum(xh[:, k], rh), np.where(neg, np.minimum(xh[:, k], -rl), xh[:, k]))
            alive &= (xl[:, k] <= xh[:, k])
    return alive


def arc_int_fwd(xl: np.ndarray, xh: np.ndarray) -> np.ndarray:
    """Bit-exact int64 forward affine edge contraction: y_{i-1} = (m/U) y_i + z, U = 1024."""
    N, M = xl.shape
    if N == 0 or M < 3:
        return np.ones(N, dtype=bool)
    U = 1024
    c = (xl + xh) >> 1
    w = np.maximum(xh - c, c - xl)
    alive = np.all(xl <= xh, axis=1)
    m_arr = np.zeros((M, N), dtype=np.int64)
    zl_arr = np.zeros((M, N), dtype=np.int64)
    zh_arr = np.zeros((M, N), dtype=np.int64)
    m_cur = np.zeros(N, dtype=np.int64)
    zl_cur = xl[:, 0] - c[:, 0]
    zh_cur = xh[:, 0] - c[:, 0]
    m_arr[1] = m_cur
    zl_arr[1] = zl_cur
    zh_arr[1] = zh_cur

    D10 = 10 * D
    D3 = 3 * D
    D10_2 = 10 * D * D
    D3U = D3 * U
    D2U = 2 * D * U
    D10U2 = D10 * U * U
    D10U = D10 * U

    for i in range(1, M - 1):
        ci_m = np.where(alive, c[:, i - 1], 0)
        ci = np.where(alive, c[:, i], 0)
        ci_p = np.where(alive, c[:, i + 1], 0)
        wi = np.where(alive, w[:, i], 0)
        wi_p = np.where(alive, w[:, i + 1], 0)
        R = D10_2 + D3 * ci_m - 14 * (ci * ci) - D10 * ci_p
        T = D3 * m_cur - 28 * U * ci

        yl_i = np.where(alive, xl[:, i] - ci, 0)
        yh_i = np.where(alive, xh[:, i] - ci, 0)
        t1 = T * yl_i
        t2 = T * yh_i
        s_i = np.maximum(0, np.maximum(yl_i, -yh_i))
        f_i = np.maximum(-yl_i, yh_i)
        yp_lo = (U * R + np.minimum(t1, t2) + D3U * zl_cur - 14 * U * (f_i * f_i)) // D10U
        yp_hi = (U * R + np.maximum(t1, t2) + D3U * zh_cur - 14 * U * (s_i * s_i) + D10U - 1) // D10U
        xl[:, i + 1] = np.maximum(xl[:, i + 1], np.maximum(ci_p + yp_lo, SENT_LO))
        xh[:, i + 1] = np.minimum(xh[:, i + 1], np.minimum(ci_p + yp_hi, SENT_HI))
        alive &= (xl[:, i + 1] <= xh[:, i + 1])

        piv_ok = alive & (np.abs(T) >= D2U)
        m_nxt = np.zeros(N, dtype=np.int64)
        zl_nxt = xl[:, i] - c[:, i]
        zh_nxt = xh[:, i] - c[:, i]
        if np.any(piv_ok):
            pi = np.flatnonzero(piv_ok)
            Tp = T[pi]
            Rp = R[pi]
            zlp = zl_cur[pi]
            zhp = zh_cur[pi]
            wip = wi[pi]
            wipp = wi_p[pi]
            mp = D10U2 // Tp
            pad = (wipp + U - 1) // U
            num_lo = -U * Rp - D3U * zhp
            num_hi = -U * Rp - D3U * zlp + 14 * U * (wip * wip)
            posT = Tp > 0
            a_lo = np.where(posT, num_lo, -num_hi)
            a_hi = np.where(posT, num_hi, -num_lo)
            d_abs = np.abs(Tp)
            z_lo_p = (a_lo // d_abs) - pad
            z_hi_p = ((a_hi + d_abs - 1) // d_abs) + pad
            ylp = xl[pi, i + 1] - c[pi, i + 1]
            yhp = xh[pi, i + 1] - c[pi, i + 1]
            p1 = mp * ylp
            p2 = mp * yhp
            my_lo = np.minimum(p1, p2) // U
            my_hi = (np.maximum(p1, p2) + U - 1) // U
            z_lo_p = np.maximum(z_lo_p, (xl[pi, i] - c[pi, i]) - my_hi)
            z_hi_p = np.minimum(z_hi_p, (xh[pi, i] - c[pi, i]) - my_lo)
            alive[pi] &= (z_lo_p <= z_hi_p)
            m_nxt[pi] = mp
            zl_nxt[pi] = z_lo_p
            zh_nxt[pi] = z_hi_p
        m_cur, zl_cur, zh_cur = m_nxt, zl_nxt, zh_nxt
        m_arr[i + 1] = m_cur
        zl_arr[i + 1] = zl_cur
        zh_arr[i + 1] = zh_cur

    for i in range(M - 2, -1, -1):
        mp = m_arr[i + 1]
        ylp = np.where(alive, xl[:, i + 1] - c[:, i + 1], 0)
        yhp = np.where(alive, xh[:, i + 1] - c[:, i + 1], 0)
        p1 = mp * ylp
        p2 = mp * yhp
        my_lo = np.minimum(p1, p2) // U
        my_hi = (np.maximum(p1, p2) + U - 1) // U
        xl[:, i] = np.maximum(xl[:, i], c[:, i] + my_lo + zl_arr[i + 1])
        xh[:, i] = np.minimum(xh[:, i], c[:, i] + my_hi + zh_arr[i + 1])
        alive &= (xl[:, i] <= xh[:, i])
    return alive


def arc_int_rev(xl: np.ndarray, xh: np.ndarray) -> np.ndarray:
    """Bit-exact int64 backward affine edge contraction: y_{i+1} = (m/U) y_i + z, U = 1024."""
    N, M = xl.shape
    if N == 0 or M < 3:
        return np.ones(N, dtype=bool)
    U = 1024
    c = (xl + xh) >> 1
    w = np.maximum(xh - c, c - xl)
    alive = np.all(xl <= xh, axis=1)
    m_arr = np.zeros((M, N), dtype=np.int64)
    zl_arr = np.zeros((M, N), dtype=np.int64)
    zh_arr = np.zeros((M, N), dtype=np.int64)
    m_cur = np.zeros(N, dtype=np.int64)
    zl_cur = xl[:, M - 1] - c[:, M - 1]
    zh_cur = xh[:, M - 1] - c[:, M - 1]
    m_arr[M - 2] = m_cur
    zl_arr[M - 2] = zl_cur
    zh_arr[M - 2] = zh_cur

    D10 = 10 * D
    D3 = 3 * D
    D10_2 = 10 * D * D
    D10U = D10 * U
    D3U = D3 * U
    D1U = D * U
    D3U2 = D3 * U * U

    for i in range(M - 2, 0, -1):
        ci_m = np.where(alive, c[:, i - 1], 0)
        ci = np.where(alive, c[:, i], 0)
        ci_p = np.where(alive, c[:, i + 1], 0)
        wi = np.where(alive, w[:, i], 0)
        wi_m = np.where(alive, w[:, i - 1], 0)
        R = D10_2 + D3 * ci_m - 14 * (ci * ci) - D10 * ci_p
        T = D10 * m_cur + 28 * U * ci

        yl_i = np.where(alive, xl[:, i] - ci, 0)
        yh_i = np.where(alive, xh[:, i] - ci, 0)
        t1 = T * yl_i
        t2 = T * yh_i
        s_i = np.maximum(0, np.maximum(yl_i, -yh_i))
        f_i = np.maximum(-yl_i, yh_i)
        ym_lo = (np.minimum(t1, t2) + D10U * zl_cur + 14 * U * (s_i * s_i) - U * R) // D3U
        ym_hi = (np.maximum(t1, t2) + D10U * zh_cur + 14 * U * (f_i * f_i) - U * R + D3U - 1) // D3U
        xl[:, i - 1] = np.maximum(xl[:, i - 1], np.maximum(ci_m + ym_lo, SENT_LO))
        xh[:, i - 1] = np.minimum(xh[:, i - 1], np.minimum(ci_m + ym_hi, SENT_HI))
        alive &= (xl[:, i - 1] <= xh[:, i - 1])

        piv_ok = alive & (np.abs(T) >= D1U)
        m_nxt = np.zeros(N, dtype=np.int64)
        zl_nxt = xl[:, i] - c[:, i]
        zh_nxt = xh[:, i] - c[:, i]
        if np.any(piv_ok):
            pi = np.flatnonzero(piv_ok)
            Tp = T[pi]
            Rp = R[pi]
            zlp = zl_cur[pi]
            zhp = zh_cur[pi]
            wip = wi[pi]
            wimp = wi_m[pi]
            mp = D3U2 // Tp
            pad = (wimp + U - 1) // U
            num_lo = U * Rp - D10U * zhp - 14 * U * (wip * wip)
            num_hi = U * Rp - D10U * zlp
            posT = Tp > 0
            a_lo = np.where(posT, num_lo, -num_hi)
            a_hi = np.where(posT, num_hi, -num_lo)
            d_abs = np.abs(Tp)
            z_lo_p = (a_lo // d_abs) - pad
            z_hi_p = ((a_hi + d_abs - 1) // d_abs) + pad
            ylm = xl[pi, i - 1] - c[pi, i - 1]
            yhm = xh[pi, i - 1] - c[pi, i - 1]
            p1 = mp * ylm
            p2 = mp * yhm
            my_lo = np.minimum(p1, p2) // U
            my_hi = (np.maximum(p1, p2) + U - 1) // U
            z_lo_p = np.maximum(z_lo_p, (xl[pi, i] - c[pi, i]) - my_hi)
            z_hi_p = np.minimum(z_hi_p, (xh[pi, i] - c[pi, i]) - my_lo)
            alive[pi] &= (z_lo_p <= z_hi_p)
            m_nxt[pi] = mp
            zl_nxt[pi] = z_lo_p
            zh_nxt[pi] = z_hi_p
        m_cur, zl_cur, zh_cur = m_nxt, zl_nxt, zh_nxt
        m_arr[i - 1] = m_cur
        zl_arr[i - 1] = zl_cur
        zh_arr[i - 1] = zh_cur

    for i in range(1, M):
        mp = m_arr[i - 1]
        ylm = np.where(alive, xl[:, i - 1] - c[:, i - 1], 0)
        yhm = np.where(alive, xh[:, i - 1] - c[:, i - 1], 0)
        p1 = mp * ylm
        p2 = mp * yhm
        my_lo = np.minimum(p1, p2) // U
        my_hi = (np.maximum(p1, p2) + U - 1) // U
        xl[:, i] = np.maximum(xl[:, i], c[:, i] + my_lo + zl_arr[i - 1])
        xh[:, i] = np.minimum(xh[:, i], c[:, i] + my_hi + zh_arr[i - 1])
        alive &= (xl[:, i] <= xh[:, i])
    return alive


def tangent_strip_int(xl: np.ndarray, xh: np.ndarray, idx0: int, alpha_L: Fraction, alpha_R: Fraction) -> np.ndarray:
    """Bit-exact int64 homogeneous tangent-strip filter for exact rational (alpha_L, alpha_R)."""
    N, M = xl.shape
    if N == 0:
        return np.ones(0, dtype=bool)
    S = 1 << 20
    dL_f = Fraction(14, 5) * alpha_L
    eL_f = Fraction(3, 10) * alpha_L * alpha_L
    dR_f = Fraction(14, 5) / alpha_R
    eR_f = Fraction(3, 10) / (alpha_R * alpha_R)

    qL = math.lcm(dL_f.denominator, eL_f.denominator)
    dLn = int(dL_f * qL)
    eLn = int(eL_f * qL)
    qR = math.lcm(dR_f.denominator, eR_f.denominator)
    dRn = int(dR_f * qR)
    eRn = int(eR_f * qR)

    max_abs_x = max(-X_MIN, X_MAX)
    max_L = max(qL * D, 2 * eLn * D + dLn * max_abs_x) * S
    max_R = max(2 * qR * D + dRn * max_abs_x, eRn * D) * S
    assert max_L < (1 << 62) and max_R < (1 << 62)
    SH_L = max(0, (max_L * S).bit_length() - 61)
    SH_R = max(0, (max_R * S).bit_length() - 61)
    assert ((max_L >> SH_L) + 3) * S < (1 << 62)
    assert ((max_R >> SH_R) + 3) * S < (1 << 62)

    TS = 1 << 24

    def solve_t_strip(coef_t, const_term, rhs_c):
        ok = np.ones(N, dtype=bool)
        tl = np.full(N, -TS, dtype=np.int64)
        th = np.full(N, TS, dtype=np.int64)
        z = coef_t == 0
        ok &= (~z) | (np.abs(const_term) <= rhs_c)
        pos = coef_t > 0
        if np.any(pos):
            d = coef_t[pos]
            tl[pos] = np.maximum(tl[pos], ((-rhs_c[pos] - const_term[pos]) * TS) // d)
            th[pos] = np.minimum(th[pos], ((rhs_c[pos] - const_term[pos]) * TS + d - 1) // d)
        neg = coef_t < 0
        if np.any(neg):
            d = -coef_t[neg]
            tl[neg] = np.maximum(tl[neg], ((const_term[neg] - rhs_c[neg]) * TS) // d)
            th[neg] = np.minimum(th[neg], ((const_term[neg] + rhs_c[neg]) * TS + d - 1) // d)
        ok &= (tl <= th)
        return ok, tl, th

    # Past sweep: k = 1 .. idx0 - 1
    a = np.zeros(N, dtype=np.int64)
    b = np.full(N, S, dtype=np.int64)
    c = np.full(N, S, dtype=np.int64)
    qLD = qL * D
    eLD = eLn * D
    for k in range(1, idx0):
        mid_x = (xl[:, k] + xh[:, k]) >> 1
        rad_x = np.maximum(xh[:, k] - mid_x, mid_x - xl[:, k])
        A = qLD * b
        B = eLD * a + dLn * mid_x * b
        C = eLD * c + dLn * rad_x * np.abs(b)
        As = A >> SH_L
        Bs = B >> SH_L
        Cs = (C >> SH_L) + 3
        n = np.maximum(np.abs(As), np.abs(Bs))
        nz = n > 0
        ns = np.where(nz, n, 1)
        a = np.where(nz, (As * S) // ns, 0)
        b = np.where(nz, (Bs * S) // ns, 0)
        c = np.minimum(np.where(nz, (Cs * S + ns - 1) // ns + 2, 0), np.abs(a) + np.abs(b))
    okL, tm1_l, tm1_h = solve_t_strip(b, a, c)

    # Future sweep: k = M - 2 down to idx0 + 1
    a = np.full(N, S, dtype=np.int64)
    b = np.zeros(N, dtype=np.int64)
    c = np.full(N, S, dtype=np.int64)
    qRD = qR * D
    eRD = eRn * D
    for k in range(M - 2, idx0, -1):
        mid_x = (xl[:, k] + xh[:, k]) >> 1
        rad_x = np.maximum(xh[:, k] - mid_x, mid_x - xl[:, k])
        A = qRD * b - dRn * mid_x * a
        B = eRD * a
        C = qRD * c + dRn * rad_x * np.abs(a)
        As = A >> SH_R
        Bs = B >> SH_R
        Cs = (C >> SH_R) + 3
        n = np.maximum(np.abs(As), np.abs(Bs))
        nz = n > 0
        ns = np.where(nz, n, 1)
        a = np.where(nz, (As * S) // ns, 0)
        b = np.where(nz, (Bs * S) // ns, 0)
        c = np.minimum(np.where(nz, (Cs * S + ns - 1) // ns + 2, 0), np.abs(a) + np.abs(b))
    okR, t1_l, t1_h = solve_t_strip(a, b, c)

    cL_f = Fraction(3, 28) * alpha_L
    cR_f = Fraction(5, 14) * alpha_R
    q0 = math.lcm(cL_f.denominator, cR_f.denominator)
    cLn = int(cL_f * q0)
    cRn = int(cR_f * q0)
    den0 = (TS // D) * q0
    x0_lo = (cLn * tm1_l - cRn * t1_h) // den0
    x0_hi = (cLn * tm1_h - cRn * t1_l + den0 - 1) // den0
    xl[:, idx0] = np.maximum(xl[:, idx0], x0_lo)
    xh[:, idx0] = np.minimum(xh[:, idx0], x0_hi)
    return okL & okR & (xl[:, idx0] <= xh[:, idx0])


def build_ord_tables():
    """Build exact int64 W=18 and W=20 exhaustive admissible ordinary word tables."""
    bits = np.array([0, 1], dtype=np.int64)
    xl = np.array([[X_MIN], [0]], dtype=np.int64)
    xh = np.array([[0], [X_MAX]], dtype=np.int64)
    signs = np.array([[-1], [1]], dtype=np.int8)
    t18 = None
    for k in range(2, 21):
        mask_prev = (1 << (k - 1)) - 1
        b0 = bits << 1
        b1 = (bits << 1) | 1
        suf0 = b0 & mask_prev
        suf1 = b1 & mask_prev
        idx0 = np.searchsorted(bits, suf0)
        ok0 = (idx0 < len(bits)) & (bits[np.minimum(idx0, len(bits) - 1)] == suf0)
        idx1 = np.searchsorted(bits, suf1)
        ok1 = (idx1 < len(bits)) & (bits[np.minimum(idx1, len(bits) - 1)] == suf1)
        N0 = int(ok0.sum())
        N1 = int(ok1.sum())
        new_bits = np.empty(N0 + N1, dtype=np.int64)
        new_xl = np.empty((N0 + N1, k), dtype=np.int64)
        new_xh = np.empty((N0 + N1, k), dtype=np.int64)
        new_s = np.empty((N0 + N1, k), dtype=np.int8)
        p0 = np.flatnonzero(ok0)
        q0 = idx0[ok0]
        new_bits[:N0] = b0[p0]
        new_xl[:N0, :-1] = xl[p0]
        new_xh[:N0, :-1] = xh[p0]
        new_s[:N0, :-1] = signs[p0]
        new_xl[:N0, -1] = X_MIN
        new_xh[:N0, -1] = 0
        new_s[:N0, -1] = -1
        new_xl[:N0, 1:] = np.maximum(new_xl[:N0, 1:], xl[q0])
        new_xh[:N0, 1:] = np.minimum(new_xh[:N0, 1:], xh[q0])
        p1 = np.flatnonzero(ok1)
        q1 = idx1[ok1]
        new_bits[N0:] = b1[p1]
        new_xl[N0:, :-1] = xl[p1]
        new_xh[N0:, :-1] = xh[p1]
        new_s[N0:, :-1] = signs[p1]
        new_xl[N0:, -1] = 0
        new_xh[N0:, -1] = X_MAX
        new_s[N0:, -1] = 1
        new_xl[N0:, 1:] = np.maximum(new_xl[N0:, 1:], xl[q1])
        new_xh[N0:, 1:] = np.minimum(new_xh[N0:, 1:], xh[q1])
        ord_i = np.argsort(new_bits)
        new_bits = new_bits[ord_i]
        new_xl = new_xl[ord_i]
        new_xh = new_xh[ord_i]
        new_s = new_s[ord_i]
        ok = np.all(new_xl <= new_xh, axis=1)
        new_bits, new_xl, new_xh, new_s = new_bits[ok], new_xl[ok], new_xh[ok], new_s[ok]
        if k >= 3:
            a = relax_int(new_xl, new_xh, new_s, 3)
            new_bits, new_xl, new_xh, new_s = new_bits[a], new_xl[a], new_xh[a], new_s[a]
            a = arc_int_fwd(new_xl, new_xh)
            new_bits, new_xl, new_xh, new_s = new_bits[a], new_xl[a], new_xh[a], new_s[a]
            a = arc_int_rev(new_xl, new_xh)
            new_bits, new_xl, new_xh, new_s = new_bits[a], new_xl[a], new_xh[a], new_s[a]
            a = relax_int(new_xl, new_xh, new_s, 2)
            new_bits, new_xl, new_xh, new_s = new_bits[a], new_xl[a], new_xh[a], new_s[a]
        bits, xl, xh, signs = new_bits, new_xl, new_xh, new_s
        if k == 18:
            t18 = (bits.copy(), xl.copy(), xh.copy(), signs.copy())
    return t18, (bits, xl, xh, signs)


def signs_to_u64(signs: np.ndarray) -> np.ndarray:
    res = np.zeros(len(signs), dtype=np.int64)
    for j in range(signs.shape[1]):
        res = (res << 1) | (signs[:, j] == 1).astype(np.int64)
    return res


def merge_same_word(xl: np.ndarray, xh: np.ndarray, signs: np.ndarray):
    w = signs_to_u64(signs)
    order = np.argsort(w)
    w, xl, xh, signs = w[order], xl[order], xh[order], signs[order]
    uniq, idx = np.unique(w, return_index=True)
    if len(uniq) == len(w):
        return uniq, xl, xh, signs
    return uniq, np.minimum.reduceat(xl, idx, axis=0), np.maximum.reduceat(xh, idx, axis=0), signs[idx]


def build_right_union(t18, L0: int = 11, R0: int = 13, V_len: int = 24):
    """Build exact int64 UNION of M_R = L0 + R0 + 1 + V_len = 49 marked-phase boxes across Band A & Band B."""
    ord_bits, ord_xl, ord_xh, ord_s = t18
    W_ORD = 18

    def ext_r(xl, xh, signs):
        N, M = xl.shape
        xl = np.vstack([np.hstack([xl, np.full((N, 1), X_MIN, np.int64)]), np.hstack([xl, np.zeros((N, 1), np.int64)])])
        xh = np.vstack([np.hstack([xh, np.zeros((N, 1), np.int64)]), np.hstack([xh, np.full((N, 1), X_MAX, np.int64)])])
        signs = np.vstack([np.hstack([signs, np.full((N, 1), -1, np.int8)]), np.hstack([signs, np.full((N, 1), 1, np.int8)])])
        M2 = M + 1
        keys = np.zeros(len(xl), dtype=np.int64)
        for j in range(W_ORD):
            keys = (keys << 1) | (signs[:, M2 - W_ORD + j] == 1).astype(np.int64)
        idx = np.searchsorted(ord_bits, keys)
        ok = (idx < len(ord_bits)) & (ord_bits[np.minimum(idx, len(ord_bits) - 1)] == keys)
        xl, xh, signs, idx = xl[ok], xh[ok], signs[ok], idx[ok]
        xl[:, M2 - W_ORD:] = np.maximum(xl[:, M2 - W_ORD:], ord_xl[idx])
        xh[:, M2 - W_ORD:] = np.minimum(xh[:, M2 - W_ORD:], ord_xh[idx])
        ok2 = np.all(xl[:, M2 - W_ORD:] <= xh[:, M2 - W_ORD:], axis=1)
        return xl[ok2], xh[ok2], signs[ok2]

    def ext_l(xl, xh, signs):
        N, _ = xl.shape
        xl = np.vstack([np.hstack([np.full((N, 1), X_MIN, np.int64), xl]), np.hstack([np.zeros((N, 1), np.int64), xl])])
        xh = np.vstack([np.hstack([np.zeros((N, 1), np.int64), xh]), np.hstack([np.full((N, 1), X_MAX, np.int64), xh])])
        signs = np.vstack([np.hstack([np.full((N, 1), -1, np.int8), signs]), np.hstack([np.full((N, 1), 1, np.int8), signs])])
        keys = np.zeros(len(xl), dtype=np.int64)
        for j in range(W_ORD):
            keys = (keys << 1) | (signs[:, j] == 1).astype(np.int64)
        idx = np.searchsorted(ord_bits, keys)
        ok = (idx < len(ord_bits)) & (ord_bits[np.minimum(idx, len(ord_bits) - 1)] == keys)
        xl, xh, signs, idx = xl[ok], xh[ok], signs[ok], idx[ok]
        xl[:, :W_ORD] = np.maximum(xl[:, :W_ORD], ord_xl[idx])
        xh[:, :W_ORD] = np.minimum(xh[:, :W_ORD], ord_xh[idx])
        ok2 = np.all(xl[:, :W_ORD] <= xh[:, :W_ORD], axis=1)
        return xl[ok2], xh[ok2], signs[ok2]

    def filter_all(xl, xh, signs, idx0, aL, aR, full=True):
        a = relax_int(xl, xh, signs, 2)
        xl, xh, signs = xl[a], xh[a], signs[a]
        if full:
            a = arc_int_fwd(xl, xh)
            xl, xh, signs = xl[a], xh[a], signs[a]
            a = arc_int_rev(xl, xh)
            xl, xh, signs = xl[a], xh[a], signs[a]
        a = tangent_strip_int(xl, xh, idx0, aL, aR)
        xl, xh, signs = xl[a], xh[a], signs[a]
        a = relax_int(xl, xh, signs, 2)
        return xl[a], xh[a], signs[a]

    def refine_hull(xl, xh, signs, idx0, aL, aR, n_rounds=3):
        for _ in range(n_rounds):
            N, M = xl.shape
            if N == 0:
                break
            c_lo = max(1, idx0 - 5)
            c_hi = min(M - 1, idx0 + 6)
            best_c = np.argmax(xh[:, c_lo:c_hi] - xl[:, c_lo:c_hi], axis=1) + c_lo
            rows = np.arange(N)
            mid = (xl[rows, best_c] + xh[rows, best_c]) >> 1
            xl1 = xl.copy()
            xh1 = xh.copy()
            xh1[rows, best_c] = mid
            xl2 = xl.copy()
            xh2 = xh.copy()
            xl2[rows, best_c] = mid
            xl_b = np.vstack([xl1, xl2])
            xh_b = np.vstack([xh1, xh2])
            s_b = np.vstack([signs, signs])
            a = relax_int(xl_b, xh_b, s_b, 2)
            a &= arc_int_fwd(xl_b, xh_b)
            a &= arc_int_rev(xl_b, xh_b)
            a &= tangent_strip_int(xl_b, xh_b, idx0, aL, aR)
            a &= relax_int(xl_b, xh_b, s_b, 2)
            ok1 = a[:N]
            ok2 = a[N:]
            keep = ok1 | ok2
            new_xl = np.where((ok1 & ok2)[:, None], np.minimum(xl_b[:N], xl_b[N:]), np.where(ok1[:, None], xl_b[:N], xl_b[N:]))
            new_xh = np.where((ok1 & ok2)[:, None], np.maximum(xh_b[:N], xh_b[N:]), np.where(ok1[:, None], xh_b[:N], xh_b[N:]))
            xl, xh, signs = new_xl[keep], new_xh[keep], signs[keep]
        return xl, xh, signs

    def split_x0(xl, xh, signs, idx0, aL, aR, target_w_frac, max_rounds=12):
        max_w = max(2, int(target_w_frac * D))
        for _ in range(max_rounds):
            N, M = xl.shape
            if N == 0:
                break
            c_lo = max(1, idx0 - 1)
            c_hi = min(M - 1, idx0 + 2)
            w = xh[:, c_lo:c_hi] - xl[:, c_lo:c_hi]
            wide = np.max(w, axis=1) > max_w
            if not np.any(wide):
                break
            wi = np.flatnonzero(wide)
            best_c = np.argmax(w[wi], axis=1) + c_lo
            mid = (xl[wi, best_c] + xh[wi, best_c]) >> 1
            xl1 = xl[wi].copy()
            xh1 = xh[wi].copy()
            xh1[np.arange(len(wi)), best_c] = mid
            xl2 = xl[wi].copy()
            xh2 = xh[wi].copy()
            xl2[np.arange(len(wi)), best_c] = mid
            s_w = signs[wi]
            xl_b = np.vstack([xl1, xl2])
            xh_b = np.vstack([xh1, xh2])
            s_b = np.vstack([s_w, s_w])
            xl_b, xh_b, s_b = filter_all(xl_b, xh_b, s_b, idx0, aL, aR, full=True)
            keep = ~wide
            xl = np.vstack([xl[keep], xl_b])
            xh = np.vstack([xh[keep], xh_b])
            signs = np.vstack([signs[keep], s_b])
        return xl, xh, signs

    bands = [
        ("Band A [sqrt(3/10), 3/4]", Fraction(11, 6), Fraction(3, 4)),
        ("Band B [3/4, 1)",          Fraction(4, 3),  Fraction(1, 1)),
    ]
    # Exact algebraic check of spectral-radius cover: (11/6)^2 = 121/36 > 10/3, and 3/4 * 4/3 = 1
    assert Fraction(11, 6) ** 2 > Fraction(10, 3)
    assert Fraction(3, 4) * Fraction(4, 3) == Fraction(1, 1)

    band_res = []
    c_sets = []
    for _, aL, aR in bands:
        xl, xh, signs = ord_xl.copy(), ord_xh.copy(), ord_s.copy()
        L, R = 8, 9
        xl, xh, signs = filter_all(xl, xh, signs, L, aL, aR, full=True)
        for _ in range(R0 - R):
            xl, xh, signs = ext_r(xl, xh, signs)
            R += 1
            xl, xh, signs = filter_all(xl, xh, signs, L, aL, aR, full=True)
        for _ in range(L0 - L):
            xl, xh, signs = ext_l(xl, xh, signs)
            L += 1
            xl, xh, signs = filter_all(xl, xh, signs, L, aL, aR, full=True)
        xl, xh, signs = refine_hull(xl, xh, signs, L, aL, aR, n_rounds=3)
        c_sets.append(signs_to_u64(signs))
        xl_r, xh_r, s_r = split_x0(xl, xh, signs, L, aL, aR, 1e-4, 12)
        for dv in range(1, V_len + 1):
            xl_r, xh_r, s_r = ext_r(xl_r, xh_r, s_r)
            xl_r, xh_r, s_r = filter_all(xl_r, xh_r, s_r, L, aL, aR, full=(dv % 2 == 0))
            if dv == 12:
                xl_r, xh_r, s_r = split_x0(xl_r, xh_r, s_r, L, aL, aR, 2e-5, 8)
        band_res.append(merge_same_word(xl_r, xh_r, s_r))

    wA, xlA, xhA, sA = band_res[0]
    wB, xlB, xhB, sB = band_res[1]
    wU = np.union1d(wA, wB)
    M_R = sA.shape[1]
    NU = len(wU)
    xlU = np.full((NU, M_R), X_MAX, dtype=np.int64)
    xhU = np.full((NU, M_R), X_MIN, dtype=np.int64)
    sU = np.empty((NU, M_R), dtype=np.int8)
    inA_U = np.zeros(NU, dtype=bool)
    inB_U = np.zeros(NU, dtype=bool)
    pA = np.searchsorted(wU, wA)
    xlU[pA] = np.minimum(xlU[pA], xlA)
    xhU[pA] = np.maximum(xhU[pA], xhA)
    sU[pA] = sA
    inA_U[pA] = True
    pB = np.searchsorted(wU, wB)
    xlU[pB] = np.minimum(xlU[pB], xlB)
    xhU[pB] = np.maximum(xhU[pB], xhB)
    sU[pB] = sB
    inB_U[pB] = True
    c_words = np.union1d(c_sets[0], c_sets[1])
    return c_words, wU, xlU, xhU, sU, inA_U, inB_U


# --- Phase 2: Rigorous Higham-certified outward float64 cyclic filters (contiguous (p, N) layout) ---

def f64_relax_cyclic_T(fl: np.ndarray, fh: np.ndarray, bs: np.ndarray, n_sweeps: int = 1) -> np.ndarray:
    """Outward-rounded float64 cyclic relaxation (fwd + bwd + sqrt) in contiguous (p, N) layout."""
    p, N = fl.shape
    if N == 0:
        return np.ones(0, dtype=bool)
    alive = np.all(fl <= fh, axis=0)
    for _ in range(n_sweeps):
        for k in range(p):
            km = (k - 1) % p
            kp = (k + 1) % p
            l = np.where(alive, fl[k], 0.0)
            h = np.where(alive, fh[k], 0.0)
            s = np.maximum(0.0, np.maximum(l, -h))
            f = np.maximum(-l, h)
            nl = (10.0 + 3.0 * fl[km] - 14.0 * (f * f)) * 0.1 - SQRT_PRE
            nh = (10.0 + 3.0 * fh[km] - 14.0 * (s * s)) * 0.1 + SQRT_PRE
            fl[kp] = np.maximum(fl[kp], np.minimum(nl, BOX_CLIP))
            fh[kp] = np.minimum(fh[kp], np.maximum(nh, -BOX_CLIP))
            alive &= (fl[kp] <= fh[kp])
        for k in range(p - 1, -1, -1):
            km = (k - 1) % p
            kp = (k + 1) % p
            l = np.where(alive, fl[k], 0.0)
            h = np.where(alive, fh[k], 0.0)
            s = np.maximum(0.0, np.maximum(l, -h))
            f = np.maximum(-l, h)
            nl = (10.0 * fl[kp] - 10.0 + 14.0 * (s * s)) / 3.0 - SQRT_PRE
            nh = (10.0 * fh[kp] - 10.0 + 14.0 * (f * f)) / 3.0 + SQRT_PRE
            fl[km] = np.maximum(fl[km], np.minimum(nl, BOX_CLIP))
            fh[km] = np.minimum(fh[km], np.maximum(nh, -BOX_CLIP))
            alive &= (fl[km] <= fh[km])
        for k in range(p):
            km = (k - 1) % p
            kp = (k + 1) % p
            a_sq = (10.0 + 3.0 * fl[km] - 10.0 * fh[kp]) / 14.0 - SQRT_PRE
            b_sq = (10.0 + 3.0 * fh[km] - 10.0 * fl[kp]) / 14.0 + SQRT_PRE
            alive &= (b_sq >= 0.0)
            rl = np.maximum(0.0, np.sqrt(np.maximum(0.0, np.where(alive, a_sq, 0.0))) - SQRT_POST)
            rh = np.sqrt(np.maximum(0.0, np.where(alive, b_sq, 0.0))) + SQRT_POST
            sg = bs[k]
            pos = (sg == 1)
            neg = (sg == -1)
            fl[k] = np.where(pos, np.maximum(fl[k], rl), np.where(neg, np.maximum(fl[k], -rh), fl[k]))
            fh[k] = np.where(pos, np.minimum(fh[k], rh), np.where(neg, np.minimum(fh[k], -rl), fh[k]))
            alive &= (fl[k] <= fh[k])
    return alive


def f64_arc_fast_fwd_bwd_T(fl: np.ndarray, fh: np.ndarray, bs: np.ndarray, idx0: int, W_wrap: int = 4):
    """Outward-rounded float64 cyclic bidirectional affine edge contraction with early dead-row shrinking."""
    p, N = fl.shape
    if N == 0:
        return fl, fh, bs, np.ones(0, dtype=bool)
    keep_all = np.ones(N, dtype=bool)
    alive_idx = np.arange(N, dtype=np.int32)
    W = min(W_wrap, p)
    cols = [(idx0 + s) % p for s in range(-W, p + W)]
    M = len(cols)

    # --- Forward pass ---
    el = fl[cols]
    eh = fh[cols]
    alive = np.all(el <= eh, axis=0)
    c = 0.5 * (el + eh)
    w = np.clip(np.maximum(eh - c, c - el), 0.0, 3.0) * UP + PAD_F
    m_arr = np.zeros((M, N))
    zl_arr = np.zeros((M, N))
    zh_arr = np.zeros((M, N))
    mc = np.zeros(N)
    zlc = np.clip(el[0] - c[0], -3.0, 3.0) - PAD_F
    zhc = np.clip(eh[0] - c[0], -3.0, 3.0) + PAD_F
    m_arr[1] = mc
    zl_arr[1] = zlc
    zh_arr[1] = zhc

    for i in range(1, M - 1):
        cm = np.where(alive, c[i - 1], 0.0)
        ci = np.where(alive, c[i], 0.0)
        cp = np.where(alive, c[i + 1], 0.0)
        wi = np.where(alive, w[i], 0.0)
        R = 10.0 + 3.0 * cm - 14.0 * (ci * ci) - 10.0 * cp
        T = 3.0 * mc - 28.0 * ci
        yl_i = np.where(alive, el[i] - ci, 0.0)
        yh_i = np.where(alive, eh[i] - ci, 0.0)
        t1 = T * yl_i
        t2 = T * yh_i
        s_i = np.maximum(0.0, np.maximum(yl_i, -yh_i))
        f_i = np.maximum(-yl_i, yh_i)
        zabs = np.maximum(np.abs(zlc), np.abs(zhc))
        err_y = 1e-12 * (1.0 + wi + np.abs(R) + np.abs(T) * wi + 3.0 * zabs + 14.0 * wi * wi)
        el[i + 1] = np.maximum(el[i + 1], np.minimum(cp + (R + np.minimum(t1, t2) + 3.0 * zlc - 14.0 * (f_i * f_i) - err_y) * 0.1, BOX_CLIP))
        eh[i + 1] = np.minimum(eh[i + 1], np.maximum(cp + (R + np.maximum(t1, t2) + 3.0 * zhc - 14.0 * (s_i * s_i) + err_y) * 0.1, -BOX_CLIP))
        alive &= (el[i + 1] <= eh[i + 1])

        piv = alive & (np.abs(T) >= 0.25)
        Ts = np.where(piv, T, 1.0)
        mp = np.where(piv, 10.0 / Ts, 0.0)
        err_n = 1e-12 * (1.0 + wi + np.abs(R) + 3.0 * zabs + 14.0 * wi * wi)
        nlo = -R - 3.0 * zhc - err_n
        nhi = -R - 3.0 * zlc + 14.0 * (wi * wi) + err_n
        wipp = np.where(alive, w[i + 1], 0.0)
        qlo = nlo / Ts
        qhi = nhi / Ts
        pad_z = 1e-12 * (np.abs(mp) * wipp + np.abs(qlo) + np.abs(qhi) + 1.0)
        pos = Ts > 0.0
        zlo = np.where(pos, qlo, qhi) - pad_z
        zhi = np.where(pos, qhi, qlo) + pad_z
        ylp = np.where(alive, el[i + 1] - cp, 0.0)
        yhp = np.where(alive, eh[i + 1] - cp, 0.0)
        p1 = mp * ylp
        p2 = mp * yhp
        my_pad = 1e-12 * (np.abs(mp) * wipp + 1.0) + PAD_F
        zlo = np.maximum(zlo, yl_i - np.maximum(p1, p2) - my_pad)
        zhi = np.minimum(zhi, yh_i - np.minimum(p1, p2) + my_pad)
        alive &= (~piv) | (zlo <= zhi)
        mc = np.where(alive, mp, 0.0)
        zlc = np.where(piv & alive, zlo, np.where(alive, yl_i - PAD_F, 0.0))
        zhc = np.where(piv & alive, zhi, np.where(alive, yh_i + PAD_F, 0.0))
        m_arr[i + 1] = mc
        zl_arr[i + 1] = zlc
        zh_arr[i + 1] = zhc

    if not np.any(alive):
        keep_all[:] = False
        return fl[:, :0], fh[:, :0], bs[:, :0], keep_all
    if not np.all(alive):
        alive_idx = alive_idx[alive]
        el = np.ascontiguousarray(el[:, alive])
        eh = np.ascontiguousarray(eh[:, alive])
        c = np.ascontiguousarray(c[:, alive])
        m_arr = np.ascontiguousarray(m_arr[:, alive])
        zl_arr = np.ascontiguousarray(zl_arr[:, alive])
        zh_arr = np.ascontiguousarray(zh_arr[:, alive])
        fl = np.ascontiguousarray(fl[:, alive])
        fh = np.ascontiguousarray(fh[:, alive])
        bs = np.ascontiguousarray(bs[:, alive])
        alive = np.ones(len(alive_idx), dtype=bool)

    for i in range(M - 2, -1, -1):
        mp = m_arr[i + 1]
        ylp = np.where(alive, el[i + 1] - c[i + 1], 0.0)
        yhp = np.where(alive, eh[i + 1] - c[i + 1], 0.0)
        p1 = mp * ylp
        p2 = mp * yhp
        pad = 1e-12 * (np.abs(mp) * np.maximum(np.abs(ylp), np.abs(yhp)) + 1.0) + PAD_F
        el[i] = np.maximum(el[i], np.minimum(c[i] + np.minimum(p1, p2) + zl_arr[i + 1] - pad, BOX_CLIP))
        eh[i] = np.minimum(eh[i], np.maximum(c[i] + np.maximum(p1, p2) + zh_arr[i + 1] + pad, -BOX_CLIP))
        alive &= (el[i] <= eh[i])

    for idx_m, col in enumerate(cols):
        fl[col] = np.maximum(fl[col], el[idx_m])
        fh[col] = np.minimum(fh[col], eh[idx_m])
    alive &= np.all(fl <= fh, axis=0)
    if not np.any(alive):
        keep_all[:] = False
        return fl[:, :0], fh[:, :0], bs[:, :0], keep_all
    if not np.all(alive):
        alive_idx = alive_idx[alive]
        fl = np.ascontiguousarray(fl[:, alive])
        fh = np.ascontiguousarray(fh[:, alive])
        bs = np.ascontiguousarray(bs[:, alive])

    # --- Backward pass ---
    N2 = fl.shape[1]
    alive = np.ones(N2, dtype=bool)
    el = fl[cols]
    eh = fh[cols]
    c = 0.5 * (el + eh)
    w = np.clip(np.maximum(eh - c, c - el), 0.0, 3.0) * UP + PAD_F
    m_arr = np.zeros((M, N2))
    zl_arr = np.zeros((M, N2))
    zh_arr = np.zeros((M, N2))
    mc = np.zeros(N2)
    zlc = np.clip(el[M - 1] - c[M - 1], -3.0, 3.0) - PAD_F
    zhc = np.clip(eh[M - 1] - c[M - 1], -3.0, 3.0) + PAD_F
    m_arr[M - 2] = mc
    zl_arr[M - 2] = zlc
    zh_arr[M - 2] = zhc

    for i in range(M - 2, 0, -1):
        cm = np.where(alive, c[i - 1], 0.0)
        ci = np.where(alive, c[i], 0.0)
        cp = np.where(alive, c[i + 1], 0.0)
        wi = np.where(alive, w[i], 0.0)
        R = 10.0 + 3.0 * cm - 14.0 * (ci * ci) - 10.0 * cp
        T = 10.0 * mc + 28.0 * ci
        yl_i = np.where(alive, el[i] - ci, 0.0)
        yh_i = np.where(alive, eh[i] - ci, 0.0)
        t1 = T * yl_i
        t2 = T * yh_i
        s_i = np.maximum(0.0, np.maximum(yl_i, -yh_i))
        f_i = np.maximum(-yl_i, yh_i)
        zabs = np.maximum(np.abs(zlc), np.abs(zhc))
        err_y = 1e-12 * (1.0 + wi + np.abs(R) + np.abs(T) * wi + 10.0 * zabs + 14.0 * wi * wi)
        el[i - 1] = np.maximum(el[i - 1], np.minimum(cm + (np.minimum(t1, t2) + 10.0 * zlc + 14.0 * (s_i * s_i) - R - err_y) / 3.0, BOX_CLIP))
        eh[i - 1] = np.minimum(eh[i - 1], np.maximum(cm + (np.maximum(t1, t2) + 10.0 * zhc + 14.0 * (f_i * f_i) - R + err_y) / 3.0, -BOX_CLIP))
        alive &= (el[i - 1] <= eh[i - 1])

        piv = alive & (np.abs(T) >= 0.25)
        Ts = np.where(piv, T, 1.0)
        mp = np.where(piv, 3.0 / Ts, 0.0)
        err_n = 1e-12 * (1.0 + wi + np.abs(R) + 10.0 * zabs + 14.0 * wi * wi)
        nlo = R - 10.0 * zhc - 14.0 * (wi * wi) - err_n
        nhi = R - 10.0 * zlc + err_n
        wimp = np.where(alive, w[i - 1], 0.0)
        qlo = nlo / Ts
        qhi = nhi / Ts
        pad_z = 1e-12 * (np.abs(mp) * wimp + np.abs(qlo) + np.abs(qhi) + 1.0)
        pos = Ts > 0.0
        zlo = np.where(pos, qlo, qhi) - pad_z
        zhi = np.where(pos, qhi, qlo) + pad_z
        ylm = np.where(alive, el[i - 1] - cm, 0.0)
        yhm = np.where(alive, eh[i - 1] - cm, 0.0)
        p1 = mp * ylm
        p2 = mp * yhm
        my_pad = 1e-12 * (np.abs(mp) * wimp + 1.0) + PAD_F
        zlo = np.maximum(zlo, yl_i - np.maximum(p1, p2) - my_pad)
        zhi = np.minimum(zhi, yh_i - np.minimum(p1, p2) + my_pad)
        alive &= (~piv) | (zlo <= zhi)
        mc = np.where(alive, mp, 0.0)
        zlc = np.where(piv & alive, zlo, np.where(alive, yl_i - PAD_F, 0.0))
        zhc = np.where(piv & alive, zhi, np.where(alive, yh_i + PAD_F, 0.0))
        m_arr[i - 1] = mc
        zl_arr[i - 1] = zlc
        zh_arr[i - 1] = zhc

    if not np.any(alive):
        keep_all[:] = False
        return fl[:, :0], fh[:, :0], bs[:, :0], keep_all
    if not np.all(alive):
        alive_idx = alive_idx[alive]
        el = np.ascontiguousarray(el[:, alive])
        eh = np.ascontiguousarray(eh[:, alive])
        c = np.ascontiguousarray(c[:, alive])
        m_arr = np.ascontiguousarray(m_arr[:, alive])
        zl_arr = np.ascontiguousarray(zl_arr[:, alive])
        zh_arr = np.ascontiguousarray(zh_arr[:, alive])
        fl = np.ascontiguousarray(fl[:, alive])
        fh = np.ascontiguousarray(fh[:, alive])
        bs = np.ascontiguousarray(bs[:, alive])
        alive = np.ones(len(alive_idx), dtype=bool)

    for i in range(1, M):
        mp = m_arr[i - 1]
        ylm = np.where(alive, el[i - 1] - c[i - 1], 0.0)
        yhm = np.where(alive, eh[i - 1] - c[i - 1], 0.0)
        p1 = mp * ylm
        p2 = mp * yhm
        pad = 1e-12 * (np.abs(mp) * np.maximum(np.abs(ylm), np.abs(yhm)) + 1.0) + PAD_F
        el[i] = np.maximum(el[i], np.minimum(c[i] + np.minimum(p1, p2) + zl_arr[i - 1] - pad, BOX_CLIP))
        eh[i] = np.minimum(eh[i], np.maximum(c[i] + np.maximum(p1, p2) + zh_arr[i - 1] + pad, -BOX_CLIP))
        alive &= (el[i] <= eh[i])

    for idx_m, col in enumerate(cols):
        fl[col] = np.maximum(fl[col], el[idx_m])
        fh[col] = np.minimum(fh[col], eh[idx_m])
    alive &= np.all(fl <= fh, axis=0)
    alive_idx = alive_idx[alive]
    keep_all[:] = False
    keep_all[alive_idx] = True
    return np.ascontiguousarray(fl[:, alive]), np.ascontiguousarray(fh[:, alive]), np.ascontiguousarray(bs[:, alive]), keep_all


def f64_ts_T(fl: np.ndarray, fh: np.ndarray, idx0: int, aL_f: float, aR_f: float, n_periods: int = 2) -> np.ndarray:
    """Cancellation-safe outward-rounded float64 cyclic tangent strip for n_periods full cycles."""
    p, N = fl.shape
    if N == 0:
        return np.ones(0, dtype=bool)
    dL = 2.8 * aL_f
    eL = 0.3 * aL_f * aL_f
    dR = 2.8 / aR_f
    eR = 0.3 / (aR_f * aR_f)
    steps = n_periods * p

    def solve_t(ct, cn, rc):
        ok = np.ones(N, dtype=bool)
        tl = np.full(N, -1.0)
        th = np.full(N, 1.0)
        rc = np.nextafter(rc * UP + PAD_F, np.inf)
        z = np.abs(ct) < 1e-13
        ok &= (~z) | (np.abs(cn) <= rc * UP + 1e-12)
        pos_ = ct >= 1e-13
        if np.any(pos_):
            d = ct[pos_]
            tl[pos_] = np.maximum(tl[pos_], (-rc[pos_] - cn[pos_]) / d - 1e-12)
            th[pos_] = np.minimum(th[pos_], (rc[pos_] - cn[pos_]) / d + 1e-12)
        neg_ = ct <= -1e-13
        if np.any(neg_):
            d = -ct[neg_]
            tl[neg_] = np.maximum(tl[neg_], (cn[neg_] - rc[neg_]) / d - 1e-12)
            th[neg_] = np.minimum(th[neg_], (cn[neg_] + rc[neg_]) / d + 1e-12)
        return ok & (tl <= th), tl, th

    a = np.zeros(N)
    b = np.ones(N)
    cc = np.ones(N)
    for s_i in range(-steps, 0):
        col = (idx0 + s_i) % p
        xm = 0.5 * (fl[col] + fh[col])
        xr = 0.5 * (fh[col] - fl[col]) * UP + PAD_F
        A = b
        B = eL * a + dL * xm * b
        # Cancellation-safe error pad using sum of positive term magnitudes!
        err_c = 1e-12 * (np.abs(b) + eL * np.abs(a) + dL * np.abs(xm * b) + eL * cc + 1.0)
        C = (eL * cc + dL * xr * np.abs(b)) * UP + err_c
        n = np.maximum(np.abs(A), np.abs(B))
        nz = n > 0.0
        ns = np.where(nz, n, 1.0)
        a = np.where(nz, A / ns, 0.0)
        b = np.where(nz, B / ns, 0.0)
        cc = np.minimum(np.where(nz, (C / ns) * UP + 1e-12, 0.0), np.nextafter(np.abs(a) + np.abs(b), np.inf))
    okL, tm1_l, tm1_h = solve_t(b, a, cc)

    a = np.ones(N)
    b = np.zeros(N)
    cc = np.ones(N)
    for s_i in range(steps, 0, -1):
        col = (idx0 + s_i) % p
        xm = 0.5 * (fl[col] + fh[col])
        xr = 0.5 * (fh[col] - fl[col]) * UP + PAD_F
        A = b - dR * xm * a
        B = eR * a
        err_c = 1e-12 * (np.abs(b) + dR * np.abs(xm * a) + eR * np.abs(a) + cc + 1.0)
        C = (cc + dR * xr * np.abs(a)) * UP + err_c
        n = np.maximum(np.abs(A), np.abs(B))
        nz = n > 0.0
        ns = np.where(nz, n, 1.0)
        a = np.where(nz, A / ns, 0.0)
        b = np.where(nz, B / ns, 0.0)
        cc = np.minimum(np.where(nz, (C / ns) * UP + 1e-12, 0.0), np.nextafter(np.abs(a) + np.abs(b), np.inf))
    okR, t1_l, t1_h = solve_t(a, b, cc)

    cL = (3.0 / 28.0) * aL_f
    cR = (5.0 / 14.0) * aR_f
    fl[idx0] = np.maximum(fl[idx0], cL * tm1_l - cR * t1_h - 1e-12)
    fh[idx0] = np.minimum(fh[idx0], cL * tm1_h - cR * t1_l + 1e-12)
    return okL & okR & (fl[idx0] <= fh[idx0])


def dyadic_excludes(bl, bh, max_nodes=512):
    """Discard boxes only by exact interval arithmetic on a fixed binary grid.

    The incoming endpoints are binary64 enclosures. Floating point is used to
    choose a preconditioning matrix; every use of that matrix in the test is exact.
    """
    scale = 1 << 144
    matrix_scale = 1 << 48
    period = len(bl)

    def ceil_div(n, d):
        return -((-n) // d)

    def endpoint(value, upper):
        n, d = float(value).as_integer_ratio()
        return ceil_div(n * scale, d) if upper else (n * scale) // d

    def product_bounds(a, b, l, h):
        corners = (a * l, a * h, b * l, b * h)
        return min(corners), max(corners)

    def trace_excludes(lower, upper):
        # Each column obeys u[k+1] = -(14/5) x[k] u[k] + (3/10) u[k-1].
        col1, prev1 = (scale, scale), (0, 0)
        col2, prev2 = (0, 0), (scale, scale)
        for l, h in zip(lower, upper):
            def next_entry(cur, prev):
                pl, ph = product_bounds(l, h, *cur)
                return ((-28 * ph + 3 * scale * prev[0]) // (10 * scale),
                        ceil_div(-28 * pl + 3 * scale * prev[1], 10 * scale))
            col1, prev1 = next_entry(col1, prev1), col1
            col2, prev2 = next_entry(col2, prev2), col2
        den = 10 ** period
        threshold = scale * (den + (-3) ** period)
        return ((col1[0] + prev2[0]) * den >= threshold or
                (col1[1] + prev2[1]) * den <= -threshold)

    def contract(lower, upper):
        mid = [(l + h) // 2 for l, h in zip(lower, upper)]
        jac = np.zeros((period, period))
        for k, v in enumerate(mid):
            jac[k, (k+1) % period] += 10
            jac[k, (k-1) % period] -= 3
            jac[k, k] += 28 * (v / scale)
        try:
            approximate = np.linalg.inv(jac)
        except np.linalg.LinAlgError:
            return lower, upper
        if not np.isfinite(approximate).all():
            return lower, upper
        # Symmetric dyadic secant bound. All entries of Y, m, d, and the
        # matrix arithmetic below are Python integers; NumPy only schedules them.
        y = np.array([[round(float(e) * matrix_scale) for e in row]
                      for row in approximate], dtype=object)
        m = np.array(mid, dtype=object)
        radius = np.array([max(mk-lo, hi-mk) for lo, hi, mk in zip(lower, upper, mid)],
                          dtype=object)
        f = (10 * np.roll(m, -1) - 3 * np.roll(m, 1) - 10 * scale) * scale + 14 * m * m
        divisor = matrix_scale * scale
        base = m * divisor - y @ f
        residual = (matrix_scale * np.eye(period, dtype=object) - 10 * np.roll(y, 1, axis=1)
                    + 3 * np.roll(y, -1, axis=1)) * scale - 28 * y * m
        spread = np.abs(residual) @ radius + 14 * (np.abs(y) @ (radius * radius))
        lo_out = [max(lo, int(value) // divisor) for lo, value in zip(lower, base-spread)]
        hi_out = [min(hi, ceil_div(int(value), divisor)) for hi, value in zip(upper, base+spread)]
        if any(lo > hi for lo, hi in zip(lo_out, hi_out)):
            return None
        return lo_out, hi_out

    stack = [([endpoint(v, False) for v in bl], [endpoint(v, True) for v in bh])]
    visited = 0
    while stack:
        lower, upper = stack.pop()
        visited += 1
        if visited > max_nodes:
            return False
        for _ in range(8):
            if trace_excludes(lower, upper):
                break
            old_width = max(h-l for l, h in zip(lower, upper))
            result = contract(lower, upper)
            if result is None:
                break
            lower, upper = result
            widths = [h-l for l, h in zip(lower, upper)]
            if max(widths) * 2 <= old_width and max(widths) > 1:
                continue
            if trace_excludes(lower, upper):
                break
            k = max(range(period), key=widths.__getitem__)
            if widths[k] < 2:
                return False
            middle = (lower[k] + upper[k]) // 2
            left_upper, right_lower = upper.copy(), lower.copy()
            left_upper[k] = right_lower[k] = middle
            stack.extend(((lower, left_upper), (right_lower, upper)))
            break
        else:
            # A whole contraction block shrank the box. Finish that same box.
            stack.append((lower, upper))
    return True


def eliminate_batch_union(fl: np.ndarray, fh: np.ndarray, bs: np.ndarray, inA: np.ndarray, inB: np.ndarray, idx0: int):
    """Eliminate a batch of period-p union boxes down to ZERO, returning (remaining, iv_calls)."""
    p, N = fl.shape
    if N == 0:
        return 0, 0
    if p <= 5:
        rem = 0
        iv_c = 0
        for mask_b, aL, aR in [(inA, Fraction(11, 6), Fraction(3, 4)), (inB, Fraction(4, 3), Fraction(1, 1))]:
            for j in np.flatnonzero(mask_b):
                iv_c += 1
                if not dyadic_excludes(fl[:, j], fh[:, j]):
                    rem += 1
        return rem, iv_c

    # Pass 1: band-independent cyclic arc + relax + single-band covering tangent strip
    fl, fh, bs, ok = f64_arc_fast_fwd_bwd_T(fl, fh, bs, idx0, W_wrap=4)
    inA, inB = inA[ok], inB[ok]
    if fl.shape[1] == 0:
        return 0, 0
    ok = f64_relax_cyclic_T(fl, fh, bs, 1)
    fl = np.ascontiguousarray(fl[:, ok])
    fh = np.ascontiguousarray(fh[:, ok])
    bs = np.ascontiguousarray(bs[:, ok])
    inA, inB = inA[ok], inB[ok]
    if fl.shape[1] == 0:
        return 0, 0
    ok = f64_ts_T(fl, fh, idx0, 11.0 / 6.0, 1.0, n_periods=1)
    fl = np.ascontiguousarray(fl[:, ok])
    fh = np.ascontiguousarray(fh[:, ok])
    bs = np.ascontiguousarray(bs[:, ok])
    inA, inB = inA[ok], inB[ok]
    if fl.shape[1] == 0:
        return 0, 0
    ok = f64_relax_cyclic_T(fl, fh, bs, 1)
    fl = np.ascontiguousarray(fl[:, ok])
    fh = np.ascontiguousarray(fh[:, ok])
    bs = np.ascontiguousarray(bs[:, ok])
    inA, inB = inA[ok], inB[ok]
    if fl.shape[1] == 0:
        return 0, 0

    # Pass 2: band-specific contraction + vectorized bisection + 144-bit dyadic finisher
    rem_tot = 0
    iv_calls = 0
    for mask_b, aL, aR in [(inA, Fraction(11, 6), Fraction(3, 4)), (inB, Fraction(4, 3), Fraction(1, 1))]:
        if not np.any(mask_b):
            continue
        aLf, aRf = float(aL), float(aR)
        bf_l = np.ascontiguousarray(fl[:, mask_b])
        bf_h = np.ascontiguousarray(fh[:, mask_b])
        bb = np.ascontiguousarray(bs[:, mask_b])
        for _ in range(2):
            bf_l, bf_h, bb, _ = f64_arc_fast_fwd_bwd_T(bf_l, bf_h, bb, idx0, W_wrap=10)
            if bf_l.shape[1] == 0:
                break
            ok = f64_relax_cyclic_T(bf_l, bf_h, bb, 1)
            bf_l = np.ascontiguousarray(bf_l[:, ok])
            bf_h = np.ascontiguousarray(bf_h[:, ok])
            bb = np.ascontiguousarray(bb[:, ok])
            if bf_l.shape[1] == 0:
                break
            ok = f64_ts_T(bf_l, bf_h, idx0, aLf, aRf, n_periods=3)
            bf_l = np.ascontiguousarray(bf_l[:, ok])
            bf_h = np.ascontiguousarray(bf_h[:, ok])
            bb = np.ascontiguousarray(bb[:, ok])
            if bf_l.shape[1] == 0:
                break
            ok = f64_relax_cyclic_T(bf_l, bf_h, bb, 1)
            bf_l = np.ascontiguousarray(bf_l[:, ok])
            bf_h = np.ascontiguousarray(bf_h[:, ok])
            bb = np.ascontiguousarray(bb[:, ok])
        depth = 0
        while bf_l.shape[1] > 0 and depth < 8 and bf_l.shape[1] < 2048:
            # Hand boxes already near float64 floor (< 1e-8) straight to 144-bit dyadics!
            max_ws = np.max(bf_h - bf_l, axis=0)
            tiny = max_ws < 1e-8
            if np.any(tiny):
                for j in np.flatnonzero(tiny):
                    iv_calls += 1
                    if not dyadic_excludes(bf_l[:, j], bf_h[:, j]):
                        rem_tot += 1
                keep = ~tiny
                bf_l = np.ascontiguousarray(bf_l[:, keep])
                bf_h = np.ascontiguousarray(bf_h[:, keep])
                bb = np.ascontiguousarray(bb[:, keep])
                if bf_l.shape[1] == 0:
                    break
            depth += 1
            w0 = bf_h[idx0] - bf_l[idx0]
            bc = np.where(w0 > 1e-4, idx0, np.argmax(bf_h - bf_l, axis=0))
            cols_i = np.arange(bf_l.shape[1])
            mid = 0.5 * (bf_l[bc, cols_i] + bf_h[bc, cols_i])
            fl1 = bf_l.copy()
            fh1 = bf_h.copy()
            fh1[bc, cols_i] = mid
            fl2 = bf_l.copy()
            fh2 = bf_h.copy()
            fl2[bc, cols_i] = mid
            bf_l = np.ascontiguousarray(np.hstack([fl1, fl2]))
            bf_h = np.ascontiguousarray(np.hstack([fh1, fh2]))
            bb = np.ascontiguousarray(np.hstack([bb, bb]))
            bf_l, bf_h, bb, _ = f64_arc_fast_fwd_bwd_T(bf_l, bf_h, bb, idx0, W_wrap=10)
            if bf_l.shape[1] == 0:
                break
            ok = f64_relax_cyclic_T(bf_l, bf_h, bb, 1)
            bf_l = np.ascontiguousarray(bf_l[:, ok])
            bf_h = np.ascontiguousarray(bf_h[:, ok])
            bb = np.ascontiguousarray(bb[:, ok])
            if bf_l.shape[1] == 0:
                break
            ok = f64_ts_T(bf_l, bf_h, idx0, aLf, aRf, n_periods=4)
            bf_l = np.ascontiguousarray(bf_l[:, ok])
            bf_h = np.ascontiguousarray(bf_h[:, ok])
            bb = np.ascontiguousarray(bb[:, ok])
            if bf_l.shape[1] == 0:
                break
            ok = f64_relax_cyclic_T(bf_l, bf_h, bb, 1)
            bf_l = np.ascontiguousarray(bf_l[:, ok])
            bf_h = np.ascontiguousarray(bf_h[:, ok])
            bb = np.ascontiguousarray(bb[:, ok])
        for j in range(bf_l.shape[1]):
            iv_calls += 1
            if not dyadic_excludes(bf_l[:, j], bf_h[:, j]):
                rem_tot += 1
    return rem_tot, iv_calls


def compatible_seams(rows, words, gap, bounds_lo, bounds_hi, ordinary_index, ordinary_lo, ordinary_hi):
    """Intersect two ordinary 20-symbol windows with the ends of the marked block.

    Relative to the first gap symbol (offset 0), use windows [-10, 9]
    and [gap-10, gap+9]. Ten coordinates in each already belong to the
    marked block. A genuine orbit lies in both boxes on every shared coordinate.
    """
    window_mask = (1 << 20) - 1
    left = ordinary_index[(words >> (gap + 9)) & window_mask]
    right = ordinary_index[(words >> 9) & window_mask]
    valid = (left >= 0) & (right >= 0)
    rows, words, left, right = rows[valid], words[valid], left[valid], right[valid]
    for depth in (0, 3, 6, 9, 1, 4, 7, 2, 5, 8):
        if not len(rows):
            break
        # The last known coordinate, then the first known coordinate across the gap.
        li, ri = 9 - depth, 10 + depth
        lf, rf = bounds_lo.shape[1] - 1 - depth, depth
        valid = ((bounds_lo[rows, lf] <= ordinary_hi[left, li])
                 & (bounds_hi[rows, lf] >= ordinary_lo[left, li])
                 & (bounds_lo[rows, rf] <= ordinary_hi[right, ri])
                 & (bounds_hi[rows, rf] >= ordinary_lo[right, ri]))
        rows, words, left, right = rows[valid], words[valid], left[valid], right[valid]
    return rows, words


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    t0 = time.time()
    print(f"[henon-sink] Building exact int64 W=18 & W=20 admissible word tables (D={D})...", file=sys.stderr, flush=True)
    t18, t20 = build_ord_tables()
    ord20_bits, ord20_xl, ord20_xh, _ = t20
    adm20 = np.zeros(1 << 20, dtype=bool)
    adm20[ord20_bits] = True
    MASK20 = (1 << 20) - 1
    ord20_idx = np.full(1 << 20, -1, dtype=np.int32)
    ord20_idx[ord20_bits] = np.arange(len(ord20_bits), dtype=np.int32)
    print(f"[henon-sink] W=18: {len(t18[0]):,} words | W=20: {len(ord20_bits):,} words ({time.time() - t0:.2f}s)", file=sys.stderr, flush=True)

    L0, R0, V_len = 11, 13, 24
    t_r = time.time()
    c_words, wU, xlU, xhU, sU, inA_U, inB_U = build_right_union(t18, L0=L0, R0=R0, V_len=V_len)
    M_R = sU.shape[1]
    NU = len(wU)
    assert M_R == L0 + R0 + 1 + V_len == 49
    print(f"[henon-sink] Exact int64 UNION M_R={M_R}: {NU:,} unique words (central={len(c_words)}) in {time.time() - t_r:.2f}s", file=sys.stderr, flush=True)

    invD = 1.0 / D
    tot_cand = 0
    tot_iv = 0

    # --- Case 1: 1 <= p <= M_R (direct cyclic fold of M_R=49 union boxes) ---
    t_small = time.time()
    for p in range(1, M_R + 1):
        # Bit-periodicity check on M_R bits: s[k] == s[k + p] for all 0 <= k < M_R - p
        if p < M_R:
            ok = np.all(sU[:, :M_R - p] == sU[:, p:], axis=1)
        else:
            ok = np.ones(NU, dtype=bool)
        if not np.any(ok):
            continue
        idx_ok = np.flatnonzero(ok)
        # Fold coordinates modulo p (exact integer intersection)
        nb = len(idx_ok)
        fxl = np.full((nb, p), X_MIN, dtype=np.int64)
        fxh = np.full((nb, p), X_MAX, dtype=np.int64)
        fs = sU[idx_ok, :p].copy()
        for k in range(M_R):
            col = k % p
            fxl[:, col] = np.maximum(fxl[:, col], xlU[idx_ok, k])
            fxh[:, col] = np.minimum(fxh[:, col], xhU[idx_ok, k])
        ok2 = np.all(fxl <= fxh, axis=1)
        if not np.any(ok2):
            continue
        idx_ok = idx_ok[ok2]
        fxl, fxh, fs = fxl[ok2], fxh[ok2], fs[ok2]
        # Cyclic W=20 admissibility check across seam
        nb = len(idx_ok)
        # Build length-(p + 19) cyclic sign stream for each surviving word
        ok3 = np.ones(nb, dtype=bool)
        win = np.zeros(nb, dtype=np.int64)
        for step in range(p + 19):
            win = ((win << 1) | (fs[:, step % p] == 1).astype(np.int64)) & MASK20
            if step >= 19:
                ok3 &= adm20[win]
        if not np.any(ok3):
            continue
        idx_ok = idx_ok[ok3]
        fxl, fxh, fs = fxl[ok3], fxh[ok3], fs[ok3]
        tot_cand += len(idx_ok)
        fl = np.ascontiguousarray(fxl.T * invD - 1e-14)
        fh = np.ascontiguousarray(fxh.T * invD + 1e-14)
        bs = np.ascontiguousarray(fs.T)
        rem, ivc = eliminate_batch_union(fl, fh, bs, inA_U[idx_ok], inB_U[idx_ok], L0 % p)
        tot_iv += ivc
        assert rem == 0, f"Period p={p} left {rem} unresolved boxes!"
    print(f"[henon-sink] Excluded all 1 <= p <= {M_R} ({tot_cand:,} folded cand, dyadic={tot_iv}) in {time.time() - t_small:.2f}s", file=sys.stderr, flush=True)

    # --- Case 2: M_R + 1 <= p <= P_MAX (pure-bitmask LEFT |U|=21 + RIGHT M_R=49 MITM) ---
    U_LEN = 21
    assert 0 < P_MAX - M_R <= U_LEN - 2
    t_u = time.time()
    cid = np.arange(len(c_words), dtype=np.int32)
    top19 = (c_words >> 6).astype(np.int64)
    u_bits = np.zeros(len(c_words), dtype=np.int64)
    for step in range(U_LEN):
        k0 = top19
        k1 = (1 << 19) | top19
        ok0 = adm20[k0]
        ok1 = adm20[k1]
        cid = np.concatenate([cid[ok0], cid[ok1]])
        top19 = np.concatenate([k0[ok0] >> 1, k1[ok1] >> 1])
        u_bits = np.concatenate([u_bits[ok0], u_bits[ok1] | (1 << step)])
    # Sort the whole symbolic key once. Every shorter overlap is a prefix
    # of this same nonnegative packed key, with G free trailing bits.
    sorted_words = (c_words[cid] << U_LEN) | u_bits
    del cid, top19, u_bits
    sorted_words.sort()
    extension_mask = (1 << U_LEN) - 1
    r_c = wU >> (M_R - 25)
    print(f"[henon-sink] Built pure-bitmask LEFT |U|={U_LEN}: {len(sorted_words):,} words in {time.time() - t_u:.2f}s", file=sys.stderr, flush=True)

    BS = 8192
    R_CHUNK = 384
    for p in range(M_R + 1, P_MAX + 1):
        tp = time.time()
        G = p - M_R
        m = U_LEN - G
        mask_m = (1 << m) - 1
        key_r = (r_c << m) | (wU & mask_m)

        n_seam_p = 0
        iv_p = 0
        for r_st in range(0, NU, R_CHUNK):
            r_en = min(r_st + R_CHUNK, NU)
            kr_c = key_r[r_st:r_en]
            lo = np.searchsorted(sorted_words, kr_c << G, side="left")
            hi = np.searchsorted(sorted_words, (kr_c + 1) << G, side="left")
            counts = hi - lo
            tot = int(np.sum(counts))
            if tot == 0:
                continue
            r_idx = np.repeat(np.arange(r_st, r_en, dtype=np.int32), counts)
            offsets = np.arange(tot, dtype=np.int64) - np.repeat(np.cumsum(counts) - counts, counts)
            uu = sorted_words[np.repeat(lo, counts) + offsets] & extension_mask
            stream = (((wU[r_idx] >> m) & ((1 << 19) - 1)) << U_LEN) | uu
            alive = np.ones(tot, dtype=bool)
            for k in range(G):
                alive &= adm20[(stream >> k) & MASK20]
            r_idx = r_idx[alive]
            stream = stream[alive]
            if len(r_idx) == 0:
                continue
            full_s = (stream << 19) | ((r_c[r_idx] >> 6) & ((1 << 19) - 1))
            r_idx, full_s = compatible_seams(r_idx, full_s, G, xlU, xhU, ord20_idx, ord20_xl, ord20_xh)
            n_seam_p += len(r_idx)
            for st in range(0, len(r_idx), BS):
                en = min(st + BS, len(r_idx))
                ri = r_idx[st:en]
                fs = full_s[st:en]
                nb = en - st
                fl = np.empty((p, nb), dtype=np.float64)
                fh = np.empty((p, nb), dtype=np.float64)
                bs = np.empty((p, nb), dtype=np.int8)
                fl[:M_R] = xlU[ri].T * invD - 1e-14
                fh[:M_R] = xhU[ri].T * invD + 1e-14
                bs[:M_R] = sU[ri].T
                for j in range(G):
                    pos = 19 + G - 1 - j
                    idx20 = ord20_idx[(fs >> (pos - 10)) & MASK20]
                    if np.any(idx20 < 0):
                        raise ArithmeticError("A retained seam lacks its enclosing window")
                    fl[M_R + j] = ord20_xl[idx20, 9] * invD - 1e-14
                    fh[M_R + j] = ord20_xh[idx20, 9] * invD + 1e-14
                    bs[M_R + j] = np.where((fs >> pos) & 1, 1, -1).astype(np.int8)
                rem, ivc = eliminate_batch_union(fl, fh, bs, inA_U[ri], inB_U[ri], L0)
                iv_p += ivc
                assert rem == 0, f"Period p={p} left {rem} unresolved boxes!"
        tot_cand += n_seam_p
        tot_iv += iv_p
        if p >= 50:
            dt = time.time() - tp
            print(f"[henon-sink] p={p:2d} (G={G:2d}, m={m:2d}): {n_seam_p:9,d} seam cand -> 0 remaining (dyadic={iv_p:3d}, {dt:5.2f}s)", file=sys.stderr, flush=True)

    elapsed = time.time() - t0
    print(f"[henon-sink] CERTIFIED: NO attracting periodic orbit of period 1 <= p <= {P_MAX} in Q! Total cand={tot_cand:,}, dyadic={tot_iv}, elapsed={elapsed:.2f}s", file=sys.stderr, flush=True)
    print(json.dumps({"interval": ["0", f"1/{P_MAX + 1}"]}))


if __name__ == "__main__":
    main()

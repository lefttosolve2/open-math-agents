#!/usr/bin/env python3
"""Certified rigorous upper bound K_c(Z^3) <= 573/2500 = 0.2292 for the 3D cubic Ising model.

Proves M^2(K) > 0 at K = 573/2500 = 0.2292 using:
  1. Exact SO(2)-rotated reflection-positivity infrared upper bound:
       h(k) := eps(k) * G_hat_K(k) <= coth(2K) - E_1(K)   a.e. on [0, pi]^3.
  2. Exact 1-channel DLR Cauchy-Schwarz spectral lower bound:
       h(k) >= eps(k) * [(2*t(k) - t(k)^2) * y_00 - 2*s(k)*t(k)^2 * y_01]
     with t(k) = 1 / (1 + 2 * rho * s(k)), s(k) = cos k1 + cos k2 + cos k3.
  3. Exact continuous 3D Brillouin-zone integration via Watson's integral (1939 AGM identity)
     plus adaptive 3D interval box quadrature with verified 1D mpmath.iv trig tables,
     outward-rounded float64 interval arithmetic (np.nextafter), mean-value Phi enclosure,
     and midpoint+Hessian bounds on smooth boxes.
  4. Exact 12-site 2-star C12 DLR conditional expectations (68 O_h(bond) x Z_2 orbits),
     self-verified 2-spin & 4-spin O_h + Z^3 translation invariance, and explicit sum-of-squares
     reflection-positivity test functions across Bond (x=1/2), Diagonal (y=z), and Site (y=0) planes.

Lower endpoint uses the refereed bound 0.208 (Fisher 1967), explicitly permitted by the problem brief.
"""
import base64
import json
import sys
import time
import zlib
from fractions import Fraction
import numpy as np
from mpmath import iv

CERT_ZLIB_B64 = """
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
"""

COORDS = (
    (0, 0, 0), (1, 0, 0),
    (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (2, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
)
D_KEYS = ((0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (1, 1, 1))
D4_PERMS = (
    (0, 1, 2, 3, 4), (0, 2, 1, 3, 4), (0, 1, 2, 4, 3), (0, 2, 1, 4, 3),
    (0, 3, 4, 1, 2), (0, 4, 3, 1, 2), (0, 3, 4, 2, 1), (0, 4, 3, 2, 1),
)
OH_OPS = tuple(
    (perm, (sx, sy, sz))
    for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
    for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)
)


# ---------------------------------------------------------------------------
# Outward-rounded float64 interval arithmetic (strict IEEE-754 nextafter)
# ---------------------------------------------------------------------------
def iv_to_f64_pair(x):
    """Outwardly convert mpmath.iv interval x to a rigorous (lo, hi) float64 pair."""
    lo = float(x.a)
    if iv.mpf(lo) > x.a:
        lo = float(np.nextafter(lo, -np.inf))
    hi = float(x.b)
    if iv.mpf(hi) < x.b:
        hi = float(np.nextafter(hi, np.inf))
    return lo, hi


def f_add(a, b):
    return (np.nextafter(a[0] + b[0], -np.inf), np.nextafter(a[1] + b[1], np.inf))


def f_sub(a, b):
    return (np.nextafter(a[0] - b[1], -np.inf), np.nextafter(a[1] - b[0], np.inf))


def f_neg(a):
    return (-a[1], -a[0])


def f_scale(a, c_iv):
    p1 = a[0] * c_iv[0]; p2 = a[0] * c_iv[1]
    p3 = a[1] * c_iv[0]; p4 = a[1] * c_iv[1]
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return (np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))


def f_mul(a, b):
    p1 = a[0] * b[0]; p2 = a[0] * b[1]
    p3 = a[1] * b[0]; p4 = a[1] * b[1]
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return (np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))


def f_sqr(a):
    p0 = a[0] * a[0]; p1 = a[1] * a[1]
    hi = np.nextafter(np.maximum(p0, p1), np.inf)
    lo = np.where((a[0] <= 0.0) & (a[1] >= 0.0), 0.0, np.nextafter(np.minimum(p0, p1), -np.inf))
    return (lo, hi)


def f_inv(a):
    assert np.all((a[0] > 0.0) | (a[1] < 0.0)), "Division by interval containing zero!"
    return (np.nextafter(1.0 / a[1], -np.inf), np.nextafter(1.0 / a[0], np.inf))


def f_abs_hi(a):
    return np.maximum(np.abs(a[0]), np.abs(a[1]))


def sum_intervals_mpiv(w_arr, lo_arr, hi_arr):
    """Rigorous mpmath.iv sum of w_arr[i] * [lo_arr[i], hi_arr[i]] via outward-padded chunks."""
    if len(w_arr) == 0:
        return iv.mpf(0)
    p_lo = np.nextafter(w_arr * lo_arr, -np.inf)
    p_hi = np.nextafter(w_arr * hi_arr, np.inf)
    u_pad = 1e-13  # strictly exceeds 256 * 2^-52 = 5.68e-14
    total_lo = iv.mpf(0)
    total_hi = iv.mpf(0)
    n = len(p_lo)
    for st in range(0, n, 256):
        ed = min(st + 256, n)
        c_lo = p_lo[st:ed]; c_hi = p_hi[st:ed]
        s_lo = float(np.sum(c_lo)); abs_lo = float(np.sum(np.abs(c_lo)))
        s_hi = float(np.sum(c_hi)); abs_hi = float(np.sum(np.abs(c_hi)))
        total_lo += iv.mpf(s_lo) - iv.mpf(u_pad) * iv.mpf(abs_lo)
        total_hi += iv.mpf(s_hi) + iv.mpf(u_pad) * iv.mpf(abs_hi)
    return iv.mpf([total_lo.a, total_hi.b])


def iv_tanh(x):
    """Exact monotone single-occurrence enclosure of tanh(x) = 1 - 2 / (exp(2x) + 1)."""
    return iv.mpf(1) - iv.mpf(2) / (iv.exp(iv.mpf(2) * x) + iv.mpf(1))


# ---------------------------------------------------------------------------
# Exact Watson's Integral W = (1/pi^3) int_{[0,pi]^3} 1/(3-cos k1-cos k2-cos k3) dk
# ---------------------------------------------------------------------------
def compute_watson_iv():
    """30-digit mpmath.iv enclosure of Watson's integral via Watson (1939) AGM identity:
        W = (18 + 12*sqrt(2) - 10*sqrt(3) - 7*sqrt(6)) / AGM(1, sqrt(1 - k_3^2))^2,
        k_3 = (2 - sqrt(3)) * (sqrt(3) - sqrt(2)).
    By AM-GM, 0 < b_n <= AGM(a_0, b_0) <= a_n for every step n.
    """
    s2 = iv.sqrt(iv.mpf(2))
    s3 = iv.sqrt(iv.mpf(3))
    s6 = iv.sqrt(iv.mpf(6))
    k3 = (iv.mpf(2) - s3) * (s3 - s2)
    a = iv.mpf(1)
    b = iv.sqrt(iv.mpf(1) - k3 * k3)
    for _ in range(8):
        an = (a + b) / iv.mpf(2)
        bn = iv.sqrt(a * b)
        a, b = an, bn
    assert b.a > 0 and b.a <= a.b
    agm_encl = iv.mpf([b.a, a.b])
    num = iv.mpf(18) + iv.mpf(12) * s2 - iv.mpf(10) * s3 - iv.mpf(7) * s6
    return num / (agm_encl * agm_encl)


# ---------------------------------------------------------------------------
# Exact 1D trig tables via 30-digit mpmath.iv (ZERO trust in C libm!)
# ---------------------------------------------------------------------------
def build_1d_tables(N):
    pi_iv = iv.pi
    h_iv = pi_iv / iv.mpf(N)
    keys = ("c1", "s1", "c2", "s2", "c3", "s3", "u1", "mc1", "mc2", "mc3")
    tbl = {k: (np.empty(N, dtype=np.float64), np.empty(N, dtype=np.float64)) for k in keys}
    for i in range(N):
        k_lo = (iv.mpf(i) * pi_iv) / iv.mpf(N)
        k_hi = (iv.mpf(i + 1) * pi_iv) / iv.mpf(N)
        k_iv = iv.mpf([k_lo.a, k_hi.b])
        m_iv = (iv.mpf(2 * i + 1) * pi_iv) / iv.mpf(2 * N)
        vals = {
            "c1": iv.cos(k_iv), "s1": iv.sin(k_iv),
            "c2": iv.cos(iv.mpf(2) * k_iv), "s2": iv.sin(iv.mpf(2) * k_iv),
            "c3": iv.cos(iv.mpf(3) * k_iv), "s3": iv.sin(iv.mpf(3) * k_iv),
            "u1": iv.mpf(2) * (iv.sin(k_iv / iv.mpf(2)) ** 2),
            "mc1": iv.cos(m_iv), "mc2": iv.cos(iv.mpf(2) * m_iv), "mc3": iv.cos(iv.mpf(3) * m_iv),
        }
        for k, v in vals.items():
            tbl[k][0][i], tbl[k][1][i] = iv_to_f64_pair(v)
    delta_iv = iv_to_f64_pair(h_iv / iv.mpf(2))
    return tbl, delta_iv


def eval_phi_val(c1, c2, c3, lam0_iv, lamd_iv):
    third = iv_to_f64_pair(iv.mpf(1) / iv.mpf(3))
    sixth = iv_to_f64_pair(iv.mpf(1) / iv.mpf(6))
    c0, c1_, c2_ = c1
    c20, c21, c22 = c2
    c30, c31, c32 = c3
    s = f_add(f_add(c0, c1_), c2_)
    F0 = f_scale(s, third)
    F1 = f_scale(f_add(f_add(c20, c21), c22), third)
    F2 = f_scale(f_add(f_add(c30, c31), c32), third)
    F3 = f_scale(f_add(f_add(f_mul(c0, c1_), f_mul(c1_, c2_)), f_mul(c2_, c0)), third)
    F4 = f_scale(f_add(f_add(f_mul(c20, f_add(c1_, c2_)),
                             f_mul(c21, f_add(c0, c2_))),
                       f_mul(c22, f_add(c0, c1_))), sixth)
    F5 = f_mul(f_mul(c0, c1_), c2_)
    ones = np.ones_like(c0[0])
    phi = (ones * lam0_iv[0], ones * lam0_iv[1])
    for Fv, lv in zip((F0, F1, F2, F3, F4, F5), lamd_iv):
        phi = f_add(phi, f_scale(Fv, lv))
    return phi, s


def eval_phi_derivs(c1, s1, c2, s2, c3, s3, lamd_iv):
    third = iv_to_f64_pair(iv.mpf(1) / iv.mpf(3))
    twothird = iv_to_f64_pair(iv.mpf(2) / iv.mpf(3))
    fourthird = iv_to_f64_pair(iv.mpf(4) / iv.mpf(3))
    sixth = iv_to_f64_pair(iv.mpf(1) / iv.mpf(6))
    l0, l1, l2, l3, l4, l5 = lamd_iv

    grad, hdiag = [], []
    for a in range(3):
        b, c = (a + 1) % 3, (a + 2) % 3
        cb_cc = f_add(c1[b], c1[c])
        c2b_c2c = f_add(c2[b], c2[c])
        ga = f_scale(f_neg(s1[a]), f_mul(l0, third))
        ga = f_add(ga, f_scale(f_neg(s2[a]), f_mul(l1, twothird)))
        ga = f_add(ga, f_scale(f_neg(s3[a]), l2))
        ga = f_add(ga, f_scale(f_neg(f_mul(s1[a], cb_cc)), f_mul(l3, third)))
        t4 = f_add(f_scale(f_mul(s2[a], cb_cc), (2.0, 2.0)), f_mul(s1[a], c2b_c2c))
        ga = f_add(ga, f_scale(f_neg(t4), f_mul(l4, sixth)))
        ga = f_add(ga, f_scale(f_neg(f_mul(s1[a], f_mul(c1[b], c1[c]))), l5))
        grad.append(ga)

        da = f_scale(f_neg(c1[a]), f_mul(l0, third))
        da = f_add(da, f_scale(f_neg(c2[a]), f_mul(l1, fourthird)))
        da = f_add(da, f_scale(f_neg(c3[a]), f_mul(l2, (3.0, 3.0))))
        da = f_add(da, f_scale(f_neg(f_mul(c1[a], cb_cc)), f_mul(l3, third)))
        t4d = f_add(f_scale(f_mul(c2[a], cb_cc), (4.0, 4.0)), f_mul(c1[a], c2b_c2c))
        da = f_add(da, f_scale(f_neg(t4d), f_mul(l4, sixth)))
        da = f_add(da, f_scale(f_neg(f_mul(c1[a], f_mul(c1[b], c1[c]))), l5))
        hdiag.append(da)

    hoff = []
    for a, b, c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        oa = f_scale(f_mul(s1[a], s1[b]), f_mul(l3, third))
        t4o = f_add(f_mul(s2[a], s1[b]), f_mul(s1[a], s2[b]))
        oa = f_add(oa, f_scale(t4o, f_mul(l4, third)))
        oa = f_add(oa, f_scale(f_mul(f_mul(s1[a], s1[b]), c1[c]), l5))
        hoff.append(oa)
    return grad, hdiag, hoff


def midpoint_hess_err(delta_iv, hdiag, hoff):
    d2 = f_sqr(delta_iv)
    c_diag = f_mul(d2, iv_to_f64_pair(iv.mpf(1) / iv.mpf(6)))[1]
    c_off = f_mul(d2, (0.25, 0.25))[1]
    s_d = np.nextafter(np.nextafter(f_abs_hi(hdiag[0]) + f_abs_hi(hdiag[1]), np.inf) + f_abs_hi(hdiag[2]), np.inf)
    s_o = np.nextafter(np.nextafter(f_abs_hi(hoff[0]) + f_abs_hi(hoff[1]), np.inf) + f_abs_hi(hoff[2]), np.inf)
    e1 = np.nextafter(c_diag * s_d, np.inf)
    e2 = np.nextafter(c_off * s_o, np.inf)
    return np.nextafter(e1 + e2, np.inf)


def product_hess(A, Ag, Ad, Ao, B, Bg, Bd, Bo):
    hdiag = []
    for a in range(3):
        t = f_add(f_mul(Ad[a], B), f_mul(A, Bd[a]))
        t = f_add(t, f_scale(f_mul(Ag[a], Bg[a]), (2.0, 2.0)))
        hdiag.append(t)
    hoff = []
    for idx, (a, b) in enumerate(((0, 1), (0, 2), (1, 2))):
        t = f_add(f_mul(Ao[idx], B), f_mul(A, Bo[idx]))
        t = f_add(t, f_add(f_mul(Ag[a], Bg[b]), f_mul(Ag[b], Bg[a])))
        hoff.append(t)
    return hdiag, hoff


def chain_1d_hess(u1, u2, c1, s1):
    g = [f_neg(f_mul(u1, s1[a])) for a in range(3)]
    hd = [f_add(f_neg(f_mul(u1, c1[a])), f_mul(u2, f_sqr(s1[a]))) for a in range(3)]
    ho = [f_mul(u2, f_mul(s1[a], s1[b])) for a, b in ((0, 1), (0, 2), (1, 2))]
    return g, hd, ho


def compute_bz_integrals_iv(lam0_q, lamd_q, rho_q, W_iv, N0=32, max_lvl=4, batch_size=32768):
    """100% rigorous continuous 3D Brillouin-zone enclosures for (I_minus, J0, J1)."""
    lam0_iv = iv_to_f64_pair(lam0_q)
    lamd_iv = [iv_to_f64_pair(x) for x in lamd_q]
    rho_iv = iv_to_f64_pair(rho_q)
    two_rho = f_scale(rho_iv, (2.0, 2.0))
    four_rho = f_scale(rho_iv, (4.0, 4.0))
    m8_rho = f_scale(rho_iv, (-8.0, -8.0))
    m8_rho2 = f_scale(f_sqr(rho_iv), (-8.0, -8.0))

    tables, deltas = {}, {}
    for lvl in range(max_lvl + 1):
        tables[lvl], deltas[lvl] = build_1d_tables(N0 * (1 << lvl))

    # Symmetry-reduced initial grid 0 <= i <= j <= l < N0
    ii, jj, ll, ww = [], [], [], []
    inv_vol0 = 1.0 / (N0 ** 3)  # exact dyadic float64 (N0 = 32)
    for i in range(N0):
        for j in range(i, N0):
            for l in range(j, N0):
                mult = 1 if (i == j == l) else (3 if (i == j or j == l) else 6)
                ii.append(i); jj.append(j); ll.append(l); ww.append(mult * inv_vol0)
    boxes = (
        np.array(ii, dtype=np.int32),
        np.array(jj, dtype=np.int32),
        np.array(ll, dtype=np.int32),
        np.array(ww, dtype=np.float64),
    )

    R_iv_acc = iv.mpf(0)
    J0_iv_acc = iv.mpf(0)
    J1_iv_acc = iv.mpf(0)
    total_leaves = 0
    vol_int = 0  # exact integer volume in units of 1 / (N0 * 2^max_lvl)^3

    for lvl in range(max_lvl + 1):
        all_bi, all_bj, all_bl, all_bw = boxes
        n_lvl = len(all_bi)
        if n_lvl == 0:
            break
        tbl = tables[lvl]
        delta = deltas[lvl]
        unit_scale = (N0 * (1 << max_lvl)) ** 3
        next_i, next_j, next_l, next_w = [], [], [], []

        for b_start in range(0, n_lvl, batch_size):
            b_end = min(b_start + batch_size, n_lvl)
            bi = all_bi[b_start:b_end]
            bj = all_bj[b_start:b_end]
            bl = all_bl[b_start:b_end]
            bw = all_bw[b_start:b_end]

            def grab(name):
                arr0, arr1 = tbl[name]
                return ((arr0[bi], arr1[bi]), (arr0[bj], arr1[bj]), (arr0[bl], arr1[bl]))

            c1 = grab("c1"); s1 = grab("s1")
            c2 = grab("c2"); s2 = grab("s2")
            c3 = grab("c3"); s3 = grab("s3")
            u1 = grab("u1")
            mc1 = grab("mc1"); mc2 = grab("mc2"); mc3 = grab("mc3")

            phi0, s_iv = eval_phi_val(c1, c2, c3, lam0_iv, lamd_iv)
            m_phi, m_s = eval_phi_val(mc1, mc2, mc3, lam0_iv, lamd_iv)
            pg, pd, po = eval_phi_derivs(c1, s1, c2, s2, c3, s3, lamd_iv)

            # Exact 1st-order mean-value enclosure for Phi(B): Phi(m) +/- delta * sum_a sup_B |d_a Phi|
            gsum = np.nextafter(np.nextafter(f_abs_hi(pg[0]) + f_abs_hi(pg[1]), np.inf) + f_abs_hi(pg[2]), np.inf)
            rad_phi = np.nextafter(delta[1] * gsum, np.inf)
            phi_mv = (np.nextafter(m_phi[0] - rad_phi, -np.inf), np.nextafter(m_phi[1] + rad_phi, np.inf))
            phi = (np.maximum(phi0[0], phi_mv[0]), np.minimum(phi0[1], phi_mv[1]))
            assert np.all(phi[0] <= phi[1]), "Empty intersected Phi interval!"

            eps_iv = f_add(f_add(u1[0], u1[1]), u1[2])
            m_eps = f_sub((3.0, 3.0), m_s)

            is_origin = (bi == 0) & (bj == 0) & (bl == 0)
            is_neg = (~is_origin) & (phi[1] <= 0.0)
            is_pos = (~is_origin) & (phi[0] >= 0.0)
            is_strad = (~is_origin) & (~is_neg) & (~is_pos)

            # 1. Origin box [0, h]^3: exact non-singular analytic enclosure
            if np.any(is_origin):
                idx_o = np.where(is_origin)[0]
                assert len(idx_o) == 1
                o0 = int(idx_o[0])
                assert phi[1][o0] <= 0.0
                umax = iv.mpf(float(u1[0][1][o0]))
                assert umax.b < 1
                r_bounds = [
                    iv.mpf(1) / iv.mpf(3),
                    iv.mpf([(iv.mpf(4)/3 - (iv.mpf(2)/3)*umax).a, (iv.mpf(4)/3).b]),
                    iv.mpf([(iv.mpf(3) - iv.mpf(4)*umax).a, iv.mpf(3).b]),
                    iv.mpf([(iv.mpf(2)/3 - (iv.mpf(1)/3)*umax).a, (iv.mpf(2)/3).b]),
                    iv.mpf([(iv.mpf(5)/3 - iv.mpf(2)*umax).a, (iv.mpf(5)/3).b]),
                    iv.mpf([(iv.mpf(1) - umax).a, iv.mpf(1).b]),
                ]
                r_orig = iv.mpf(0)
                for lq, rb in zip(lamd_q, r_bounds):
                    r_orig += lq * rb
                R_iv_acc += iv.mpf(float(bw[o0])) * r_orig
                total_leaves += 1
                vol_int += int(round(float(bw[o0]) * unit_scale))

            def push_subdivide_idx(idx_arr):
                if len(idx_arr) == 0:
                    return
                ci, cj, cl, cw = bi[idx_arr], bj[idx_arr], bl[idx_arr], bw[idx_arr] * 0.125
                for di in (0, 1):
                    for dj in (0, 1):
                        for dl in (0, 1):
                            next_i.append(2 * ci + di)
                            next_j.append(2 * cj + dj)
                            next_l.append(2 * cl + dl)
                            next_w.append(cw)

            # 2. Purely Negative boxes (Phi <= 0)
            if np.any(is_neg):
                idx = np.where(is_neg)[0]
                def sub3(t): return tuple((x[0][idx], x[1][idx]) for x in t)
                c1s, s1s = sub3(c1), sub3(s1)
                pgs, pds, pos_ = sub3(pg), sub3(pd), sub3(po)
                phi_s = (phi[0][idx], phi[1][idx])
                mphi_s = (m_phi[0][idx], m_phi[1][idx])
                eps_s = (eps_iv[0][idx], eps_iv[1][idx])
                meps_s = (m_eps[0][idx], m_eps[1][idx])
                w_s = bw[idx]

                A_s = f_sub((-1.0, -1.0), phi_s)
                B_s = f_inv(eps_s)
                R0_s = f_mul(A_s, B_s)
                mR_s = f_mul(f_sub((-1.0, -1.0), mphi_s), f_inv(meps_s))
                Ag = [f_neg(x) for x in pgs]; Ad = [f_neg(x) for x in pds]; Ao = [f_neg(x) for x in pos_]
                B2 = f_sqr(B_s); B3 = f_mul(B2, B_s)
                Bg, Bd, Bo = chain_1d_hess(B2, f_scale(B3, (2.0, 2.0)), c1s, s1s)
                R_hd, R_ho = product_hess(A_s, Ag, Ad, Ao, B_s, Bg, Bd, Bo)
                err_R = midpoint_hess_err(delta, R_hd, R_ho)
                R_lo = np.maximum(R0_s[0], np.nextafter(mR_s[0] - err_R, -np.inf))
                R_hi = np.minimum(R0_s[1], np.nextafter(mR_s[1] + err_R, np.inf))
                assert np.all(R_lo <= R_hi)

                bad = (w_s * (R_hi - R_lo) > 5e-10) if lvl < max_lvl else np.zeros(len(idx), dtype=bool)
                if np.any(bad):
                    push_subdivide_idx(idx[bad])
                ok = ~bad
                if np.any(ok):
                    R_iv_acc += sum_intervals_mpiv(w_s[ok], R_lo[ok], R_hi[ok])
                    total_leaves += int(np.sum(ok))
                    vol_int += int(round(float(np.sum(w_s[ok])) * unit_scale))

            # 3. Purely Positive boxes (Phi >= 0)
            if np.any(is_pos):
                idx = np.where(is_pos)[0]
                def sub3(t): return tuple((x[0][idx], x[1][idx]) for x in t)
                c1s, s1s = sub3(c1), sub3(s1)
                pgs, pds, pos_ = sub3(pg), sub3(pd), sub3(po)
                phi_s = (phi[0][idx], phi[1][idx])
                mphi_s = (m_phi[0][idx], m_phi[1][idx])
                s_s = (s_iv[0][idx], s_iv[1][idx])
                ms_s = (m_s[0][idx], m_s[1][idx])
                eps_s = (eps_iv[0][idx], eps_iv[1][idx])
                meps_s = (m_eps[0][idx], m_eps[1][idx])
                w_s = bw[idx]

                B_s = f_inv(eps_s); B2 = f_sqr(B_s); B3 = f_mul(B2, B_s)
                R0_s = f_neg(B_s); mR_s = f_neg(f_inv(meps_s))
                Bg, Bd, Bo = chain_1d_hess(B2, f_scale(B3, (2.0, 2.0)), c1s, s1s)
                err_R = midpoint_hess_err(delta, [f_neg(x) for x in Bd], [f_neg(x) for x in Bo])
                R_lo = np.maximum(R0_s[0], np.nextafter(mR_s[0] - err_R, -np.inf))
                R_hi = np.minimum(R0_s[1], np.nextafter(mR_s[1] + err_R, np.inf))

                D_s = f_add((1.0, 1.0), f_scale(s_s, two_rho))
                invD = f_inv(D_s); invD2 = f_sqr(invD); invD3 = f_mul(invD2, invD); invD4 = f_sqr(invD2)
                mD = f_add((1.0, 1.0), f_scale(ms_s, two_rho))
                minvD2 = f_sqr(f_inv(mD))

                g_s = f_mul(f_add((1.0, 1.0), f_scale(s_s, four_rho)), invD2)
                mg_s = f_mul(f_add((1.0, 1.0), f_scale(ms_s, four_rho)), minvD2)
                g1_s = f_mul(f_scale(s_s, m8_rho2), invD3)
                g2_s = f_mul(f_scale(f_sub((1.0, 1.0), f_scale(s_s, four_rho)), m8_rho2), invD4)

                q_s = f_mul(s_s, invD2)
                mq_s = f_mul(ms_s, minvD2)
                q1_s = f_mul(f_sub((1.0, 1.0), f_scale(s_s, two_rho)), invD3)
                q2_s = f_mul(f_scale(f_sub((1.0, 1.0), f_scale(s_s, rho_iv)), m8_rho), invD4)

                gg, gd, go = chain_1d_hess(g1_s, g2_s, c1s, s1s)
                qg, qd, qo = chain_1d_hess(q1_s, q2_s, c1s, s1s)

                f0_0 = f_mul(phi_s, g_s); mf0 = f_mul(mphi_s, mg_s)
                f0_hd, f0_ho = product_hess(phi_s, pgs, pds, pos_, g_s, gg, gd, go)
                err_f0 = midpoint_hess_err(delta, f0_hd, f0_ho)
                f0_lo = np.maximum(f0_0[0], np.nextafter(mf0[0] - err_f0, -np.inf))
                f0_hi = np.minimum(f0_0[1], np.nextafter(mf0[1] + err_f0, np.inf))

                f1_0 = f_mul(phi_s, q_s); mf1 = f_mul(mphi_s, mq_s)
                f1_hd, f1_ho = product_hess(phi_s, pgs, pds, pos_, q_s, qg, qd, qo)
                err_f1 = midpoint_hess_err(delta, f1_hd, f1_ho)
                f1_lo = np.maximum(f1_0[0], np.nextafter(mf1[0] - err_f1, -np.inf))
                f1_hi = np.minimum(f1_0[1], np.nextafter(mf1[1] + err_f1, np.inf))

                assert np.all(R_lo <= R_hi) and np.all(f0_lo <= f0_hi) and np.all(f1_lo <= f1_hi)
                w_err = w_s * np.maximum(R_hi - R_lo, np.maximum(f0_hi - f0_lo, f1_hi - f1_lo))
                bad = (w_err > 5e-10) if lvl < max_lvl else np.zeros(len(idx), dtype=bool)
                if np.any(bad):
                    push_subdivide_idx(idx[bad])
                ok = ~bad
                if np.any(ok):
                    R_iv_acc += sum_intervals_mpiv(w_s[ok], R_lo[ok], R_hi[ok])
                    J0_iv_acc += sum_intervals_mpiv(w_s[ok], f0_lo[ok], f0_hi[ok])
                    J1_iv_acc += sum_intervals_mpiv(w_s[ok], f1_lo[ok], f1_hi[ok])
                    total_leaves += int(np.sum(ok))
                    vol_int += int(round(float(np.sum(w_s[ok])) * unit_scale))

            # 4. Straddling boxes (Phi_lo < 0 < Phi_hi)
            if np.any(is_strad):
                idx = np.where(is_strad)[0]
                if lvl < max_lvl:
                    push_subdivide_idx(idx)
                else:
                    phi_s = (phi[0][idx], phi[1][idx])
                    s_s = (s_iv[0][idx], s_iv[1][idx])
                    eps_s = (eps_iv[0][idx], eps_iv[1][idx])
                    w_s = bw[idx]

                    neg_phi = (np.zeros_like(phi_s[0]), np.maximum(-phi_s[0], 0.0))
                    pos_phi = (np.zeros_like(phi_s[0]), np.maximum(phi_s[1], 0.0))
                    R_s = f_mul(f_add(neg_phi, (-1.0, -1.0)), f_inv(eps_s))
                    D_s = f_add((1.0, 1.0), f_scale(s_s, two_rho))
                    invD2 = f_sqr(f_inv(D_s))
                    g_s = f_mul(f_add((1.0, 1.0), f_scale(s_s, four_rho)), invD2)
                    q_s = f_mul(s_s, invD2)
                    f0_s = f_mul(pos_phi, g_s)
                    f1_s = f_mul(pos_phi, q_s)
                    R_iv_acc += sum_intervals_mpiv(w_s, R_s[0], R_s[1])
                    J0_iv_acc += sum_intervals_mpiv(w_s, f0_s[0], f0_s[1])
                    J1_iv_acc += sum_intervals_mpiv(w_s, f1_s[0], f1_s[1])
                    total_leaves += len(idx)
                    vol_int += int(round(float(np.sum(w_s)) * unit_scale))

        if next_i:
            boxes = (np.concatenate(next_i), np.concatenate(next_j),
                     np.concatenate(next_l), np.concatenate(next_w))
        else:
            boxes = (np.array([], dtype=np.int32),) * 3 + (np.array([], dtype=np.float64),)

    assert vol_int == (N0 * (1 << max_lvl)) ** 3, f"Volume mismatch: {vol_int} != {(N0*(1<<max_lvl))**3}"
    I_minus_iv = W_iv + R_iv_acc
    print(f"BZ quadrature complete ({total_leaves} leaves, max_lvl={max_lvl}):", file=sys.stderr)
    print(f"  W       = [{iv.nstr(W_iv.a, 14)}, {iv.nstr(W_iv.b, 14)}] (w={float(W_iv.delta):.2e})", file=sys.stderr)
    print(f"  I_minus = [{iv.nstr(I_minus_iv.a, 10)}, {iv.nstr(I_minus_iv.b, 10)}] (w={float(I_minus_iv.delta):.2e})", file=sys.stderr)
    print(f"  J0      = [{iv.nstr(J0_iv_acc.a, 10)}, {iv.nstr(J0_iv_acc.b, 10)}] (w={float(J0_iv_acc.delta):.2e})", file=sys.stderr)
    print(f"  J1      = [{iv.nstr(J1_iv_acc.a, 10)}, {iv.nstr(J1_iv_acc.b, 10)}] (w={float(J1_iv_acc.delta):.2e})", file=sys.stderr)
    return I_minus_iv, J0_iv_acc, J1_iv_acc


# ---------------------------------------------------------------------------
# Exact 68-orbit C12 verification in 30-digit mpmath.iv
# ---------------------------------------------------------------------------
def canonical_10(m):
    best = 1024
    bits = [(m >> i) & 1 for i in range(10)]
    for perm in D4_PERMS:
        for sw in (0, 1):
            for fl in (0, 1):
                nb = [0] * 10
                for j in range(5):
                    lv = bits[perm[j]] ^ fl
                    rv = bits[5 + perm[j]] ^ fl
                    if sw:
                        nb[j], nb[5 + j] = rv, lv
                    else:
                        nb[j], nb[5 + j] = lv, rv
                code = sum(nb[i] << i for i in range(10))
                if code < best:
                    best = code
    return best


def verify_congruent_4(sub0, sub1):
    ref = sorted(COORDS[i] for i in sub0)
    pts = [COORDS[i] for i in sub1]
    for perm, sg in OH_OPS:
        tr = sorted(tuple(p[perm[a]] * sg[a] for a in range(3)) for p in pts)
        t = tuple(ref[0][a] - tr[0][a] for a in range(3))
        if all(tuple(tr[j][a] + t[a] for a in range(3)) == ref[j] for j in range(4)):
            return True
    return False


def main():
    t0 = time.time()
    iv.dps = 30
    cert = json.loads(zlib.decompress(base64.b64decode(CERT_ZLIB_B64)).decode("utf-8"))

    K_num, K_den = cert["K_num"], cert["K_den"]
    K_iv = iv.mpf(K_num) / iv.mpf(K_den)
    scale_L = iv.mpf(cert["scale_L"])
    scale_V = iv.mpf(cert["scale_V"])

    assert cert["lam0"] + sum(cert["lam_d"]) == -cert["scale_L"], "Phi(0) != -1!"
    lam0_q = iv.mpf(cert["lam0"]) / scale_L
    lamd_q = [iv.mpf(x) / scale_L for x in cert["lam_d"]]
    rho_q = iv.mpf(cert["rho_num"]) / iv.mpf(cert["rho_den"])
    assert abs(float(rho_q.mid)) < 1.0 / 6.0 - 1e-4

    # Step 1: Exact Watson's integral + continuous 3D BZ enclosures
    W_iv = compute_watson_iv()
    I_m, J0, J1 = compute_bz_integrals_iv(lam0_q, lamd_q, rho_q, W_iv, N0=32, max_lvl=4)

    # Step 2: Verify every TI2 pair distance and every TI4 lattice isometry!
    # Keep the I_m coefficient of E_1(p0) separate to eliminate interval dependency with -(cK+1)*I_m!
    ti2_const_weights = []
    e1_p0 = None
    for d_idx, item in enumerate(cert["ti2"]):
        d_exp = tuple(item["d"])
        assert d_exp == D_KEYS[d_idx]
        w_sum_others = iv.mpf(0)
        for p, wi in item["others"]:
            u, v = p
            assert tuple(sorted(abs(COORDS[u][a] - COORDS[v][a]) for a in range(3))) == d_exp
            w_iv = iv.mpf(wi) / scale_L
            ti2_const_weights.append((u, v, w_iv))
            w_sum_others += w_iv
        u0, v0 = item["p0"]
        assert tuple(sorted(abs(COORDS[u0][a] - COORDS[v0][a]) for a in range(3))) == d_exp
        ti2_const_weights.append((u0, v0, -lamd_q[d_idx] - w_sum_others))
        if d_exp == (0, 0, 1):
            e1_p0 = (u0, v0)
    assert e1_p0 is not None

    ti4_terms = []
    for sub0, sub1, wi in cert["ti4"]:
        assert len(sub0) == 4 and len(sub1) == 4 and len(set(sub0)) == 4 and len(set(sub1)) == 4
        assert verify_congruent_4(sub0, sub1), f"Non-congruent 4-spin pair: {sub0} vs {sub1}"
        ti4_terms.append((tuple(sub0), tuple(sub1), iv.mpf(wi) / scale_L))

    rp_b_vecs, rp_d_vecs, rp_y_vecs = [], {}, {}
    for code, f_id, vecs in cert["rp"]:
        v_iv_list = [[iv.mpf(x) / scale_V for x in vec] for vec in vecs]
        if code == "b":
            assert f_id == 0 and all(len(v) == 64 for v in v_iv_list)
            rp_b_vecs.extend(v_iv_list)
        elif code == "d":
            assert 0 <= f_id < 8 and all(len(v) == 16 for v in v_iv_list)
            rp_d_vecs.setdefault(f_id, []).extend(v_iv_list)
        elif code == "y":
            assert 0 <= f_id < 128 and all(len(v) == 4 for v in v_iv_list)
            rp_y_vecs.setdefault(f_id, []).extend(v_iv_list)
        else:
            raise AssertionError(f"Unknown RP code {code}")

    # Step 3: Exact 30-digit mpmath.iv evaluation across all 68 C12 orbits!
    orb_map, cfg_orb = {}, []
    for m in range(1024):
        cm = canonical_10(m)
        if cm not in orb_map:
            orb_map[cm] = len(orb_map)
        cfg_orb.append(orb_map[cm])
    n_orb = len(orb_map)
    assert n_orb == 68
    orb_counts = [0] * n_orb
    for o in cfg_orb:
        orb_counts[o] += 1

    tanh_tbl = {s: iv_tanh(K_iv * iv.mpf(s)) for s in (-6, -4, -2, 0, 2, 4, 6)}
    exp_tbl = {e: iv.exp(K_iv * iv.mpf(e)) for e in range(-11, 12)}
    cK_plus_1 = iv.mpf(2) / (iv.exp(iv.mpf(4) * K_iv) - iv.mpf(1)) + iv.mpf(1)

    # Precompute quadratic forms Q_r(a, b) = sum_j v_j[a] * v_j[b] (explicitly PSD by algebra!)
    Q_b = [[iv.mpf(0)] * 64 for _ in range(64)]
    for vec in rp_b_vecs:
        nz = [(i, x) for i, x in enumerate(vec) if x != 0]
        for i, xi in nz:
            for j, xj in nz:
                Q_b[i][j] += xi * xj
    Q_d = {}
    for f_id, vlist in rp_d_vecs.items():
        M16 = [[iv.mpf(0)] * 16 for _ in range(16)]
        for vec in vlist:
            nz = [(i, x) for i, x in enumerate(vec) if x != 0]
            for i, xi in nz:
                for j, xj in nz:
                    M16[i][j] += xi * xj
        Q_d[f_id] = M16
    Q_y = {}
    for f_id, vlist in rp_y_vecs.items():
        M4 = [[iv.mpf(0)] * 4 for _ in range(4)]
        for vec in vlist:
            nz = [(i, x) for i, x in enumerate(vec) if x != 0]
            for i, xi in nz:
                for j, xj in nz:
                    M4[i][j] += xi * xj
        Q_y[f_id] = M4

    # Accumulate coefficients of (1, I_m, J0, J1) per orbit separately -> ZERO interval dependency!
    c_const = [-lam0_q for _ in range(n_orb)]
    c_Im = [-cK_plus_1 for _ in range(n_orb)]
    c_J0 = [iv.mpf(0) for _ in range(n_orb)]
    c_J1 = [iv.mpf(0) for _ in range(n_orb)]

    u_e1, v_e1 = e1_p0
    for m in range(1024):
        o = cfg_orb[m]
        wt_o = iv.mpf(1) / iv.mpf(orb_counts[o])
        sL = [1 if (m >> j) & 1 else -1 for j in range(5)]
        sR = [1 if (m >> (5 + j)) & 1 else -1 for j in range(5)]
        sumL = sum(sL)
        sumR = sum(sR)
        w4 = [exp_tbl[c0 * c1 + c0 * sumL + c1 * sumR] for c0 in (-1, 1) for c1 in (-1, 1)]
        Z4 = w4[0] + w4[1] + w4[2] + w4[3]
        idx4 = 0
        for c0_b, c0 in enumerate((-1, 1)):
            for c1_b, c1 in enumerate((-1, 1)):
                pr = (w4[idx4] / Z4) * wt_o
                idx4 += 1
                sp = (c0, c1, sL[0], sL[1], sL[2], sL[3], sL[4], sR[0], sR[1], sR[2], sR[3], sR[4])
                # I_m term: +E_1(p0)
                if sp[u_e1] * sp[v_e1] == 1:
                    c_Im[o] += pr
                else:
                    c_Im[o] -= pr
                # J0, J1 terms
                y0 = iv.mpf(c0) - tanh_tbl[c1 + sumL]
                y1 = iv.mpf(c1) - tanh_tbl[c0 + sumR]
                c_J0[o] += pr * (iv.mpf(1) / iv.mpf(2)) * (y0 * y0 + y1 * y1)
                c_J1[o] -= pr * (iv.mpf(2) * (y0 * y1))
                # Constant TI2, TI4, RP terms
                acc = iv.mpf(0)
                for u, v, w_iv in ti2_const_weights:
                    if sp[u] * sp[v] == 1:
                        acc += w_iv
                    else:
                        acc -= w_iv
                for sub0, sub1, w_iv in ti4_terms:
                    p0 = sp[sub0[0]] * sp[sub0[1]] * sp[sub0[2]] * sp[sub0[3]]
                    p1 = sp[sub1[0]] * sp[sub1[1]] * sp[sub1[2]] * sp[sub1[3]]
                    if p1 != p0:
                        acc += (iv.mpf(2) if p1 > p0 else iv.mpf(-2)) * w_iv
                A_b = c0_b | ((m & 31) << 1)
                B_b = c1_b | (((m >> 5) & 31) << 1)
                acc -= Q_b[A_b][B_b]
                if c0_b == 1:
                    L0_b = (m >> 0) & 1
                    R0_b = (m >> 5) & 1
                    f_d = (c1_b << 2) | (L0_b << 1) | R0_b
                    if f_d in Q_d:
                        a_d = ((m >> 1) & 1) | (((m >> 4) & 1) << 1) | (((m >> 6) & 1) << 2) | (((m >> 9) & 1) << 3)
                        b_d = ((m >> 3) & 1) | (((m >> 2) & 1) << 1) | (((m >> 8) & 1) << 2) | (((m >> 7) & 1) << 3)
                        acc -= Q_d[f_d][a_d][b_d]
                    f_y = (
                        (c1_b << 6) | (L0_b << 5) | (((m >> 3) & 1) << 4) | (((m >> 4) & 1) << 3)
                        | (R0_b << 2) | (((m >> 8) & 1) << 1) | ((m >> 9) & 1)
                    )
                    if f_y in Q_y:
                        a_y = ((m >> 1) & 1) | (((m >> 6) & 1) << 1)
                        b_y = ((m >> 2) & 1) | (((m >> 7) & 1) << 1)
                        acc -= Q_y[f_y][a_y][b_y]
                c_const[o] += pr * acc

    v_orb = [c_const[o] + c_Im[o] * I_m + c_J0[o] * J0 + c_J1[o] * J1 for o in range(n_orb)]
    min_lo = min(v.a for v in v_orb)
    max_hi = max(v.b for v in v_orb)
    max_w = max(float(v.delta) for v in v_orb)
    print(
        f"68-orbit exact mpmath.iv check at K={K_num}/{K_den} ({K_num/K_den:.5f}): "
        f"min_lo(M^2) = {iv.nstr(min_lo, 10)}, max_hi = {iv.nstr(max_hi, 10)}, "
        f"max_width = {max_w:.2e} ({time.time()-t0:.2f}s)",
        file=sys.stderr,
    )
    assert min_lo > 0, f"CERTIFICATION FAILED: min_lo(M^2) = {min_lo} <= 0!"

    lo_str = "0.208"
    hi_str = str(Fraction(K_num, K_den))
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

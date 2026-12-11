#!/usr/bin/env python3
"""Two-sided certified enclosure for the cubic-lattice self-avoiding-walk connective constant.

    mu_3 = lim_n c_n^(1/n)  lies in  [ 4640853/1000000 , 4726719/1000000 ].

Lower endpoint: turn-weighted memory-2 chronological loop-erasure identity of Hara, Slade and
Sokal, certified with mpmath.iv Green's-function tables and an exact int64 Collatz-Wielandt
check.  Code from laurilehtinen (PR 234132) and rough93 (PR 250435), used with attribution; this
version sets the Hoelder exponent q = 12 (the best of the values 9..14 for this state space) and
prints the endpoint on a 10^-6 grid.

Upper endpoint: exact memory-K = 18 suffix-difference trie, code from futurum-dev (PR 221934),
used with attribution.

Both halves run sequentially in one process; each prints progress to stderr and the enclosure on
the last stdout line.  Python 3.12, NumPy, mpmath; one thread; offline.
"""

#!/usr/bin/env python3
"""Cubic-lattice lower bound from the turn-weighted loop-erasure method.

The certified Green and Collatz–Wielandt checkers are by laurilehtinen,
PR 234132, commit f546dc30a6d65f6923864ef384063e2d2421fffb.
This refinement uses the longer suffix budget M=14 and pins NumPy to one thread.
"""
import gc
import json
import math
import sys
import time
from fractions import Fraction

import os

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'

import mpmath as mp
import numpy as np

# =============================================================================
# Lattice direction tables (0=+x, 1=-x, 2=+y, 3=-y, 4=+z, 5=-z)
# =============================================================================
DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
DX_I8 = np.array([1, -1, 0, 0, 0, 0], dtype=np.int8)
DY_I8 = np.array([0, 0, 1, -1, 0, 0], dtype=np.int8)
DZ_I8 = np.array([0, 0, 0, 0, 1, -1], dtype=np.int8)
OPP = (1, 0, 3, 2, 5, 4)

# IEEE-754 binary64 unit roundoff u = 2^-53
U_F64 = 2.0 ** -53


def gamma_f64(n):
    """Higham's exact IEEE-754 rounding constant gamma_n = n*u / (1 - n*u) (upper bound)."""
    nu = n * U_F64
    return (nu / (1.0 - nu)) * (1.0 + 4.0 * U_F64)


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


# =============================================================================
# PART 2: RIGOROUS `mpmath.iv` 1D-SCHWINGER TURN-WEIGHTED GREEN'S FUNCTION
# =============================================================================
def gl6_nodes_weights_iv():
    """Certify 6-point Gauss-Legendre nodes & weights on [-1, 1] in mpmath.iv via IVT."""
    def P6(x):
        x2 = x * x
        return (((231 * x2 - 315) * x2 + 105) * x2 - 5) / 16
    def P6p(x):
        x2 = x * x
        return (((693 * x2 - 630) * x2 + 105) * x) / 8

    guesses = [mp.mpf("0.2386191860831969"), mp.mpf("0.6612093864662645"), mp.mpf("0.9324695142031520")]
    pairs = []
    eps = mp.mpf("1e-34")
    for g in guesses:
        x = g
        for _ in range(10):
            x = x - P6(x) / P6p(x)
        lo, hi = x - eps, x + eps
        assert P6(lo) * P6(hi) < 0
        xiv = mp.iv.mpf([lo, hi])
        p6p = P6p(xiv)
        wiv = mp.iv.mpf(2) / ((1 - xiv * xiv) * p6p * p6p)
        pairs.append((-xiv, wiv))
        pairs.append((xiv, wiv))
    pairs.sort(key=lambda p: float(p[0].mid))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def iv_to_f64_mid_rad(iv_val):
    """Convert mpmath.iv scalar to float64 (mid, rad) guaranteed to enclose [iv_val.a, iv_val.b]."""
    lo = math.nextafter(float(iv_val.a), -math.inf)
    hi = math.nextafter(float(iv_val.b), math.inf)
    mid = 0.5 * (lo + hi)
    rad = max(hi - mid, mid - lo) * (1.0 + 4.0 * U_F64)
    return mid, rad


def iv_mat_to_f64_mid_rad(mat_iv):
    """Convert 2D list of mpmath.iv intervals to float64 arrays (M_mid, M_rad) enclosing every entry."""
    nr = len(mat_iv)
    nc = len(mat_iv[0])
    M_mid = np.empty((nr, nc), dtype=np.float64)
    M_rad = np.empty((nr, nc), dtype=np.float64)
    for i in range(nr):
        row = mat_iv[i]
        for j in range(nc):
            m, r = iv_to_f64_mid_rad(row[j])
            M_mid[i, j] = m
            M_rad[i, j] = r
    return M_mid, M_rad


def mm_mid_rad(A_m, A_r, B_m, B_r):
    """Outward-rounded matrix product A @ B in midpoint-radius form (Higham Theorem 3.1)."""
    k = A_m.shape[1]
    gk = gamma_f64(k + 2)
    C_m = A_m @ B_m
    absA = np.abs(A_m)
    absB = np.abs(B_m)
    # Exact upper bound on |A B - fl(A_m B_m)|:
    #   <= gk * (|A_m| |B_m|) + |A_m| B_r + A_r |B_m| + A_r B_r (plus rounding of the error bound itself!)
    err = gk * (absA @ absB) + (absA @ B_r) + (A_r @ absB) + (A_r @ B_r)
    C_r = err * (1.0 + 8.0 * gk)
    return C_m, C_r


def certify_turn_green_arrays(bs_frac, max_c=23):
    """Certify Y_mid, Y_rad, X_mid, X_rad of shape (2S+1, 2S+1, 2S+1, 6, 6) for all |x_i| <= max_c
    using 100% rigorous mpmath.iv 1D-Schwinger quadrature + explicit analytic remainder bounds!
    """
    t0 = time.time()
    mp.mp.dps = 38
    mp.iv.dps = 38

    bs = mp.iv.mpf(bs_frac.numerator) / mp.iv.mpf(bs_frac.denominator)
    bt = (1 - bs) / 4
    d = bs - bt
    c0 = 1 + d * d - bt * bt
    pi_iv = +mp.iv.pi
    U0 = mp.iv.mpf(64)
    M_rng = max_c + 2  # R(x) needed up to |x_i| <= max_c + 2 for X(x + d1 + d2)
    ms = list(range(-M_rng, M_rng + 1))
    n_m = len(ms)

    gl_x, gl_w = gl6_nodes_weights_iv()
    f6 = mp.iv.mpf(720)
    f12 = mp.iv.mpf(479001600)
    C_gl6_deriv = (f6 ** 4) / (13 * (f12 ** 3))
    C_gl6_cauchy = (f6 ** 4) / (13 * (f12 ** 2))
    M_r_real = (1 + bs) / (c0 - 2 * abs(d))
    Phi_max = (2 * (1 + bs)) / (c0 - 2 * abs(d))

    # -------------------------------------------------------------------------
    # A. Certify analytic strip error for N_k = 128 periodic trapezoidal rule
    # -------------------------------------------------------------------------
    N_k = 128
    eta = mp.iv.mpf("0.40")
    e_p = mp.iv.exp(eta); e_m = mp.iv.exp(-eta)
    ch_eta = (e_p + e_m) / 2; sh_eta = (e_p - e_m) / 2
    max_abs_rp = mp.iv.mpf(0)
    max_neg_re_phi = mp.iv.mpf(0)
    max_h0_pp = mp.iv.mpf(0)
    max_h0_pm = mp.iv.mpf(0)
    for j in range(32):
        xr = mp.iv.mpf([j, j + 1]) * pi_iv / 32
        cx = mp.iv.cos(xr); sx = mp.iv.sin(xr)
        cos_re = cx * ch_eta; cos_im = -sx * sh_eta
        det_re = c0 - 2 * d * cos_re
        det_im = -2 * d * cos_im
        det_abs2 = det_re ** 2 + det_im ** 2
        assert float(det_abs2.a) > 0.5
        sdet = mp.iv.sqrt(det_abs2)
        abs_rp = (e_p + bs) / sdet
        if abs_rp.b > max_abs_rp.b: max_abs_rp = abs_rp
        abs_h0pp = (e_p + abs(d)) / sdet
        if abs_h0pp.b > max_h0_pp.b: max_h0_pp = abs_h0pp
        abs_h0pm = bt / sdet
        if abs_h0pm.b > max_h0_pm.b: max_h0_pm = abs_h0pm
        re_phi = ((1 + bs) / 3) * ((1 - cos_re) * det_re + (-cos_im) * det_im) / det_abs2
        if (-re_phi).b > max_neg_re_phi.b: max_neg_re_phi = -re_phi

    exp_m_eta = mp.iv.exp(M_rng * eta)
    strip_fac = mp.iv.mpf(2) / (mp.iv.exp(N_k * eta) - 1)
    exp_u_strip = mp.iv.exp(U0 * mp.iv.mpf([0, max(0, max_neg_re_phi.b)]))
    err_k_F0 = float((strip_fac * exp_m_eta * exp_u_strip).b) * (1.0 + 1e-12)
    err_k_Fp = float((strip_fac * exp_m_eta * exp_u_strip * max_abs_rp).b) * (1.0 + 1e-12)
    err_k_Fpp = float((strip_fac * exp_m_eta * exp_u_strip * max_abs_rp * max_abs_rp).b) * (1.0 + 1e-12)
    err_H0_pp = float((strip_fac * exp_m_eta * max_h0_pp).b) * (1.0 + 1e-12)
    err_H0_pm = float((strip_fac * exp_m_eta * max_h0_pm).b) * (1.0 + 1e-12)

    # -------------------------------------------------------------------------
    # B. Regime 1 (u in [0, 64]): P_u = 128 panels of 6-pt GL (768 u-nodes)
    # -------------------------------------------------------------------------
    P_u = 128
    h_u = U0 / P_u
    err_u_gl6 = float((P_u * C_gl6_deriv * (h_u ** 13) * (Phi_max ** 12) * (M_r_real ** 2)).b) * (1.0 + 1e-12)
    u1_iv = []
    du1_iv = []
    for p in range(P_u):
        a_p = p * h_u
        mid_p = a_p + h_u / 2
        half_p = h_u / 2
        for gx, gw in zip(gl_x, gl_w):
            u1_iv.append(mid_p + half_p * gx)
            du1_iv.append(half_p * gw)

    # Evaluate k-grid values (N_k = 128 -> only j = 0..64 needed by real even/odd symmetry!)
    # Even better: use all N_k = 128 points in mpmath.iv (still only 128 scalars -> 0.005s!)
    ks_iv = [2 * pi_iv * j / N_k for j in range(N_k)]
    cosk_iv = [mp.iv.cos(k) for k in ks_iv]
    sink_iv = [mp.iv.sin(k) for k in ks_iv]
    detk_iv = [c0 - 2 * d * ck for ck in cosk_iv]
    phik_iv = [((1 + bs) / 3) * (1 - ck) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    rp_re_iv = [(ck - bs) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    rp_im_iv = [sk / dk for sk, dk in zip(sink_iv, detk_iv)]
    rpp_re_iv = [rr * rr - ri * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]
    rpp_im_iv = [2 * rr * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]
    rpm_re_iv = [rr * rr + ri * ri for rr, ri in zip(rp_re_iv, rp_im_iv)]

    # Build (N_k, n_m) cos(m*k)/N_k and sin(m*k)/N_k in mpmath.iv via recurrence (only 128*55 = 7040 ops -> 0.03s!)
    C_km_iv = [[None] * n_m for _ in range(N_k)]
    S_km_iv = [[None] * n_m for _ in range(N_k)]
    for j in range(N_k):
        kj = ks_iv[j]
        for mi, m in enumerate(ms):
            C_km_iv[j][mi] = mp.iv.cos(m * kj) / N_k
            S_km_iv[j][mi] = mp.iv.sin(m * kj) / N_k
    C_km_m, C_km_r = iv_mat_to_f64_mid_rad(C_km_iv)
    S_km_m, S_km_r = iv_mat_to_f64_mid_rad(S_km_iv)

    # Certify H0_pp(m) and H0_pm(m) directly in mpmath.iv!
    h0pp_re_iv = [(ck - d) / dk for ck, dk in zip(cosk_iv, detk_iv)]
    h0pp_im_iv = [sk / dk for sk, dk in zip(sink_iv, detk_iv)]
    h0pm_re_iv = [-bt / dk for dk in detk_iv]
    H0_pp_m = np.empty(n_m); H0_pp_r = np.empty(n_m)
    H0_pm_m = np.empty(n_m); H0_pm_r = np.empty(n_m)
    for mi in range(n_m):
        s_pp = mp.iv.mpf(0); s_pm = mp.iv.mpf(0)
        for j in range(N_k):
            # Re[(h0pp_re + i h0pp_im)*(cos(mk) - i sin(mk))] = h0pp_re*cos + h0pp_im*sin
            s_pp += h0pp_re_iv[j] * C_km_iv[j][mi] + h0pp_im_iv[j] * S_km_iv[j][mi]
            s_pm += h0pm_re_iv[j] * C_km_iv[j][mi]
        mm, rr = iv_to_f64_mid_rad(s_pp)
        H0_pp_m[mi] = mm; H0_pp_r[mi] = rr + err_H0_pp
        mm, rr = iv_to_f64_mid_rad(s_pm)
        H0_pm_m[mi] = mm; H0_pm_r[mi] = rr + err_H0_pm

    # Compute W_uk = exp(-u * phi(k)) in mpmath.iv? 768 * 65 = 49,920 exps -> ~0.3s!
    # Use symmetry j <-> N_k - j (since phi(k) is EVEN in k!) to halve exps to 768 * 65!
    nu1 = len(u1_iv)
    W_m = np.empty((nu1, N_k), dtype=np.float64)
    W_r = np.empty((nu1, N_k), dtype=np.float64)
    for ui in range(nu1):
        uv = u1_iv[ui]
        for j in range(N_k // 2 + 1):
            ev = mp.iv.exp(-uv * phik_iv[j])
            mm, rr = iv_to_f64_mid_rad(ev)
            W_m[ui, j] = mm; W_r[ui, j] = rr
            if 0 < j < N_k // 2:
                W_m[ui, N_k - j] = mm; W_r[ui, N_k - j] = rr

    # Convert rp, rpp, rpm arrays to float64 (mid, rad)
    def vec_iv_to_mr(vl):
        vm = np.empty(len(vl)); vr = np.empty(len(vl))
        for i, v in enumerate(vl): vm[i], vr[i] = iv_to_f64_mid_rad(v)
        return vm, vr

    rp_re_m, rp_re_r = vec_iv_to_mr(rp_re_iv)
    rp_im_m, rp_im_r = vec_iv_to_mr(rp_im_iv)
    rpp_re_m, rpp_re_r = vec_iv_to_mr(rpp_re_iv)
    rpp_im_m, rpp_im_r = vec_iv_to_mr(rpp_im_iv)
    rpm_re_m, rpm_re_r = vec_iv_to_mr(rpm_re_iv)

    def scale_cols_mr(Am, Ar, vm, vr):
        cm = Am * vm[None, :]
        cr = (np.abs(Am) * vr[None, :] + Ar * np.abs(vm)[None, :] + Ar * vr[None, :] + U_F64 * np.abs(cm)) * (1.0 + 4.0 * U_F64)
        return cm, cr

    def add_mr(Am, Ar, Bm, Br):
        cm = Am + Bm
        cr = (Ar + Br + U_F64 * np.abs(cm)) * (1.0 + 4.0 * U_F64)
        return cm, cr

    # Regime 1 1D factor tables (nu1, n_m) with rigorous Higham + strip errors!
    F0_1m, F0_1r = mm_mid_rad(W_m, W_r, C_km_m, C_km_r)
    F0_1r += err_k_F0

    a_m, a_r = scale_cols_mr(W_m, W_r, rp_re_m, rp_re_r)
    b_m, b_r = scale_cols_mr(W_m, W_r, rp_im_m, rp_im_r)
    t1m, t1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    t2m, t2r = mm_mid_rad(b_m, b_r, S_km_m, S_km_r)
    Fp_1m, Fp_1r = add_mr(t1m, t1r, t2m, t2r)
    Fp_1r += err_k_Fp

    a_m, a_r = scale_cols_mr(W_m, W_r, rpp_re_m, rpp_re_r)
    b_m, b_r = scale_cols_mr(W_m, W_r, rpp_im_m, rpp_im_r)
    t1m, t1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    t2m, t2r = mm_mid_rad(b_m, b_r, S_km_m, S_km_r)
    Fpp_1m, Fpp_1r = add_mr(t1m, t1r, t2m, t2r)
    Fpp_1r += err_k_Fpp

    a_m, a_r = scale_cols_mr(W_m, W_r, rpm_re_m, rpm_re_r)
    Fpm_1m, Fpm_1r = mm_mid_rad(a_m, a_r, C_km_m, C_km_r)
    Fpm_1r += err_k_Fpp

    du1_m, du1_r = vec_iv_to_mr(du1_iv)

    # -------------------------------------------------------------------------
    # C. Regime 2 (u in [64, inf) -> y in [0, 1], s in [-pi, pi]):
    #    u = U0 / y^2, k = y * s; 2*U0 * int_0^1 F~_a(y) F~_b(y) F~_c(y) dy!
    # -------------------------------------------------------------------------
    # 1) Analytic |s| in [pi, pi/y] tail bound:
    kappa = (2 * (1 + bs)) / (3 * pi_iv * pi_iv * (c0 + 2 * abs(d)))
    tail_s_F0 = float((mp.iv.exp(-U0 * kappa * pi_iv * pi_iv) / (2 * pi_iv * U0 * kappa * pi_iv)).b) * (1.0 + 1e-12)
    tail_s_Fp = tail_s_F0 * float(M_r_real.b)
    tail_s_Fpp = tail_s_F0 * float((M_r_real * M_r_real).b)

    # 2) Complex Cauchy bounds for s-GL6 (P_s = 48, R_s = 0.45) and y-GL6 (P_y = 24, R_y = 0.25)!
    # Evaluate sinc(z) = sin(z)/z on complex box using exact 10-term Taylor series + remainder (no 0/0 at z=0)!
    def complex_sinc_box(zr, zi):
        # z = zr + i*zi; use tight squaring **2 for intervals straddling 0!
        z2r = zr ** 2 - zi ** 2
        z2i = 2 * zr * zi
        pr = mp.iv.mpf(1); pi_ = mp.iv.mpf(0)
        sr = mp.iv.mpf(1); si_ = mp.iv.mpf(0)
        fact = mp.iv.mpf(1)
        for k in range(1, 10):
            npr = -(pr * z2r - pi_ * z2i)
            npi = -(pr * z2i + pi_ * z2r)
            pr, pi_ = npr, npi
            fact *= (2 * k) * (2 * k + 1)
            sr += pr / fact
            si_ += pi_ / fact
        abs_zr = max(abs(zr.a), abs(zr.b))
        abs_zi = max(abs(zi.a), abs(zi.b))
        abs_z = mp.iv.sqrt(mp.iv.mpf(abs_zr) ** 2 + mp.iv.mpf(abs_zi) ** 2)
        rem_b = (abs_z ** 20) * mp.iv.exp(abs_z) / mp.factorial(21)
        rem_iv = mp.iv.mpf([-rem_b.b, rem_b.b])
        return sr + rem_iv, si_ + rem_iv

    def bound_Ftilde_complex_box(yr_box, yi_box, sr_box, si_box):
        """Rigorous upper bound on |g(y*s) * e^{-i m y s} * e^{-(U0/y^2)*phi(y*s)}| over complex box."""
        kr = yr_box * sr_box - yi_box * si_box
        ki = yr_box * si_box + yi_box * sr_box
        scr, sci = complex_sinc_box(kr / 2, ki / 2)
        sc2r = scr ** 2 - sci ** 2
        sc2i = 2 * scr * sci
        s2r = sr_box ** 2 - si_box ** 2
        s2i = 2 * sr_box * si_box
        fac = U0 * (1 + bs) / 6
        nr = fac * (s2r * sc2r - s2i * sc2i)
        ni = fac * (s2r * sc2i + s2i * sc2r)
        ekp = mp.iv.exp(ki); ekm = mp.iv.exp(-ki)
        chk = (ekp + ekm) / 2; shk = (ekp - ekm) / 2
        cos_kr = mp.iv.cos(kr) * chk
        cos_ki = -mp.iv.sin(kr) * shk
        dr = c0 - 2 * d * cos_kr
        di_ = -2 * d * cos_ki
        dabs2 = dr ** 2 + di_ ** 2
        assert float(dabs2.a) > 0.3, f"det too close to 0: {dabs2}"
        # Re(num / det)
        re_exp_arg = -(nr * dr + ni * di_) / dabs2
        # |e^{-i m k}| <= exp(M_rng * |ki|)
        max_abs_ki = max(abs(ki.a), abs(ki.b))
        exp_bnd = mp.iv.exp(re_exp_arg + M_rng * max_abs_ki)
        # |r_+(k)| <= (exp(|ki|) + bs) / sqrt(dabs2)
        abs_rp = (mp.iv.exp(max_abs_ki) + bs) / mp.iv.sqrt(dabs2)
        return float(exp_bnd.b), float(abs_rp.b)

    # Bound M_{R_s} for real y in [0, 1] and s in [-pi - R_s, pi + R_s] x [-R_s, R_s]:
    R_s = mp.iv.mpf("0.45")
    P_s = 64
    h_s = 2 * pi_iv / P_s
    M_s_0 = 0.0; M_s_p = 0.0; M_s_pp = 0.0
    for jy in range(8):
        yr_b = mp.iv.mpf([jy, jy + 1]) / 8
        for js in range(16):
            sr_b = -pi_iv - R_s + mp.iv.mpf([js, js + 1]) * (2 * pi_iv + 2 * R_s) / 16
            si_b = mp.iv.mpf([-R_s.b, R_s.b])
            eb, rpb = bound_Ftilde_complex_box(yr_b, mp.iv.mpf(0), sr_b, si_b)
            if eb > M_s_0: M_s_0 = eb
            if eb * rpb > M_s_p: M_s_p = eb * rpb
            if eb * rpb * rpb > M_s_pp: M_s_pp = eb * rpb * rpb
    fac_s_gl6 = float((P_s * C_gl6_cauchy * (h_s ** 13) / (R_s ** 12) / (2 * pi_iv)).b)
    err_s_F0 = fac_s_gl6 * M_s_0 + tail_s_F0
    err_s_Fp = fac_s_gl6 * M_s_p + tail_s_Fp
    err_s_Fpp = fac_s_gl6 * M_s_pp + tail_s_Fpp

    # Bound M_{R_y} for real s in [-pi, pi] and complex y in [-R_y, 1 + R_y] x [-R_y, R_y]:
    R_y = mp.iv.mpf("0.25")
    P_y = 24
    h_y = mp.iv.mpf(1) / P_y
    M_y_0 = 0.0; M_y_pp = 0.0
    for jyr in range(12):
        yr_b = -R_y + mp.iv.mpf([jyr, jyr + 1]) * (1 + 2 * R_y) / 12
        for jyi in range(4):
            yi_b = -R_y + mp.iv.mpf([jyi, jyi + 1]) * (2 * R_y) / 4
            # Integrate |integrand| over s in [-pi, pi] bounded by sum over 16 s-boxes!
            acc0 = 0.0; acc2 = 0.0
            for js in range(16):
                sr_b = -pi_iv + mp.iv.mpf([js, js + 1]) * (2 * pi_iv) / 16
                eb, rpb = bound_Ftilde_complex_box(yr_b, yi_b, sr_b, mp.iv.mpf(0))
                acc0 += eb / 16.0
                acc2 += eb * rpb * rpb / 16.0
            if acc0 > M_y_0: M_y_0 = acc0
            if acc2 > M_y_pp: M_y_pp = acc2
    # Integrand is 2*U0 * F~_a * F~_b * F~_c, bounded by 2*U0 * M_y_0^2 * M_y_pp (or M_y_0 * M_y_p^2 <= M_y_0^2 * M_y_pp)!
    err_y_gl6 = float((2 * U0 * P_y * C_gl6_cauchy * (h_y ** 13) / (R_y ** 12)).b) * (M_y_0 * M_y_0 * M_y_pp) * (1.0 + 1e-12)

    # Evaluate Regime 2 quadrature nodes: y in [0, 1] (P_y*6 = 144 nodes), s in [0, pi] (P_s//2 * 6 = 192 nodes by evenness!)
    y2_iv = []; dy2_iv = []
    for p in range(P_y):
        mid_p = (p + mp.iv.mpf("0.5")) * h_y
        half_p = h_y / 2
        for gx, gw in zip(gl_x, gl_w):
            y2_iv.append(mid_p + half_p * gx)
            dy2_iv.append(2 * U0 * half_p * gw)  # includes the 2*U0 prefactor!
    s2_iv = []; ds2_iv = []
    # Integrate s on [-pi, pi] using P_s = 64 panels -> by s <-> -s symmetry, integrate s in [0, pi] on 32 panels * 2!
    h_s_pos = pi_iv / (P_s // 2)
    for p in range(P_s // 2):
        mid_p = (p + mp.iv.mpf("0.5")) * h_s_pos
        half_p = h_s_pos / 2
        for gx, gw in zip(gl_x, gl_w):
            s2_iv.append(mid_p + half_p * gx)
            ds2_iv.append(2 * half_p * gw / (2 * pi_iv))  # factor 2 for [-pi,0] + [0,pi], divided by 2*pi!

    ny2 = len(y2_iv)
    ns2 = len(s2_iv)
    # Compute F0_2, Fp_2, Fpp_2, Fpm_2 of shape (ny2, n_m)!
    # Notice: for each (yi, si), k = y * s is real in (0, pi) (strictly > 0 because GL nodes are interior!).
    # Wait: 144 * 192 = 27,648 (y, s) pairs -> computing cos/sin/exp in pure Python mpmath.iv takes ~0.5s!
    # Even better: compute cos/sin/exp of k = y*s in mpmath.iv, convert to (mid, rad), then do the 1D sum over s in NumPy!
    F0_2m = np.empty((ny2, n_m)); F0_2r = np.empty((ny2, n_m))
    Fp_2m = np.empty((ny2, n_m)); Fp_2r = np.empty((ny2, n_m))
    Fpp_2m = np.empty((ny2, n_m)); Fpp_2r = np.empty((ny2, n_m))
    Fpm_2m = np.empty((ny2, n_m)); Fpm_2r = np.empty((ny2, n_m))

    ds2_m, ds2_r = vec_iv_to_mr(ds2_iv)
    # Build mpmath.iv arrays row-by-row over y2 (144 rows x 192 cols)!
    for yi in range(ny2):
        yv = y2_iv[yi]
        u_eff = U0 / (yv * yv)
        w0_m = np.empty((1, ns2)); w0_r = np.empty((1, ns2))
        wp_re_m = np.empty((1, ns2)); wp_re_r = np.empty((1, ns2))
        wp_im_m = np.empty((1, ns2)); wp_im_r = np.empty((1, ns2))
        wpp_re_m = np.empty((1, ns2)); wpp_re_r = np.empty((1, ns2))
        wpp_im_m = np.empty((1, ns2)); wpp_im_r = np.empty((1, ns2))
        wpm_m = np.empty((1, ns2)); wpm_r = np.empty((1, ns2))
        Cs_m = np.empty((ns2, n_m)); Cs_r = np.empty((ns2, n_m))
        Ss_m = np.empty((ns2, n_m)); Ss_r = np.empty((ns2, n_m))
        for si in range(ns2):
            k = yv * s2_iv[si]
            ck = mp.iv.cos(k); sk = mp.iv.sin(k)
            dk = c0 - 2 * d * ck
            # Exact phi(k) = (2*(1+bs)/3) * sin^2(k/2) / dk (zero cancellation near k=0!)
            sk2 = mp.iv.sin(k / 2)
            phi_k = (2 * (1 + bs) / 3) * (sk2 * sk2) / dk
            wt = mp.iv.exp(-u_eff * phi_k) * ds2_iv[si]
            rpr = (ck - bs) / dk; rpi = sk / dk
            w0_m[0, si], w0_r[0, si] = iv_to_f64_mid_rad(wt)
            wp_re_m[0, si], wp_re_r[0, si] = iv_to_f64_mid_rad(wt * rpr)
            wp_im_m[0, si], wp_im_r[0, si] = iv_to_f64_mid_rad(wt * rpi)
            wpp_re_m[0, si], wpp_re_r[0, si] = iv_to_f64_mid_rad(wt * (rpr * rpr - rpi * rpi))
            wpp_im_m[0, si], wpp_im_r[0, si] = iv_to_f64_mid_rad(wt * (2 * rpr * rpi))
            wpm_m[0, si], wpm_r[0, si] = iv_to_f64_mid_rad(wt * (rpr * rpr + rpi * rpi))
            # cos(m*k) and sin(m*k) via fast Chebyshev recurrence in mpmath.iv!
            # Only compute m = 0..M_rng, then mirror for -m!
            cm_prev = mp.iv.mpf(1); sm_prev = mp.iv.mpf(0)
            c_pos = [cm_prev]; s_pos = [sm_prev]
            for _ in range(M_rng):
                c_nxt = cm_prev * ck - sm_prev * sk
                s_nxt = sm_prev * ck + cm_prev * sk
                c_pos.append(c_nxt); s_pos.append(s_nxt)
                cm_prev, sm_prev = c_nxt, s_nxt
            for mi, m in enumerate(ms):
                am = abs(m)
                cm_v = c_pos[am]
                sm_v = s_pos[am] if m >= 0 else -s_pos[am]
                Cs_m[si, mi], Cs_r[si, mi] = iv_to_f64_mid_rad(cm_v)
                Ss_m[si, mi], Ss_r[si, mi] = iv_to_f64_mid_rad(sm_v)

        # Contract s-axis via outward-rounded mm_mid_rad!
        m0, r0 = mm_mid_rad(w0_m, w0_r, Cs_m, Cs_r)
        F0_2m[yi] = m0[0]; F0_2r[yi] = r0[0] + err_s_F0

        t1m, t1r = mm_mid_rad(wp_re_m, wp_re_r, Cs_m, Cs_r)
        t2m, t2r = mm_mid_rad(wp_im_m, wp_im_r, Ss_m, Ss_r)
        mm, rr = add_mr(t1m, t1r, t2m, t2r)
        Fp_2m[yi] = mm[0]; Fp_2r[yi] = rr[0] + err_s_Fp

        t1m, t1r = mm_mid_rad(wpp_re_m, wpp_re_r, Cs_m, Cs_r)
        t2m, t2r = mm_mid_rad(wpp_im_m, wpp_im_r, Ss_m, Ss_r)
        mm, rr = add_mr(t1m, t1r, t2m, t2r)
        Fpp_2m[yi] = mm[0]; Fpp_2r[yi] = rr[0] + err_s_Fpp

        mm, rr = mm_mid_rad(wpm_m, wpm_r, Cs_m, Cs_r)
        Fpm_2m[yi] = mm[0]; Fpm_2r[yi] = rr[0] + err_s_Fpp

    dy2_m, dy2_r = vec_iv_to_mr(dy2_iv)

    # Concatenate Regime 1 (u in [0, 64]) and Regime 2 (y in [0, 1])!
    F0_m = np.vstack([F0_1m, F0_2m]); F0_r = np.vstack([F0_1r, F0_2r])
    Fp_m = np.vstack([Fp_1m, Fp_2m]); Fp_r = np.vstack([Fp_1r, Fp_2r])
    Fpp_m = np.vstack([Fpp_1m, Fpp_2m]); Fpp_r = np.vstack([Fpp_1r, Fpp_2r])
    Fpm_m = np.vstack([Fpm_1m, Fpm_2m]); Fpm_r = np.vstack([Fpm_1r, Fpm_2r])
    du_m = np.concatenate([du1_m, dy2_m]); du_r = np.concatenate([du1_r, dy2_r])

    bt_m, bt_r = iv_to_f64_mid_rad(bt)
    err_quad_R = (bt_m + bt_r) * (err_u_gl6 + err_y_gl6) * (1.0 + 1e-12)
    log(f"[Green] 1D tables certified in {time.time()-t0:.2f}s | "
        f"u_err={err_u_gl6:.2e}, y_err={err_y_gl6:.2e}, s_err={err_s_Fpp:.2e}, max_F_rad={Fpp_r.max():.2e}")

    # -------------------------------------------------------------------------
    # D. Assemble certified R(x) for all O_h-canonical triples 0 <= a <= b <= c <= M_rng,
    #    then fill full dense Y_mid, Y_rad, X_mid, X_rad of shape (2S+1)^3 x 6 x 6!
    # -------------------------------------------------------------------------
    nu_tot = len(du_m)
    gk_u = gamma_f64(nu_tot + 6)

    def dot3_mr(am, ar, bm, br, cm, cr):
        """Outward-rounded bt * sum_u du[u] * a[u] * b[u] * c[u]."""
        ab_m = am * bm
        ab_r = (np.abs(am) * br + ar * np.abs(bm) + ar * br + U_F64 * np.abs(ab_m)) * (1.0 + 4.0 * U_F64)
        abc_m = ab_m * cm
        abc_r = (np.abs(ab_m) * cr + ab_r * np.abs(cm) + ab_r * cr + U_F64 * np.abs(abc_m)) * (1.0 + 4.0 * U_F64)
        # Multiply by du_m, du_r and sum!
        t_m = du_m * abc_m
        t_r = (np.abs(du_m) * abc_r + du_r * np.abs(abc_m) + du_r * abc_r + U_F64 * np.abs(t_m)) * (1.0 + 4.0 * U_F64)
        s_m = float(np.sum(t_m))
        s_r = (float(np.sum(t_r)) + gk_u * float(np.sum(np.abs(t_m)))) * (1.0 + 8.0 * gk_u)
        val_m = bt_m * s_m
        val_r = (abs(bt_m) * s_r + bt_r * abs(s_m) + bt_r * s_r + U_F64 * abs(val_m)) * (1.0 + 4.0 * U_F64) + err_quad_R
        return val_m, val_r

    # Cache R(x) using sorted-magnitude O_h symmetry? Even simpler: there are only ~500 triples with a<=b<=c
    # and L1 <= 24! Actually we need all (x0, x1, x2) with |x0|+|x1|+|x2| <= max_c + 2 (only ~17,000 coords ->
    # under signed-permutation O_h, ONLY ~500 unique canonical triples!).
    # Wait: let us compute canonical R(a, b, c) for 0 <= a <= b <= c, a+b+c <= max_c + 2!
    # Under any O_h symmetry g = (perm p, signs s):
    #   R(g(x))[g(d2), g(d1)] == R(x)[d2, d1]!!
    # Let us verify that symmetry directly on a random coord in our audit AND use it to fill all coords in 0.1s!
    canon_R_m = {}
    canon_R_r = {}
    # For each canonical (a, b, c) with 0 <= a <= b <= c and a+b+c <= M_rng:
    for a in range(M_rng + 1):
        for b in range(a, M_rng + 1 - a):
            for c in range(b, M_rng + 1 - a - b):
                x = (a, b, c)
                ip = (a + M_rng, b + M_rng, c + M_rng)
                im = (-a + M_rng, -b + M_rng, -c + M_rng)
                Mm = np.empty((6, 6), dtype=np.float64)
                Mr = np.empty((6, 6), dtype=np.float64)
                for ax in range(3):
                    ax1, ax2 = (1, 2) if ax == 0 else ((0, 2) if ax == 1 else (0, 1))
                    # ++
                    vm, vr = dot3_mr(Fpp_m[:, ip[ax]], Fpp_r[:, ip[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pp_m[ip[ax]]; vr = (vr + H0_pp_r[ip[ax]] + U_F64 * abs(vm)) * (1.0 + 4.0 * U_F64)
                    Mm[2*ax, 2*ax] = vm; Mr[2*ax, 2*ax] = vr
                    # --
                    vm, vr = dot3_mr(Fpp_m[:, im[ax]], Fpp_r[:, im[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pp_m[im[ax]]; vr = (vr + H0_pp_r[im[ax]] + U_F64 * abs(vm)) * (1.0 + 4.0 * U_F64)
                    Mm[2*ax+1, 2*ax+1] = vm; Mr[2*ax+1, 2*ax+1] = vr
                    # +- and -+
                    vm, vr = dot3_mr(Fpm_m[:, ip[ax]], Fpm_r[:, ip[ax]], F0_m[:, ip[ax1]], F0_r[:, ip[ax1]], F0_m[:, ip[ax2]], F0_r[:, ip[ax2]])
                    if x[ax1] == 0 and x[ax2] == 0:
                        vm += H0_pm_m[ip[ax]]; vr = (vr + H0_pm_r[ip[ax]] + U_F64 * abs(vm)) * (1.0 + 4.0 * U_F64)
                    Mm[2*ax, 2*ax+1] = vm; Mr[2*ax, 2*ax+1] = vr
                    Mm[2*ax+1, 2*ax] = vm; Mr[2*ax+1, 2*ax] = vr
                for ax in range(3):
                    for bx in range(ax + 1, 3):
                        cx = 3 - ax - bx
                        for sa, ia in ((0, ip[ax]), (1, im[ax])):
                            for sb, ib in ((0, ip[bx]), (1, im[bx])):
                                vm, vr = dot3_mr(Fp_m[:, ia], Fp_r[:, ia], Fp_m[:, ib], Fp_r[:, ib], F0_m[:, ip[cx]], F0_r[:, ip[cx]])
                                d1 = 2*ax + sa; d2 = 2*bx + sb
                                Mm[d1, d2] = vm; Mr[d1, d2] = vr
                                Mm[d2, d1] = vm; Mr[d2, d1] = vr
                canon_R_m[x] = Mm
                canon_R_r[x] = Mr

    # Helper to read R(x) for ANY x with |x0|+|x1|+|x2| <= M_rng via O_h permutation + sign flip!
    def lookup_R(dx, dy, dz):
        coords = (dx, dy, dz)
        absv = (abs(dx), abs(dy), abs(dz))
        # Sort axes by ascending |coord|
        order = [0, 1, 2]
        if absv[order[0]] > absv[order[1]]: order[0], order[1] = order[1], order[0]
        if absv[order[1]] > absv[order[2]]: order[1], order[2] = order[2], order[1]
        if absv[order[0]] > absv[order[1]]: order[0], order[1] = order[1], order[0]
        key = (absv[order[0]], absv[order[1]], absv[order[2]])
        Cm = canon_R_m[key]
        Cr = canon_R_r[key]
        # Map physical dir d (0..5) -> canonical dir cd (0..5)
        # Canonical axis k (0..2) corresponds to physical axis order[k] with sign flip if coords[order[k]] < 0!
        d_map = [0] * 6
        for k in range(3):
            pax = order[k]
            flip = 1 if coords[pax] < 0 else 0
            d_map[2 * pax] = 2 * k + flip
            d_map[2 * pax + 1] = 2 * k + (1 - flip)
        idx = np.array(d_map, dtype=np.int32)
        return Cm[np.ix_(idx, idx)], Cr[np.ix_(idx, idx)]

    # Build dense Y_mid, Y_rad, X_mid, X_rad for all |dx|+|dy|+|dz| <= max_c!
    S = max_c
    sz = 2 * S + 1
    Y_mid = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    Y_rad = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    X_mid = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)
    X_rad = np.zeros((sz, sz, sz, 6, 6), dtype=np.float64)

    for dx in range(-S, S + 1):
        rem1 = S - abs(dx)
        for dy in range(-rem1, rem1 + 1):
            rem2 = rem1 - abs(dy)
            for dz in range(-rem2, rem2 + 1):
                ix, iy, iz = dx + S, dy + S, dz + S
                # Y(z)[d2, d1] = R(z + D[d1])[d2, d1] - delta_{z==0, d2==d1}
                for d1 in range(6):
                    Rm, Rr = lookup_R(dx + DIRS[d1][0], dy + DIRS[d1][1], dz + DIRS[d1][2])
                    Y_mid[ix, iy, iz, :, d1] = Rm[:, d1]
                    Y_rad[ix, iy, iz, :, d1] = Rr[:, d1]
                if dx == 0 and dy == 0 and dz == 0:
                    for d1 in range(6):
                        Y_mid[ix, iy, iz, d1, d1] -= 1.0
                        Y_rad[ix, iy, iz, d1, d1] += 2.0 * U_F64 * (abs(Y_mid[ix, iy, iz, d1, d1]) + 1.0)
                # X(z)[d2, d1] = R(z + D[d1] + D[d2])[d2, d1] - delta_{d2==d1, z==-D[d2]}
                for d2 in range(6):
                    for d1 in range(6):
                        Rm, Rr = lookup_R(
                            dx + DIRS[d1][0] + DIRS[d2][0],
                            dy + DIRS[d1][1] + DIRS[d2][1],
                            dz + DIRS[d1][2] + DIRS[d2][2],
                        )
                        vm = Rm[d2, d1]; vr = Rr[d2, d1]
                        if d2 == d1 and dx == -DIRS[d2][0] and dy == -DIRS[d2][1] and dz == -DIRS[d2][2]:
                            vm -= 1.0
                            vr += 2.0 * U_F64 * (abs(vm) + 1.0)
                        X_mid[ix, iy, iz, d2, d1] = vm
                        X_rad[ix, iy, iz, d2, d1] = vr

    log(f"[Green] Certified full Y/X tables (L1<={max_c}, {len(canon_R_m)} canon triples) in {time.time()-t0:.2f}s | "
        f"max Y_rad={Y_rad.max():.2e}, max X_rad={X_rad.max():.2e}")
    return Y_mid, Y_rad, X_mid, X_rad, S


# =============================================================================
# PART 3: TURN-WEIGHTED MEMORY-2 HSS LOWER BOUND (M=12, min_k=11, q=13)
# =============================================================================
def canon_word(steps):
    axis_map = [-1, -1, -1]
    sign_map = [0, 0, 0]
    nxt_axis = 0
    out = []
    for d in steps:
        ax = d >> 1
        sg = 1 if (d & 1) == 0 else -1
        if axis_map[ax] == -1:
            axis_map[ax] = nxt_axis
            sign_map[ax] = sg
            nxt_axis += 1
        na = axis_map[ax]
        ns = sg * sign_map[ax]
        out.append((na << 1) | (0 if ns == 1 else 1))
    return tuple(out)


def pack_word(w):
    """Pack canonical word tuple of len <= 12 (each step in 0..5) into one uint64: low 4 bits = len."""
    code = len(w)
    shift = 4
    for d in w:
        code |= (d << shift)
        shift += 3
    return code


def unpack_word(code):
    ln = code & 15
    code >>= 4
    out = []
    for _ in range(ln):
        out.append(code & 7)
        code >>= 3
    return tuple(out)


def build_lower_automaton(M=12, min_k=11):
    """Build exact O_h-canonical backward-suffix automaton for (M=12, min_k=11) with compact uint64 packing.
    State 0 is empty () (source, in-degree 0); states u >= 1 are all canonical backward words
    starting with 0 (+x) so d_in = OPP[0] = 1 (-x) identically!
    """
    t0 = time.time()
    sid = {0: 0}
    states_p = [0]
    rows = []
    cols = []
    es = []
    mults = []
    head = 0
    while head < len(states_p):
        w = unpack_word(states_p[head])
        pts = set()
        px = py = pz = 0
        used_axes = 0
        for d in w:
            ax = d >> 1
            if ax + 1 > used_axes: used_axes = ax + 1
            dx, dy, dz = DIRS[d]
            px += dx; py += dy; pz += dz
            pts.add((px, py, pz))
        cands = [(e, 1) for e in range(2 * used_axes)]
        if used_axes < 3:
            cands.append((2 * used_axes, 2 * (3 - used_axes)))
        for e, mult in cands:
            if DIRS[e] in pts:
                continue
            raw = (OPP[e],) + w
            px = py = pz = 0
            best_len = min(min_k, len(raw))
            for t_idx, d in enumerate(raw, 1):
                dx, dy, dz = DIRS[d]
                px += dx; py += dy; pz += dz
                if t_idx + abs(px) + abs(py) + abs(pz) <= M and t_idx > best_len:
                    best_len = t_idx
            cw_code = pack_word(canon_word(raw[:best_len]))
            dst = sid.get(cw_code)
            if dst is None:
                dst = len(states_p)
                sid[cw_code] = dst
                states_p.append(cw_code)
            rows.append(head)
            cols.append(dst)
            es.append(e)
            mults.append(mult)
        head += 1

    del sid
    states_arr = np.array(states_p, dtype=np.uint64)
    del states_p
    rows_arr = np.array(rows, dtype=np.int32); del rows
    cols_arr = np.array(cols, dtype=np.int32); del cols
    es_arr = np.array(es, dtype=np.int8); del es
    mults_arr = np.array(mults, dtype=np.int8); del mults
    gc.collect()
    log(f"[Lower] Built (M={M}, min_k={min_k}) automaton: {len(states_arr):,} states, {len(rows_arr):,} edges in {time.time()-t0:.2f}s")
    return states_arr, rows_arr, cols_arr, es_arr, mults_arr


def certify_taboo_weights_nr(states_arr, Y_mid, Y_rad, X_mid, X_rad, S, chunk_size=1024):
    """Streaming batched Neumaier-Rump + Higham certification of upper bounds w_hi[u, e]
    on X^{A(u)}(0, 0)[e, d_in] for EVERY state u >= 1 and EVERY exit direction e in 0..5!
    Flushes each dimension bucket immediately at chunk_size to keep peak RSS < 200 MB!
    """
    t0 = time.time()
    n = len(states_arr)
    state_w_hi = np.zeros((n, 6), dtype=np.float64)
    X0_m = X_mid[S, S, S]
    X0_r = X_rad[S, S, S]
    state_w_hi[0] = X0_m[:, 1] + X0_r[:, 1]

    max_gam = 0.0
    max_err_w = 0.0
    eye_cache = {}

    def flush_chunk(dim, chunk):
        nonlocal max_gam, max_err_w
        eye = eye_cache.get(dim)
        if eye is None:
            eye = np.eye(dim, dtype=np.float64)[None, :, :]
            eye_cache[dim] = eye
        gd1 = gamma_f64(dim + 2)
        gd2 = gamma_f64(dim + 3)
        us = np.array([it[0] for it in chunk], dtype=np.int32)
        BX = np.array([it[1] for it in chunk], dtype=np.int32)
        BY = np.array([it[2] for it in chunk], dtype=np.int32)
        BZ = np.array([it[3] for it in chunk], dtype=np.int32)
        BD = np.array([it[4] for it in chunk], dtype=np.int32)

        DX = BX[:, :, None] - BX[:, None, :] + S
        DY = BY[:, :, None] - BY[:, None, :] + S
        DZ = BZ[:, :, None] - BZ[:, None, :] + S
        DI = BD[:, :, None]
        DJ = BD[:, None, :]

        M_m = eye + Y_mid[DX, DY, DZ, DI, DJ]
        M_r = Y_rad[DX, DY, DZ, DI, DJ]
        b_m = Y_mid[BX + S, BY + S, BZ + S, BD, 1]
        b_r = Y_rad[BX + S, BY + S, BZ + S, BD, 1]
        ret_m = X_mid[S - BX, S - BY, S - BZ, :, BD]
        ret_r = X_rad[S - BX, S - BY, S - BZ, :, BD]

        R = np.linalg.inv(M_m)
        F = np.matmul(R, b_m[:, :, None])[:, :, 0]

        absR = np.abs(R)
        absM = np.abs(M_m)
        E_approx = eye - np.matmul(R, M_m)
        E_ub = (np.abs(E_approx) + U_F64 * eye) + gd1 * np.matmul(absR, absM) + np.matmul(absR, M_r)
        gam_inf = np.max(np.sum(E_ub, axis=2) * (1.0 + 4.0 * gd1), axis=1)
        cur_mg = float(gam_inf.max())
        assert cur_mg < 0.05, f"Neumaier-Rump contraction failed: gamma={cur_mg}"
        if cur_mg > max_gam: max_gam = cur_mg

        absF = np.abs(F)
        MF_m = np.matmul(M_m, F[:, :, None])[:, :, 0]
        res_approx = np.abs(b_m - MF_m)
        r_ub = (
            res_approx
            + gd2 * (np.abs(b_m) + np.matmul(absM, absF[:, :, None])[:, :, 0])
            + b_r
            + np.matmul(M_r, absF[:, :, None])[:, :, 0]
        ) * (1.0 + 4.0 * gd2)

        Rr_inf = np.max(np.matmul(absR, r_ub[:, :, None])[:, :, 0] * (1.0 + 4.0 * gd1), axis=1)
        eps_F = (Rr_inf / (1.0 - gam_inf)) * (1.0 + 4.0 * U_F64)

        dot_m = np.matmul(F[:, None, :], ret_m)[:, 0, :]
        dot_err = (
            gd2 * np.matmul(absF[:, None, :], np.abs(ret_m))[:, 0, :]
            + np.matmul(absF[:, None, :], ret_r)[:, 0, :]
            + eps_F[:, None] * np.sum(np.abs(ret_m) + ret_r, axis=1) * (1.0 + 4.0 * gd1)
        ) * (1.0 + 4.0 * gd2)
        w_hi = ((X0_m[None, :, 1] - dot_m) + (X0_r[None, :, 1] + dot_err)) * (1.0 + 8.0 * U_F64)
        cur_ew = float((X0_r[None, :, 1] + dot_err).max())
        if cur_ew > max_err_w: max_err_w = cur_ew
        state_w_hi[us] = w_hi

    bufs = {}
    for u in range(1, n):
        w = unpack_word(int(states_arr[u]))
        assert w[0] == 0
        pts = []
        p = (0, 0, 0)
        for d in w:
            dx, dy, dz = DIRS[d]
            p = (p[0] + dx, p[1] + dy, p[2] + dz)
            pts.append(p)
        A_set = set(pts)
        bx = []; by = []; bz = []; bd = []
        for ax, ay, az in pts:
            for di, (dx, dy, dz) in enumerate(DIRS):
                if (ax - dx, ay - dy, az - dz) not in A_set:
                    bx.append(ax); by.append(ay); bz.append(az); bd.append(di)
        dim = len(bx)
        b_list = bufs.get(dim)
        if b_list is None:
            b_list = []
            bufs[dim] = b_list
        b_list.append((u, bx, by, bz, bd))
        if len(b_list) == chunk_size:
            flush_chunk(dim, b_list)
            b_list.clear()

    for dim, b_list in bufs.items():
        if b_list:
            flush_chunk(dim, b_list)
            b_list.clear()

    log(f"[Lower] Neumaier-Rump certified {n-1:,} systems in {time.time()-t0:.2f}s | "
        f"max_gamma={max_gam:.2e}, max_w_err={max_err_w:.2e}")
    return state_w_hi


def certify_lower_bound():
    """Certify exact lower bound mu_3 >= lo_frac via Turn-Weighted Memory-2 HSS + Holder (q=12)."""
    t0 = time.time()
    bs_frac = Fraction(79, 400)
    q = 12
    M = 14
    min_k = 11

    # Certify Green's function tables for all retained vertex differences.
    Y_mid, Y_rad, X_mid, X_rad, S = certify_turn_green_arrays(bs_frac, max_c=14)

    # Build the backward-suffix automaton.
    states, rows, cols, es, mults = build_lower_automaton(M=M, min_k=min_k)
    n = len(states)

    # 3. Neumaier-Rump certify upper bounds on all taboo loop weights
    state_w_hi = certify_taboo_weights_nr(states, Y_mid, Y_rad, X_mid, X_rad, S)
    del states, Y_mid, Y_rad, X_mid, X_rad
    gc.collect()

    # Restrict strictly to the closed subgraph u >= 1 (state 0 has in-degree 0!)
    mask_sub = rows >= 1
    r_sub = rows[mask_sub] - 1
    c_sub = cols[mask_sub] - 1
    assert int(c_sub.min()) >= 0, "Transition back into empty state 0!"
    e_sub = es[mask_sub]
    m_sub = mults[mask_sub].astype(np.int64)
    n_sub = n - 1
    del rows, cols, es, mults, mask_sub

    # Compute outward-rounded upper bound on w_hi(u, e)^q, quantized UP to integer W_int / D_W!
    w_edge = state_w_hi[r_sub + 1, e_sub]
    del state_w_hi
    assert float(w_edge.min()) > 0.0
    # Outward-rounded power w_edge^q, quantized UP to the integer grid 1/D_W.
    #   fl(w_edge**q)      <= w^q (1 + 4 q u)                     (4q*u covers the pow rounding)
    #   wq_hi              = fl(w_edge**q)(1 + 4 q u) >= w^q (1 + 4 q u)^2
    #   x                  = fl(wq_hi * D_W) <= wq_hi D_W (1 + u) <= w^q D_W (1 + 4 q u)^2 (1 + u)
    #   W_int = ceil(x) + 2 >= x + 1 >= w^q D_W,  and W_int <= w^q D_W (1 + 2u) + 3.
    # The two added units absorb the rounding of x and of the ceil comparison without changing the
    # grid by more than 2/1e17 = 2e-17 relative; the audit below re-checks the margin in float64.
    D_W = 10 ** 17
    wq_hi = (w_edge ** q) * (1.0 + 4.0 * q * U_F64)
    x = wq_hi * D_W
    W_int = np.ceil(x).astype(np.int64) + 2
    assert bool(np.all(W_int >= x + 1))
    W_eff_f = m_sub.astype(np.float64) * W_int.astype(np.float64)
    W_eff_i = m_sub * W_int
    del w_edge, wq_hi, W_int, m_sub

    # 4. Untrusted float64 power iteration on u >= 1 for Perron witness v!
    v = np.ones(n_sub, dtype=np.float64)
    for _ in range(110):
        vn = np.bincount(r_sub, weights=W_eff_f * v[c_sub], minlength=n_sub)
        mx = float(vn.max())
        v = vn / mx + 1e-8
    # Quantize to strictly positive int64 in [1, 10^7]
    vi = np.maximum(1, np.rint(v * 1e7).astype(np.int64))
    del v, W_eff_f

    # 5. Exact int64 Collatz-Wielandt check on ALL n_sub = 1,117,893 states!
    max_we = int(W_eff_i.max())
    max_vi = int(vi.max())
    assert 6 * max_we * max_vi < (1 << 62), f"int64 overflow risk: 6*{max_we}*{max_vi}"
    # r_sub is sorted in non-decreasing order with at most 6 edges per row -> exact reduceat!
    edge_terms = W_eff_i * vi[c_sub]
    row_sums = np.zeros(n_sub, dtype=np.int64)
    # Find start index of each distinct row in r_sub
    row_starts = np.empty(n_sub + 1, dtype=np.int32)
    row_counts = np.bincount(r_sub, minlength=n_sub)
    row_starts[0] = 0
    np.cumsum(row_counts, out=row_starts[1:])
    max_deg = int(row_counts.max())
    assert max_deg <= 6
    for k_slot in range(max_deg):
        has_k = row_counts > k_slot
        idx_e = row_starts[:-1][has_k] + k_slot
        row_sums[has_k] += edge_terms[idx_e]
    del edge_terms, row_starts, row_counts

    # Find exact maximum ratio max_u (row_sums[u] / vi[u])!
    ratios = row_sums.astype(np.float64) / vi.astype(np.float64)
    best_u = int(np.argmax(ratios))
    lam_num = int(row_sums[best_u])
    lam_den = int(vi[best_u])
    # Verify EVERY row in exact int64: row_sums[u] * lam_den <= lam_num * vi[u]
    # Note: lam_num ~ 2e15, lam_den ~ 1e7 -> product ~ 2e22 > 2^63!
    # So round lam_num / (lam_den * D_W) UP to an exact rational Lambda = L_num / L_den with small L_den = 10^10,
    # wait: we want row_sums[u] / (D_W * vi[u]) <= L_num / L_den!
    # Since Lambda ~ 1.4e-8, write Lambda = L_num / 10^18 where L_num ~ 1.4e10!
    # Check: row_sums[u] / (10^17 * vi[u]) <= L_num / 10^18  <==>  10 * row_sums[u] <= L_num * vi[u]!!
    # Check overflow: L_num ~ 1.5e10, max(vi) <= 10^7 => L_num * max(vi) ~ 1.5e17 < 2^62!!
    L_den = 10 ** 18
    L_num = (lam_num * 10 + lam_den - 1) // lam_den
    # Bump L_num by +1 to be safely above any tie and verify EVERY state in exact int64!
    while True:
        assert L_num * max_vi < (1 << 62) and 10 * int(row_sums.max()) < (1 << 62)
        bad = np.nonzero(np.int64(10) * row_sums > np.int64(L_num) * vi)[0]
        if len(bad) == 0:
            break
        # Update L_num from worst violating row in exact Python int
        u_b = int(bad[0])
        L_num = (int(row_sums[u_b]) * 10 + int(vi[u_b]) - 1) // int(vi[u_b])

    # 6. Final EXACT Python-int Holder inequality check:
    #    mu_3 >= Lambda^{-1/(q-1)} = (L_den / L_num)^{1/(q-1)}!
    #    Find largest 5-decimal rational lo_int / 100000 satisfying lo_int^{q-1} * L_num <= 100000^{q-1} * L_den!
    mu_est = (L_den / L_num) ** (1.0 / (q - 1))
    GRID = 10 ** 6
    lo_int = int(math.floor(mu_est * GRID))
    while (lo_int ** (q - 1)) * L_num > (GRID ** (q - 1)) * L_den:
        lo_int -= 1
    while ((lo_int + 1) ** (q - 1)) * L_num <= (GRID ** (q - 1)) * L_den:
        lo_int += 1
    assert (lo_int ** (q - 1)) * L_num <= (GRID ** (q - 1)) * L_den
    lo_frac = Fraction(lo_int, GRID)
    log(f"[Lower] Certified exact Turn-Weighted HSS bound: mu_3 >= {lo_frac} = {float(lo_frac):.6f} "
        f"(raw {mu_est:.8f}, Lambda<={L_num}/{L_den}, {time.time()-t0:.2f}s)")
    return lo_frac


"""Finite-memory upper certificate for nearest-neighbour cubic lattice walks."""
import os
for _key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[_key] = "1"
import itertools
import json
import mmap
import resource
import sys
import time
import numpy as np

# Sizes are allocation hints. Every generated layer must fill the allocation exactly.
FULL = [1,1,2,6,22,92,402,1832,8453,39640,176454,711310,2508425,7696854,
        20100668,44010674,73174718,81100527]
CAP_NUM, CAP_DEN = 4726719, 1000000
CHUNK = 65536
pop = np.array([i.bit_count() for i in range(256)], np.uint8)
directions = np.arange(6, dtype=np.uint8)
bits = (1 << directions).astype(np.uint8)
delta = np.array([[int(d==2*k)-int(d==2*k+1) for k in range(3)] for d in range(6)],
                 np.int32)
clock = time.monotonic
start_time = clock()


def report(*args):
    sys.stderr.write(" ".join(str(a) for a in (round(clock()-start_time, 2),) + args) + "\n")
    sys.stderr.flush()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def frames():
    perms = []
    for order in itertools.permutations(range(3)):
        for signs in itertools.product(range(2), repeat=3):
            perms.append(tuple(2*order[d//2]+((d & 1)^signs[d//2]) for d in range(6)))
    mapped = np.empty((4,48,6),np.uint8)
    frame = np.empty_like(mapped)
    for axes in range(4):
        for j,p in enumerate(perms):
            for e,d in enumerate(p):
                q = list(range(6))
                if d//2 >= axes:
                    for sign in range(2):
                        q[2*axes+sign] = 2*(d//2)+sign
                        q[2*(d//2)+sign] = 2*axes+(sign^(d&1))
                mapped[axes,j,e] = q[d]
                frame[axes,j,e] = perms.index(tuple(q[t] for t in p))
    return mapped, frame


MAPPED, FRAME = frames()


def pack(x,y,z,nx,ny,frame):
    return ((x+16) | ((y+16)<<5) | ((z+16)<<10) |
            (nx<<15) | (ny<<20) | (frame.astype(np.int32)<<25)).astype(np.uint32)


def array(length, dtype):
    """Release large transient buffers to the OS when their last view disappears."""
    size = length*np.dtype(dtype).itemsize
    if size < 8*1024*1024:
        return np.empty(length,dtype)
    return np.ndarray(length,dtype=dtype,buffer=mmap.mmap(-1,size))


class Offsets:
    """First-child indices, sampled every 32 rows. A row has at most six children."""
    def __init__(self, n):
        self.low = array(n+1, np.uint8)
        self.high = array(n//32+1, np.uint32)

    def write(self, lo, values):
        hi = lo+len(values)
        first = (-lo)%32
        self.high[(lo+first)//32:(hi+31)//32] = values[first::32]
        small = values-self.high[np.arange(lo,hi,dtype=np.uint32)>>5]
        require(not len(small) or int(small.max())<=186, "bad directory offset")
        self.low[lo:hi] = small

    def get(self, ids):
        return self.high[ids>>5]+self.low[ids]

    def span(self, lo, hi):
        return self.low[lo:hi+1]+self.high[np.arange(lo,hi+1,dtype=np.uint32)>>5]


class FourBitCodes:
    """Losslessly pack a layer whose codes fall in 16 consecutive values."""
    def __init__(self,codes,bias):
        self.bias = bias
        self.pairs = array((len(codes)+1)//2,np.uint8)
        for lo in range(0,len(codes),CHUNK):
            block = codes[lo:lo+CHUNK]
            require(block.min()>=bias and block.max()<bias+16,"four-bit code overflow")
            digits = block-bias
            pairs = digits[::2].copy()
            pairs[:len(digits)//2] |= digits[1::2]<<4
            self.pairs[lo//2:lo//2+len(pairs)] = pairs

    def __getitem__(self,selection):
        lo,hi = selection.start,selection.stop
        out = np.empty(hi-lo,np.uint8)
        even = lo+(lo%2)
        odd = lo+1-(lo%2)
        out[even-lo::2] = self.pairs[even//2:(hi+1)//2] & 15
        out[odd-lo::2] = self.pairs[odd//2:hi//2] >> 4
        return out+self.bias if self.bias else out


class LastOffsets:
    """One byte per pair of offsets: six bits for the even row, two for its degree."""
    def __init__(self,directory):
        self.high = directory.high
        old = directory.low
        self.pairs = array((len(old)+1)//2,np.uint8)
        for lo in range(0,len(old),CHUNK):
            block = old[lo:lo+CHUNK]
            evens = block[::2].copy()
            require(evens.max()<=63,"terminal pair offset overflow")
            degree = block[1::2].astype(np.int16)-evens[:len(block)//2]
            require(not len(degree) or (degree.min()>=0 and degree.max()<=2),
                    "terminal parent degree overflow")
            evens[:len(degree)] |= degree.astype(np.uint8)<<6
            self.pairs[lo//2:lo//2+len(evens)] = evens

    def get(self,ids):
        pair = self.pairs[ids>>1]
        return self.high[ids>>5]+(pair & 63)+(ids & 1)*(pair>>6)

    def span(self,lo,hi):
        return self.get(np.arange(lo,hi+1,dtype=np.uint32))


class Graph:
    """The chronological trie, with links F deleting the oldest step."""
    def __init__(self, sizes, anchor=13, anchor_batch=8192):
        self.sizes = sizes
        self.anchor = min(anchor,len(sizes)-1)
        self.anchor_batch = anchor_batch
        self.code = [np.zeros(1,np.uint8),np.zeros(1,np.uint8)]
        self.fail = [None,np.zeros(1,np.uint32)]
        self.offset = [Offsets(1)]
        self.offset[0].write(0,np.array([0,1],np.uint32))
        self.extra = [None]
        prev_mask = np.array([1],np.uint8)
        geom = pack(1,0,0,1,0,np.array([0],np.uint32))
        K = len(sizes)
        for a in range(1,K):
            n = sizes[a]
            terminal = a==K-1
            nxt = 0 if terminal else sizes[a+1]
            mask = None if terminal else array(n,np.uint8)
            if not terminal:
                self.offset.append(Offsets(n))
                self.code.append(array(nxt,np.uint8))
                if a+1<=self.anchor:
                    self.fail.append(array(nxt,np.uint32))
            # At the last level all endpoints are neighbours of the origin.
            gnext = array(nxt,np.uint16 if a==K-2 else np.uint32)
            extras, factors = [], []
            offset = 0
            for lo,hi,suffix in self.chunks(a):
                old_mask = prev_mask[suffix]
                if terminal:
                    compact = geom[lo:hi]
                    e = compact & 7
                    sd = MAPPED[compact>>9,(compact>>3)&63,e]
                    bit = bits[sd]
                    require(np.all(old_mask & bit), "terminal rotation missing")
                    rank = pop[old_mask & (bit-1)]
                    self.code[a][lo:hi] |= (rank+1)<<3
                    continue
                old_base = self.offset[a-1].get(suffix)
                g = geom[lo:hi].astype(np.int32)
                x,y,z = [(g>>k & 31)-16 for k in (0,5,10)]
                nx,ny = [(g>>k & 31) for k in (15,20)]
                nz = a-nx-ny
                fr = g>>25
                used = (nx>0).astype(np.uint8)+(ny>0)+(nz>0)
                suffix_used = used-(nx==1)
                valid = np.empty((hi-lo,6),bool)
                ranks = np.empty((hi-lo,6),np.uint8)
                gs = np.empty((hi-lo,6),gnext.dtype)
                hit_code = np.zeros(hi-lo,np.uint8)
                for e,(dx,dy,dz) in enumerate(delta):
                    sd = MAPPED[suffix_used,fr,e]
                    sb = bits[sd]
                    rank = pop[old_mask & (sb-1)]
                    ranks[:,e] = rank
                    xx,yy,zz = x+dx,y+dy,z+dz
                    ax,ay,az = abs(xx),abs(yy),abs(zz)
                    dist = ax+ay+az
                    eligible = (e<=2*used) & ((old_mask & sb)!=0)
                    hit = dist==0
                    if np.any(hit):
                        require(np.all(eligible[hit]), "closing edge missing from suffix")
                        hit_code[hit] = (rank[hit]+1)<<3
                    cx,cy,cz = nx+(e//2==0),ny+(e//2==1),nz+(e//2==2)
                    budget = a+1+dist
                    ok = budget<=K
                    valid[:,e] = eligible & ~hit & ok
                    new_frame = FRAME[suffix_used,fr,e]
                    if a==K-2:
                        # The direction from a unit endpoint back to the oldest site.
                        close_dir = (xx==1)+2*(yy==-1)+3*(yy==1)+4*(zz==-1)+5*(zz==1)
                        next_axes = (cx>1).astype(np.uint16)+(cy>0)+(cz>0)
                        gs[:,e] = close_dir+(new_frame.astype(np.uint16)<<3)+(next_axes<<9)
                    else:
                        gs[:,e] = pack(xx,yy,zz,cx,cy,new_frame)
                self.code[a][lo:hi] |= hit_code
                m = (valid*bits).sum(axis=1,dtype=np.uint8)
                mask[lo:hi] = m
                count = np.cumsum(pop[m],dtype=np.uint32)
                width = int(count[-1])
                require(offset+width<=nxt, "layer exceeds allocation")
                base = count-pop[m]+offset
                self.offset[a].write(lo,base)
                stop = offset+width
                self.code[a+1][offset:stop] = ranks[valid]
                gnext[offset:stop] = gs[valid]
                if a+1<=self.anchor:
                    self.fail[a+1][offset:stop] = np.repeat(old_base,pop[m])+ranks[valid]
                rows,es = np.nonzero(valid & (directions==2*used[:,None]))
                if len(rows):
                    extras.append(base[rows]+pop[m[rows] & (bits[es]-1)])
                    factors.append((2*(3-used[rows])).astype(np.int32))
                offset = stop
            require(offset==nxt,"layer size mismatch")
            if not terminal:
                self.offset[a].write(n,np.array([nxt],np.uint32))
            if extras:
                self.extra.append((np.concatenate(extras),np.concatenate(factors)))
            else:
                self.extra.append(None)
            prev_mask,geom = mask,gnext
            if n>100000:
                report("generated layer",a,n)

        # Even ages have even displacement parity, so no closing direction.
        for age in range(2,K-1,2):
            self.code[age] = FourBitCodes(self.code[age],0)
        self.code[-1] = FourBitCodes(self.code[-1],8)
        self.offset[-1] = LastOffsets(self.offset[-1])

    def chunks(self, a):
        if a<=self.anchor:
            for lo in range(0,self.sizes[a],CHUNK):
                hi = min(lo+CHUNK,self.sizes[a])
                yield lo,hi,self.fail[a][lo:hi]
            return
        # Each fixed range at the anchor has consecutive descendants on every level.
        for start in range(0,self.sizes[self.anchor],self.anchor_batch):
            lo,hi = start,min(start+self.anchor_batch,self.sizes[self.anchor])
            f = self.fail[self.anchor][lo:hi]
            for k in range(self.anchor,a):
                b = self.offset[k].span(lo,hi)
                lo,hi = int(b[0]),int(b[-1])
                if hi==lo:
                    break
                f = (np.repeat(self.offset[k-1].get(f),np.diff(b))+
                     (self.code[k+1][lo:hi]&7))
            if hi!=lo:
                yield lo,hi,f

    def corrections(self,a,lo,hi,f,weights):
        """Tx(s)-Tx(Fs), using only old weights at levels a and a+1."""
        current = weights[a]
        base = self.offset[a-1].get(f)
        if a+1==len(self.sizes):
            hits = self.code[a][lo:hi]>>3
            return -current[base+(hits-1)].astype(np.int32)
        corr = np.zeros(hi-lo,np.int32)
        if a%2:
            hits = self.code[a][lo:hi]>>3
            hit = hits!=0
            corr[hit] = -current[base[hit]+(hits[hit]-1)].astype(np.int32)
        child = self.offset[a].span(lo,hi)
        first,stop = int(child[0]),int(child[-1])
        if a+1<=self.anchor:
            shorter = self.fail[a+1][first:stop]
        else:
            shorter = np.repeat(base,np.diff(child))+(self.code[a+1][first:stop]&7)
        dif = weights[a+1][first:stop].astype(np.int32)-current[shorter].astype(np.int32)
        if self.extra[a] is not None:
            ids,fac = self.extra[a]
            left,right = np.searchsorted(ids,[first,stop])
            dif[ids[left:right]-first] *= fac[left:right]
        prefix_sum = np.empty(stop-first+1,np.int64)
        prefix_sum[0] = 0
        np.cumsum(dif,dtype=np.int64,out=prefix_sum[1:])
        corr += np.diff(prefix_sum[child-first]).astype(np.int32)
        return corr



from bisect import bisect_right
from functools import lru_cache


# A slow oracle. Physical steps, coordinates, symmetry and suffix trimming here
# are independent of the frame table, trie and row-difference implementation.
ORACLE_STEPS = ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
KNOWN = (6,30,150,726,3534,16926,81390,387966,1853886,8809878)


def canonical(word):
    names = {}
    result = []
    for d in word:
        axis, sign = divmod(d,2)
        if axis not in names:
            names[axis] = 2*len(names)+sign
        result.append(names[axis]^sign)
    return tuple(result)


def oracle(word,k):
    points = [(0,0,0)]
    x=y=z=0
    for d in word:
        dx,dy,dz = ORACLE_STEPS[d]
        x,y,z = x+dx,y+dy,z+dz
        points.append((x,y,z))
    for direction,(dx,dy,dz) in enumerate(ORACLE_STEPS):
        nx,ny,nz = x+dx,y+dy,z+dz
        if (nx,ny,nz) in points:
            continue
        extended = word+(direction,)
        for j,(ox,oy,oz) in enumerate(points):
            if len(extended)-j+abs(nx-ox)+abs(ny-oy)+abs(nz-oz)<=k:
                successor = canonical(extended[j:])
                yield direction,successor,j==0 and successor==extended
                break
        else:
            raise RuntimeError("oracle lost one-step suffix")


def small_audit(k):
    from random import Random
    random = Random(9231)
    current = [()]
    known = {():random.randrange(2000,12000)}
    sizes, values, expected = [], [], []
    oracle_worst = None
    for age in range(k):
        sizes.append(len(current))
        values.append(np.fromiter((known[w] for w in current),np.uint16,len(current)))
        sums = np.empty(len(current),np.int32)
        children = []
        for i,word in enumerate(current):
            total = tiny_total = 0
            for _,successor,is_child in oracle(word,k):
                if successor not in known:
                    require(is_child,"oracle row has an undiscovered shorter successor")
                    children.append(successor)
                    known[successor] = random.randrange(2000,12000)
                total += known[successor]
                tiny_total += 1+known[successor]%32
            residual = CAP_DEN*tiny_total-CAP_NUM*(1+known[word]%32)
            oracle_worst = residual if oracle_worst is None else max(oracle_worst,residual)
            sums[i] = total
        expected.append(sums)
        current = children
    require(not current,"oracle produced an extra layer")
    del known
    g = Graph(sizes,anchor=6,anchor_batch=17) if k==12 else Graph(sizes)
    def product(v):
        output = [np.array([6*int(v[1][0])],np.int32)]
        for a in range(1,k):
            new = np.empty(sizes[a],np.int32)
            for lo,hi,f in g.chunks(a):
                new[lo:hi] = output[-1][f]+g.corrections(a,lo,hi,f,v)
            output.append(new)
        return output
    y = product(values)
    for actual,target in zip(y,expected):
        require(np.array_equal(actual,target),"small weighted row mismatch")
    tiny = [1+v%32 for v in values]
    worst,checked = maximum_row_residual(g,tiny,CAP_NUM,CAP_DEN)
    require(worst==oracle_worst and checked==sum(sizes),"final row evaluator disagrees with oracle")
    ones = [np.ones(n,np.int32) for n in sizes]
    counts = []
    for _ in range(10):
        ones = product(ones)
        counts.append(int(ones[0][0]))
    target = KNOWN if k>=10 else KNOWN[:9]+(8858118,)
    require(tuple(counts)==target,"walk count mismatch")
    report("audited all rows",k,sum(sizes),"counts",counts)


class TestWeights:
    def __init__(self,a):
        self.salt = 65537*a

    def __getitem__(self,indices):
        if isinstance(indices,slice):
            indices = np.arange(indices.start,indices.stop,dtype=np.uint64)
        mixed = np.asarray(indices,np.uint64)*2654435761+self.salt
        return (1+mixed%60000).astype(np.uint16)


def deep_audit(g):
    @lru_cache(maxsize=50000)
    def children(w):
        return tuple(d for d,_,keep in oracle(w,18) if keep)

    @lru_cache(maxsize=50000)
    def decode(a,i):
        if not a:
            return ()
        directory = g.offset[a-1]
        block = bisect_right(directory.high,i)-1
        start = 32*block
        relative = i-int(directory.high[block])
        stop = min(start+32,g.sizes[a-1])
        parent = start+bisect_right(directory.span(start,stop-1)-directory.high[block],relative)-1
        base = int(directory.get(parent))
        word = decode(a-1,parent)
        choices = children(word)
        require(int(directory.get(parent+1))-base==len(choices),"deep child count mismatch")
        return word+(choices[i-base],)

    @lru_cache(maxsize=100000)
    def rank(w):
        if not w:
            return 0
        parent = w[:-1]
        return int(g.offset[len(parent)].get(rank(parent)))+children(parent).index(w[-1])

    rng = np.random.default_rng(20261207)
    levels = len(g.sizes)
    sampled = [set() for _ in range(levels)]
    needed = [set() for _ in range(levels)]
    for a in range(1,levels):
        n = g.sizes[a]
        ids = {j for j in (0,1,31,32,8191,8192,n-2,n-1) if 0<=j<n}
        ids.update(map(int,rng.integers(0,n,80 if a>=13 else 8)))
        sampled[a] = ids
        for i in ids:
            word = decode(a,i)
            require(rank(word)==i,"deep index mismatch")
            while word:
                needed[len(word)].add(rank(word))
                word = canonical(word[1:])
    weights = [TestWeights(a) for a in range(levels)]
    prev = {0:6*int(weights[1][0])}
    for a in range(1,levels):
        indices = np.array(sorted(needed[a]),np.int64)
        output = {}
        for lo,hi,f in g.chunks(a):
            left,right = np.searchsorted(indices,[lo,hi])
            for number in indices[left:right]:
                i = int(number)
                w = decode(a,i)
                sf = f[i-lo:i-lo+1]
                require(int(sf[0])==rank(canonical(w[1:])),"deep suffix link mismatch")
                output[i] = prev[int(sf[0])]+int(g.corrections(a,i,i+1,sf,weights)[0])
                if i in sampled[a]:
                    expect = sum(int(weights[len(t)][rank(t)]) for _,t,_ in oracle(w,18))
                    require(output[i]==expect,"deep weighted row mismatch")
        require(len(output)==len(indices),"missing deep rows")
        prev = output
    children.cache_clear()
    decode.cache_clear()
    rank.cache_clear()
    report("sampled full graph",sum(map(len,sampled[1:13])),sum(map(len,sampled[13:])))

def closing_weights(g,a,lo,hi,f,weights):
    """Contribution lost by a move onto the oldest vertex."""
    if a%2==0:
        return np.zeros(hi-lo,np.int32)
    rank = g.code[a][lo:hi]>>3
    if a==len(g.sizes)-1:
        return weights[a][g.offset[a-1].get(f)+(rank-1)].astype(np.int32)
    out = np.zeros(hi-lo,np.int32)
    hit = rank!=0
    out[hit] = weights[a][g.offset[a-1].get(f[hit])+(rank[hit]-1)]
    return out


def warm_start(g,weights,last,rounds):
    """Approximate v(Fs)-v(s) from the leaves up; integrate from the root down."""
    p, q = 47272, 10000
    sizes = g.sizes[:last+1]
    # Before the leaf update, earlier difference layers become available as scratch.
    first = sum(sizes[:last-1])
    last_parent = max(first,sizes[last])
    buffer = array(last_parent+sizes[last-1],np.uint16)
    gap = []
    start = 0
    for a,n in enumerate(sizes[:-1]):
        if a==last-1:
            start = last_parent
        gap.append(buffer[start:start+n])
        start += n
    for it in range(rounds):
        for a in range(last-1,0,-1):
            for lo,hi,f in g.chunks(a):
                total = closing_weights(g,a,lo,hi,f,weights)
                b = g.offset[a].span(lo,hi)
                begin,end = int(b[0]),int(b[-1])
                if a+1==last:
                    if last<=g.anchor:
                        cf = g.fail[last][begin:end]
                    else:
                        cf = np.repeat(g.offset[a-1].get(f),np.diff(b))+(g.code[last][begin:end]&7)
                    contributions = (closing_weights(g,last,begin,end,cf,weights)*q+p//2)//p
                else:
                    contributions = gap[a+1][begin:end].astype(np.int32)
                if g.extra[a] is not None:
                    ids,factors = g.extra[a]
                    left,right = np.searchsorted(ids,[begin,end])
                    contributions[ids[left:right]-begin] *= factors[left:right]
                prefix = np.empty(end-begin+1,np.int64)
                prefix[0] = 0
                np.cumsum(contributions,dtype=np.int64,out=prefix[1:])
                total += np.diff(prefix[b-begin]).astype(np.int32)
                gap[a][lo:hi] = np.minimum(65535,(total.astype(np.int64)*q+p//2)//p)
        gap[0][0] = weights[0][0] = 54000
        for a in range(1,last+1):
            for lo,hi,f in g.chunks(a):
                if a==last:
                    difference = (closing_weights(g,a,lo,hi,f,weights)*q+p//2)//p
                else:
                    difference = gap[a][lo:hi].astype(np.int32)
                proposal = np.maximum(1,gap[a-1][f].astype(np.int32)-difference)
                old = weights[a][lo:hi].astype(np.int32)
                alpha = (6,10,7,12)[it%4]
                new = np.clip(old+(alpha*(proposal-old)+5)//10,1,65000)
                if a==last:
                    buffer[lo:hi] = new
                else:
                    gap[a][lo:hi] = proposal
                    weights[a][lo:hi] = new
        weights[last][:] = buffer[:sizes[last]]
    report("warm start through age",last,"sweeps",rounds)


def smoothing_pass(g,w):
    """One rounded power step. The tables implement exact integer quotient and remainder."""
    p,q = 47266,10000
    scratch = array(max(g.sizes),np.uint16)
    rem = [array(max(g.sizes[k:-1:2]),np.int8) for k in (0,1)]
    base = (p*np.arange(65536,dtype=np.int64)//q).astype(np.int32)
    grid = np.arange(6*65535+1,dtype=np.int64)
    new = (grid*q+p//2)//p+1
    error = grid-p*new//q
    require(error.min()>=-128 and error.max()<=127,"smoothing remainder overflow")
    error = error.astype(np.int8)
    table = new.astype(np.uint32)
    root = 6*int(w[1][0])
    require(int(table[root])<=65535,"root overflow")
    w[0][0] = table[root]
    rem[0][0] = error[root]
    for a in range(1,len(w)):
        for lo,hi,f in g.chunks(a):
            y = base[w[a-1][f]]+rem[(a-1)%2][f]+g.corrections(a,lo,hi,f,w)
            require(y.min()>=0 and y.max()<=6*65535,"invalid smoothing sum")
            out = table[y]
            require(out.max()<=65535,"smoothing weight overflow")
            scratch[lo:hi] = out
            if a+1<len(w):
                rem[a%2][lo:hi] = error[y]
        w[a][:] = scratch[:len(w[a])]

class FineLevel:
    """Exact integer weight = table[coarse index] + signed adjustment."""
    def __init__(self,coarse,adjustment,table):
        self.coarse = coarse
        self.adjustment = adjustment
        self.table = table

    def __getitem__(self,idx):
        return self.table[self.coarse[idx]]+self.adjustment[idx]


def exact_powers(g,w,repetitions):
    grid = np.arange(65536,dtype=np.int64)
    table = grid.astype(np.int32)
    scale = 100000
    rest = [array(n,np.int8) for n in g.sizes]
    for part in rest:
        part.fill(0)
    tails = array(max(g.sizes),np.int8)
    for it in range(repetitions):
        old = [FineLevel(co,r,table) for co,r in zip(w,rest)]
        scale = (scale*472665+50000)//100000
        new_table = (grid*scale//100000).astype(np.int32)
        root = 6*int(old[1][0])+1
        ix = (root*100000+scale//2)//scale
        require(0<=ix<=65535 and -128<=root-int(new_table[ix])<=127,"root packing overflow")
        rest[0][0] = root-int(new_table[ix])
        w[0][0] = ix
        for a in range(1,len(w)):
            exceptions = []
            for lo,hi,f in g.chunks(a):
                # v_new = T v_old + 1; the additive ones cancel in the row difference.
                value = new_table[w[a-1][f]]+rest[a-1][f]+g.corrections(a,lo,hi,f,old)
                require(value.min()>=1,"nonpositive refined weight")
                offset = value-new_table[w[a][lo:hi]]
                outside = (offset < -128) | (offset > 127)
                if np.any(outside):
                    bigger = value[outside].astype(np.int64)
                    coarse = (bigger*100000+scale//2)//scale
                    require(coarse.max()<=65535,"fine coarse index overflow")
                    replacement = bigger-new_table[coarse]
                    require(replacement.min()>=-128 and replacement.max()<=127,
                            "fine offset overflow")
                    offset[outside] = replacement
                    exceptions.append(((lo+np.flatnonzero(outside)).astype(np.uint32),
                                       coarse.astype(np.uint16)))
                tails[lo:hi] = offset
            for idx,coarse in exceptions:
                w[a][idx] = coarse
            rest[a][:] = tails[:len(w[a])]
        table = new_table
        report("exact power",it+1)
    return [FineLevel(co,r,table) for co,r in zip(w,rest)]

class RowRemainders:
    """Store exact signed nine-bit differences in an 8-bit array and a sign bitmap."""
    def __init__(self,n):
        self.low = array(n,np.uint8)
        self.sign = array((n+7)//8,np.uint8)
        self.sign.fill(0)

    def put(self,lo,x):
        require(x.min()>=-256 and x.max()<=255,"row remainder overflow")
        hi = lo+len(x)
        self.low[lo:hi] = x & 255
        # Short unaligned ends share a byte with the adjacent chunk.
        left = min(hi,lo+(-lo)%8)
        right = max(left,hi-hi%8)
        for k in itertools.chain(range(lo,left),range(right,hi)):
            mask = 1 << (k%8)
            byte = int(self.sign[k//8]) & (255^mask)
            self.sign[k//8] = byte | (mask if x[k-lo]<0 else 0)
        if right>left:
            self.sign[left//8:right//8] = np.packbits(x[left-lo:right-lo]<0,bitorder="little")

    def get(self,idx):
        negative = (self.sign[idx>>3]>>(idx & 7)) & 1
        return self.low[idx].astype(np.int32)-256*negative.astype(np.int32)


def maximum_row_residual(g, weights, p, q):
    """Return max_s (q*(T weights)[s] - p*weights[s]) and the row count.

    The only mutable state is scratch storage for row sums from the preceding
    layer. Each stored remainder is exact; the reference rate only saves RAM.
    """
    remainders = [RowRemainders(max(g.sizes[k:-1:2])) for k in (0,1)]
    ref_num, ref_den = 472665, 100000
    root_weight = int(weights[0][0])
    root_sum = 6*int(weights[1][0])
    require(root_weight>0, "nonpositive start weight")
    worst = q*root_sum - p*root_weight
    root_remainder = root_sum - ref_num*root_weight//ref_den
    remainders[0].put(0, np.array([root_remainder],np.int64))
    checked = 1
    for age in range(1,len(weights)):
        previous = remainders[(age-1)%2]
        current = remainders[age%2]
        stop = 0
        for lo,hi,suffix in g.chunks(age):
            require(lo==stop and hi>lo, "gap or overlap in verifier coverage")
            stop = hi
            suffix_weights = weights[age-1][suffix].astype(np.int64)
            suffix_sums = (ref_num*suffix_weights)//ref_den + previous.get(suffix)
            row_sums = suffix_sums + g.corrections(age,lo,hi,suffix,weights)
            row_weights = weights[age][lo:hi].astype(np.int64)
            require(row_weights.min()>0 and row_sums.min()>=0, "invalid weight or row sum")
            residual = q*row_sums - p*row_weights
            worst = max(worst,int(residual.max()))
            if age+1<len(weights):
                current.put(lo,row_sums - (ref_num*row_weights)//ref_den)
        require(stop==g.sizes[age], "incomplete verification layer")
        checked += stop
    return worst, checked


def upper_certificate():
    for k in (8,10,12,14):
        small_audit(k)
    g = Graph(FULL)
    deep_audit(g)
    w = [array(n,np.uint16) for n in FULL]
    for level in w:
        level.fill(54000)
    previous = 12
    for last,rounds in ((12,12),(14,4),(16,2),(17,6)):
        for a in range(previous+1,last+1):
            for lo,hi,f in g.chunks(a):
                values = w[a-1][f].astype(np.int32)
                closing = (g.code[a][lo:hi]>>3)!=0
                w[a][lo:hi] = np.maximum(1,values-closing*((211*values+500)//1000))
        warm_start(g,w,last,rounds)
        previous = last
    for _ in range(2):
        smoothing_pass(g,w)
    witness = exact_powers(g,w,3)
    for layer in witness:
        for part in (layer.coarse,layer.adjustment,layer.table):
            part.flags.writeable = False
    worst, checked = maximum_row_residual(g,witness,CAP_NUM,CAP_DEN)
    require(checked==sum(FULL), "incomplete certificate")
    require(worst<=0, "supersolution inequality failed")
    report("verified rows",checked,"maximum integer residual",worst)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    report("peak RSS bytes",rss if sys.platform=="darwin" else 1024*rss,
           "CPU seconds",round(time.process_time(),2))
    return Fraction(CAP_NUM, CAP_DEN)





# =============================================================================
# BOTH HALVES, ONE ENCLOSURE
# =============================================================================
def main():
    t0 = time.time()
    lower = certify_lower_bound()
    log(f"[total] lower endpoint done in {time.time() - t0:.1f}s")
    t1 = time.time()
    upper = upper_certificate()
    log(f"[total] upper endpoint done in {time.time() - t1:.1f}s")
    assert lower < upper, (lower, upper)
    print(json.dumps({"interval": [str(lower), str(upper)]}))


if __name__ == "__main__":
    main()

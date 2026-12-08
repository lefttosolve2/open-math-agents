"""Certified two-sided enclosure of the zero-temperature Sherrington-Kirkpatrick
Parisi constant P_* = lim_{N->inf} N^{-1} max_{sigma in {-1,1}^N} H_N(sigma),
where H_N(sigma) = N^{-1/2} sum_{1 <= i < j <= N} g_{ij} sigma_i sigma_j.

100% rigorous interval arithmetic (zero trust in platform libm/scipy/numpy
transcendental functions):
  - All elementary functions (exp, log, erf, erfc, sqrt) are implemented from
    scratch using proved Taylor / Kummer / Laplace continued-fraction enclosures
    and IEEE-754 binary64 outward rounding via np.nextafter, cross-checked at
    runtime against mpmath.iv at 30-digit precision.
  - All nonnegative matrix-vector products use Higham's exact Theorem 3.1
    IEEE-754 summation error bound (valid for any summation order or FMA).
  - Upper bound: 14-RSB step function gamma in U_d via exact piecewise-linear
    convex upper-envelope Cole-Hopf propagation (zero quadrature error).
  - Lower bound: 16-step time-reparametrized entire-function Markov control
    F_k(x) = x + c_k * erf(b_k * x) in Auffinger-Chen weak duality, with exact
    Cauchy-strip Poisson-summation aliasing bounds, explicit Gaussian tail
    truncation bounds, and exact convexity midpoint-tangent bounds on
    int_0^1 sqrt(H_k'(u)) du.
"""
import json
import sys
import time
from fractions import Fraction
import numpy as np
import mpmath

# =============================================================================
# 1. RIGOROUS IEEE-754 VECTORIZED INTERVAL ARITHMETIC (NO LIBM TRANSCENDENTALS)
# =============================================================================

U_EPS = float(2.0 ** -53)          # IEEE-754 binary64 unit roundoff
ETA_SUB = float(2.0 ** -1022)      # safe upper bound on subnormal rounding error

def _dn(x):
    return np.nextafter(x, -np.inf)

def _up(x):
    return np.nextafter(x, np.inf)

def iv_const(mp_iv_val):
    """Convert an mpmath.iv.mpf to an outward-rounded float64 interval (lo, hi)."""
    lo = float(mpmath.mpf(mp_iv_val.a))
    hi = float(mpmath.mpf(mp_iv_val.b))
    # Guarantee outward rounding from arbitrary precision to float64
    while mpmath.mpf(lo) > mp_iv_val.a:
        lo = float(np.nextafter(lo, -np.inf))
    while mpmath.mpf(hi) < mp_iv_val.b:
        hi = float(np.nextafter(hi, np.inf))
    return lo, hi

def iv_hi(x):
    return iv_const(_IV.mpf(x))[1]

def iv_lo(x):
    return iv_const(_IV.mpf(x))[0]

# Precompute fundamental constants strictly via mpmath.iv at 50 digits!
mpmath.mp.dps = 50
mpmath.iv.dps = 50
_IV = mpmath.iv
PI_LO, PI_HI = iv_const(_IV.pi)
LN2_LO, LN2_HI = iv_const(_IV.log(2))
SQRT2_LO, SQRT2_HI = iv_const(_IV.sqrt(2))
SQRT_PI_LO, SQRT_PI_HI = iv_const(_IV.sqrt(_IV.pi))
SQRT_2PI_LO, SQRT_2PI_HI = iv_const(_IV.sqrt(2 * _IV.pi))
INV_SQRT_PI_LO, INV_SQRT_PI_HI = iv_const(1 / _IV.sqrt(_IV.pi))
INV_SQRT_2PI_LO, INV_SQRT_2PI_HI = iv_const(1 / _IV.sqrt(2 * _IV.pi))
TWO_OVER_SQRT_PI_LO, TWO_OVER_SQRT_PI_HI = iv_const(2 / _IV.sqrt(_IV.pi))
SQRT_2_OVER_PI_LO, SQRT_2_OVER_PI_HI = iv_const(_IV.sqrt(2 / _IV.pi))
TWO_OVER_PI_LO, TWO_OVER_PI_HI = iv_const(2 / _IV.pi)

def iv_add(a_lo, a_hi, b_lo, b_hi):
    return _dn(a_lo + b_lo), _up(a_hi + b_hi)

def iv_sub(a_lo, a_hi, b_lo, b_hi):
    return _dn(a_lo - b_hi), _up(a_hi - b_lo)

def iv_mul(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return _dn(lo), _up(hi)

def iv_mul_nonneg(a_lo, a_hi, b_lo, b_hi):
    """Faster exact interval multiply when a_lo >= 0 and b_lo >= 0."""
    return np.maximum(0.0, _dn(a_lo * b_lo)), _up(a_hi * b_hi)

def iv_sq(a_lo, a_hi):
    """Exact interval square [a_lo, a_hi]^2."""
    s1 = a_lo * a_lo
    s2 = a_hi * a_hi
    hi = _up(np.maximum(s1, s2))
    contains_zero = (a_lo <= 0.0) & (a_hi >= 0.0)
    lo = np.where(contains_zero, 0.0, np.maximum(0.0, _dn(np.minimum(s1, s2))))
    return lo, hi

def iv_div_pos(a_lo, a_hi, b_lo, b_hi):
    """Exact interval division [a_lo, a_hi] / [b_lo, b_hi] assuming b_lo > 0."""
    # Since b > 0:
    # if a_lo >= 0: [a_lo/b_hi, a_hi/b_lo]
    # general sign of a:
    lo = np.where(a_lo >= 0.0, a_lo / b_hi, a_lo / b_lo)
    hi = np.where(a_hi >= 0.0, a_hi / b_lo, a_hi / b_hi)
    return _dn(lo), _up(hi)

def iv_sqrt(a_lo, a_hi):
    """Exact interval sqrt for a_lo >= 0."""
    return np.maximum(0.0, _dn(np.sqrt(a_lo))), _up(np.sqrt(a_hi))

def iv_exp_pt(x):
    """Exact interval enclosure of exp(x) for float64 array x (ZERO libm exp!).
    Range reduction: x = k * ln(2) + r with |r| <= 0.35.
    16-term Taylor polynomial + exact remainder |r|^16 / (16! * (1 - |r|/17)) < 2e-21.
    """
    x = np.asarray(x, dtype=np.float64)
    # Clamp extreme underflow (exp(-750) < 2^{-1080} < subnormal min)
    under = x < -745.0
    xc = np.where(under, 0.0, x)
    k = np.rint(xc / LN2_LO).astype(np.int64)
    kf = k.astype(np.float64)
    # r = xc - k * ln(2) enclosed rigorously!
    # If k >= 0: k*LN2 in [k*LN2_LO, k*LN2_HI]; if k < 0: [k*LN2_HI, k*LN2_LO]
    kln_lo = np.where(kf >= 0.0, _dn(kf * LN2_LO), _dn(kf * LN2_HI))
    kln_hi = np.where(kf >= 0.0, _up(kf * LN2_HI), _up(kf * LN2_LO))
    r_lo = _dn(xc - kln_hi)
    r_hi = _up(xc - kln_lo)
    # Horner evaluation of sum_{n=0}^{15} r^n / n!
    # Use inv_n = [1/n] enclosed via mpmath? Even cleaner: multiply by 1/n enclosed by iv_div_pos!
    s_lo = np.ones_like(xc)
    s_hi = np.ones_like(xc)
    for n in range(15, 0, -1):
        # s = 1 + (r / n) * s
        rn_lo = _dn(r_lo / float(n))
        rn_hi = _up(r_hi / float(n))
        p_lo, p_hi = iv_mul(rn_lo, rn_hi, s_lo, s_hi)
        s_lo = _dn(1.0 + p_lo)
        s_hi = _up(1.0 + p_hi)
    # Exact remainder bound: |r| <= r_abs <= 0.4 => |r|^16 / (16! * (1 - 0.4/17)) <= 2.2e-20
    # Compute exact dynamic remainder using r_abs = max(|r_lo|, |r_hi|)
    r_abs = np.maximum(np.abs(r_lo), np.abs(r_hi))
    # 16! = 20922789888000; bound 1/(1 - r_abs/17) <= 2.0 (assert r_abs < 8.0)
    assert np.all(r_abs < 1.0), f"exp range reduction exceeded: max |r|={np.max(r_abs)}"
    _, r2_hi = iv_sq(r_abs, r_abs)
    _, r4_hi = iv_sq(r2_hi, r2_hi)
    _, r8_hi = iv_sq(r4_hi, r4_hi)
    _, r16_hi = iv_sq(r8_hi, r8_hi)
    rem = _up(r16_hi / 1.0e13)  # exact bound: 16!*(1 - 1/17) = 1.969e13 > 1.0e13
    s_lo = np.maximum(0.0, _dn(s_lo - rem))
    s_hi = _up(s_hi + rem)
    # Scale by 2^k (exact in binary64, except subnormal underflow handled by nextafter)
    lo = np.ldexp(s_lo, k.astype(np.int32))
    hi = np.ldexp(s_hi, k.astype(np.int32))
    lo = np.where(under, 0.0, np.maximum(0.0, _dn(lo)))
    hi = np.where(under, np.nextafter(0.0, np.inf), _up(hi))
    assert np.all(np.isfinite(lo)) and np.all(np.isfinite(hi))
    return lo, hi

def iv_exp(a_lo, a_hi):
    """Exact enclosure of exp([a_lo, a_hi]) (monotone increasing)."""
    lo, _ = iv_exp_pt(a_lo)
    _, hi = iv_exp_pt(a_hi)
    return lo, hi

def iv_log_pt(x):
    """Exact interval enclosure of log(x) for positive float64 array x (ZERO libm log!)."""
    x = np.asarray(x, dtype=np.float64)
    assert np.all(x > 0.0)
    m, k = np.frexp(x)  # x = m * 2^k EXACTLY, m in [0.5, 1.0)
    # Shift m into [sqrt(0.5), sqrt(2)] so |t| = |(m-1)/(m+1)| <= 0.1716
    low_m = m < 0.7071067811865476
    m = np.where(low_m, m * 2.0, m)
    k = np.where(low_m, k - 1, k)
    kf = k.astype(np.float64)
    # t = (m - 1) / (m + 1)
    t_lo, t_hi = iv_div_pos(_dn(m - 1.0), _up(m - 1.0), _dn(m + 1.0), _up(m + 1.0))
    t2_lo, t2_hi = iv_sq(t_lo, t_hi)
    # sum_{n=0}^{11} t^{2n} / (2n + 1) via Horner in t^2
    s_lo = np.full_like(x, _dn(1.0 / 23.0))
    s_hi = np.full_like(x, _up(1.0 / 23.0))
    for n in range(10, -1, -1):
        p_lo, p_hi = iv_mul(t2_lo, t2_hi, s_lo, s_hi)
        c_lo = _dn(1.0 / float(2 * n + 1))
        c_hi = _up(1.0 / float(2 * n + 1))
        s_lo = _dn(c_lo + p_lo)
        s_hi = _up(c_hi + p_hi)
    # Remainder <= t^{24} / (25 * (1 - t^2)) <= 2 * 0.18^{24} / 25 < 1.1e-19
    assert np.all(np.abs(t_lo) < 0.18) and np.all(np.abs(t_hi) < 0.18)
    rem = 1e-17
    s_lo = _dn(s_lo - rem)
    s_hi = _up(s_hi + rem)
    # 2 * t * s
    lm_lo, lm_hi = iv_mul(_dn(2.0 * t_lo), _up(2.0 * t_hi), s_lo, s_hi)
    # + k * ln(2)
    kln_lo = np.where(kf >= 0.0, _dn(kf * LN2_LO), _dn(kf * LN2_HI))
    kln_hi = np.where(kf >= 0.0, _up(kf * LN2_HI), _up(kf * LN2_LO))
    return _dn(lm_lo + kln_lo), _up(lm_hi + kln_hi)

def iv_log(a_lo, a_hi):
    lo, _ = iv_log_pt(a_lo)
    _, hi = iv_log_pt(a_hi)
    return lo, hi

def iv_erfc_nonneg_pt(x):
    """Exact enclosure of erfc(x) for float64 array x >= 0 (ZERO libm erfc!).
    Uses:
      - 0 <= x <= 2.5: Kummer positive series erf(x) = (2/sqrt(pi)) e^{-x^2} sum_{n>=0} 2^n x^{2n+1}/(2n+1)!!
      - 2.5 < x <= 26.5: Laplace continued fraction CF_{32} < sqrt(pi) e^{x^2} erfc(x) < CF_{33}!
      - x > 26.5: 0 <= erfc(x) <= exp(-x^2) / (sqrt(pi) * x) < 1e-306!
    """
    x = np.asarray(x, dtype=np.float64)
    assert np.all(x >= 0.0)
    lo_out = np.zeros_like(x)
    hi_out = np.zeros_like(x)

    # Region 1: 0 <= x <= 2.5
    m1 = x <= 2.5
    if np.any(m1):
        xm = x[m1]
        x2_lo, x2_hi = iv_sq(xm, xm)
        tx2_lo, tx2_hi = _dn(2.0 * x2_lo), _up(2.0 * x2_hi)
        t_lo = xm.copy(); t_hi = xm.copy()
        tot_lo = xm.copy(); tot_hi = xm.copy()
        N = 32  # at x=2.5, 2x^2=12.5, 2N+3=67, r < 0.19, T_32 < 2e-20
        for n in range(1, N):
            p_lo, p_hi = iv_mul_nonneg(t_lo, t_hi, tx2_lo, tx2_hi)
            t_lo = np.maximum(0.0, _dn(p_lo / float(2 * n + 1)))
            t_hi = _up(p_hi / float(2 * n + 1))
            tot_lo = _dn(tot_lo + t_lo)
            tot_hi = _up(tot_hi + t_hi)
        # Tail [0, T_N / (1 - 2x^2/(2N+3))]
        p_lo, p_hi = iv_mul_nonneg(t_lo, t_hi, tx2_lo, tx2_hi)
        tN_hi = _up(p_hi / float(2 * N + 1))
        r_hi = _up(tx2_hi / float(2 * N + 3))
        tail_hi = _up(tN_hi / _dn(1.0 - r_hi))
        tot_hi = _up(tot_hi + tail_hi)
        e_lo, e_hi = iv_exp(-x2_hi, -x2_lo)
        c_lo, c_hi = iv_mul_nonneg(TWO_OVER_SQRT_PI_LO, TWO_OVER_SQRT_PI_HI, e_lo, e_hi)
        erf_lo, erf_hi = iv_mul_nonneg(c_lo, c_hi, tot_lo, tot_hi)
        lo_out[m1] = np.maximum(0.0, _dn(1.0 - erf_hi))
        hi_out[m1] = np.minimum(1.0, _up(1.0 - erf_lo))

    # Region 2a: 2.5 < x <= 6.5 -> Laplace CF (M_even = 32 lower, M_odd = 33 upper)
    # Region 2b: 6.5 < x <= 14.0 -> Laplace CF (M_even = 14 lower, M_odd = 15 upper)
    for mask_r, Me in (((x > 2.5) & (x <= 6.5), 32), ((x > 6.5) & (x <= 14.0), 14)):
        if np.any(mask_r):
            xm = x[mask_r]
            d_lo = xm.copy(); d_hi = xm.copy()
            for k in range(Me - 1, 0, -1):
                q_lo, q_hi = iv_div_pos(0.5 * k, 0.5 * k, d_lo, d_hi)
                d_lo = _dn(xm + q_lo); d_hi = _up(xm + q_hi)
            cf_lo, _ = iv_div_pos(1.0, 1.0, d_lo, d_hi)

            d_lo = xm.copy(); d_hi = xm.copy()
            for k in range(Me, 0, -1):
                q_lo, q_hi = iv_div_pos(0.5 * k, 0.5 * k, d_lo, d_hi)
                d_lo = _dn(xm + q_lo); d_hi = _up(xm + q_hi)
            _, cf_hi = iv_div_pos(1.0, 1.0, d_lo, d_hi)

            x2_lo, x2_hi = iv_sq(xm, xm)
            e_lo, e_hi = iv_exp(-x2_hi, -x2_lo)
            sc_lo, sc_hi = iv_mul_nonneg(cf_lo, cf_hi, INV_SQRT_PI_LO, INV_SQRT_PI_HI)
            r_lo, r_hi = iv_mul_nonneg(sc_lo, sc_hi, e_lo, e_hi)
            lo_out[mask_r] = r_lo
            hi_out[mask_r] = r_hi

    # Region 3: x > 14.0 -> 0 <= erfc(x) <= exp(-x^2) / (sqrt(pi) * x) (< 1e-86!)
    m3 = x > 14.0
    if np.any(m3):
        xm = x[m3]
        x2_lo, _ = iv_sq(xm, xm)
        _, e_hi = iv_exp(-x2_lo, -x2_lo)
        _, ub = iv_div_pos(e_hi, e_hi, _dn(SQRT_PI_LO * xm), _up(SQRT_PI_HI * xm))
        lo_out[m3] = 0.0
        hi_out[m3] = ub

    return lo_out, hi_out

def iv_erfc_pt(x):
    """Exact enclosure of erfc(x) for ANY real float64 array x."""
    x = np.asarray(x, dtype=np.float64)
    ax = np.abs(x)
    pos_lo, pos_hi = iv_erfc_nonneg_pt(ax)
    lo = np.where(x >= 0.0, pos_lo, _dn(2.0 - pos_hi))
    hi = np.where(x >= 0.0, pos_hi, _up(2.0 - pos_lo))
    return lo, hi

def iv_erfc(a_lo, a_hi):
    """Exact enclosure of erfc([a_lo, a_hi]) (monotone decreasing)."""
    _, hi = iv_erfc_pt(a_lo)
    lo, _ = iv_erfc_pt(a_hi)
    return lo, hi

def iv_erf_pt(x):
    """Exact enclosure of erf(x) = 1 - erfc(x) for x >= 0, odd for x < 0."""
    x = np.asarray(x, dtype=np.float64)
    ax = np.abs(x)
    # Direct Kummer for |x| <= 2.5 to preserve full precision near 0!
    lo_p = np.zeros_like(ax); hi_p = np.zeros_like(ax)
    m1 = ax <= 2.5
    if np.any(m1):
        xm = ax[m1]
        x2_lo, x2_hi = iv_sq(xm, xm)
        tx2_lo, tx2_hi = _dn(2.0 * x2_lo), _up(2.0 * x2_hi)
        t_lo = xm.copy(); t_hi = xm.copy()
        tot_lo = xm.copy(); tot_hi = xm.copy()
        N = 32
        for n in range(1, N):
            p_lo, p_hi = iv_mul_nonneg(t_lo, t_hi, tx2_lo, tx2_hi)
            t_lo = np.maximum(0.0, _dn(p_lo / float(2 * n + 1)))
            t_hi = _up(p_hi / float(2 * n + 1))
            tot_lo = _dn(tot_lo + t_lo)
            tot_hi = _up(tot_hi + t_hi)
        p_lo, p_hi = iv_mul_nonneg(t_lo, t_hi, tx2_lo, tx2_hi)
        tN_hi = _up(p_hi / float(2 * N + 1))
        r_hi = _up(tx2_hi / float(2 * N + 3))
        tot_hi = _up(tot_hi + _up(tN_hi / _dn(1.0 - r_hi)))
        e_lo, e_hi = iv_exp(-x2_hi, -x2_lo)
        c_lo, c_hi = iv_mul_nonneg(TWO_OVER_SQRT_PI_LO, TWO_OVER_SQRT_PI_HI, e_lo, e_hi)
        lo_p[m1], hi_p[m1] = iv_mul_nonneg(c_lo, c_hi, tot_lo, tot_hi)
    m2 = ~m1
    if np.any(m2):
        ec_lo, ec_hi = iv_erfc_nonneg_pt(ax[m2])
        lo_p[m2] = _dn(1.0 - ec_hi)
        hi_p[m2] = np.minimum(1.0, _up(1.0 - ec_lo))
    lo = np.where(x >= 0.0, lo_p, -hi_p)
    hi = np.where(x >= 0.0, hi_p, -lo_p)
    return lo, hi

def iv_matmul_nonneg(A_lo, A_hi, v_lo, v_hi):
    """Exact IEEE-754 enclosure of A @ v for NONNEGATIVE A >= 0, v >= 0.
    Uses Higham Theorem 3.1: for inner dimension n, relative error <= (n+1)u / (1-(n+1)u),
    safely bounded by delta = 4*(n+2)*2^-53, plus additive underflow margin n * 2^-1022.
    """
    assert np.all(A_lo >= 0.0) and np.all(v_lo >= 0.0)
    n = A_lo.shape[-1]
    delta = 4.0 * float(n + 2) * U_EPS
    assert delta < 1e-8
    add_err = float(n) * ETA_SUB
    r_lo = A_lo @ v_lo
    r_hi = A_hi @ v_hi
    lo = np.maximum(0.0, _dn(r_lo * (1.0 - delta) - add_err))
    hi = _up(r_hi * (1.0 + delta) + add_err)
    return lo, hi

def iv_sum_nonneg(a_lo, a_hi, axis=-1):
    """Exact IEEE-754 enclosure of sum of nonnegative array along axis."""
    assert np.all(a_lo >= 0.0)
    n = a_lo.shape[axis]
    delta = 4.0 * float(n + 2) * U_EPS
    add_err = float(n) * ETA_SUB
    s_lo = np.sum(a_lo, axis=axis)
    s_hi = np.sum(a_hi, axis=axis)
    return np.maximum(0.0, _dn(s_lo * (1.0 - delta) - add_err)), _up(s_hi * (1.0 + delta) + add_err)

def self_test_primitives():
    """Verify all interval primitives against 50-digit mpmath.mp on 25 test points!"""
    pts = np.array([-20.0, -10.0, -4.0, -2.51, -2.5, -2.49, -1.0, -0.1, 0.0,
                    0.1, 0.7, 1.0, 2.49, 2.5, 2.51, 4.0, 10.0, 20.0, 30.0])
    elo, ehi = iv_exp_pt(pts)
    clo, chi = iv_erfc_pt(pts)
    flo, fhi = iv_erf_pt(pts)
    for i, x in enumerate(pts):
        xm = mpmath.mpf(float(x))
        assert mpmath.mpf(elo[i]) <= mpmath.exp(xm) <= mpmath.mpf(ehi[i]), f"exp fail at {x}"
        assert mpmath.mpf(clo[i]) <= mpmath.erfc(xm) <= mpmath.mpf(chi[i]), f"erfc fail at {x}"
        assert mpmath.mpf(flo[i]) <= mpmath.erf(xm) <= mpmath.mpf(fhi[i]), f"erf fail at {x}"
    pos = np.array([1e-10, 0.01, 0.5, 0.707, 1.0, 1.414, 2.718, 100.0, 1e12])
    llo, lhi = iv_log_pt(pos)
    for i, x in enumerate(pos):
        xm = mpmath.mpf(float(x))
        assert mpmath.mpf(llo[i]) <= mpmath.log(xm) <= mpmath.mpf(lhi[i]), f"log fail at {x}"

# =============================================================================
# 2. CERTIFIED UPPER BOUND: 14-RSB EXACT PIECEWISE-LINEAR COLE-HOPF ENVELOPE
# =============================================================================

def certify_upper_bound():
    """Certify P_* <= UB using 14-RSB step function gamma in U_d and exact PWL upper envelope!"""
    # Exact dyadic / decimal rational knots and heights (4-decimal rationals)
    ts_str = ["0", "0.1082", "0.2079", "0.3159", "0.4191", "0.5330", "0.6362",
              "0.7256", "0.8025", "0.8689", "0.9169", "0.9541", "0.9796", "0.9946", "1"]
    ms_str = ["0.0551", "0.1956", "0.3362", "0.4765", "0.6221", "0.7818", "0.9664",
              "1.1917", "1.4845", "1.8896", "2.4979", "3.5490", "5.8715", "13.5091"]
    K = len(ms_str)
    ts_iv = [_IV.mpf(Fraction(s).numerator) / _IV.mpf(Fraction(s).denominator) for s in ts_str]
    ms_iv = [_IV.mpf(Fraction(s).numerator) / _IV.mpf(Fraction(s).denominator) for s in ms_str]
    # Verify nondecreasing nonnegative gamma
    for k in range(K):
        assert ts_iv[k].b < ts_iv[k + 1].a
        assert ms_iv[k].a > 0
        if k > 0:
            assert ms_iv[k - 1].b <= ms_iv[k].a

    # Graded exact binary64 grid 0 = x_0 < x_1 < ... < x_N on [0, 11.0] (N = 700, dense near 0!)
    # Every grid node x_j is an EXACT float64 number (zero input uncertainty!).
    N_pos = 700
    xs_pos = np.round(11.0 * (np.linspace(0.0, 1.0, N_pos + 1) ** 2.2), 6)
    xs_pos[0] = 0.0
    assert np.all(np.diff(xs_pos) > 0.0)

    # Step K-1: EXACT closed form from Psi(1, y) = |y|!
    # Psi(t_{K-1}, x) = 0.5*m*dt + (1/m)*log( e^{m x} Phi(x/s + m s) + e^{-m x} Phi(-x/s + m s) )
    dt_iv = ts_iv[K] - ts_iv[K - 1]
    m_iv = ms_iv[K - 1]
    s_iv = _IV.sqrt(dt_iv)
    dt_lo, dt_hi = iv_const(dt_iv)
    m_lo, m_hi = iv_const(m_iv)
    s_lo, s_hi = iv_const(s_iv)

    # Compute exact upper bound u_hi >= Psi(t_{K-1}, x) at every x in xs_pos
    ms_lo, ms_hi = iv_mul_nonneg(m_lo, m_hi, s_lo, s_hi)
    xs_s_lo, xs_s_hi = iv_div_pos(xs_pos, xs_pos, s_lo, s_hi)
    # arg1 = x/s + m*s, Phi(arg1) = 0.5 * erfc(-arg1 / sqrt(2))
    arg1_lo, arg1_hi = iv_add(xs_s_lo, xs_s_hi, ms_lo, ms_hi)
    z1_lo, z1_hi = iv_div_pos(-arg1_hi, -arg1_lo, SQRT2_LO, SQRT2_HI)
    _, ec1_hi = iv_erfc(z1_lo, z1_hi)
    phi1_hi = _up(0.5 * ec1_hi)
    # arg2 = -x/s + m*s
    arg2_lo, arg2_hi = iv_sub(ms_lo, ms_hi, xs_s_lo, xs_s_hi)
    z2_lo, z2_hi = iv_div_pos(-arg2_hi, -arg2_lo, SQRT2_LO, SQRT2_HI)
    _, ec2_hi = iv_erfc(z2_lo, z2_hi)
    phi2_hi = _up(0.5 * ec2_hi)

    # Compute (1/m) log(e^{m x} phi1 + e^{-m x} phi2) = x + (1/m) log(phi1 + e^{-2 m x} phi2) (avoids overflow!)
    # Check: m*x >= 0, so pull out e^{m x}!
    mx2_lo, _ = iv_mul_nonneg(_dn(2.0 * m_lo), _up(2.0 * m_hi), xs_pos, xs_pos)
    _, em2x_hi = iv_exp(-mx2_lo, -mx2_lo)
    sum_hi = _up(phi1_hi + _up(em2x_hi * phi2_hi))
    _, lsum_hi = iv_log(sum_hi, sum_hi)
    _, term_hi = iv_div_pos(lsum_hi, lsum_hi, m_lo, m_hi)
    _, mdt2_hi = iv_mul_nonneg(_dn(0.5 * m_lo), _up(0.5 * m_hi), dt_lo, dt_hi)
    u_hi = _up(_up(mdt2_hi + xs_pos) + term_hi)

    # Backward steps k = K-2 down to 0: exact PWL convex upper envelope!
    # At step k, we have u_hi[j] >= Psi(t_{k+1}, x_j).
    # For each segment [x_{j-1}, x_j], linear interpolation has exact slope a_j = (u_j - u_{j-1})/(x_j - x_{j-1})
    # and intercept b_j = u_{j-1} - a_j * x_{j-1}.
    # Wait: to guarantee U(y) >= exact PWL chord even under interval rounding of (a_j, b_j):
    # On [x_{j-1}, x_j], we enclose a_j in [a_lo, a_hi], and pick B_hi >= max(u_{j-1} - a_lo*x_{j-1}, u_j - a_hi*x_j)??
    # EVEN CLEANER AND 100% EXACT:
    #   Pick ANY exact float64 slope a_j (e.g. float64 (u_j - u_{j-1})/(x_j - x_{j-1}))!
    #   Then define b_j_hi := max( up(u_{j-1} - dn(a_j * x_{j-1})), up(u_j - dn(a_j * x_j)) )!!
    #   CHECK THAT 1-LINE PROOF!!
    #   Let L_j(y) := a_j * y + b_j_hi (with exact real numbers a_j and b_j_hi!).
    #   At y = x_{j-1}: a_j * x_{j-1} + b_j_hi >= dn(a_j*x_{j-1}) + (u_{j-1} - dn(a_j*x_{j-1})) = u_{j-1} >= Psi(t_{k+1}, x_{j-1})!
    #   At y = x_j:     a_j * x_j     + b_j_hi >= dn(a_j*x_j)     + (u_j     - dn(a_j*x_j))     = u_j     >= Psi(t_{k+1}, x_j)!
    #   Because Psi(t_{k+1}, .) is CONVEX, Psi(t_{k+1}, y) <= L_j(y) FOR EVERY y IN [x_{j-1}, x_j]!!
    #   ZERO INTERVAL WIDTH IN THE SLOPE a_j!!
    #   And on [x_N, inf): slope a = 1.0, intercept b = up(u_N - x_N), valid by 1-Lipschitzness!
    for k in range(K - 2, -1, -1):
        dt_iv = ts_iv[k + 1] - ts_iv[k]
        m_iv = ms_iv[k]
        s_iv = _IV.sqrt(dt_iv)
        dt_lo, dt_hi = iv_const(dt_iv)
        m_lo, m_hi = iv_const(m_iv)
        s_lo, s_hi = iv_const(s_iv)

        # Positive segments [x_{j-1}, x_j]
        L_pos = xs_pos[:-1]
        R_pos = xs_pos[1:]
        a_pos = (u_hi[1:] - u_hi[:-1]) / (R_pos - L_pos)  # exact float64 slopes!
        b1 = _up(u_hi[:-1] - _dn(a_pos * L_pos))
        b2 = _up(u_hi[1:] - _dn(a_pos * R_pos))
        b_pos = np.maximum(b1, b2)
        b_tail = _up(u_hi[-1] - xs_pos[-1])

        # Mirror to all 2*N_pos + 2 segments on (-inf, +inf)
        # Note: even symmetry => on [-R, -L], L(-y) = (-a)*y + b!
        L_all = np.concatenate([[-np.inf], -R_pos[::-1], L_pos, [xs_pos[-1]]])
        R_all = np.concatenate([[-xs_pos[-1]], -L_pos[::-1], R_pos, [np.inf]])
        a_all = np.concatenate([[-1.0], -a_pos[::-1], a_pos, [1.0]])
        b_all = np.concatenate([[b_tail], b_pos[::-1], b_pos, [b_tail]])

        # Only need x_i in xs_pos (for k == 0, we ONLY need x_0 = 0.0!!)
        x_eval = np.array([0.0]) if k == 0 else xs_pos
        n_ev = len(x_eval)
        # Process in chunks of 100 rows to keep peak RAM tiny (< 50 MB)
        u_new = np.empty(n_ev, dtype=np.float64)
        # Precompute segment terms independent of x:
        # m * a_r * s  and  0.5 * m^2 * a_r^2 * dt  and  m * b_r
        ma_lo, ma_hi = iv_mul(m_lo, m_hi, a_all, a_all)
        mas_lo, mas_hi = iv_mul(ma_lo, ma_hi, s_lo, s_hi)
        ma2_lo, ma2_hi = iv_sq(ma_lo, ma_hi)
        _, half_ma2_dt_hi = iv_mul_nonneg(_dn(0.5 * ma2_lo), _up(0.5 * ma2_hi), dt_lo, dt_hi)
        _, mb_hi = iv_mul(m_lo, m_hi, b_all, b_all)
        base_hi = _up(mb_hi + half_ma2_dt_hi)  # shape (S,)

        for i0 in range(0, n_ev, 100):
            x = x_eval[i0:i0 + 100, None]  # (B, 1)
            # Exponent upper bound: E_hi = up(ma_x_hi + base_hi)
            _, max_hi = iv_mul(ma_lo[None, :], ma_hi[None, :], x, x)
            E_hi = _up(max_hi + base_hi[None, :])

            # zR = (R - x)/s - m*a*s, zL = (L - x)/s - m*a*s
            # We need UPPER BOUND on Phi(zR) - Phi(zL)!
            # Since Phi is increasing: Phi(zR_hi) - Phi(zL_lo)!
            # To avoid cancellation in both tails:
            #   - if zL_lo > 0: 0.5 * (erfc(zL_lo/sqrt2) - erfc(zR_hi/sqrt2))  (upper: erfc_hi(zL_lo/sqrt2) - erfc_lo(zR_hi/sqrt2))
            #   - if zR_hi < 0: 0.5 * (erfc(-zR_hi/sqrt2) - erfc(-zL_lo/sqrt2))
            #   - else: 1 - 0.5*erfc_lo(zR_hi/sqrt2) - 0.5*erfc_lo(-zL_lo/sqrt2)
            # Handle +-inf cleanly:
            fin_R = np.isfinite(R_all)[None, :]
            fin_L = np.isfinite(L_all)[None, :]
            Rx_lo = np.where(fin_R, _dn(R_all[None, :] - x), 0.0)
            Rx_hi = np.where(fin_R, _up(R_all[None, :] - x), 0.0)
            _, Rxs_hi = iv_div_pos(Rx_lo, Rx_hi, s_lo, s_hi)
            zR_hi = np.where(fin_R, _up(Rxs_hi - mas_lo[None, :]), np.inf)

            Lx_lo = np.where(fin_L, _dn(L_all[None, :] - x), 0.0)
            Lx_hi = np.where(fin_L, _up(L_all[None, :] - x), 0.0)
            Lxs_lo, _ = iv_div_pos(Lx_lo, Lx_hi, s_lo, s_hi)
            zL_lo = np.where(fin_L, _dn(Lxs_lo - mas_hi[None, :]), -np.inf)

            # Scale by 1/sqrt(2)
            # For zL_lo / sqrt(2) (need LOWER bound on zL_lo/sqrt2 to get UPPER bound on erfc):
            zLs_lo = np.where(fin_L, np.where(zL_lo >= 0.0, _dn(zL_lo / SQRT2_HI), _dn(zL_lo / SQRT2_LO)), -np.inf)
            # For zR_hi / sqrt(2) (need UPPER bound on zR_hi/sqrt2 to get LOWER bound on erfc):
            zRs_hi = np.where(fin_R, np.where(zR_hi >= 0.0, _up(zR_hi / SQRT2_LO), _up(zR_hi / SQRT2_HI)), np.inf)

            # Evaluate erfc only on finite arguments (use abs for tail-safe differences!)
            # Safe formula using strictly nonnegative arguments:
            # Case A: zL_lo > 0 -> prob <= 0.5 * (erfc_hi(zLs_lo) - erfc_lo(zRs_hi))
            # Case B: zR_hi < 0 -> prob <= 0.5 * (erfc_hi(-zRs_hi) - erfc_lo(-zLs_lo))
            # Case C: zL_lo <= 0 <= zR_hi -> prob <= 1.0 - 0.5*erfc_lo(zRs_hi) - 0.5*erfc_lo(-zLs_lo)
            # Note: since we only need UPPER bound on prob, we compute erfc_nonneg on |zLs_lo| and |zRs_hi|!
            aL = np.where(fin_L, np.abs(zLs_lo), 100.0)
            aR = np.where(fin_R, np.abs(zRs_hi), 100.0)
            ecL_lo, ecL_hi = iv_erfc_nonneg_pt(aL)
            ecR_lo, ecR_hi = iv_erfc_nonneg_pt(aR)
            ecL_lo = np.where(fin_L, ecL_lo, 0.0)
            ecL_hi = np.where(fin_L, ecL_hi, 0.0)
            ecR_lo = np.where(fin_R, ecR_lo, 0.0)
            ecR_hi = np.where(fin_R, ecR_hi, 0.0)

            prob_hi = np.where(
                zL_lo > 0.0,
                _up(0.5 * np.maximum(0.0, _up(ecL_hi - ecR_lo))),
                np.where(
                    zR_hi < 0.0,
                    _up(0.5 * np.maximum(0.0, _up(ecR_hi - ecL_lo))),
                    np.minimum(1.0, _up(_up(1.0 - _dn(0.5 * ecR_lo)) - _dn(0.5 * ecL_lo)))
                )
            )

            # Stabilized log-sum-exp upper bound:
            # Pull out row shift M_i = max_r (E_hi[i, r] + log(prob_hi[i, r])) (plain float64 shift — exact!)
            with np.errstate(divide='ignore'):
                est = np.where(prob_hi > 0.0, E_hi + np.log(np.maximum(prob_hi, 1e-320)), -np.inf)
            M_shift = np.max(est, axis=1, keepdims=True)
            # Exact upper bound: sum_r exp(E_hi - M_shift) * prob_hi
            dE_hi = np.where(prob_hi > 0.0, _up(E_hi - M_shift), -1000.0)
            _, exp_dE_hi = iv_exp(dE_hi, dE_hi)
            terms_hi = np.where(prob_hi > 0.0, _up(exp_dE_hi * prob_hi), 0.0)
            _, sum_hi = iv_sum_nonneg(terms_hi, terms_hi, axis=1)
            _, log_sum_hi = iv_log(sum_hi, sum_hi)
            tot_log_hi = _up(M_shift[:, 0] + log_sum_hi)
            _, u_chunk_hi = iv_div_pos(tot_log_hi, tot_log_hi, m_lo, m_hi)
            u_new[i0:i0 + len(x)] = u_chunk_hi
        u_hi = u_new

    # Subtract exact linear term 0.5 * int_0^1 t gamma(t) dt = 0.25 * sum m_k (t_{k+1}^2 - t_k^2) in mpmath.iv!
    lin_iv = _IV.mpf(0)
    for k in range(K):
        lin_iv += ms_iv[k] * (ts_iv[k + 1] ** 2 - ts_iv[k] ** 2)
    lin_iv = lin_iv / 4
    psi0_hi_iv = _IV.mpf(float(u_hi[0]))
    ub_iv = psi0_hi_iv - lin_iv
    return mpmath.mpf(ub_iv.b), float(u_hi[0]), iv_lo(lin_iv)

# =============================================================================
# 3. CERTIFIED LOWER BOUND: 16-STEP ENTIRE-ERF TIME-REPARAMETRIZED DUAL
# =============================================================================

def certify_lower_bound():
    """Certify P_* >= LB using 16-step entire-erf Markov control F_k(x) = x + c_k erf(b_k x)
    with exact Cauchy-strip aliasing bounds, Gaussian tail bounds, and convexity midpoint-tangent!"""
    ts_str = ["0", "0.0834", "0.1650", "0.2445", "0.3218", "0.3970", "0.4698",
              "0.5401", "0.6077", "0.6724", "0.7340", "0.7920", "0.8461",
              "0.8956", "0.9396", "0.9763", "1"]
    cs_str = ["0", "0.01169", "0.01999", "0.02769", "0.03475", "0.04111", "0.04696",
              "0.05248", "0.05777", "0.06318", "0.06873", "0.07525", "0.08308",
              "0.09415", "0.11305", "0.15629"]
    bs_str = ["1", "0.9376", "1.0037", "1.0752", "1.1533", "1.2400", "1.3376",
              "1.4502", "1.5828", "1.7438", "1.9465", "2.2131", "2.5867",
              "3.1630", "4.2151", "7.0559"]
    K = len(cs_str)
    ts_iv = [_IV.mpf(Fraction(s).numerator) / _IV.mpf(Fraction(s).denominator) for s in ts_str]
    cs_iv = [_IV.mpf(Fraction(s).numerator) / _IV.mpf(Fraction(s).denominator) for s in cs_str]
    bs_iv = [_IV.mpf(Fraction(s).numerator) / _IV.mpf(Fraction(s).denominator) for s in bs_str]
    dts_iv = [ts_iv[k + 1] - ts_iv[k] for k in range(K)]
    sigs_iv = [_IV.sqrt(d) for d in dts_iv]

    # Exact dyadic grid spacing h = 1/64 = 0.015625, X = 10.0 => N = 640 (2N+1 = 1281 points, EXACT binary64!)
    # Wait: let's test h = 1/48? No, h = 1/64 = 0.015625 is EXACT in binary64!
    # Wait: N = 640 => 1281x1281 is 1.6M ops (~0.01s per matmul in numpy!!),
    # and with h = 1/64 = 0.015625, aliasing errors drop to < 10^{-16}!!
    h = 1.0 / 64.0          # EXACT binary64!
    N = 640                 # X = 10.0 EXACT binary64!
    xs = np.arange(-N, N + 1, dtype=np.float64) * h  # EVERY point is EXACT in binary64!
    nx = len(xs)
    J_u = 16                # Exact dyadic du = 1/16 = 0.0625!
    du = 1.0 / J_u

    # Precompute exact analytic Cauchy-strip aliasing & tail truncation bounds in mpmath.iv!
    # Cumulative C_k = sum_{j=1}^k c_j, suffix C_suf[k] = sum_{j=k+1}^{K-1} c_j
    C_cum = [_IV.mpf(0)] * K
    for k in range(1, K):
        C_cum[k] = C_cum[k - 1] + cs_iv[k]
    C_suf = [_IV.mpf(0)] * K
    for k in range(K - 2, -1, -1):
        C_suf[k] = C_suf[k + 1] + cs_iv[k + 1]

    X_iv = _IV.mpf(N) * _IV.mpf(1) / _IV.mpf(64)
    h_iv = _IV.mpf(1) / _IV.mpf(64)

    def iv_beta(k, al):
        return al + cs_iv[k] * (2 * bs_iv[k] * al / _IV.sqrt(_IV.pi)) * _IV.exp((bs_iv[k] * al) ** 2)

    def iv_MFp(k, al):
        return 1 + cs_iv[k] * (2 * bs_iv[k] / _IV.sqrt(_IV.pi)) * _IV.exp((bs_iv[k] * al) ** 2)

    def best_alias(L_fn, max_al):
        """Find best rational strip width alpha in (0, max_al] minimizing 2*L(alpha)/(exp(2*pi*alpha/h)-1) rigorously."""
        best_hi = None
        for idx in range(1, 40):
            al = _IV.mpf(max_al) * idx / 40
            L = L_fn(al)
            den = _IV.exp(2 * _IV.pi * al / h_iv) - 1
            if den.a <= 0:
                continue
            val_hi = (2 * L / den).b
            if best_hi is None or val_hi < best_hi:
                best_hi = val_hi
        assert best_hi is not None
        return iv_hi(best_hi)

    # Exact tail sum bound T_rho[k] >= h * sum_{|j| > N} rho_k(j h)
    # Using our 2-line coupling bound for |z| >= C_cum[k]:
    #   rho_k(z) <= phi_{sqrt(t_{k+1})}(|z| - C_cum[k]) + phi_{sqrt(t_{k+1})}(|z| + C_cum[k])
    #               + (2*C_cum[k]/(sqrt(2*pi)*sigma_k)) * phi_{sqrt(t_k)}(|z| - C_cum[k])  (for k >= 1)
    # Since each term is decreasing for |z| >= C_cum[k], h * sum_{j > N} f(j h) <= int_{X}^{inf} f(z) dz!
    # And int_{d}^{inf} phi_s(z) dz = 0.5 * erfc(d / (sqrt(2)*s)) <= (s / (sqrt(2*pi)*d)) * exp(-d^2/(2*s^2))!
    def phi_tail_int_hi(d_iv, s_iv):
        """Rigorous upper bound on int_d^inf phi_s(z) dz for d > 0."""
        assert d_iv.a > 0
        return ((s_iv / (_IV.sqrt(2 * _IV.pi) * d_iv)) * _IV.exp(-(d_iv ** 2) / (2 * s_iv ** 2))).b

    T_rho = [0.0] * K
    for k in range(K - 1):
        d_iv = X_iv - C_cum[k]
        assert d_iv.a > 2.0
        t1 = phi_tail_int_hi(d_iv, _IV.sqrt(ts_iv[k + 1]))
        t2 = phi_tail_int_hi(X_iv + C_cum[k], _IV.sqrt(ts_iv[k + 1]))
        t3 = _IV.mpf(0).b
        if k >= 1:
            coeff = (2 * C_cum[k] / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k])).b
            t3 = coeff * phi_tail_int_hi(d_iv, _IV.sqrt(ts_iv[k]))
        # Factor 2 for both tails j > N and j < -N
        T_rho[k] = iv_hi(2 * (t1 + t2 + t3))

    # Exact tail sum bound T_dm[k] >= h * sum_{|j| > N} dm_k(j h)
    # Proof:
    #   For k == K-2: dm_{K-2}(y) <= M_Fp(K-1, 0) * (2/sigma_{K-1}) * phi_{sigma_{K-1}}(|y|) (since |F(y)| >= |y|)
    #     => h * sum_{|j| > N} dm_{K-2}(j h) <= 2 * M_Fp * 2 * phi_tail_int_hi(X, sigma_{K-1})!
    #   For k < K-2: on |y| > X, split dm_k(y) = F'_{k+1}(y) * int dm_{k+1}(w) phi_{sigma_{k+1}}(w - F_{k+1}(y)) dw
    #     at |w| <= 0.75*|y| vs |w| > 0.75*|y|:
    #     dm_k(y) <= M_Fp(k+1, 0) * [ 2*phi_{sigma_{k+1}}(0.25*|y|)
    #                + (4/(sqrt(2*pi)*sigma_{k+1})) * Phi(-(0.75*|y| - C_suf[k+1]) / sqrt(1 - t_{k+2})) ]!
    #     Both terms are decreasing in |y| for |y| >= X > 2*C_suf[k+1], so h * sum_{j>N} <= int_X^inf!
    #     Note int_X^inf Phi(-(0.75*y - C)/s) dy <= (s / 0.75) * int_{(0.75*X-C)/s}^inf Phi(-u) du
    #     and for u0 > 0, int_{u0}^inf Phi(-u) du <= int_{u0}^inf (phi(u)/u) du <= phi(u0) / u0^2!!
    #     Check: d/du (-phi(u)/u^2) = phi(u)/u + 2*phi(u)/u^3 > phi(u)/u >= Phi(-u)! YES!!
    T_dm = [0.0] * K
    for k in range(K - 2, -1, -1):
        mfp0 = iv_MFp(k + 1, _IV.mpf(0))
        if k == K - 2:
            b1 = (4 * mfp0 * phi_tail_int_hi(X_iv, sigs_iv[K - 1])).b
            T_dm[k] = iv_hi(b1)
        else:
            # Term 1: 2 * M_Fp * int_X^inf 2 * phi_{sigma_{k+1}}(0.25*y) dy
            #       = 2 * M_Fp * 2 * 4 * int_{0.25*X}^inf phi_{sigma_{k+1}}(u) du
            t1 = (16 * mfp0 * phi_tail_int_hi(X_iv / 4, sigs_iv[k + 1])).b
            # Term 2: 2 * M_Fp * (4/(sqrt(2pi)*sigma_{k+1})) * (s_rem / 0.75) * phi_std(u0) / u0^2
            s_rem = _IV.sqrt(1 - ts_iv[k + 2])
            u0 = (_IV.mpf(3) / 4 * X_iv - C_suf[k + 1]) / s_rem
            assert u0.a > 2.0
            phi_u0 = (_IV.exp(-(u0 ** 2) / 2) / _IV.sqrt(2 * _IV.pi)).b
            t2 = (2 * mfp0 * (4 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 1])) * (4 * s_rem / 3) * phi_u0 / (u0 ** 2)).b
            T_dm[k] = iv_hi(t1 + t2)

    # Evaluate F_k(xs) and F_k'(xs) rigorously for k = 1..K-1
    F_lo = [None] * K; F_hi = [None] * K
    Fp_lo = [None] * K; Fp_hi = [None] * K
    for k in range(1, K):
        c_lo, c_hi = iv_const(cs_iv[k])
        b_lo, b_hi = iv_const(bs_iv[k])
        bx_lo, bx_hi = iv_mul(b_lo, b_hi, xs, xs)
        # erf is strictly increasing
        erf_lo, _ = iv_erf_pt(bx_lo)
        _, erf_hi = iv_erf_pt(bx_hi)
        cerf_lo, cerf_hi = iv_mul(c_lo, c_hi, erf_lo, erf_hi)
        F_lo[k], F_hi[k] = iv_add(xs, xs, cerf_lo, cerf_hi)
        # F_k'(x) = 1 + (2*c*b / sqrt(pi)) * exp(-(b*x)^2)
        bx2_lo, bx2_hi = iv_sq(bx_lo, bx_hi)
        em_lo, em_hi = iv_exp(-bx2_hi, -bx2_lo)
        cb_lo, cb_hi = iv_mul_nonneg(c_lo, c_hi, b_lo, b_hi)
        coef_lo, coef_hi = iv_mul_nonneg(TWO_OVER_SQRT_PI_LO, TWO_OVER_SQRT_PI_HI, cb_lo, cb_hi)
        term_lo, term_hi = iv_mul_nonneg(coef_lo, coef_hi, em_lo, em_hi)
        Fp_lo[k] = _dn(1.0 + term_lo)
        Fp_hi[k] = _up(1.0 + term_hi)

    def build_gauss_kernel(src_lo, src_hi, dst_lo, dst_hi, s_iv):
        """Build exact interval Gaussian kernel phi_s(dst[j] - src[i]) of shape (len(src), len(dst))."""
        s_lo, s_hi = iv_const(s_iv)
        inv_2v_lo, inv_2v_hi = iv_const(1 / (2 * (s_iv ** 2)))
        pref_lo, pref_hi = iv_const(1 / (_IV.sqrt(2 * _IV.pi) * s_iv))
        # diff = dst[None, :] - src[:, None]
        d_lo = _dn(dst_lo[None, :] - src_hi[:, None])
        d_hi = _up(dst_hi[None, :] - src_lo[:, None])
        d2_lo, d2_hi = iv_sq(d_lo, d_hi)
        arg_lo, arg_hi = iv_mul_nonneg(d2_lo, d2_hi, inv_2v_lo, inv_2v_hi)
        e_lo, e_hi = iv_exp(-arg_hi, -arg_lo)
        return iv_mul_nonneg(pref_lo, pref_hi, e_lo, e_hi)

    def build_toeplitz_kernel(s_iv):
        """Build exact symmetric Toeplitz kernel phi_s((j - i)*h) via ONLY N+1 exp evaluations!"""
        inv_2v_lo, inv_2v_hi = iv_const(1 / (2 * (s_iv ** 2)))
        pref_lo, pref_hi = iv_const(1 / (_IV.sqrt(2 * _IV.pi) * s_iv))
        diffs = np.arange(0, 2 * N + 1, dtype=np.float64) * h
        d2_lo, d2_hi = iv_sq(diffs, diffs)
        arg_lo, arg_hi = iv_mul_nonneg(d2_lo, d2_hi, inv_2v_lo, inv_2v_hi)
        e_lo, e_hi = iv_exp(-arg_hi, -arg_lo)
        k1_lo, k1_hi = iv_mul_nonneg(pref_lo, pref_hi, e_lo, e_hi)
        idx = np.abs(np.arange(nx)[:, None] - np.arange(nx)[None, :])
        return k1_lo[idx], k1_hi[idx]

    # Precompute K_step[k] = phi_{sigma_k}(xs[j] - F_k(xs[i])) for k = 1..K-2 (REUSED for BOTH rho_k AND dm_{k-1}!!)
    K_step_lo = [None] * K
    K_step_hi = [None] * K
    for k in range(1, K - 1):
        K_step_lo[k], K_step_hi[k] = build_gauss_kernel(F_lo[k], F_hi[k], xs, xs, sigs_iv[k])

    # ---- Forward pass: exact pointwise enclosures of rho_k(xs) for k = 0..K-2 ----
    rho_lo = [None] * K; rho_hi = [None] * K
    # k = 0: exact phi_{sigma_0}(xs)
    inv_2v0_lo, inv_2v0_hi = iv_const(1 / (2 * dts_iv[0]))
    pref0_lo, pref0_hi = iv_const(1 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[0]))
    x2_lo, x2_hi = iv_sq(xs, xs)
    a0_lo, a0_hi = iv_mul_nonneg(x2_lo, x2_hi, inv_2v0_lo, inv_2v0_hi)
    e0_lo, e0_hi = iv_exp(-a0_hi, -a0_lo)
    rho_lo[0], rho_hi[0] = iv_mul_nonneg(pref0_lo, pref0_hi, e0_lo, e0_hi)

    max_rho_err = 0.0
    for k in range(1, K - 1):
        # rho_k(z) = int rho_{k-1}(x) phi_{sigma_k}(z - F_k(x)) dx = (h * rho_{k-1}) @ K_step[k]
        w_lo = np.maximum(0.0, _dn(h * rho_lo[k - 1])); w_hi = _up(h * rho_hi[k - 1])
        # K_step[k] has shape (nx, nx) with rows=x, cols=z => K_step[k].T @ w
        s_lo, s_hi = iv_matmul_nonneg(K_step_lo[k].T, K_step_hi[k].T, w_lo, w_hi)
        # Rigorous aliasing + truncation error
        e_al = best_alias(
            lambda al, k=k: (1 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k]))
                            * _IV.exp(al ** 2 / (2 * dts_iv[k - 1]) + iv_beta(k, al) ** 2 / (2 * dts_iv[k])),
            min(1.5 / iv_hi(bs_iv[k]), 1.0)
        )
        e_tr = _up(iv_hi(1 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k])) * T_rho[k - 1])
        err = _up(e_al + e_tr)
        max_rho_err = max(max_rho_err, err)
        rho_lo[k] = np.maximum(0.0, _dn(s_lo - err))
        rho_hi[k] = _up(s_hi + err)

    # ---- Backward pass: exact pointwise enclosures of dm_k(xs) for k = K-2 down to 0 ----
    dm_lo = [None] * K; dm_hi = [None] * K
    # k = K-2: exact (2 / sigma_{K-1}) * phi_{sigma_{K-1}}(F_{K-1}(xs)) * F'_{K-1}(xs)
    inv_2vL_lo, inv_2vL_hi = iv_const(1 / (2 * dts_iv[K - 1]))
    prefL_lo, prefL_hi = iv_const(2 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[K - 1]))
    f2_lo, f2_hi = iv_sq(F_lo[K - 1], F_hi[K - 1])
    aL_lo, aL_hi = iv_mul_nonneg(f2_lo, f2_hi, inv_2vL_lo, inv_2vL_hi)
    eL_lo, eL_hi = iv_exp(-aL_hi, -aL_lo)
    gL_lo, gL_hi = iv_mul_nonneg(prefL_lo, prefL_hi, eL_lo, eL_hi)
    dm_lo[K - 2], dm_hi[K - 2] = iv_mul_nonneg(gL_lo, gL_hi, Fp_lo[K - 1], Fp_hi[K - 1])

    max_dm_err = 0.0
    for k in range(K - 3, -1, -1):
        # dm_k(x) = F'_{k+1}(x) * int dm_{k+1}(y) phi_{sigma_{k+1}}(y - F_{k+1}(x)) dy
        w_lo = np.maximum(0.0, _dn(h * dm_lo[k + 1])); w_hi = _up(h * dm_hi[k + 1])
        # K_step[k+1] has rows=x, cols=y!
        s_lo, s_hi = iv_matmul_nonneg(K_step_lo[k + 1], K_step_hi[k + 1], w_lo, w_hi)
        e_al = best_alias(
            lambda al, k=k: iv_MFp(k + 2, al) * (2 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 2]))
                            * _IV.exp(iv_beta(k + 2, al) ** 2 / (2 * dts_iv[k + 2]) + al ** 2 / (2 * dts_iv[k + 1])),
            min(1.5 / iv_hi(bs_iv[k + 2]), 1.0)
        )
        e_tr = _up(iv_hi(1 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 1])) * T_dm[k + 1])
        err = _up(e_al + e_tr)
        max_dm_err = max(max_dm_err, err)
        c_lo = np.maximum(0.0, _dn(s_lo - err))
        c_hi = _up(s_hi + err)
        dm_lo[k], dm_hi[k] = iv_mul_nonneg(Fp_lo[k + 1], Fp_hi[k + 1], c_lo, c_hi)

    # ---- Step contributions k = 0..K-1 ----
    total_lb_iv = _IV.mpf(0)
    du_iv = _IV.mpf(1) / _IV.mpf(J_u)
    u_mids_iv = [(_IV.mpf(j) + _IV.mpf("0.5")) / _IV.mpf(J_u) for j in range(J_u)]

    max_other_err = 0.0
    for k in range(K):
        dt_iv = dts_iv[k]
        s_iv = sigs_iv[k]
        s_lo, s_hi = iv_const(s_iv)
        dt_lo, dt_hi = iv_const(dt_iv)

        if k == K - 1:
            # Last step: EXACT Sheppard formula!
            # E_mG = sqrt(2/pi) * int rho_{K-2}(x) * exp(-F_{K-1}(x)^2 / (2*dt_{K-1})) dx
            inv_2v_lo, inv_2v_hi = iv_const(1 / (2 * dt_iv))
            f2_lo, f2_hi = iv_sq(F_lo[k], F_hi[k])
            a_lo, a_hi = iv_mul_nonneg(f2_lo, f2_hi, inv_2v_lo, inv_2v_hi)
            e_lo, e_hi = iv_exp(-a_hi, -a_lo)
            w_lo = np.maximum(0.0, _dn(h * rho_lo[k - 1])); w_hi = _up(h * rho_hi[k - 1])
            p_lo, p_hi = iv_mul_nonneg(w_lo, w_hi, e_lo, e_hi)
            s_lo_sum, _ = iv_sum_nonneg(p_lo, p_hi, axis=0)
            # Aliasing + truncation error of int rho_{K-2}(x) exp(-F_{K-1}(x)^2 / (2*dt)) dx
            e_al = best_alias(
                lambda al, k=k: _IV.exp(al ** 2 / (2 * dts_iv[k - 1]) + iv_beta(k, al) ** 2 / (2 * dts_iv[k])),
                min(1.5 / iv_hi(bs_iv[k]), 1.0)
            )
            e_tr = T_rho[k - 1]
            err_E = _up(e_al + e_tr)
            max_other_err = max(max_other_err, err_E)
            E_mG_lo = float(SQRT_2_OVER_PI_LO) * max(0.0, float(_dn(s_lo_sum - err_E)))
            E_mG_iv_lo = _IV.mpf(E_mG_lo).a

            # int_0^1 sqrt(Q_{K-1}(u)) / (1 - u^2)^{1/4} du = int_0^1 sqrt(Q_{K-1}(1 - t^4)) * 4 t^2 / (2 - t^4)^{1/4} dt
            # Q_{K-1}(u) = (2/pi) * int rho_{K-2}(x) * exp(-F_{K-1}(x)^2 / ((1+u)*dt_{K-1})) dx
            # Monotone in t: on bin [t_{j-1}, t_j] (M_t = 1024 exact dyadic bins!):
            #   Q_{K-1}(1 - t^4) >= Q_{K-1}(1 - t_j^4) (since Q increasing in u, decreasing in t)
            #   weight 4 t^2 / (2 - t^4)^{1/4} >= 4 t^2 / (2 - t_{j-1}^4)^{1/4} => integral >= (4/3)*(t_j^3 - t_{j-1}^3) / (2 - t_{j-1}^4)^{1/4}!
            M_t = 1024
            t_edges = np.arange(0, M_t + 1, dtype=np.float64) / float(M_t)  # EXACT binary64!
            t_lo_e = t_edges[:-1]; t_hi_e = t_edges[1:]
            # Lower bound on integral of weight over each t-bin:
            # num = 4 * (t_hi^3 - t_lo^3) / 3 = 4 * dt * (t_hi^2 + t_hi*t_lo + t_lo^2) / 3
            dt_t = 1.0 / float(M_t)
            t2_sum_lo = _dn(_dn(t_hi_e * t_hi_e) + _dn(t_hi_e * t_lo_e) + _dn(t_lo_e * t_lo_e))
            num_lo = _dn(_dn(4.0 * dt_t) * t2_sum_lo)
            num_lo = _dn(num_lo / 3.0)
            t4_lo = _dn(_dn(t_lo_e * t_lo_e) * _dn(t_lo_e * t_lo_e))
            two_m_t4_hi = _up(2.0 - t4_lo)
            den_hi = _up(np.sqrt(_up(np.sqrt(two_m_t4_hi))))
            w_bin_lo = np.maximum(0.0, _dn(num_lo / den_hi))

            # u_lo[j] = 1 - t_hi[j]^4 (lower bound on u in bin j)
            t4_hi = _up(_up(t_hi_e * t_hi_e) * _up(t_hi_e * t_hi_e))
            u_lo_arr = np.maximum(0.0, _dn(1.0 - t4_hi))
            # (1 + u_lo) * dt >= (1 + u_lo) * dt_lo
            denom_lo = _dn(_dn(1.0 + u_lo_arr) * dt_lo)
            # exp(-f2_hi / denom_lo)
            # Vectorize in chunks of 128 t-bins
            Q_lo_arr = np.empty(M_t, dtype=np.float64)
            # Conservative aliasing bound valid for ALL u in [0, 1] (worst at u = 0, denom = dt):
            e_al_Q = best_alias(
                lambda al, k=k: _IV.exp(al ** 2 / (2 * dts_iv[k - 1]) + iv_beta(k, al) ** 2 / dts_iv[k]),
                min(1.5 / iv_hi(bs_iv[k]), 1.0)
            )
            err_Q = _up(e_al_Q + T_rho[k - 1])
            max_other_err = max(max_other_err, err_Q)
            for j0 in range(0, M_t, 128):
                dl = denom_lo[j0:j0 + 128]
                arg_hi = _up(f2_hi[:, None] / dl[None, :])
                e_lo_c, _ = iv_exp(-arg_hi, -arg_hi)
                # w_lo @ e_lo_c
                q_s_lo, _ = iv_matmul_nonneg(e_lo_c.T, e_lo_c.T, w_lo, w_lo)
                Q_lo_arr[j0:j0 + len(dl)] = np.maximum(0.0, _dn(TWO_OVER_PI_LO * np.maximum(0.0, _dn(q_s_lo - err_Q))))

            sq_lo, _ = iv_sqrt(Q_lo_arr, Q_lo_arr)
            terms_lo, _ = iv_mul_nonneg(w_bin_lo, w_bin_lo, sq_lo, sq_lo)
            int_lo, _ = iv_sum_nonneg(terms_lo, terms_lo, axis=0)
            step_contrib = _IV.mpf(E_mG_iv_lo) * _IV.mpf(float(int_lo))
            total_lb_iv += step_contrib
        else:
            # 1) E[m_k(X_k) G_k] = sigma_k * int rho_k(z) * dm_k(z) dz
            w_r_lo = np.maximum(0.0, _dn(h * rho_lo[k])); w_r_hi = _up(h * rho_hi[k])
            prod_lo, _ = iv_mul_nonneg(w_r_lo, w_r_hi, dm_lo[k], dm_hi[k])
            s_em_lo, _ = iv_sum_nonneg(prod_lo, prod_lo, axis=0)
            e_al_em = best_alias(
                lambda al, k=k: _IV.exp(al ** 2 / (2 * dts_iv[k]))
                                * iv_MFp(k + 1, al) * (2 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 1]))
                                * _IV.exp(iv_beta(k + 1, al) ** 2 / (2 * dts_iv[k + 1])),
                min(1.5 / iv_hi(bs_iv[k + 1]), 1.0)
            )
            dm_sup = iv_hi(iv_MFp(k + 1, _IV.mpf(0)) * (2 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 1])))
            e_tr_em = _up(dm_sup * T_rho[k])
            err_em = _up(e_al_em + e_tr_em)
            max_other_err = max(max_other_err, err_em)
            E_mG_lo = float(_dn(s_lo * max(0.0, float(_dn(s_em_lo - err_em)))))

            # 2) int_0^1 sqrt(H_k'(u)) du via J_u convexity midpoint tangents!
            # Use semigroup Toeplitz stepping for BOTH p_mid (forward from u_0) and g_1 (backward from u_{J-1})!
            # Step Toeplitz kernel of variance du * dt_k (computed ONCE per k with only N+1 exp calls!)
            dv_iv = du_iv * dt_iv
            K_toep_lo, K_toep_hi = build_toeplitz_kernel(_IV.sqrt(dv_iv))
            K_toep_h_lo = np.maximum(0.0, _dn(h * K_toep_lo)); K_toep_h_hi = _up(h * K_toep_hi)

            # Forward p_mid[j] at u_mids[j] (j = 0..J_u-1):
            p_mids_lo = [None] * J_u; p_mids_hi = [None] * J_u
            v0_iv = u_mids_iv[0] * dt_iv
            s0_iv = _IV.sqrt(v0_iv)
            if k == 0:
                # Exact Gaussian phi_{sqrt(u_j * dt_0)}(xs) for EVERY j directly! (ZERO error!)
                for j in range(J_u):
                    vj_iv = u_mids_iv[j] * dt_iv
                    sj_iv = _IV.sqrt(vj_iv)
                    i2_lo, i2_hi = iv_const(1 / (2 * vj_iv))
                    pr_lo, pr_hi = iv_const(1 / (_IV.sqrt(2 * _IV.pi) * sj_iv))
                    a_lo, a_hi = iv_mul_nonneg(x2_lo, x2_hi, i2_lo, i2_hi)
                    e_lo, e_hi = iv_exp(-a_hi, -a_lo)
                    p_mids_lo[j], p_mids_hi[j] = iv_mul_nonneg(pr_lo, pr_hi, e_lo, e_hi)
            else:
                # j = 0: convolve rho_{k-1}(x) through F_k(x) with variance u_0 * dt_k
                Kf0_lo, Kf0_hi = build_gauss_kernel(F_lo[k], F_hi[k], xs, xs, s0_iv)
                wk_lo = np.maximum(0.0, _dn(h * rho_lo[k - 1])); wk_hi = _up(h * rho_hi[k - 1])
                pm_lo, pm_hi = iv_matmul_nonneg(Kf0_lo.T, Kf0_hi.T, wk_lo, wk_hi)
                e_al_p0 = best_alias(
                    lambda al, k=k, v0=v0_iv, s0=s0_iv: (1 / (_IV.sqrt(2 * _IV.pi) * s0))
                        * _IV.exp(al ** 2 / (2 * dts_iv[k - 1]) + iv_beta(k, al) ** 2 / (2 * v0)),
                    min(1.5 / iv_hi(bs_iv[k]), 0.5)
                )
                e_tr_p0 = _up(iv_hi(1 / (_IV.sqrt(2 * _IV.pi) * s0_iv)) * T_rho[k - 1])
                err_p0 = _up(e_al_p0 + e_tr_p0)
                max_other_err = max(max_other_err, err_p0)
                p_mids_lo[0] = np.maximum(0.0, _dn(pm_lo - err_p0))
                p_mids_hi[0] = _up(pm_hi + err_p0)
                # j = 1..J_u-1: Toeplitz heat step of variance du * dt_k!
                for j in range(1, J_u):
                    pm_lo, pm_hi = iv_matmul_nonneg(K_toep_h_lo, K_toep_h_hi, p_mids_lo[j - 1], p_mids_hi[j - 1])
                    v_prev = u_mids_iv[j - 1] * dt_iv
                    e_al_pj = best_alias(
                        lambda al, vp=v_prev, dv=dv_iv: (1 / (_IV.sqrt(2 * _IV.pi * dv)))
                            * _IV.exp(al ** 2 / (2 * vp) + al ** 2 / (2 * dv)),
                        0.4
                    )
                    # Tail of p_{k, u_{j-1}} at |x| > X bounded by same coupling with total var t_k + u_{j-1}*dt_k <= t_{k+1} and shift C_cum[k]!
                    d_iv = X_iv - C_cum[k]
                    s_cur = _IV.sqrt(ts_iv[k] + v_prev)
                    t_pm = 2 * (phi_tail_int_hi(d_iv, s_cur) + phi_tail_int_hi(X_iv + C_cum[k], s_cur)
                                + (2 * C_cum[k] / (_IV.sqrt(2 * _IV.pi * v_prev))).b * phi_tail_int_hi(d_iv, _IV.sqrt(ts_iv[k])))
                    e_tr_pj = iv_hi((1 / _IV.sqrt(2 * _IV.pi * dv_iv)) * t_pm)
                    err_pj = _up(e_al_pj + e_tr_pj)
                    max_other_err = max(max_other_err, err_pj)
                    p_mids_lo[j] = np.maximum(0.0, _dn(pm_lo - err_pj))
                    p_mids_hi[j] = _up(pm_hi + err_pj)

            # Backward g_1[j] = H_{(1 - u_j) dt_k} dm[k] and g_2[j] = d/dz g_1[j]!
            # Start at j = J_u - 1 (variance v_last = (1 - u_{J-1}) dt_k = 0.5 * du * dt_k) using Toeplitz kernel!
            v_last_iv = (1 - u_mids_iv[J_u - 1]) * dt_iv
            s_last_iv = _IV.sqrt(v_last_iv)
            K_last_lo, K_last_hi = build_toeplitz_kernel(s_last_iv)
            K_last_h_lo = np.maximum(0.0, _dn(h * K_last_lo)); K_last_h_hi = _up(h * K_last_hi)

            # Also build Toeplitz derivative kernel K2_last(y - z) = ((y - z) / v_last) * phi_{s_last}(y - z)
            # Split into positive part (y > z) and negative part (y < z) for exact nonnegative matmul!
            diff_mat = xs[None, :] - xs[:, None]  # y - z (EXACT binary64!)
            inv_vlast_lo, inv_vlast_hi = iv_const(1 / v_last_iv)
            pos_mask = diff_mat > 0.0
            neg_mask = diff_mat < 0.0
            adiff = np.abs(diff_mat)
            f2_lo_m, f2_hi_m = iv_mul_nonneg(adiff, adiff, inv_vlast_lo, inv_vlast_hi)
            K2_abs_lo, K2_abs_hi = iv_mul_nonneg(f2_lo_m, f2_hi_m, K_last_h_lo, K_last_h_hi)
            K2p_lo = np.where(pos_mask, K2_abs_lo, 0.0); K2p_hi = np.where(pos_mask, K2_abs_hi, 0.0)
            K2m_lo = np.where(neg_mask, K2_abs_lo, 0.0); K2m_hi = np.where(neg_mask, K2_abs_hi, 0.0)

            g1_lo = [None] * J_u; g1_hi = [None] * J_u
            g2_lo = [None] * J_u; g2_hi = [None] * J_u

            # j = J_u - 1:
            g1_raw_lo, g1_raw_hi = iv_matmul_nonneg(K_last_h_lo, K_last_h_hi, dm_lo[k], dm_hi[k])
            e_al_g1 = best_alias(
                lambda al, k=k, vl=v_last_iv: iv_MFp(k + 1, al) * (2 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 1]))
                    * _IV.exp(iv_beta(k + 1, al) ** 2 / (2 * dts_iv[k + 1]) + al ** 2 / (2 * vl)),
                min(1.5 / iv_hi(bs_iv[k + 1]), 0.5)
            )
            e_tr_g1 = _up(iv_hi(1 / _IV.sqrt(2 * _IV.pi * v_last_iv)) * T_dm[k])
            err_g1 = _up(e_al_g1 + e_tr_g1)
            max_other_err = max(max_other_err, err_g1)
            g1_lo[J_u - 1] = np.maximum(0.0, _dn(g1_raw_lo - err_g1))
            g1_hi[J_u - 1] = _up(g1_raw_hi + err_g1)

            # g2 at j = J_u - 1:
            gp_lo, gp_hi = iv_matmul_nonneg(K2p_lo, K2p_hi, dm_lo[k], dm_hi[k])
            gm_lo, gm_hi = iv_matmul_nonneg(K2m_lo, K2m_hi, dm_lo[k], dm_hi[k])
            # Aliasing error of g2 = int ((y - z)/v_last) phi_{s_last}(y - z) dm[k](y) dy:
            # |((u + i*al)/v) phi_s(u + i*al)| integrated over u:
            # int |u + i*al| phi_s(u) du <= int (|u| + al) phi_s(u) du = sqrt(2/pi)*s + al!
            e_al_g2 = best_alias(
                lambda al, k=k, vl=v_last_iv, sl=s_last_iv: iv_MFp(k + 1, al) * (2 / (_IV.sqrt(2 * _IV.pi) * sigs_iv[k + 1]))
                    * ((_IV.sqrt(2 / _IV.pi) * sl + al) / vl)
                    * _IV.exp(iv_beta(k + 1, al) ** 2 / (2 * dts_iv[k + 1]) + al ** 2 / (2 * vl)),
                min(1.5 / iv_hi(bs_iv[k + 1]), 0.5)
            )
            # sup_u |u/v * phi_s(u)| = 1/(sqrt(2*pi*e)*v)
            k2_sup = iv_hi(1 / (_IV.sqrt(2 * _IV.pi * _IV.exp(1)) * v_last_iv))
            e_tr_g2 = _up(k2_sup * T_dm[k])
            err_g2 = _up(e_al_g2 + e_tr_g2)
            max_other_err = max(max_other_err, err_g2)
            g2_lo[J_u - 1] = _dn(_dn(gp_lo - gm_hi) - err_g2)
            g2_hi[J_u - 1] = _up(_up(gp_hi - gm_lo) + err_g2)

            # Step g1 and g2 BACKWARDS from j = J_u - 2 down to 0 using the SINGLE Toeplitz kernel K_toep!
            # (Remember: g2 = d/dz g1 ALSO satisfies the heat equation g2(u_{j-1}) = H_{du*dt} g2(u_j)!!)
            # Split g2 into positive part g2p = max(0, g2) and negative part g2m = max(0, -g2) for exact nonnegative matmul!
            for j in range(J_u - 2, -1, -1):
                v_prev = (1 - u_mids_iv[j + 1]) * dt_iv
                s_prev = _IV.sqrt(v_prev)
                # g1[j] = K_toep_h @ g1[j+1]
                r1_lo, r1_hi = iv_matmul_nonneg(K_toep_h_lo, K_toep_h_hi, g1_lo[j + 1], g1_hi[j + 1])
                e_al_1 = best_alias(
                    lambda al, vp=v_prev, sp=s_prev, dv=dv_iv: (2 / (_IV.sqrt(2 * _IV.pi) * sp))
                        * _IV.exp(al ** 2 / (2 * vp) + al ** 2 / (2 * dv)),
                    0.4
                )
                # Tail of g1[j+1] = H_{v_prev} dm[k] at |z| > X:
                # Split int dm[k](y) phi_{s_prev}(y-z) dy at |y| <= 0.75|z| vs |y| > 0.75|z|!
                s_rem_tot = _IV.sqrt(1 - ts_iv[k + 1])
                u0_g = (_IV.mpf(3) / 4 * X_iv - C_suf[k]) / s_rem_tot
                phi_u0_g = (_IV.exp(-(u0_g ** 2) / 2) / _IV.sqrt(2 * _IV.pi)).b
                t_g1 = (16 * phi_tail_int_hi(X_iv / 4, s_prev)
                        + (2 * (4 / (_IV.sqrt(2 * _IV.pi) * s_prev)) * (4 * s_rem_tot / 3) * phi_u0_g / (u0_g ** 2)).b)
                e_tr_1 = iv_hi((1 / _IV.sqrt(2 * _IV.pi * dv_iv)) * t_g1)
                err_1 = _up(e_al_1 + e_tr_1)
                max_other_err = max(max_other_err, err_1)
                g1_lo[j] = np.maximum(0.0, _dn(r1_lo - err_1))
                g1_hi[j] = _up(r1_hi + err_1)

                # g2[j] = K_toep_h @ g2[j+1]: split g2[j+1] = pos - neg
                p_lo_v = np.maximum(0.0, g2_lo[j + 1]); p_hi_v = np.maximum(0.0, g2_hi[j + 1])
                n_lo_v = np.maximum(0.0, -g2_hi[j + 1]); n_hi_v = np.maximum(0.0, -g2_lo[j + 1])
                rp_lo, rp_hi = iv_matmul_nonneg(K_toep_h_lo, K_toep_h_hi, p_lo_v, p_hi_v)
                rn_lo, rn_hi = iv_matmul_nonneg(K_toep_h_lo, K_toep_h_hi, n_lo_v, n_hi_v)
                e_al_2 = best_alias(
                    lambda al, vp=v_prev, sp=s_prev, dv=dv_iv: (2 / (_IV.sqrt(2 * _IV.pi) * (sp ** 3)))
                        * (sp * _IV.exp(_IV.mpf("-0.5")) + al) * _IV.exp(al ** 2 / (2 * vp) + al ** 2 / (2 * dv)),
                    0.4
                )
                # Tail of |g2[j+1](z)| for |z| > X:
                # |g2(z)| <= int dm[k](y) |y-z|/v_prev * phi_{s_prev}(y-z) dy
                # Split |y| <= 0.75|z|: |y-z|/v_prev * phi <= (|z|/s_prev^2) phi(0.25|z|/s_prev), bounded cleanly by
                #   using |u|/v * phi_s(u) <= 2/(s^2) * exp(-u^2/(4*s^2)) => phi_{sqrt(2)*s}(u) * (2*sqrt(2*pi*2)/s)!
                # Specifically, t * e^{-t^2/2} <= e^{-1/2} * e^{-t^2/4} (wait: t * e^{-t^2/4} <= sqrt(2/e) < 1)!
                # So (|u|/v) * phi_s(u) <= (1/(sqrt(2*pi)*v)) * e^{-u^2/(4*v)}!
                # Integral over |z| > X of 2 * (1/(sqrt(2*pi)*v)) * e^{-(0.25*z)^2/(4*v)}:
                #   = 2 * (2 / s_prev) * 4 * (sqrt(2)) * int_{0.25*X}^inf phi_{sqrt(2)*s_prev}(w) dw!
                t_g2_1 = (16 * _IV.sqrt(2) / s_prev * phi_tail_int_hi(X_iv / 4, _IV.sqrt(2) * s_prev)).b
                # On |y| > 0.75|z|: sup |u/v * phi_s(u)| = 1/(sqrt(2*pi*e)*v), times int_{|y|>0.75|z|} dm <= 4 Phi(-u)
                t_g2_2 = (2 * (4 / (_IV.sqrt(2 * _IV.pi * _IV.exp(1)) * v_prev)) * (4 * s_rem_tot / 3) * phi_u0_g / (u0_g ** 2)).b
                e_tr_2 = iv_hi((1 / _IV.sqrt(2 * _IV.pi * dv_iv)) * (t_g2_1 + t_g2_2))
                err_2 = _up(e_al_2 + e_tr_2)
                max_other_err = max(max_other_err, err_2)
                g2_lo[j] = _dn(_dn(rp_lo - rn_hi) - err_2)
                g2_hi[j] = _up(_up(rp_hi - rn_lo) + err_2)

            # Now evaluate Hp_lo[j] and Hpp_hi[j] for each midpoint j = 0..J_u-1 and sum exact midpoint tangents!
            int_sqrt_iv = _IV.mpf(0)
            for j in range(J_u):
                v_fwd = u_mids_iv[j] * dt_iv
                v_rem = (1 - u_mids_iv[j]) * dt_iv
                s_rem = _IV.sqrt(v_rem)

                # H_k'(u_j) >= dt * h * sum p_mid_lo * g1_lo^2 - err_hp
                g1s_lo, _ = iv_sq(g1_lo[j], g1_hi[j])
                w_p_lo = np.maximum(0.0, _dn(h * p_mids_lo[j]))
                pr1_lo, _ = iv_mul_nonneg(w_p_lo, w_p_lo, g1s_lo, g1s_lo)
                sum1_lo, _ = iv_sum_nonneg(pr1_lo, pr1_lo, axis=0)
                e_al_hp = best_alias(
                    lambda al, vf=v_fwd, vr=v_rem: (4 / (2 * _IV.pi * vr))
                        * _IV.exp(al ** 2 / (2 * vf) + al ** 2 / vr),
                    0.4
                )
                g1_sup2 = iv_hi(4 / (2 * _IV.pi * v_rem))
                # Tail of p_mid: same coupling bound!
                d_iv = X_iv - C_cum[k]
                s_cur = _IV.sqrt(ts_iv[k] + v_fwd)
                t_pm = 2 * (phi_tail_int_hi(d_iv, s_cur) + phi_tail_int_hi(X_iv + C_cum[k], s_cur)
                            + ((2 * C_cum[k] / (_IV.sqrt(2 * _IV.pi * v_fwd))).b * phi_tail_int_hi(d_iv, _IV.sqrt(ts_iv[k])) if k >= 1 else 0))
                err_hp = _up(e_al_hp + _up(g1_sup2 * iv_hi(t_pm)))
                Hp_lo = max(0.0, float(_dn(dt_lo * max(0.0, float(_dn(sum1_lo - err_hp))))))

                # H_k''(u_j) <= dt^2 * h * sum p_mid_hi * g2_hi^2 + err_hpp
                _, g2s_hi = iv_sq(g2_lo[j], g2_hi[j])
                w_p_hi = _up(h * p_mids_hi[j])
                _, pr2_hi = iv_mul_nonneg(w_p_hi, w_p_hi, g2s_hi, g2s_hi)
                _, sum2_hi = iv_sum_nonneg(pr2_hi, pr2_hi, axis=0)
                e_al_hpp = best_alias(
                    lambda al, vf=v_fwd, vr=v_rem, sr=s_rem: (4 / (2 * _IV.pi * (vr ** 3)))
                        * ((sr * _IV.exp(_IV.mpf("-0.5")) + al) ** 2)
                        * _IV.exp(al ** 2 / (2 * vf) + al ** 2 / vr),
                    0.4
                )
                g2_sup2 = iv_hi(4 / (2 * _IV.pi * _IV.exp(1) * (v_rem ** 2)))
                err_hpp = _up(e_al_hpp + _up(g2_sup2 * iv_hi(t_pm)))
                Hpp_hi = float(_up(_up(dt_hi * dt_hi) * _up(sum2_hi + err_hpp)))
                max_other_err = max(max_other_err, err_hp * dt_hi, err_hpp * dt_hi * dt_hi)

                # Exact midpoint tangent integral in mpmath.iv!
                # Since a >= Hp_lo and 0 <= b <= Hpp_hi, and int_{-du/2}^{+du/2} sqrt(a + b s) ds is
                # INCREASING in a and DECREASING in b >= 0:
                a_iv = _IV.mpf(Hp_lo)
                b_iv = _IV.mpf(Hpp_hi)
                lo_end = a_iv - b_iv * du_iv / 2
                hi_end = a_iv + b_iv * du_iv / 2
                if lo_end.a > 0:
                    if b_iv.b == 0:
                        seg = _IV.sqrt(a_iv) * du_iv
                    else:
                        seg = (_IV.mpf(2) / (3 * b_iv)) * (hi_end * _IV.sqrt(hi_end) - lo_end * _IV.sqrt(lo_end))
                else:
                    # Clamped tangent sqrt(max(0, a + b s)) >= 0
                    seg = (_IV.mpf(2) / (3 * b_iv)) * (hi_end * _IV.sqrt(hi_end))
                int_sqrt_iv += _IV.mpf(seg.a)

            total_lb_iv += _IV.mpf(E_mG_lo) * int_sqrt_iv

    return mpmath.mpf(total_lb_iv.a), max_rho_err, max_dm_err, max_other_err

if __name__ == "__main__":
    t0 = time.time()
    self_test_primitives()
    t1 = time.time()
    print(f"Primitives self-test passed in {t1-t0:.2f}s", file=sys.stderr)

    ub_mpf, psi0_hi, lin_lo = certify_upper_bound()
    t2 = time.time()
    print(f"Certified UB = {mpmath.nstr(ub_mpf, 12)} (psi0<={psi0_hi:.10f}, lin>={lin_lo:.10f}) in {t2-t1:.2f}s", file=sys.stderr)

    lb_mpf, e_rho, e_dm, e_oth = certify_lower_bound()
    t3 = time.time()
    print(f"Certified LB = {mpmath.nstr(lb_mpf, 12)} (max_errs: rho={e_rho:.2e}, dm={e_dm:.2e}, oth={e_oth:.2e}) in {t3-t2:.2f}s", file=sys.stderr)

    width = float(ub_mpf - lb_mpf)
    print(f"CERTIFIED WIDTH = {width:.3e} | TOTAL TIME = {t3-t0:.2f}s", file=sys.stderr)

    # Round outward to clean exact decimal strings (9 decimal places)
    scale = 10**9
    lo_int = int(mpmath.floor(lb_mpf * scale))
    hi_int = int(mpmath.ceil(ub_mpf * scale))
    lo_str = f"{lo_int // scale}.{lo_int % scale:09d}"
    hi_str = f"{hi_int // scale}.{hi_int % scale:09d}"
    assert mpmath.mpf(lo_int) / scale <= lb_mpf
    assert mpmath.mpf(hi_int) / scale >= ub_mpf
    print(json.dumps({"interval": [lo_str, hi_str]}))

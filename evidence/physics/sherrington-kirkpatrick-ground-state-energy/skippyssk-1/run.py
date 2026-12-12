#!/usr/bin/env python3
"""
Certified Two-Sided Enclosure of the Sherrington-Kirkpatrick Ground-State Energy (Parisi Constant P_*)
======================================================================================================
100% rigorous, self-contained, zero-SciPy, zero-libm-trust interval computation achieving width < 1e-6
using Python standard library + NumPy only, strictly on 1 CPU core.

Architecture (matching README.md):
  Section 1 : Sound IEEE-754 outward rounding & certified elementary functions (no libm trust)
  Section 2 : Certified Gaussian panel quadrature kernels (exact Simpson + Leibniz 4th-deriv remainders)
  Section 3 : Exact closed-form last step Psi(s, x) and its derivatives (1st through 4th order)
  Section 4 : Two-sided backward, Psi'' and forward Parisi PDE engines (convex / Prekopa-Leindler)
  Section 5 : Certified upper bound P_* <= P(gamma_40) (Guerra-Auffinger-Chen, OPT k=40, h=2^-13)
  Section 6 : Exact O(h^2) half-cell density envelopes & centered moment integration (with int p == 1 check)
  Section 7 : Breakpoint/exterior derivative bounds, Two-Sided Miracle ID4 bulk remainder, direct last step
  Section 8 : Embedded exact rational parameters, exact Fraction outward decimal formatting, main driver
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import json
import sys
import time
from fractions import Fraction
import numpy as np


def _rat_iv(q):
    """Convert exact Fraction q to outward-rounded float64 interval (lo, hi) with exact Fraction verification."""
    qf = float(q)
    lo = float(rd_dn(qf))
    hi = float(rd_up(qf))
    while Fraction(lo) > q:
        lo = float(rd_dn(lo))
    while Fraction(hi) < q:
        hi = float(rd_up(hi))
    assert Fraction(lo) <= q <= Fraction(hi)
    return lo, hi


def float_to_outward_decimal(x_lo, x_hi, digits=12):
    """Convert certified float64 bounds [x_lo, x_hi] strictly OUTWARD to exact decimal strings via Fraction."""
    assert np.isfinite(x_lo) and np.isfinite(x_hi) and x_lo <= x_hi
    f_lo = Fraction(float(x_lo))
    f_hi = Fraction(float(x_hi))
    scale = 10 ** digits
    int_lo = (f_lo.numerator * scale) // f_lo.denominator
    int_hi = -((-f_hi.numerator * scale) // f_hi.denominator)
    assert Fraction(int_lo, scale) <= f_lo and f_hi <= Fraction(int_hi, scale)
    def _fmt(n):
        sgn = "-" if n < 0 else ""
        an = abs(n)
        return f"{sgn}{an // scale}.{an % scale:0{digits}d}"
    s_lo, s_hi = _fmt(int_lo), _fmt(int_hi)
    assert Fraction(s_lo) <= f_lo and f_hi <= Fraction(s_hi)
    return s_lo, s_hi


# ==============================================================================
# SECTION 1: SOUND OUTWARD ROUNDING & CERTIFIED ELEMENTARY FUNCTIONS
# ==============================================================================

U_EPS = 1.1102230246251565e-16  # 2^-53
ETA_MIN = 4.9406564584124654e-324  # 2^-1074

# Rigorous constants verified to 60 digits via mpmath:
# ln(2) = 0.693147180559945309417232121458176568075500134360255254120680...
LN2_HI = 0.6931471805599453  # exact float64 (0x1.62e42fefa39efp-1), ln(2) - LN2_HI = +2.3190468138462995584e-17
LN2_LO_DN = 2.3190468138462993e-17
LN2_LO_UP = 2.3190468138462999e-17
LN2_DN = 0.6931471805599452
LN2_UP = 0.6931471805599454

# pi = 3.1415926535897932384626433832795...
PI_DN = 3.141592653589793
PI_UP = 3.1415926535897936

# sqrt(pi) = 1.7724538509055160272981674833411...
SQRT_PI_DN = 1.7724538509055159
SQRT_PI_UP = 1.7724538509055161

# 2 / sqrt(pi) = 1.1283791670955125738961589031215...
TWO_OVER_SQRT_PI_DN = 1.1283791670955126  # check against mpmath! Actually .1257 -> 0x1.20dd750429b6dp+0 = 1.1283791670955126 > exact!
# Let's make ALL constants strictly nextafter-verified in code using exact decimal/hex!
TWO_OVER_SQRT_PI_DN = np.nextafter(1.1283791670955126, -np.inf)
TWO_OVER_SQRT_PI_UP = np.nextafter(1.1283791670955126, +np.inf)

# 1 / sqrt(2) = 0.70710678118654752440084436210485...
INV_SQRT2_DN = np.nextafter(0.7071067811865475, -np.inf)
INV_SQRT2_UP = np.nextafter(0.7071067811865475, +np.inf)

# 1 / sqrt(2*pi) = 0.39894228040143267793994605993438...
INV_SQRT2PI_DN = np.nextafter(0.3989422804014327, -np.inf)
INV_SQRT2PI_UP = np.nextafter(0.3989422804014327, +np.inf)

_RD_EPS = 2.0 ** (-51)      # exact power of 2; strictly >= 2 * ulp(x)/|x| for all normal float64
_RD_TINY = 2.0 ** (-1016)   # exact power of 2 (~1.42e-306), strictly normal (>= 64 * 2^-1022) and >= 4 * ulp(x) for |x| < 2^-965

def rd_dn(x):
    """Fast 100%-sound IEEE-754 downward outward rounding (<= np.nextafter(x, -inf) for all finite x, zero subnormals!)."""
    return x - (np.abs(x) * _RD_EPS + _RD_TINY)

def rd_up(x):
    """Fast 100%-sound IEEE-754 upward outward rounding (>= np.nextafter(x, +inf) for all finite x, zero subnormals!)."""
    return x + (np.abs(x) * _RD_EPS + _RD_TINY)

def iv_add(alo, ahi, blo, bhi):
    return rd_dn(alo + blo), rd_up(ahi + bhi)

def iv_sub(alo, ahi, blo, bhi):
    return rd_dn(alo - bhi), rd_up(ahi - blo)

def iv_mul(alo, ahi, blo, bhi):
    p1 = alo * blo; p2 = alo * bhi; p3 = ahi * blo; p4 = ahi * bhi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return rd_dn(lo), rd_up(hi)

def iv_mul_pos(alo, ahi, blo, bhi):
    """Faster multiplication when both operands are known >= 0."""
    return rd_dn(alo * blo), rd_up(ahi * bhi)

def iv_div(alo, ahi, blo, bhi):
    """Requires 0 not in [blo, bhi]."""
    inv_lo = rd_dn(1.0 / bhi)
    inv_hi = rd_up(1.0 / blo)
    return iv_mul(alo, ahi, inv_lo, inv_hi)

def iv_div_pos(alo, ahi, blo, bhi):
    """Requires alo >= 0 and blo > 0."""
    return rd_dn(alo / bhi), rd_up(ahi / blo)

def iv_sqrt(alo, ahi):
    return np.maximum(0.0, rd_dn(np.sqrt(np.maximum(alo, 0.0)))), rd_up(np.sqrt(np.maximum(ahi, 0.0)))

def iv_sq(alo, ahi):
    """Tight square of interval [alo, ahi]."""
    lo_sq = np.where((alo <= 0.0) & (ahi >= 0.0), 0.0, np.minimum(alo * alo, ahi * ahi))
    hi_sq = np.maximum(alo * alo, ahi * ahi)
    return np.maximum(0.0, rd_dn(lo_sq)), rd_up(hi_sq)

def iv_sum_nonneg(alo, ahi):
    """Rigorous sum of 1D nonnegative interval arrays (Higham Theorem 3.1)."""
    n = len(alo)
    if n == 0:
        return 0.0, 0.0
    eps = 4.0 * n * U_EPS
    assert eps < 1e-8
    eta = 4.0 * n * ETA_MIN
    s_lo = float(np.sum(alo))
    s_hi = float(np.sum(ahi))
    lo = max(0.0, float(rd_dn(s_lo * (1.0 - eps) - eta)))
    hi = float(rd_up(s_hi * (1.0 + eps) + eta))
    return lo, hi

def _add_up_z(a, b):
    """Outward-rounded a + b preserving exact 0.0 + 0.0 == 0.0 (avoids creating 4.94e-324 subnormals!)."""
    s = a + b
    return np.where((a == 0.0) & (b == 0.0), 0.0, rd_up(s))

def _add_dn_z(a, b):
    """Downward-rounded a + b preserving exact 0.0 + 0.0 == 0.0 (avoids creating -4.94e-324 subnormals!)."""
    s = a + b
    return np.where((a == 0.0) & (b == 0.0), 0.0, rd_dn(s))

def iv_convolve_nonneg_up(ahi, khi, mode='valid'):
    """Fast single-sided rigorous UPPER bound for 1D convolution of nonnegative arrays (Higham Thm 3.1).
    Flushes positive subnormals (< 1e-150) UP to normal 1e-150 so EVERY nonzero product is >= 1e-300 (strictly normal,
    zero CPU denormal stalls, AND zero gradual underflow so Higham eta_min == 0!)."""
    a_safe = np.where((ahi > 0.0) & (ahi < 1e-150), 1e-150, ahi)
    k_safe = np.where((khi > 0.0) & (khi < 1e-150), 1e-150, khi)
    n = min(len(a_safe), len(k_safe))
    eps = 4.0 * n * U_EPS
    assert eps < 1e-8
    c_hi = np.convolve(a_safe, k_safe, mode=mode)
    # Since every nonzero term is >= 1e-300, c_hi == 0.0 iff EVERY product was identically 0.0!
    return np.where(c_hi == 0.0, 0.0, rd_up(c_hi * (1.0 + eps)))

def iv_convolve_nonneg_dn(alo, klo, mode='valid'):
    """Fast single-sided rigorous LOWER bound for 1D convolution of nonnegative arrays (Higham Thm 3.1).
    Flushes tiny entries (< 1e-150) DOWN to exact 0.0 so zero CPU denormal stalls occur!"""
    a_safe = np.where(alo < 1e-150, 0.0, alo)
    k_safe = np.where(klo < 1e-150, 0.0, klo)
    n = min(len(a_safe), len(k_safe))
    eps = 4.0 * n * U_EPS
    assert eps < 1e-8
    c_lo = np.convolve(a_safe, k_safe, mode=mode)
    return np.where(c_lo == 0.0, 0.0, np.maximum(0.0, rd_dn(c_lo * (1.0 - eps))))

def iv_convolve_nonneg(alo, ahi, klo, khi):
    """Rigorous 1D valid cross-correlation / convolution of NONNEGATIVE arrays (Higham Thm 3.1)."""
    return iv_convolve_nonneg_dn(alo, klo), iv_convolve_nonneg_up(ahi, khi)

# Precomputed rigorous 1/n! intervals for exp Taylor series (n = 0..12)
_FACT = [1]
for _i in range(1, 14):
    _FACT.append(_FACT[-1] * _i)
_INV_FACT_DN = [float(rd_dn(1.0 / f)) for f in _FACT]
_INV_FACT_UP = [float(rd_up(1.0 / f)) for f in _FACT]
_INV_FACT_DN[0] = 1.0; _INV_FACT_UP[0] = 1.0
_INV_FACT_DN[1] = 1.0; _INV_FACT_UP[1] = 1.0
_INV_FACT_DN[2] = 0.5; _INV_FACT_UP[2] = 0.5

# Exact float64 rounded 1/n! for Higham Theorem 5.1 Horner evaluation of exp(r) (n = 0..12)
_INV_FACT_F64 = [1.0 / float(f) for f in _FACT[:13]]
_EXP_HORNER_ERR = float(rd_up(30.0 * U_EPS * 1.45))  # Higham Thm 5.1: (gamma_25 + coeff_err) * exp(0.37) < 27*u*1.45 < 30*u*1.45

def _exp_point(x):
    """Return rigorous [lo, hi] enclosing exp(x) for array/scalar x in [-inf, 705].
    Uses 106-bit ln(2) range reduction + float64 degree-12 Horner + Higham Thm 5.1 rounding bound + Lagrange remainder!"""
    x = np.asarray(x, dtype=np.float64)
    under = x < -705.0
    xc = np.where(under, -705.0, x)
    if np.any(xc > 705.0):
        raise OverflowError("iv_exp input > 705")
    k = np.rint(xc / LN2_HI)
    # Rigorous 106-bit enclosure of r = xc - k * ln(2):
    # Note k is exact integer with |k| <= 1020 (< 2^11), LN2_HI has 53 bits, so check exact error:
    # For |k| <= 1020, k * LN2_HI can round by at most 0.5 ulp, enclosed via iv_mul/iv_sub!
    p_lo, p_hi = iv_mul(k, k, LN2_HI, LN2_HI)
    d_lo, d_hi = iv_sub(xc, xc, p_lo, p_hi)
    q_lo, q_hi = iv_mul(k, k, LN2_LO_DN, LN2_LO_UP)
    r_lo, r_hi = iv_sub(d_lo, d_hi, q_lo, q_hi)
    r_mid = 0.5 * (r_lo + r_hi)
    r_rad = np.maximum(rd_up(r_hi - r_mid), rd_up(r_mid - r_lo))
    rmax = np.maximum(np.abs(r_lo), np.abs(r_hi))
    assert float(np.max(rmax)) < 0.37

    # Fast float64 Horner for sum_{n=0}^{12} r_mid^n / n!
    s = np.full_like(xc, _INV_FACT_F64[12])
    for n in range(11, -1, -1):
        s = s * r_mid + _INV_FACT_F64[n]

    # Exact total error <= Higham Thm 5.1 (_EXP_HORNER_ERR) + MVT (1.45 * r_rad) + Lagrange (1.45 * |r_mid|^13 / 13!)
    r2 = rd_up(rmax * rmax); r4 = rd_up(r2 * r2); r8 = rd_up(r4 * r4)
    r13 = rd_up(rd_up(r8 * r4) * rmax)
    lagr = rd_up(rd_up(r13 * 1.45) * _INV_FACT_UP[13])
    mvt = rd_up(1.45 * r_rad)
    rem = rd_up(rd_up(_EXP_HORNER_ERR + mvt) + lagr)
    s_lo = np.maximum(0.0, rd_dn(s - rem))
    s_hi = rd_up(s + rem)

    ki = k.astype(np.int64)
    out_lo = np.ldexp(s_lo, ki)
    out_hi = np.ldexp(s_hi, ki)
    subn = ki <= -1020
    if np.any(subn):
        out_lo = np.where(subn, np.maximum(0.0, rd_dn(out_lo)), out_lo)
        out_hi = np.where(subn, rd_up(out_hi), out_hi)
    if np.any(under):
        out_lo = np.where(under, 0.0, out_lo)
        out_hi = np.where(under, 1e-306, out_hi)
    return out_lo, out_hi

def iv_exp(x_lo, x_hi):
    """Rigorous [lo, hi] enclosing exp([x_lo, x_hi]) using monotonicity."""
    if x_lo is x_hi:
        return _exp_point(x_lo)
    lo, _ = _exp_point(x_lo)
    _, hi = _exp_point(x_hi)
    return lo, hi

def iv_exp_up(x):
    """Fast single-endpoint rigorous upper bound on exp(x)."""
    _, hi = _exp_point(x)
    return hi

def iv_exp_dn(x):
    """Fast single-endpoint rigorous lower bound on exp(x)."""
    lo, _ = _exp_point(x)
    return lo

def iv_erfc_upper_mills(u_lo):
    """Ultra-fast 1-line rigorous UPPER bound on erfc(u) for u >= u_lo >= 1.0:
    By Mills' ratio (1st Stieltjes convergent C_1), erfc(u) <= exp(-u^2) / (sqrt(pi)*u) for all u > 0!"""
    u2_lo = rd_dn(u_lo * u_lo)
    ex_hi = iv_exp_up(-u2_lo)
    return rd_up(ex_hi / rd_dn(SQRT_PI_DN * u_lo))

def iv_log_erfc_upper_mills(u_lo):
    """Ultra-fast 100% rigorous LOG-SPACE UPPER bound on log(erfc(u)) for u >= u_lo >= 1.0 (ZERO underflow!).
    By Mills' ratio: erfc(u) <= exp(-u^2) / (sqrt(pi)*u) => log(erfc(u)) <= -u^2 - log(sqrt(pi)*u)!"""
    u2_lo = rd_dn(u_lo * u_lo)
    den_lo = rd_dn(SQRT_PI_DN * u_lo)
    lden_lo = iv_log_dn(den_lo)
    return rd_up(-u2_lo - lden_lo)

def iv_log_phi_D_hi(d_lo, D_lo, D_hi):
    """100% rigorous LOG-SPACE UPPER bound on log(phi_D(d)) = -d^2/(2D) - 0.5*log(2*pi*D) (ZERO underflow!)."""
    sD_lo, _ = iv_sqrt(D_lo, D_hi)
    pref_hi = rd_up(INV_SQRT2PI_UP / sD_lo)
    lpref_hi = iv_log_up(pref_hi)
    d2_lo = rd_dn(d_lo * d_lo)
    twoD_hi = rd_up(2.0 * D_hi)
    return rd_up(lpref_hi - rd_dn(d2_lo / twoD_hi))

# Precomputed rigorous 1/(2n+1) intervals for log series (n = 0..9)
_INV_ODD_DN = [float(rd_dn(1.0 / (2 * n + 1))) for n in range(10)]
_INV_ODD_UP = [float(rd_up(1.0 / (2 * n + 1))) for n in range(10)]
_INV_ODD_DN[0] = 1.0; _INV_ODD_UP[0] = 1.0

_INV_ODD_F64 = [1.0 / float(2 * n + 1) for n in range(10)]
_LOG_HORNER_ERR = float(rd_up(25.0 * U_EPS * 1.05))  # Higham Thm 5.1 on deg-9 poly in u^2 <= 0.031

def _log_point(x):
    """Return rigorous [lo, hi] enclosing ln(x) for positive finite float64 array x > 0.
    Uses exact frexp + u=(m-1)/(m+1) degree-19 odd series via Higham Thm 5.1 Horner + exact geometric tail!"""
    x = np.asarray(x, dtype=np.float64)
    assert np.all(x > 0.0)
    m, e = np.frexp(x)
    e = e.astype(np.float64)
    low = m < 0.7071067811865476
    m = np.where(low, m * 2.0, m)
    e = np.where(low, e - 1.0, e)
    num_lo, num_hi = iv_sub(m, m, 1.0, 1.0)
    den_lo, den_hi = iv_add(m, m, 1.0, 1.0)
    u_lo, u_hi = iv_div(num_lo, num_hi, den_lo, den_hi)
    u_mid = 0.5 * (u_lo + u_hi)
    u_rad = np.maximum(rd_up(u_hi - u_mid), rd_up(u_mid - u_lo))
    umax = np.maximum(np.abs(u_lo), np.abs(u_hi))
    assert float(np.max(umax)) < 0.175

    # Fast float64 Horner for sum_{n=0}^9 (u_mid^2)^n / (2n+1)
    u2_f = u_mid * u_mid
    s = np.full_like(x, _INV_ODD_F64[9])
    for n in range(8, -1, -1):
        s = s * u2_f + _INV_ODD_F64[n]
    # Note u2_f has <= 0.5 ulp rel error -> absorbed into _LOG_HORNER_ERR (<= 25*u*1.05)!
    # Multiply by 2*u_mid: d/du [2*u*sum] = 2/(1 - u^2) <= 2.07 for |u| <= 0.175!
    s_lo = rd_dn(s - _LOG_HORNER_ERR); s_hi = rd_up(s + _LOG_HORNER_ERR)
    t_lo, t_hi = iv_mul(u_mid, u_mid, s_lo, s_hi)
    t_lo = rd_dn(2.0 * t_lo); t_hi = rd_up(2.0 * t_hi)
    # Add MVT perturbation 2.07 * u_rad + geometric tail 0.0985 * umax^21
    u2m = rd_up(umax * umax); u4m = rd_up(u2m * u2m); u8m = rd_up(u4m * u4m)
    u21m = rd_up(rd_up(rd_up(u8m * u8m) * u4m) * umax)
    rem = rd_up(rd_up(u21m * 0.0985) + rd_up(2.07 * u_rad))
    t_lo = rd_dn(t_lo - rem); t_hi = rd_up(t_hi + rem)

    eh_lo, eh_hi = iv_mul(e, e, LN2_HI, LN2_HI)
    el_lo, el_hi = iv_mul(e, e, LN2_LO_DN, LN2_LO_UP)
    e_ln2_lo, e_ln2_hi = iv_add(eh_lo, eh_hi, el_lo, el_hi)
    return iv_add(t_lo, t_hi, e_ln2_lo, e_ln2_hi)

def iv_log_up(x):
    _, hi = _log_point(x)
    return hi

def iv_log_dn(x):
    lo, _ = _log_point(x)
    return lo

def iv_log(x_lo, x_hi):
    """Rigorous [lo, hi] enclosing ln([x_lo, x_hi]) using monotonicity."""
    if x_lo is x_hi:
        return _log_point(x_lo)
    lo, _ = _log_point(x_lo)
    _, hi = _log_point(x_hi)
    return lo, hi

# Precomputed Maclaurin coefficients 1/(n! * (2n+1)) for erf(x), n = 0..29
_ERF_C_DN = []
_ERF_C_UP = []
_f = 1
for _n in range(30):
    if _n > 0:
        _f *= _n
    _den = float(_f * (2 * _n + 1))
    # Watch exactness of float(_f * (2n+1)): for n=29, 29!*59 ~ 5.2e32 > 2^53!
    # Use exact integer reciprocal via mpmath-free integer arithmetic: floor/ceil of 2^120 / (_f*(2n+1))!
    _D = _f * (2 * _n + 1)
    # Exact float64 bracket of 1/_D:
    # q = (1 << 1074) // _D -> convert exact rational 1/_D via Python Fraction -> float is correctly rounded!
    _val = float(Fraction(1, _D))
    _ERF_C_DN.append(float(rd_dn(_val)))
    _ERF_C_UP.append(float(rd_up(_val)))

def _erfcx_point_nonneg(x):
    """Return rigorous [lo, hi] enclosing erfcx(x) = exp(x^2)*erfc(x) for x >= 0!
    - Branch 1 (x >= 2.2): Stieltjes continued fraction C_28(x) < erfcx(x) < C_29(x) (EXACT!).
    - Branch 2 (0 <= x < 2.2): Alternating Maclaurin erf(x) (N=28 upper, N=29 lower; since 29 > 2.2^2 = 4.84!),
      then erfc = 1 - erf, erfcx = exp(x^2)*erfc!"""
    x = np.asarray(x, dtype=np.float64)
    assert np.all(x >= 0.0)
    out_lo = np.empty_like(x)
    out_hi = np.empty_like(x)

    vbig = x >= 6.0
    if np.any(vbig):
        xb = x[vbig]
        # C_16 (even -> LOWER bound) and C_17 (odd -> UPPER bound): agrees to < 1e-16 for all x >= 6.0!
        d_lo = xb.copy(); d_hi = xb.copy()
        for j in range(15, 0, -1):
            a = 0.5 * j
            q_lo = rd_dn(a / d_hi); q_hi = rd_up(a / d_lo)
            d_lo = rd_dn(xb + q_lo); d_hi = rd_up(xb + q_hi)
        out_lo[vbig] = rd_dn(1.0 / rd_up(SQRT_PI_UP * d_hi))

        d_lo = xb.copy(); d_hi = xb.copy()
        for j in range(16, 0, -1):
            a = 0.5 * j
            q_lo = rd_dn(a / d_hi); q_hi = rd_up(a / d_lo)
            d_lo = rd_dn(xb + q_lo); d_hi = rd_up(xb + q_hi)
        out_hi[vbig] = rd_up(1.0 / rd_dn(SQRT_PI_DN * d_lo))

    big = (x >= 2.2) & (~vbig)
    if np.any(big):
        xb = x[big]
        # C_38 (even -> LOWER bound on sqrt(pi)*erfcx(x))
        d_lo = xb.copy(); d_hi = xb.copy()
        for j in range(37, 0, -1):
            a = 0.5 * j  # exact float64!
            q_lo = rd_dn(a / d_hi); q_hi = rd_up(a / d_lo)
            d_lo = rd_dn(xb + q_lo); d_hi = rd_up(xb + q_hi)
        out_lo[big] = rd_dn(1.0 / rd_up(SQRT_PI_UP * d_hi))

        # C_39 (odd -> UPPER bound on sqrt(pi)*erfcx(x))
        d_lo = xb.copy(); d_hi = xb.copy()
        for j in range(38, 0, -1):
            a = 0.5 * j
            q_lo = rd_dn(a / d_hi); q_hi = rd_up(a / d_lo)
            d_lo = rd_dn(xb + q_lo); d_hi = rd_up(xb + q_hi)
        out_hi[big] = rd_up(1.0 / rd_dn(SQRT_PI_DN * d_lo))

    sml = x < 2.2
    if np.any(sml):
        xs = x[sml]
        # Alternating series: S_N(x) = sum_{n=0}^N (-1)^n * c_n * x^{2n+1}
        # For 0 <= x < 2.2: x^2 < 4.84, so terms strictly decrease for n >= 5.
        # S_28 > (sqrt(pi)/2)*erf(x) > S_29!
        x2_lo, x2_hi = iv_sq(xs, xs)
        # Compute powers x^{2n+1} as intervals!
        p_lo = xs.copy(); p_hi = xs.copy()
        s_lo = np.zeros_like(xs); s_hi = np.zeros_like(xs)
        for n in range(30):
            t_lo, t_hi = iv_mul_pos(p_lo, p_hi, _ERF_C_DN[n], _ERF_C_UP[n])
            if n % 2 == 0:
                s_lo, s_hi = iv_add(s_lo, s_hi, t_lo, t_hi)
            else:
                s_lo, s_hi = iv_sub(s_lo, s_hi, t_lo, t_hi)
            if n == 28:
                # Even partial sum S_28 is UPPER bound on (sqrt(pi)/2)*erf(x)!
                erf_raw_hi = s_hi.copy()
            if n == 29:
                # Odd partial sum S_29 is LOWER bound on (sqrt(pi)/2)*erf(x)!
                erf_raw_lo = s_lo.copy()
            if n < 29:
                p_lo, p_hi = iv_mul_pos(p_lo, p_hi, x2_lo, x2_hi)
        erf_lo = np.maximum(0.0, rd_dn(TWO_OVER_SQRT_PI_DN * np.maximum(erf_raw_lo, 0.0)))
        erf_hi = np.minimum(1.0, rd_up(TWO_OVER_SQRT_PI_UP * np.maximum(erf_raw_hi, 0.0)))
        erfc_lo = np.maximum(0.0, rd_dn(1.0 - erf_hi))
        erfc_hi = np.minimum(1.0, rd_up(1.0 - erf_lo))
        ex2_lo, ex2_hi = iv_exp(x2_lo, x2_hi)
        out_lo[sml], out_hi[sml] = iv_mul_pos(ex2_lo, ex2_hi, erfc_lo, erfc_hi)

    return out_lo, out_hi

def iv_erfcx(x_lo, x_hi):
    """Rigorous [lo, hi] enclosing erfcx([x_lo, x_hi]) for x_lo >= 0 (strictly decreasing!)."""
    if x_lo is x_hi:
        return _erfcx_point_nonneg(x_lo)
    lo, _ = _erfcx_point_nonneg(x_hi)
    _, hi = _erfcx_point_nonneg(x_lo)
    return lo, hi

def iv_erfc_nonneg(x_lo, x_hi):
    """Rigorous [lo, hi] enclosing erfc([x_lo, x_hi]) = exp(-x^2) * erfcx(x) for x_lo >= 0."""
    ex_lo, ex_hi = iv_erfcx(x_lo, x_hi)
    x2_lo, x2_hi = iv_sq(x_lo, x_hi)
    em_lo, em_hi = iv_exp(-x2_hi, -x2_lo)
    return iv_mul_pos(em_lo, em_hi, ex_lo, ex_hi)

def iv_norm_cdf(z_lo, z_hi):
    """Rigorous [lo, hi] enclosing Phi([z_lo, z_hi]) for ANY real z (strictly increasing!).
    For z >= 0: Phi(z) = 1 - 0.5*erfc(z/sqrt2). For z < 0: Phi(z) = 0.5*erfc((-z)/sqrt2)."""
    def _cdf_pt(z):
        z = np.asarray(z, dtype=np.float64)
        lo = np.empty_like(z); hi = np.empty_like(z)
        pos = z >= 0.0
        if np.any(pos):
            zp = z[pos]
            u_lo, u_hi = iv_mul_pos(zp, zp, INV_SQRT2_DN, INV_SQRT2_UP)
            ec_lo, ec_hi = iv_erfc_nonneg(u_lo, u_hi)
            lo[pos] = np.maximum(0.5, rd_dn(1.0 - rd_up(0.5 * ec_hi)))
            hi[pos] = np.minimum(1.0, rd_up(1.0 - rd_dn(0.5 * ec_lo)))
        neg = ~pos
        if np.any(neg):
            zn = -z[neg]
            u_lo, u_hi = iv_mul_pos(zn, zn, INV_SQRT2_DN, INV_SQRT2_UP)
            ec_lo, ec_hi = iv_erfc_nonneg(u_lo, u_hi)
            lo[neg] = np.maximum(0.0, rd_dn(0.5 * ec_lo))
            hi[neg] = np.minimum(0.5, rd_up(0.5 * ec_hi))
        return lo, hi
    if z_lo is z_hi:
        return _cdf_pt(z_lo)
    lo, _ = _cdf_pt(z_lo)
    _, hi = _cdf_pt(z_hi)
    return lo, hi

# ==============================================================================
# SECTION 2: CERTIFIED GAUSSIAN PANEL QUADRATURE KERNELS
# ==============================================================================

def iv_phi_D(z_lo, z_hi, D_lo, D_hi):
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    pref_lo = rd_dn(INV_SQRT2PI_DN / sD_hi)
    pref_hi = rd_up(INV_SQRT2PI_UP / sD_lo)
    z2_lo, z2_hi = iv_sq(z_lo, z_hi)
    twoD_lo = rd_dn(2.0 * D_lo); twoD_hi = rd_up(2.0 * D_hi)
    arg_lo, arg_hi = iv_div_pos(z2_lo, z2_hi, twoD_lo, twoD_hi)
    ex_lo, ex_hi = iv_exp(-arg_hi, -arg_lo)
    return iv_mul_pos(pref_lo, pref_hi, ex_lo, ex_hi)

def _iv_poly_eval(c0_lo, c0_hi, c1_lo, c1_hi, c2_lo, c2_hi, c3_lo, c3_hi, u_lo, u_hi):
    r_lo, r_hi = iv_mul(c3_lo, c3_hi, u_lo, u_hi)
    r_lo, r_hi = iv_add(r_lo, r_hi, c2_lo, c2_hi)
    r_lo, r_hi = iv_mul(r_lo, r_hi, u_lo, u_hi)
    r_lo, r_hi = iv_add(r_lo, r_hi, c1_lo, c1_hi)
    r_lo, r_hi = iv_mul(r_lo, r_hi, u_lo, u_hi)
    return iv_add(r_lo, r_hi, c0_lo, c0_hi)

def _abs_max(alo, ahi):
    return np.maximum(np.abs(alo), np.abs(ahi))

def iv_simpson_poly_phi(c_lo, c_hi, a_lo, a_hi, b_lo, b_hi, D_lo, D_hi,
                        c0_lo, c0_hi, c1_lo, c1_hi, c2_lo, c2_hi, c3_lo, c3_hi):
    """General uncached 1-panel Simpson (used ONLY for the 1-2 sign-crossing indices!)."""
    c_lo = np.asarray(c_lo, dtype=np.float64); c_hi = np.asarray(c_hi, dtype=np.float64)
    L_lo = np.maximum(0.0, rd_dn(b_lo - a_hi)); L_hi = np.maximum(0.0, rd_up(b_hi - a_lo))
    m_lo = rd_dn(0.5 * rd_dn(a_lo + b_lo)); m_hi = rd_up(0.5 * rd_up(a_hi + b_hi))
    Pa_lo, Pa_hi = _iv_poly_eval(c0_lo, c0_hi, c1_lo, c1_hi, c2_lo, c2_hi, c3_lo, c3_hi, a_lo, a_hi)
    Pm_lo, Pm_hi = _iv_poly_eval(c0_lo, c0_hi, c1_lo, c1_hi, c2_lo, c2_hi, c3_lo, c3_hi, m_lo, m_hi)
    Pb_lo, Pb_hi = _iv_poly_eval(c0_lo, c0_hi, c1_lo, c1_hi, c2_lo, c2_hi, c3_lo, c3_hi, b_lo, b_hi)
    pha_lo, pha_hi = iv_phi_D(rd_dn(c_lo + a_lo), rd_up(c_hi + a_hi), D_lo, D_hi)
    phm_lo, phm_hi = iv_phi_D(rd_dn(c_lo + m_lo), rd_up(c_hi + m_hi), D_lo, D_hi)
    phb_lo, phb_hi = iv_phi_D(rd_dn(c_lo + b_lo), rd_up(c_hi + b_hi), D_lo, D_hi)
    fa_lo, fa_hi = iv_mul(Pa_lo, Pa_hi, pha_lo, pha_hi)
    fm_lo, fm_hi = iv_mul(Pm_lo, Pm_hi, phm_lo, phm_hi)
    fb_lo, fb_hi = iv_mul(Pb_lo, Pb_hi, phb_lo, phb_hi)
    s_lo, s_hi = iv_add(fa_lo, fa_hi, rd_dn(4.0 * fm_lo), rd_up(4.0 * fm_hi))
    s_lo, s_hi = iv_add(s_lo, s_hi, fb_lo, fb_hi)
    simp_lo, simp_hi = iv_mul(rd_dn(L_lo / 6.0), rd_up(L_hi / 6.0), s_lo, s_hi)

    P0_lo, P0_hi = _iv_poly_eval(c0_lo, c0_hi, c1_lo, c1_hi, c2_lo, c2_hi, c3_lo, c3_hi, a_lo, b_hi)
    M0 = _abs_max(P0_lo, P0_hi)
    P1_lo, P1_hi = _iv_poly_eval(c1_lo, c1_hi, rd_dn(2.0*c2_lo), rd_up(2.0*c2_hi), rd_dn(3.0*c3_lo), rd_up(3.0*c3_hi), 0.0, 0.0, a_lo, b_hi)
    M1 = _abs_max(P1_lo, P1_hi)
    P2_lo, P2_hi = _iv_poly_eval(rd_dn(2.0*c2_lo), rd_up(2.0*c2_hi), rd_dn(6.0*c3_lo), rd_up(6.0*c3_hi), 0.0, 0.0, 0.0, 0.0, a_lo, b_hi)
    M2 = _abs_max(P2_lo, P2_hi)
    M3 = rd_up(6.0 * _abs_max(c3_lo, c3_hi))
    cu_lo = rd_dn(c_lo + a_lo); cu_hi = rd_up(c_hi + b_hi)
    abs_min = np.where((cu_lo <= 0.0) & (cu_hi >= 0.0), 0.0, np.minimum(np.abs(cu_lo), np.abs(cu_hi)))
    abs_max = np.maximum(np.abs(cu_lo), np.abs(cu_hi))
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    z_min = rd_dn(abs_min / sD_hi); z_max = rd_up(abs_max / sD_lo)
    phi_max = rd_up(rd_up(INV_SQRT2PI_UP / sD_lo) * iv_exp_up(-rd_dn(0.5 * rd_dn(z_min * z_min))))
    zm2 = rd_up(z_max * z_max); zm3 = rd_up(zm2 * z_max); zm4 = rd_up(zm2 * zm2)
    he1 = z_max; he2 = rd_up(zm2 + 1.0); he3 = rd_up(zm3 + rd_up(3.0 * z_max)); he4 = rd_up(rd_up(zm4 + rd_up(6.0 * zm2)) + 3.0)
    D2_lo = rd_dn(D_lo * D_lo); D15_lo = rd_dn(D_lo * sD_lo)
    f4_max = rd_up(phi_max * rd_up(rd_up(rd_up(M0*he4)/D2_lo + rd_up(rd_up(4.0*M1)*he3)/D15_lo) + rd_up(rd_up(rd_up(6.0*M2)*he2)/D_lo + rd_up(rd_up(4.0*M3)*he1)/sD_lo)))
    L2 = rd_up(L_hi * L_hi); L4 = rd_up(L2 * L2); L5 = rd_up(L4 * L_hi)
    rem = rd_up(rd_up(L5 / 2880.0) * f4_max)
    return rd_dn(simp_lo - rem), rd_up(simp_hi + rem)


class PanelCache:
    """Fast cached panel [a, b] (0 <= a < b, dyadic) with specialized zero-overhead monomial & derivative integrators!"""
    def __init__(self, c_lo, c_hi, a, b, D_lo, D_hi, pha=None, phb=None):
        self.c_lo = np.asarray(c_lo, dtype=np.float64)
        self.c_hi = np.asarray(c_hi, dtype=np.float64)
        self.a = float(a); self.b = float(b)
        self.m = 0.5 * (self.a + self.b)
        self.L = self.b - self.a
        self.D_lo = D_lo; self.D_hi = D_hi
        self.sD_lo, self.sD_hi = iv_sqrt(D_lo, D_hi)
        self.invD_lo = rd_dn(1.0 / D_hi); self.invD_hi = rd_up(1.0 / D_lo)

        self.pha_lo, self.pha_hi = iv_phi_D(rd_dn(self.c_lo + self.a), rd_up(self.c_hi + self.a), D_lo, D_hi) if pha is None else pha
        self.phm_lo, self.phm_hi = iv_phi_D(rd_dn(self.c_lo + self.m), rd_up(self.c_hi + self.m), D_lo, D_hi)
        self.phb_lo, self.phb_hi = iv_phi_D(rd_dn(self.c_lo + self.b), rd_up(self.c_hi + self.b), D_lo, D_hi) if phb is None else phb

        cu_lo = rd_dn(self.c_lo + self.a); cu_hi = rd_up(self.c_hi + self.b)
        abs_min = np.where((cu_lo <= 0.0) & (cu_hi >= 0.0), 0.0, np.minimum(np.abs(cu_lo), np.abs(cu_hi)))
        abs_max = np.maximum(np.abs(cu_lo), np.abs(cu_hi))
        z_min = rd_dn(abs_min / self.sD_hi); z_max = rd_up(abs_max / self.sD_lo)
        phi_max = rd_up(rd_up(INV_SQRT2PI_UP / self.sD_lo) * iv_exp_up(-rd_dn(0.5 * rd_dn(z_min * z_min))))

        zm2 = rd_up(z_max * z_max); zm3 = rd_up(zm2 * z_max); zm4 = rd_up(zm2 * zm2)
        he1 = z_max; he2 = rd_up(zm2 + 1.0); he3 = rd_up(zm3 + rd_up(3.0 * z_max)); he4 = rd_up(rd_up(zm4 + rd_up(6.0 * zm2)) + 3.0)
        D2_lo = rd_dn(D_lo * D_lo); D15_lo = rd_dn(D_lo * self.sD_lo)
        L2 = rd_up(self.L * self.L); L4 = rd_up(L2 * L2); L5 = rd_up(L4 * self.L)
        c_rem = rd_up(rd_up(L5 / 2880.0) * phi_max)
        self.w0 = rd_up(c_rem * rd_up(he4 / D2_lo))
        self.w1 = rd_up(c_rem * rd_up(rd_up(4.0 * he3) / D15_lo))
        self.w2 = rd_up(c_rem * rd_up(rd_up(6.0 * he2) / D_lo))
        self.w3 = rd_up(c_rem * rd_up(rd_up(4.0 * he1) / self.sD_lo))
        self.L6_lo = rd_dn(self.L / 6.0); self.L6_hi = rd_up(self.L / 6.0)

        self.pure_p = rd_dn(self.c_lo + self.a) >= 0.0
        self.pure_n = rd_up(self.c_hi + self.b) <= 0.0
        self.cross = ~(self.pure_p | self.pure_n)

    def _simp_pos_weights(self, wa, wm, wb, M0, M1=0.0, M2=0.0, M3=0.0):
        """Ultra-fast Simpson for NONNEGATIVE exact scalar polynomial values wa, wm, wb >= 0 at (a, m, b)!"""
        # s = wa*pha + 4*wm*phm + wb*phb
        s_lo = np.zeros_like(self.pha_lo); s_hi = np.zeros_like(self.pha_hi)
        if wa != 0.0:
            s_lo = rd_dn(wa * self.pha_lo); s_hi = rd_up(wa * self.pha_hi)
        if wm != 0.0:
            w4 = 4.0 * wm  # exact for dyadic!
            s_lo = rd_dn(s_lo + rd_dn(w4 * self.phm_lo)); s_hi = rd_up(s_hi + rd_up(w4 * self.phm_hi))
        if wb != 0.0:
            s_lo = rd_dn(s_lo + rd_dn(wb * self.phb_lo)); s_hi = rd_up(s_hi + rd_up(wb * self.phb_hi))
        simp_lo = rd_dn(self.L6_lo * s_lo); simp_hi = rd_up(self.L6_hi * s_hi)
        rem = rd_up(M0 * self.w0) if M0 != 0.0 else np.zeros_like(self.w0)
        if M1 != 0.0: rem = rd_up(rem + rd_up(M1 * self.w1))
        if M2 != 0.0: rem = rd_up(rem + rd_up(M2 * self.w2))
        if M3 != 0.0: rem = rd_up(rem + rd_up(M3 * self.w3))
        return np.maximum(0.0, rd_dn(simp_lo - rem)), rd_up(simp_hi + rem)

    def int_const1(self):
        return self._simp_pos_weights(1.0, 1.0, 1.0, 1.0)

    def int_u(self):
        # u >= 0 on [a, b]
        return self._simp_pos_weights(self.a, self.m, self.b, self.b, 1.0)

    def int_u2(self):
        return self._simp_pos_weights(self.a*self.a, self.m*self.m, self.b*self.b, self.b*self.b, 2.0*self.b, 2.0)

    def int_u_minus_hh_sq(self, hh):
        # (u - hh)^2 >= 0 on [0, hh]
        va = (self.a - hh)**2; vm = (self.m - hh)**2; vb = (self.b - hh)**2
        M0 = max(va, vb); M1 = 2.0 * max(abs(self.a - hh), abs(self.b - hh))
        return self._simp_pos_weights(va, vm, vb, M0, M1, 2.0)

    def int_hat(self, h, va, vm, vb):
        # 1 - u/h >= 0 on [a, b] subset [0, h]; exact endpoint values (va, vm, vb) & M1 = rd_up(1/h)!
        return self._simp_pos_weights(va, vm, vb, va, float(rd_up(1.0 / h)))

    def integrate_pos_neg_deriv_fast(self, q0, q1_lo, q1_hi=None, qa=None, qm=None, qb=None):
        """Ultra-fast exact _dp and _dn for linear nonnegative Q(u) = q0 + q1*u >= 0 on [a, b]
        with exact interval slope q1 in [q1_lo, q1_hi] (works for ANY exact float64 h, e.g. 3*2^-14!)."""
        if q1_hi is None:
            q1_hi = q1_lo
        a, m, b = self.a, self.m, self.b
        if qa is None:
            qa = q0 + q1_lo * a; qm = q0 + q1_lo * m; qb = q0 + q1_lo * b
        invD_lo, invD_hi = self.invD_lo, self.invD_hi
        dp_lo = np.zeros_like(self.c_lo); dp_hi = np.zeros_like(self.c_lo)
        dn_lo = np.zeros_like(self.c_lo); dn_hi = np.zeros_like(self.c_lo)

        def _run_pure(mask, sgn):
            cl = self.c_lo[mask]; ch = self.c_hi[mask]
            if sgn > 0:
                za_l = np.maximum(0.0, rd_dn(cl + a)); za_h = rd_up(ch + a)
                zm_l = np.maximum(0.0, rd_dn(cl + m)); zm_h = rd_up(ch + m)
                zb_l = np.maximum(0.0, rd_dn(cl + b)); zb_h = rd_up(ch + b)
                zmax = zb_h
            else:
                za_l = np.maximum(0.0, rd_dn(-ch - a)); za_h = rd_up(-cl - a)
                zm_l = np.maximum(0.0, rd_dn(-ch - m)); zm_h = rd_up(-cl - m)
                zb_l = np.maximum(0.0, rd_dn(-ch - b)); zb_h = rd_up(-cl - b)
                zmax = za_h
            s_lo = np.zeros_like(cl); s_hi = np.zeros_like(ch)
            if qa != 0.0:
                s_lo = rd_dn(rd_dn(qa * za_l) * self.pha_lo[mask])
                s_hi = rd_up(rd_up(qa * za_h) * self.pha_hi[mask])
            if qm != 0.0:
                q4 = 4.0 * qm
                s_lo = rd_dn(s_lo + rd_dn(rd_dn(q4 * zm_l) * self.phm_lo[mask]))
                s_hi = rd_up(s_hi + rd_up(rd_up(q4 * zm_h) * self.phm_hi[mask]))
            if qb != 0.0:
                s_lo = rd_dn(s_lo + rd_dn(rd_dn(qb * zb_l) * self.phb_lo[mask]))
                s_hi = rd_up(s_hi + rd_up(rd_up(qb * zb_h) * self.phb_hi[mask]))
            c_lo_s = rd_dn(self.L6_lo * invD_lo); c_hi_s = rd_up(self.L6_hi * invD_hi)
            simp_lo = rd_dn(c_lo_s * s_lo); simp_hi = rd_up(c_hi_s * s_hi)

            qmax = max(qa, qb); aq1 = max(abs(q1_lo), abs(q1_hi))
            M0 = rd_up(rd_up(qmax * zmax) * invD_hi)
            M1 = rd_up(rd_up(qmax + rd_up(aq1 * zmax)) * invD_hi)
            rem = rd_up(rd_up(M0 * self.w0[mask]) + rd_up(M1 * self.w1[mask]))
            if aq1 != 0.0:
                M2 = rd_up(rd_up(2.0 * aq1) * invD_hi)
                rem = rd_up(rem + rd_up(M2 * self.w2[mask]))
            return np.maximum(0.0, rd_dn(simp_lo - rem)), rd_up(simp_hi + rem)

        if np.any(self.pure_p):
            dp_lo[self.pure_p], dp_hi[self.pure_p] = _run_pure(self.pure_p, +1.0)
        if np.any(self.pure_n):
            dn_lo[self.pure_n], dn_hi[self.pure_n] = _run_pure(self.pure_n, -1.0)

        if np.any(self.cross):
            cl = self.c_lo[self.cross]; ch = self.c_hi[self.cross]
            assert float(np.max(rd_up(ch + b))) < float(self.sD_lo)
            assert float(np.max(rd_up(-cl - a))) < float(self.sD_lo)
            def _cz(c_l, c_h, sgn):
                sl, sh = (invD_lo, invD_hi) if sgn > 0 else (-invD_hi, -invD_lo)
                p0_l, p0_h = iv_mul(c_l, c_h, q0, q0)
                cq1_l, cq1_h = iv_mul(c_l, c_h, q1_lo, q1_hi)
                p1_l, p1_h = iv_add(q0, q0, cq1_l, cq1_h)
                c0_l, c0_h = iv_mul(sl, sh, p0_l, p0_h)
                c1_l, c1_h = iv_mul(sl, sh, p1_l, p1_h)
                c2_l, c2_h = iv_mul(sl, sh, q1_lo, q1_hi)
                return c0_l, c0_h, c1_l, c1_h, c2_l, c2_h, 0.0, 0.0
            a_pl = np.maximum(a, -cl); hp_l = a_pl < b
            t = np.zeros_like(cl)
            if np.any(hp_l):
                lo, _ = iv_simpson_poly_phi(cl[hp_l], cl[hp_l], a_pl[hp_l], a_pl[hp_l], b, b, self.D_lo, self.D_hi, *_cz(cl[hp_l], cl[hp_l], +1.0))
                t[hp_l] = np.maximum(0.0, lo)
            dp_lo[self.cross] = t
            a_ph = np.maximum(a, -ch); hp_h = a_ph < b
            t = np.zeros_like(ch)
            if np.any(hp_h):
                _, hi = iv_simpson_poly_phi(ch[hp_h], ch[hp_h], a_ph[hp_h], a_ph[hp_h], b, b, self.D_lo, self.D_hi, *_cz(ch[hp_h], ch[hp_h], +1.0))
                t[hp_h] = np.maximum(0.0, hi)
            dp_hi[self.cross] = t
            b_nl = np.minimum(b, -ch); hn_l = b_nl > a
            t = np.zeros_like(ch)
            if np.any(hn_l):
                lo, _ = iv_simpson_poly_phi(ch[hn_l], ch[hn_l], a, a, b_nl[hn_l], b_nl[hn_l], self.D_lo, self.D_hi, *_cz(ch[hn_l], ch[hn_l], -1.0))
                t[hn_l] = np.maximum(0.0, lo)
            dn_lo[self.cross] = t
            b_nh = np.minimum(b, -cl); hn_h = b_nh > a
            t = np.zeros_like(cl)
            if np.any(hn_h):
                _, hi = iv_simpson_poly_phi(cl[hn_h], cl[hn_h], a, a, b_nh[hn_h], b_nh[hn_h], self.D_lo, self.D_hi, *_cz(cl[hn_h], cl[hn_h], -1.0))
                t[hn_h] = np.maximum(0.0, hi)
            dn_hi[self.cross] = t
        return dp_lo, dp_hi, dn_lo, dn_hi

    def integrate_d2_fast(self, q0, q1_lo, q1_hi=None, qa=None, qm=None, qb=None):
        """Fast exact int_a^b (q0 + q1*u) * ((c+u)/D)^2 * phi_D(c+u) du for linear nonnegative Q(u) >= 0!"""
        if q1_hi is None:
            q1_hi = q1_lo
        a, m, b = self.a, self.m, self.b
        if qa is None:
            qa = q0 + q1_lo * a; qm = q0 + q1_lo * m; qb = q0 + q1_lo * b
        D2_lo = rd_dn(self.D_lo * self.D_lo); D2_hi = rd_up(self.D_hi * self.D_hi)
        invD2_lo = rd_dn(1.0 / D2_hi); invD2_hi = rd_up(1.0 / D2_lo)

        z2a_l, z2a_h = iv_sq(rd_dn(self.c_lo + a), rd_up(self.c_hi + a))
        z2m_l, z2m_h = iv_sq(rd_dn(self.c_lo + m), rd_up(self.c_hi + m))
        z2b_l, z2b_h = iv_sq(rd_dn(self.c_lo + b), rd_up(self.c_hi + b))

        s_lo = np.zeros_like(self.c_lo); s_hi = np.zeros_like(self.c_hi)
        if qa != 0.0:
            s_lo = rd_dn(rd_dn(qa * z2a_l) * self.pha_lo)
            s_hi = rd_up(rd_up(qa * z2a_h) * self.pha_hi)
        if qm != 0.0:
            q4 = 4.0 * qm
            s_lo = rd_dn(s_lo + rd_dn(rd_dn(q4 * z2m_l) * self.phm_lo))
            s_hi = rd_up(s_hi + rd_up(rd_up(q4 * z2m_h) * self.phm_hi))
        if qb != 0.0:
            s_lo = rd_dn(s_lo + rd_dn(rd_dn(qb * z2b_l) * self.phb_lo))
            s_hi = rd_up(s_hi + rd_up(rd_up(qb * z2b_h) * self.phb_hi))
        c_lo_s = rd_dn(self.L6_lo * invD2_lo); c_hi_s = rd_up(self.L6_hi * invD2_hi)
        simp_lo = rd_dn(c_lo_s * s_lo); simp_hi = rd_up(c_hi_s * s_hi)

        zmax = np.maximum(np.abs(rd_dn(self.c_lo + a)), np.abs(rd_up(self.c_hi + b)))
        zmax2 = rd_up(zmax * zmax)
        qmax = max(qa, qb); aq1 = max(abs(q1_lo), abs(q1_hi))
        M0 = rd_up(rd_up(qmax * zmax2) * invD2_hi)
        M1 = rd_up(rd_up(rd_up(aq1 * zmax2) + rd_up(rd_up(2.0 * qmax) * zmax)) * invD2_hi)
        M2 = rd_up(rd_up(rd_up(2.0 * qmax) + rd_up(rd_up(4.0 * aq1) * zmax)) * invD2_hi)
        rem = rd_up(rd_up(M0 * self.w0) + rd_up(M1 * self.w1))
        rem = rd_up(rem + rd_up(M2 * self.w2))
        if aq1 != 0.0:
            M3 = rd_up(rd_up(6.0 * aq1) * invD2_hi)
            rem = rd_up(rem + rd_up(M3 * self.w3))
        return np.maximum(0.0, rd_dn(simp_lo - rem)), rd_up(simp_hi + rem)


def build_backward_panel_kernels(c_lo, c_hi, h, D_lo, D_hi, need_deriv=True, need_d2=False):
    """Build ALL backward kernels (2-panel hat KR + half-cell K0R, K1R) using specialized fast-paths!"""
    hh = 0.5 * h
    invh_lo = float(rd_dn(1.0 / h)); invh_hi = float(rd_up(1.0 / h))
    p1 = PanelCache(c_lo, c_hi, 0.0, hh, D_lo, D_hi)
    p2 = PanelCache(c_lo, c_hi, hh, h, D_lo, D_hi, pha=(p1.phb_lo, p1.phb_hi))

    KR1_lo, KR1_hi = p1.int_hat(h, 1.0, 0.75, 0.5)
    KR2_lo, KR2_hi = p2.int_hat(h, 0.5, 0.25, 0.0)
    KR_lo = np.maximum(0.0, _add_dn_z(KR1_lo, KR2_lo)); KR_hi = _add_up_z(KR1_hi, KR2_hi)
    K0_lo, K0_hi = p1.int_const1()
    K1_lo, K1_hi = p1.int_u()

    out = {'KR': (KR_lo, KR_hi), 'K0': (K0_lo, K0_hi), 'K1': (K1_lo, K1_hi)}
    if need_deriv:
        dp1_lo, dp1_hi, dn1_lo, dn1_hi = p1.integrate_pos_neg_deriv_fast(1.0, -invh_hi, -invh_lo, 1.0, 0.75, 0.5)
        dp2_lo, dp2_hi, dn2_lo, dn2_hi = p2.integrate_pos_neg_deriv_fast(1.0, -invh_hi, -invh_lo, 0.5, 0.25, 0.0)
        out['KR_dp'] = (_add_dn_z(dp1_lo, dp2_lo), _add_up_z(dp1_hi, dp2_hi))
        out['KR_dn'] = (_add_dn_z(dn1_lo, dn2_lo), _add_up_z(dn1_hi, dn2_hi))
        K0_dpl, K0_dph, K0_dnl, K0_dnh = p1.integrate_pos_neg_deriv_fast(1.0, 0.0)
        K1_dpl, K1_dph, K1_dnl, K1_dnh = p1.integrate_pos_neg_deriv_fast(0.0, 1.0)
        out['K0_dp'] = (K0_dpl, K0_dph); out['K0_dn'] = (K0_dnl, K0_dnh)
        out['K1_dp'] = (K1_dpl, K1_dph); out['K1_dn'] = (K1_dnl, K1_dnh)
    if need_d2:
        d2_1l, d2_1h = p1.integrate_d2_fast(1.0, -invh_hi, -invh_lo, 1.0, 0.75, 0.5)
        d2_2l, d2_2h = p2.integrate_d2_fast(1.0, -invh_hi, -invh_lo, 0.5, 0.25, 0.0)
        out['KR_d2'] = (_add_dn_z(d2_1l, d2_2l), _add_up_z(d2_1h, d2_2h))
        out['K0_d2'] = p1.integrate_d2_fast(1.0, 0.0)
        out['K1_d2'] = p1.integrate_d2_fast(0.0, 1.0)
    return out


def build_forward_panel_kernels(c_lo, c_hi, h, dt_lo, dt_hi, need_deriv=True):
    """Build ALL forward kernels (HR, HL, AND M0/M1/M2!) sharing just 5 phi_D evaluations + specialized fast-paths!"""
    hh = 0.5 * h
    c_ext_lo = np.append(c_lo, rd_dn(c_lo[-1] + h))
    c_ext_hi = np.append(c_hi, rd_up(c_hi[-1] + h))
    pR = PanelCache(c_ext_lo, c_ext_hi, 0.0, hh, dt_lo, dt_hi)
    pL = PanelCache(-c_ext_hi, -c_ext_lo, 0.0, hh, dt_lo, dt_hi, pha=(pR.pha_lo, pR.pha_hi))

    H0R_lo, H0R_hi = pR.int_const1(); H1R_lo, H1R_hi = pR.int_u(); H2R_lo, H2R_hi = pR.int_u2()
    H0L_lo, H0L_hi = pL.int_const1(); H1L_lo, H1L_hi = pL.int_u(); H2L_lo, H2L_hi = pL.int_u2()

    M0_lo = _add_dn_z(H0R_lo[:-1], H0L_lo[1:])
    M0_hi = _add_up_z(H0R_hi[:-1], H0L_hi[1:])

    t1l, t1h = iv_sub(H1R_lo[:-1], H1R_hi[:-1], rd_dn(hh * H0R_lo[:-1]), rd_up(hh * H0R_hi[:-1]))
    t2l, t2h = iv_sub(rd_dn(hh * H0L_lo[1:]), rd_up(hh * H0L_hi[1:]), H1L_lo[1:], H1L_hi[1:])
    M1_lo, M1_hi = iv_add(t1l, t1h, t2l, t2h)

    M2L_lo, M2L_hi = pR.int_u_minus_hh_sq(hh)
    M2R_lo, M2R_hi = pL.int_u_minus_hh_sq(hh)
    M2_lo = _add_dn_z(M2L_lo[:-1], M2R_lo[1:])
    M2_hi = _add_up_z(M2L_hi[:-1], M2R_hi[1:])

    out = {
        'H0R': (H0R_lo[:-1], H0R_hi[:-1]), 'H1R': (H1R_lo[:-1], H1R_hi[:-1]), 'H2R': (H2R_lo[:-1], H2R_hi[:-1]),
        'H0L': (H0L_lo[:-1], H0L_hi[:-1]), 'H1L': (H1L_lo[:-1], H1L_hi[:-1]), 'H2L': (H2L_lo[:-1], H2L_hi[:-1]),
        'M0': (M0_lo, M0_hi), 'M1': (M1_lo, M1_hi), 'M2': (M2_lo, M2_hi),
    }
    if need_deriv:
        H0R_dpl, H0R_dph, H0R_dnl, H0R_dnh = pR.integrate_pos_neg_deriv_fast(1.0, 0.0)
        H1R_dpl, H1R_dph, H1R_dnl, H1R_dnh = pR.integrate_pos_neg_deriv_fast(0.0, 1.0)
        H0L_dnl, H0L_dnh, H0L_dpl, H0L_dph = pL.integrate_pos_neg_deriv_fast(1.0, 0.0)
        H1L_dnl, H1L_dnh, H1L_dpl, H1L_dph = pL.integrate_pos_neg_deriv_fast(0.0, 1.0)

        out['H0R_dp'] = (H0R_dpl[:-1], H0R_dph[:-1]); out['H0R_dn'] = (H0R_dnl[:-1], H0R_dnh[:-1])
        out['H1R_dp'] = (H1R_dpl[:-1], H1R_dph[:-1]); out['H1R_dn'] = (H1R_dnl[:-1], H1R_dnh[:-1])
        out['H0L_dp'] = (H0L_dpl[:-1], H0L_dph[:-1]); out['H0L_dn'] = (H0L_dnl[:-1], H0L_dnh[:-1])
        out['H1L_dp'] = (H1L_dpl[:-1], H1L_dph[:-1]); out['H1L_dn'] = (H1L_dnl[:-1], H1L_dnh[:-1])

        out['M0_dp'] = (_add_dn_z(H0R_dpl[:-1], H0L_dpl[1:]), _add_up_z(H0R_dph[:-1], H0L_dph[1:]))
        out['M0_dn'] = (_add_dn_z(H0R_dnl[:-1], H0L_dnl[1:]), _add_up_z(H0R_dnh[:-1], H0L_dnh[1:]))

        a1l, a1h = iv_sub(H1R_dpl[:-1], H1R_dph[:-1], rd_dn(hh * H0R_dpl[:-1]), rd_up(hh * H0R_dph[:-1]))
        a2l, a2h = iv_sub(rd_dn(hh * H0L_dpl[1:]), rd_up(hh * H0L_dph[1:]), H1L_dpl[1:], H1L_dph[1:])
        out['M1_dp'] = iv_add(a1l, a1h, a2l, a2h)

        b1l, b1h = iv_sub(H1R_dnl[:-1], H1R_dnh[:-1], rd_dn(hh * H0R_dnl[:-1]), rd_up(hh * H0R_dnh[:-1]))
        b2l, b2h = iv_sub(rd_dn(hh * H0L_dnl[1:]), rd_up(hh * H0L_dnh[1:]), H1L_dnl[1:], H1L_dnh[1:])
        out['M1_dn'] = iv_add(b1l, b1h, b2l, b2h)
    return out

# ==============================================================================
# SECTION 3: EXACT CLOSED-FORM LAST STEP
# ==============================================================================

def iv_exact_last_step_interval(ax_lo, ax_hi, D_lo, D_hi, m_lo, m_hi):
    """Rigorous continuous-interval enclosure (psi, px, pxx) holding for ALL x in [ax_lo, ax_hi] (0 <= ax_lo <= ax_hi)!"""
    ax_lo = np.asarray(ax_lo, dtype=np.float64)
    ax_hi = np.asarray(ax_hi, dtype=np.float64)
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    msD_lo, msD_hi = iv_mul_pos(m_lo, m_hi, sD_lo, sD_hi)
    x_sD_lo, x_sD_hi = iv_div_pos(ax_lo, ax_hi, sD_lo, sD_hi)
    z1_lo, z1_hi = iv_add(x_sD_lo, x_sD_hi, msD_lo, msD_hi)
    z2_lo, z2_hi = iv_sub(msD_lo, msD_hi, x_sD_lo, x_sD_hi)

    P1_lo, P1_hi = iv_norm_cdf(z1_lo, z1_hi)

    t2_lo = np.empty_like(ax_lo); t2_hi = np.empty_like(ax_hi)
    mask = z2_lo > -4.0
    if np.any(mask):
        al = ax_lo[mask]; ah = ax_hi[mask]
        P2_lo, P2_hi = iv_norm_cdf(z2_lo[mask], z2_hi[mask])
        ea_lo, ea_hi = iv_mul_pos(rd_dn(2.0 * m_lo), rd_up(2.0 * m_hi), al, ah)
        e_lo, e_hi = iv_exp(-ea_hi, -ea_lo)
        t2_lo[mask], t2_hi[mask] = iv_mul_pos(e_lo, e_hi, P2_lo, P2_hi)
    if np.any(~mask):
        al = ax_lo[~mask]; ah = ax_hi[~mask]
        nz2_lo = np.maximum(0.0, -z2_hi[~mask])
        nz2_hi = np.maximum(0.0, -z2_lo[~mask])
        u_lo, u_hi = iv_mul_pos(nz2_lo, nz2_hi, INV_SQRT2_DN, INV_SQRT2_UP)
        ec_lo, ec_hi = iv_erfcx(u_lo, u_hi)
        p1_lo, p1_hi = iv_mul_pos(m_lo, m_hi, al, ah)
        x2_lo, x2_hi = iv_sq(al, ah)
        p2_lo, p2_hi = iv_div_pos(x2_lo, x2_hi, rd_dn(2.0 * D_lo), rd_up(2.0 * D_hi))
        m2_lo, m2_hi = iv_sq(m_lo, m_hi)
        p3_lo, p3_hi = iv_mul_pos(rd_dn(0.5 * m2_lo), rd_up(0.5 * m2_hi), D_lo, D_hi)
        s_lo, s_hi = iv_add(p1_lo, p1_hi, p2_lo, p2_hi)
        s_lo, s_hi = iv_add(s_lo, s_hi, p3_lo, p3_hi)
        e_lo, e_hi = iv_exp(-s_hi, -s_lo)
        pr_lo, pr_hi = iv_mul_pos(e_lo, e_hi, ec_lo, ec_hi)
        t2_lo[~mask] = rd_dn(0.5 * pr_lo); t2_hi[~mask] = rd_up(0.5 * pr_hi)

    tot_lo, tot_hi = iv_add(P1_lo, P1_hi, t2_lo, t2_hi)
    lt_lo, lt_hi = iv_log(tot_lo, tot_hi)
    m2_lo, m2_hi = iv_sq(m_lo, m_hi)
    h1_lo, h1_hi = iv_mul_pos(rd_dn(0.5 * m2_lo), rd_up(0.5 * m2_hi), D_lo, D_hi)
    h2_lo, h2_hi = iv_mul_pos(m_lo, m_hi, ax_lo, ax_hi)
    lu_lo, lu_hi = iv_add(h1_lo, h1_hi, h2_lo, h2_hi)
    lu_lo, lu_hi = iv_add(lu_lo, lu_hi, lt_lo, lt_hi)
    psi_lo, psi_hi = iv_div_pos(lu_lo, lu_hi, m_lo, m_hi)

    apx_lo = np.maximum(0.0, rd_dn(rd_dn(P1_lo - t2_hi) / rd_up(P1_lo + t2_hi)))
    apx_hi = np.minimum(1.0, rd_up(rd_up(P1_hi - t2_lo) / rd_dn(P1_hi + t2_lo)))

    p1t2_lo, p1t2_hi = iv_mul_pos(P1_lo, P1_hi, t2_lo, t2_hi)
    tot2_lo, tot2_hi = iv_sq(tot_lo, tot_hi)
    om_lo, om_hi = iv_div_pos(rd_dn(4.0 * p1t2_lo), rd_up(4.0 * p1t2_hi), tot2_lo, tot2_hi)
    t_a_lo, t_a_hi = iv_mul_pos(m_lo, m_hi, om_lo, om_hi)

    z1_2_lo, z1_2_hi = iv_sq(z1_lo, z1_hi)
    ez_lo, ez_hi = iv_exp(-rd_up(0.5 * z1_2_hi), -rd_dn(0.5 * z1_2_lo))
    pref_lo = rd_dn(rd_dn(2.0 * INV_SQRT2PI_DN) / sD_hi)
    pref_hi = rd_up(rd_up(2.0 * INV_SQRT2PI_UP) / sD_lo)
    sp_num_lo, sp_num_hi = iv_mul_pos(pref_lo, pref_hi, ez_lo, ez_hi)
    sp_lo, sp_hi = iv_div_pos(sp_num_lo, sp_num_hi, tot_lo, tot_hi)

    pxx_lo, pxx_hi = iv_add(t_a_lo, t_a_hi, sp_lo, sp_hi)
    return psi_lo, psi_hi, apx_lo, apx_hi, pxx_lo, pxx_hi

def iv_exact_last_step_full(xs, D_lo, D_hi, m_lo, m_hi):
    """Return rigorous intervals (psi_lo, psi_hi, px_lo, px_hi, pxx_lo, pxx_hi) on array xs (symmetric or nonnegative)."""
    xs = np.asarray(xs, dtype=np.float64)
    ax = np.abs(xs)
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    msD_lo, msD_hi = iv_mul_pos(m_lo, m_hi, sD_lo, sD_hi)
    x_sD_lo, x_sD_hi = iv_div_pos(ax, ax, sD_lo, sD_hi)
    z1_lo, z1_hi = iv_add(x_sD_lo, x_sD_hi, msD_lo, msD_hi)
    z2_lo, z2_hi = iv_sub(msD_lo, msD_hi, x_sD_lo, x_sD_hi)

    P1_lo, P1_hi = iv_norm_cdf(z1_lo, z1_hi)

    # Term2 = exp(-2*m*ax) * Phi(z2) (always >= 0)
    t2_lo = np.empty_like(ax); t2_hi = np.empty_like(ax)
    mask = z2_lo > -4.0
    if np.any(mask):
        am = ax[mask]
        P2_lo, P2_hi = iv_norm_cdf(z2_lo[mask], z2_hi[mask])
        ea_lo, ea_hi = iv_mul_pos(rd_dn(2.0 * m_lo), rd_up(2.0 * m_hi), am, am)
        e_lo, e_hi = iv_exp(-ea_hi, -ea_lo)
        t2_lo[mask], t2_hi[mask] = iv_mul_pos(e_lo, e_hi, P2_lo, P2_hi)
    if np.any(~mask):
        am = ax[~mask]
        nz2_lo = np.maximum(0.0, -z2_hi[~mask])
        nz2_hi = np.maximum(0.0, -z2_lo[~mask])
        u_lo, u_hi = iv_mul_pos(nz2_lo, nz2_hi, INV_SQRT2_DN, INV_SQRT2_UP)
        ec_lo, ec_hi = iv_erfcx(u_lo, u_hi)
        p1_lo, p1_hi = iv_mul_pos(m_lo, m_hi, am, am)
        x2_lo, x2_hi = iv_sq(am, am)
        p2_lo, p2_hi = iv_div_pos(x2_lo, x2_hi, rd_dn(2.0 * D_lo), rd_up(2.0 * D_hi))
        m2_lo, m2_hi = iv_sq(m_lo, m_hi)
        p3_lo, p3_hi = iv_mul_pos(rd_dn(0.5 * m2_lo), rd_up(0.5 * m2_hi), D_lo, D_hi)
        s_lo, s_hi = iv_add(p1_lo, p1_hi, p2_lo, p2_hi)
        s_lo, s_hi = iv_add(s_lo, s_hi, p3_lo, p3_hi)
        e_lo, e_hi = iv_exp(-s_hi, -s_lo)
        pr_lo, pr_hi = iv_mul_pos(e_lo, e_hi, ec_lo, ec_hi)
        t2_lo[~mask] = rd_dn(0.5 * pr_lo); t2_hi[~mask] = rd_up(0.5 * pr_hi)

    # tot = P1 + t2 = P1 * (1 + r)
    tot_lo, tot_hi = iv_add(P1_lo, P1_hi, t2_lo, t2_hi)
    lt_lo, lt_hi = iv_log(tot_lo, tot_hi)
    m2_lo, m2_hi = iv_sq(m_lo, m_hi)
    h1_lo, h1_hi = iv_mul_pos(rd_dn(0.5 * m2_lo), rd_up(0.5 * m2_hi), D_lo, D_hi)
    h2_lo, h2_hi = iv_mul_pos(m_lo, m_hi, ax, ax)
    lu_lo, lu_hi = iv_add(h1_lo, h1_hi, h2_lo, h2_hi)
    lu_lo, lu_hi = iv_add(lu_lo, lu_hi, lt_lo, lt_hi)
    psi_lo, psi_hi = iv_div_pos(lu_lo, lu_hi, m_lo, m_hi)

    # |Psi'(x)| = (P1 - t2) / (P1 + t2) = 1 - 2*t2 / (P1 + t2) (monotone decreasing in t2/P1!)
    # Notice: (P1 - t2)/(P1 + t2) is STRICTLY increasing in P1 and strictly decreasing in t2!
    # Wait: P1 >= 0.5, t2 <= P1, so exact endpoint monotonicity gives TIGHTER bounds than interval division:
    #   lo = (P1_lo - t2_hi) / (P1_lo + t2_hi)  (clamped >= 0)
    #   hi = (P1_hi - t2_lo) / (P1_hi + t2_lo)  (clamped <= 1)
    apx_lo = np.maximum(0.0, rd_dn(rd_dn(P1_lo - t2_hi) / rd_up(P1_lo + t2_hi)))
    apx_hi = np.minimum(1.0, rd_up(rd_up(P1_hi - t2_lo) / rd_dn(P1_hi + t2_lo)))
    # At exact x == 0: Psi'(0) == 0 identically!
    zero_m = (xs == 0.0)
    if np.any(zero_m):
        apx_lo = np.where(zero_m, 0.0, apx_lo)
        apx_hi = np.where(zero_m, 0.0, apx_hi)

    # Psi''(x) = m * (1 - apx^2) + 2 * (1/sqrt(2*pi*D)) * exp(-0.5 * z1^2) / tot
    # Note: 1 - apx^2 = 4 * P1 * t2 / (P1 + t2)^2!
    # Using BOTH direct 1 - apx^2 AND 4*P1*t2/tot^2 (for large x where apx -> 1 and 1 - apx^2 cancels!):
    # Wait: for large x, 1 - apx^2 = (1 - apx)*(1 + apx), and 1 - apx = 2*t2/(P1 + t2) HAS ZERO CANCELLATION!!
    # Check!! 1 - apx^2 = 4 * P1 * t2 / (P1 + t2)^2 ALWAYS has ZERO cancellation for ALL x >= 0!
    p1t2_lo, p1t2_hi = iv_mul_pos(P1_lo, P1_hi, t2_lo, t2_hi)
    tot2_lo, tot2_hi = iv_sq(tot_lo, tot_hi)
    om_lo, om_hi = iv_div_pos(rd_dn(4.0 * p1t2_lo), rd_up(4.0 * p1t2_hi), tot2_lo, tot2_hi)
    t_a_lo, t_a_hi = iv_mul_pos(m_lo, m_hi, om_lo, om_hi)

    # spike = (2 * INV_SQRT2PI / sD) * exp(-0.5 * z1^2) / tot
    z1_2_lo, z1_2_hi = iv_sq(z1_lo, z1_hi)
    ez_lo, ez_hi = iv_exp(-rd_up(0.5 * z1_2_hi), -rd_dn(0.5 * z1_2_lo))
    pref_lo = rd_dn(rd_dn(2.0 * INV_SQRT2PI_DN) / sD_hi)
    pref_hi = rd_up(rd_up(2.0 * INV_SQRT2PI_UP) / sD_lo)
    sp_num_lo, sp_num_hi = iv_mul_pos(pref_lo, pref_hi, ez_lo, ez_hi)
    sp_lo, sp_hi = iv_div_pos(sp_num_lo, sp_num_hi, tot_lo, tot_hi)

    pxx_lo, pxx_hi = iv_add(t_a_lo, t_a_hi, sp_lo, sp_hi)

    # Restore odd sign for px on xs < 0
    neg = xs < 0.0
    px_lo = np.where(neg, -apx_hi, apx_lo)
    px_hi = np.where(neg, -apx_lo, apx_hi)
    return psi_lo, psi_hi, px_lo, px_hi, pxx_lo, pxx_hi

# ==============================================================================
# SECTION 4: TWO-SIDED BACKWARD, PSI'' & FORWARD PARISI PDE ENGINES
# ==============================================================================

def _zone_conv_nonneg_core(arr, arr_offset, a_start, b_end, K, d_min, d_max, t_lo, t_hi, is_up):
    """Zero-waste exact 1D cross-correlation on t in [t_lo, t_hi): chooses mode='full' when len(a_sub) <= t_hi - t_lo
    (up to 20x fewer FLOPs on narrow zones!) and mode='valid' otherwise (e.g., only_zero=True)."""
    l_lo = t_lo + d_min; l_hi = t_hi + d_max
    s_a = max(a_start, l_lo); s_b = min(b_end, l_hi)
    if s_a >= s_b:
        return np.zeros(t_hi - t_lo)
    a_sub = arr[s_a - arr_offset : s_b - arr_offset]
    conv_fn = iv_convolve_nonneg_up if is_up else iv_convolve_nonneg_dn
    if (s_b - s_a) <= (t_hi - t_lo):
        full = conv_fn(a_sub, K[::-1], mode='full')
        p0 = t_lo + d_max - s_a; p1 = t_hi + d_max - s_a
        return full[p0:p1]
    pad = np.zeros(l_hi - l_lo)
    pad[s_a - l_lo : s_b - l_lo] = a_sub
    return conv_fn(pad, K[::-1], mode='valid')

def iv_zone_conv_nonneg_up(arr_hi, a_i, K_hi, d_min, i_out_start, i_out_end):
    """Single-sided rigorous UPPER bound on sum_{l} arr[l-a_i] * K[l-t] (nonnegative inputs)."""
    d_max = d_min + len(K_hi) - 1
    b_i = a_i + len(arr_hi)
    t_lo = max(i_out_start, a_i - d_max)
    t_hi = min(i_out_end, b_i - d_min)
    out = np.zeros(i_out_end - i_out_start)
    if t_lo < t_hi:
        out[t_lo - i_out_start : t_hi - i_out_start] = _zone_conv_nonneg_core(
            arr_hi, a_i, a_i, b_i, K_hi, d_min, d_max, t_lo, t_hi, True
        )
    return out

def iv_zone_conv_nonneg_dn(arr_lo, a_i, K_lo, d_min, i_out_start, i_out_end):
    """Single-sided rigorous LOWER bound on sum_{l} arr[l-a_i] * K[l-t] (nonnegative inputs)."""
    d_max = d_min + len(K_lo) - 1
    b_i = a_i + len(arr_lo)
    t_lo = max(i_out_start, a_i - d_max)
    t_hi = min(i_out_end, b_i - d_min)
    out = np.zeros(i_out_end - i_out_start)
    if t_lo < t_hi:
        out[t_lo - i_out_start : t_hi - i_out_start] = _zone_conv_nonneg_core(
            arr_lo, a_i, a_i, b_i, K_lo, d_min, d_max, t_lo, t_hi, False
        )
    return out

def iv_zone_merged_nonneg_up(V_hi, a_i, KR_hi, KL_hi, d_min, i_out_start, i_out_end):
    """Exact merged single-sided UPPER convolution for V[:-1]*KR + V[1:]*KL."""
    nK = len(KR_hi); d_max = d_min + nK - 1
    b_i = a_i + len(V_hi) - 1
    out = np.zeros(i_out_end - i_out_start)
    if b_i - a_i >= 2:
        int_a = a_i + 1; int_b = b_i
        t_lo = max(i_out_start, int_a - d_max); t_hi = min(i_out_end, int_b - d_min)
        if t_lo < t_hi:
            K_tot = _add_up_z(KR_hi, KL_hi)
            out[t_lo - i_out_start : t_hi - i_out_start] = _zone_conv_nonneg_core(
                V_hi, a_i, int_a, int_b, K_tot, d_min, d_max, t_lo, t_hi, True
            )
    ta_lo = max(i_out_start, a_i - d_max); ta_hi = min(i_out_end, a_i - d_min + 1)
    if ta_lo < ta_hi:
        idx_k = (a_i - np.arange(ta_lo, ta_hi)) - d_min
        out[ta_lo - i_out_start : ta_hi - i_out_start] = rd_up(
            out[ta_lo - i_out_start : ta_hi - i_out_start] + rd_up(V_hi[0] * KR_hi[idx_k])
        )
    tb_lo = max(i_out_start, b_i - d_max); tb_hi = min(i_out_end, b_i - d_min + 1)
    if tb_lo < tb_hi:
        idx_k = (b_i - np.arange(tb_lo, tb_hi)) - d_min
        out[tb_lo - i_out_start : tb_hi - i_out_start] = rd_up(
            out[tb_lo - i_out_start : tb_hi - i_out_start] + rd_up(V_hi[-1] * KL_hi[idx_k])
        )
    return out

def iv_zone_merged_nonneg_dn(V_lo, a_i, KR_lo, KL_lo, d_min, i_out_start, i_out_end):
    """Exact merged single-sided LOWER convolution for V[:-1]*KR + V[1:]*KL."""
    nK = len(KR_lo); d_max = d_min + nK - 1
    b_i = a_i + len(V_lo) - 1
    out = np.zeros(i_out_end - i_out_start)
    if b_i - a_i >= 2:
        int_a = a_i + 1; int_b = b_i
        t_lo = max(i_out_start, int_a - d_max); t_hi = min(i_out_end, int_b - d_min)
        if t_lo < t_hi:
            K_tot = _add_dn_z(KR_lo, KL_lo)
            out[t_lo - i_out_start : t_hi - i_out_start] = _zone_conv_nonneg_core(
                V_lo, a_i, int_a, int_b, K_tot, d_min, d_max, t_lo, t_hi, False
            )
    ta_lo = max(i_out_start, a_i - d_max); ta_hi = min(i_out_end, a_i - d_min + 1)
    if ta_lo < ta_hi:
        idx_k = (a_i - np.arange(ta_lo, ta_hi)) - d_min
        out[ta_lo - i_out_start : ta_hi - i_out_start] = rd_dn(
            out[ta_lo - i_out_start : ta_hi - i_out_start] + rd_dn(V_lo[0] * KR_lo[idx_k])
        )
    tb_lo = max(i_out_start, b_i - d_max); tb_hi = min(i_out_end, b_i - d_min + 1)
    if tb_lo < tb_hi:
        idx_k = (b_i - np.arange(tb_lo, tb_hi)) - d_min
        out[tb_lo - i_out_start : tb_hi - i_out_start] = rd_dn(
            out[tb_lo - i_out_start : tb_hi - i_out_start] + rd_dn(V_lo[-1] * KL_lo[idx_k])
        )
    return np.maximum(0.0, out)

def iv_zone_conv_signed_dom(a_arr, a_i, K_lo, K_hi, d_min, i_out_start, i_out_end,
                            W_dom_arr, K_dom_hi, C_dom_hi, side='dn'):
    """Dominating-Kernel Signed Convolution (Higham Theorem 3.1)!
    Computes 100% rigorous LOWER (side='dn') or UPPER (side='up') bound on
      S[t] = sum_{l} a_arr[l - a_i] * K[l - t]
    using zero-waste mode='full' whenever len(a_sub) <= t_hi - t_lo!"""
    nK = len(K_lo); d_max = d_min + nK - 1
    b_i = a_i + len(a_arr)
    t_lo = max(i_out_start, a_i - d_max); t_hi = min(i_out_end, b_i - d_min)
    out = np.zeros(i_out_end - i_out_start)
    if t_lo >= t_hi:
        return out
    l_lo = t_lo + d_min; l_hi = t_hi + d_max
    s_a = max(a_i, l_lo); s_b = min(b_i, l_hi)
    if s_a >= s_b:
        return out
    a_sub = a_arr[s_a - a_i : s_b - a_i]
    K_mid = 0.5 * (K_lo + K_hi)
    flushed_k = np.abs(K_mid) < 1e-150
    K_run = np.where(flushed_k, 0.0, K_mid)
    flushed_a = np.abs(a_sub) < 1e-150
    a_run = np.where(flushed_a, 0.0, a_sub)
    if (s_b - s_a) <= (t_hi - t_lo):
        raw_full = np.convolve(a_run, K_run[::-1], mode='full')
        p0 = t_lo + d_max - s_a; p1 = t_hi + d_max - s_a
        raw = raw_full[p0:p1]
    else:
        pad_run = np.zeros(l_hi - l_lo)
        pad_run[s_a - l_lo : s_b - l_lo] = a_run
        raw = np.convolve(pad_run, K_run[::-1], mode='valid')
    n_op = min(s_b - s_a, nK)
    gamma_n = 4.0 * n_op * U_EPS
    assert gamma_n < 1e-8
    dK = np.where(flushed_k, np.maximum(np.abs(K_lo), np.abs(K_hi)), np.maximum(rd_up(K_hi - K_mid), rd_up(K_mid - K_lo)))
    num = _add_up_z(dK, np.where(K_run == 0.0, 0.0, rd_up(gamma_n * np.abs(K_run))))
    nz_k = num > 0.0
    if np.any(nz_k):
        assert np.all(K_dom_hi[nz_k] > 0.0), "Dominating kernel K_dom_hi must be positive where kernel is nonzero!"
        rho = float(np.max(rd_up(num[nz_k] / K_dom_hi[nz_k])))
    else:
        rho = 0.0
    abs_a = np.abs(a_arr)
    nz_a = abs_a > 0.0
    if np.any(nz_a):
        assert np.all(W_dom_arr[nz_a] > 0.0), "Dominating weight W_dom must be positive where a_arr is nonzero!"
        alpha = float(np.max(rd_up(abs_a[nz_a] / W_dom_arr[nz_a])))
    else:
        alpha = 0.0
    err_scale = rd_up(alpha * rho)
    flush_a_err = rd_up(1e-150 * rd_up(float(np.sum(np.maximum(np.abs(K_lo), np.abs(K_hi)))))) if np.any(flushed_a) else 0.0
    eta = rd_up(flush_a_err + rd_up(4.0 * n_op * ETA_MIN))
    err = _add_up_z(rd_up(err_scale * C_dom_hi[t_lo - i_out_start : t_hi - i_out_start]), eta)
    if side == 'dn':
        out[t_lo - i_out_start : t_hi - i_out_start] = rd_dn(raw - err)
    else:
        out[t_lo - i_out_start : t_hi - i_out_start] = rd_up(raw + err)
    return out

def _iv_tail_U_Up(xs_out, X_max, D_lo, D_hi, m_lo, m_hi, sgn_x, a_lo, a_hi, s_lo, s_hi):
    """Rigorous log-space enclosure of outer tail integral on y >= X_max (sgn_x=+1) or y <= -X_max (sgn_x=-1):
      I(x) = int_{y>=X} exp(m*(a + s*y)) * phi_D(y - x) dy
           = exp(0.5*(m*s)^2*D + m*a + m*s*x) * [0.5 * erfc(u / sqrt2)]
      where u = (X - sgn_x*x - sgn_x*m*s*D) / sqrt(D).
      Derivative: I'(x) = exp(base) * [m*s*I0 + sgn_x * phi_D(X - sgn_x*x - sgn_x*m*s*D)]
                        = exp(base) * [m*s*I0 + sgn_x * (1/sqrt(2*pi*D)) * exp(-0.5*u^2)]!
    Returns (base_lo, base_hi, log_I0_lo, log_I0_hi, d_ratio_lo, d_ratio_hi) where I'/I = d_ratio!"""
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    ms_lo, ms_hi = iv_mul(m_lo, m_hi, s_lo, s_hi)
    msD_lo, msD_hi = iv_mul(ms_lo, ms_hi, D_lo, D_hi)
    if sgn_x > 0:
        num_lo, num_hi = iv_sub(rd_dn(X_max - xs_out), rd_up(X_max - xs_out), msD_lo, msD_hi)
    else:
        num_lo, num_hi = iv_add(rd_dn(X_max + xs_out), rd_up(X_max + xs_out), msD_lo, msD_hi)
    u_lo, u_hi = iv_div(num_lo, num_hi, sD_lo, sD_hi)

    # base = 0.5*(ms)^2*D + m*a + ms*x
    ms2_lo, ms2_hi = iv_sq(ms_lo, ms_hi)
    b1_lo, b1_hi = iv_mul_pos(rd_dn(0.5 * ms2_lo), rd_up(0.5 * ms2_hi), D_lo, D_hi)
    b2_lo, b2_hi = iv_mul(m_lo, m_hi, a_lo, a_hi)
    b3_lo, b3_hi = iv_mul(ms_lo, ms_hi, xs_out, xs_out)
    base_lo, base_hi = iv_add(b1_lo, b1_hi, b2_lo, b2_hi)
    base_lo, base_hi = iv_add(base_lo, base_hi, b3_lo, b3_hi)

    # log_I0 = log(0.5 * erfc(u / sqrt2)) (decreasing in u!)
    # ratio = phi_D(u*sD) / I0 = (1/(sD*sqrt(2*pi))) * exp(-0.5*u^2) / (0.5*erfc(u/sqrt2))
    #       = (2 / (sD*sqrt(2*pi))) / erfcx(u/sqrt2)   for u >= 0!  (ZERO exp(-u^2) cancellation!)
    # Check: I0 = 0.5*exp(-0.5*u^2)*erfcx(u/sqrt2) => phi / I0 = (2*INV_SQRT2PI / sD) / erfcx(u/sqrt2)!!
    log_I0_lo = np.empty_like(u_lo); log_I0_hi = np.empty_like(u_hi)
    rat_lo = np.empty_like(u_lo); rat_hi = np.empty_like(u_hi)

    pos = u_lo >= 0.0
    if np.any(pos):
        ul = u_lo[pos]; uh = u_hi[pos]
        us_lo = rd_dn(ul * INV_SQRT2_DN); us_hi = rd_up(uh * INV_SQRT2_UP)
        ec_lo, ec_hi = iv_erfcx(us_lo, us_hi)
        lec_lo, lec_hi = iv_log(rd_dn(0.5 * ec_lo), rd_up(0.5 * ec_hi))
        u2_lo, u2_hi = iv_sq(ul, uh)
        log_I0_lo[pos] = rd_dn(lec_lo - rd_up(0.5 * u2_hi))
        log_I0_hi[pos] = rd_up(lec_hi - rd_dn(0.5 * u2_lo))
        # ratio = (2*INV_SQRT2PI / sD) / erfcx(u/sqrt2)
        c_lo = rd_dn(rd_dn(2.0 * INV_SQRT2PI_DN) / sD_hi)
        c_hi = rd_up(rd_up(2.0 * INV_SQRT2PI_UP) / sD_lo)
        rat_lo[pos], rat_hi[pos] = iv_div_pos(c_lo, c_hi, ec_lo, ec_hi)
    if np.any(~pos):
        ul = u_lo[~pos]; uh = u_hi[~pos]
        # Phi(-u) = 0.5*erfc(u/sqrt2)
        I0_lo, I0_hi = iv_norm_cdf(-uh, -ul)
        log_I0_lo[~pos], log_I0_hi[~pos] = iv_log(I0_lo, I0_hi)
        u2_lo, u2_hi = iv_sq(ul, uh)
        eu_lo, eu_hi = iv_exp(-rd_up(0.5 * u2_hi), -rd_dn(0.5 * u2_lo))
        ph_lo = rd_dn(rd_dn(INV_SQRT2PI_DN / sD_hi) * eu_lo)
        ph_hi = rd_up(rd_up(INV_SQRT2PI_UP / sD_lo) * eu_hi)
        rat_lo[~pos], rat_hi[~pos] = iv_div_pos(ph_lo, ph_hi, I0_lo, I0_hi)

    if sgn_x > 0:
        d_rat_lo, d_rat_hi = iv_add(ms_lo, ms_hi, rat_lo, rat_hi)
    else:
        d_rat_lo, d_rat_hi = iv_sub(ms_lo, ms_hi, rat_lo, rat_hi)
    return base_lo, base_hi, log_I0_lo, log_I0_hi, d_rat_lo, d_rat_hi

def iv_zone_merged_k1_dn(D_lo_v, D_hi_v, a_i, K1R_lo, K1R_hi, K1L_lo, K1L_hi, d_min, i_out_start, i_out_end,
                         V_hi, K_dom_hi, C_dom_hi, h, C_delta_dom_hi):
    """Exact merged LOWER bound for sum_{l=a_i}^{b_i-1} D_lo[l]*K1R[l-t] - sum_{l=a_i+1}^{b_i} D_hi[l]*K1L[l-t]!
    Splits interior nodes l in [a_i+1, b_i-1] into D_mid*(K1R - K1L) - delta_D*(K1R + K1L):
      - ONE single signed convolution for D_mid*(K1R - K1L),
      - ZERO extra convolutions for delta_D*(K1R + K1L) <= alpha_d * h * C_delta_dom_hi (since K1R<=h*KR, K1L<=h*KL!),
      - exact 2 scalar boundary terms at l=a_i and l=b_i!"""
    nK = len(K1R_lo); d_max = d_min + nK - 1
    b_i = a_i + len(D_lo_v) - 1
    out = np.zeros(i_out_end - i_out_start)
    if b_i - a_i >= 2:
        Dl_int = D_lo_v[1:-1]; Dh_int = D_hi_v[1:-1]
        D_mid = 0.5 * (Dl_int + Dh_int)
        delta_D = np.maximum(rd_up(Dh_int - D_mid), rd_up(D_mid - Dl_int))
        Kd_lo = rd_dn(K1R_lo - K1L_hi); Kd_hi = rd_up(K1R_hi - K1L_lo)
        out = iv_zone_conv_signed_dom(D_mid, a_i + 1, Kd_lo, Kd_hi, d_min, i_out_start, i_out_end,
                                      V_hi[1:-1], K_dom_hi, C_dom_hi, side='dn')
        nz = delta_D > 0.0
        if np.any(nz):
            alpha_d = float(np.max(rd_up(delta_D[nz] / V_hi[1:-1][nz])))
            out = rd_dn(out - rd_up(rd_up(alpha_d * h) * C_delta_dom_hi))
    # Left boundary l = a_i: +D_lo_v[0] * K1R[a_i - t]
    ta_lo = max(i_out_start, a_i - d_max); ta_hi = min(i_out_end, a_i - d_min + 1)
    if ta_lo < ta_hi:
        idx_k = (a_i - np.arange(ta_lo, ta_hi)) - d_min
        d0 = float(D_lo_v[0])
        term = rd_dn(d0 * (K1R_lo[idx_k] if d0 >= 0.0 else K1R_hi[idx_k]))
        out[ta_lo - i_out_start : ta_hi - i_out_start] = rd_dn(out[ta_lo - i_out_start : ta_hi - i_out_start] + term)
    # Right boundary l = b_i: -D_hi_v[-1] * K1L[b_i - t]
    tb_lo = max(i_out_start, b_i - d_max); tb_hi = min(i_out_end, b_i - d_min + 1)
    if tb_lo < tb_hi:
        idx_k = (b_i - np.arange(tb_lo, tb_hi)) - d_min
        d1 = float(D_hi_v[-1])
        term = rd_up(d1 * (K1L_hi[idx_k] if d1 >= 0.0 else K1L_lo[idx_k]))
        out[tb_lo - i_out_start : tb_hi - i_out_start] = rd_dn(out[tb_lo - i_out_start : tb_hi - i_out_start] - term)
    return out

def iv_step_backward_full(xs, h, psi_lo, psi_hi, px_lo, px_hi, D_lo, D_hi, m_lo, m_hi,
                          z_bounds, z_slopes=None, only_zero=False):
    """100% rigorous, zero-scipy two-sided backward step returning (psi_lo, psi_hi, px_lo, px_hi)!
    If z_slopes is None, dynamically selects midpoint slope sz = 0.5*(px_lo[mid]+px_hi[mid]) per zone!"""
    N = len(xs); i0 = N // 2
    i_out_start, i_out_end = (i0, i0 + 1) if only_zero else (i0, N)
    xs_out = xs[i_out_start:i_out_end]; M = len(xs_out)
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi); X_max = xs[-1]

    z_b_lo = []; z_b_hi = []; z_Ulo = []; z_Uhi = []; z_Uplo = []; z_Uphi = []
    z_ltrunc_U = []; z_ltrunc_J = []; z_msz = []
    n_zones = len(z_bounds) - 1
    if z_slopes is None:
        sz_list = [float(0.5 * (px_lo[(z_bounds[z] + z_bounds[z + 1]) // 2] + px_hi[(z_bounds[z] + z_bounds[z + 1]) // 2])) for z in range(n_zones)]
        # Enforce exact antisymmetry on symmetric zones so mirror kernel cache hits 100% of the time!
        for z in range(n_zones // 2):
            zm = n_zones - 1 - z
            if z_bounds[z] + z_bounds[z + 1] == (N - 1) * 2 - (z_bounds[zm] + z_bounds[zm + 1]):
                sz_list[zm] = -sz_list[z]
        if n_zones % 2 == 1 and z_bounds[n_zones // 2] + z_bounds[n_zones // 2 + 1] == N - 1:
            sz_list[n_zones // 2] = 0.0
    else:
        sz_list = [float(s) for s in z_slopes]

    kcache = {}
    def _rev_bk(bk):
        return {k: (v[0][::-1], v[1][::-1]) for k, v in bk.items()}

    for z in range(n_zones):
        a_i = z_bounds[z]; b_i = z_bounds[z + 1]
        sz = sz_list[z]
        y_z = xs[a_i:b_i + 1]
        msz_lo, msz_hi = (0.0, 0.0) if sz == 0.0 else iv_mul(m_lo, m_hi, sz, sz)
        mu_lo, mu_hi = (0.0, 0.0) if sz == 0.0 else iv_mul(msz_lo, msz_hi, D_lo, D_hi)

        # arg = m * (psi - sz * y)
        sy_lo, sy_hi = iv_mul(sz, sz, y_z, y_z)
        df_lo, df_hi = iv_sub(psi_lo[a_i:b_i + 1], psi_hi[a_i:b_i + 1], sy_lo, sy_hi)
        arg_lo, arg_hi = iv_mul(m_lo, m_hi, df_lo, df_hi)
        C_z = float(np.max(arg_hi))
        V_lo = iv_exp_dn(rd_dn(arg_lo - C_z))
        V_hi = iv_exp_up(rd_up(arg_hi - C_z))

        rad = 8.0 * sD_hi + h
        d_min = int(np.floor((mu_lo - rad) / h))
        d_max = int(np.ceil((mu_hi + rad) / h))
        overlaps = max(i_out_start, a_i - d_max) < min(i_out_end, b_i - d_min + 1)

        # Exact LOG-SPACE band truncation remainder (V <= 1 everywhere on [y_a, y_b], ZERO underflow!)
        y_a = xs[a_i]; y_b = xs[b_i]
        d_tr_lo = np.maximum(
            rd_dn(8.0 * sD_lo),
            np.maximum(rd_dn(y_a - rd_up(xs_out + mu_hi)), rd_dn(rd_dn(xs_out + mu_lo) - y_b))
        )
        u_tr_lo = rd_dn(d_tr_lo / sD_hi)
        ltrunc_U = iv_log_erfc_upper_mills(rd_dn(u_tr_lo * INV_SQRT2_DN))
        ltrunc_J = iv_log_phi_D_hi(d_tr_lo, D_lo, D_hi)

        if overlaps:
            key = (sz, d_min, d_max)
            mkey = (-sz, -d_max, -d_min)
            if key in kcache:
                bkR, bkL = kcache[key]
            elif mkey in kcache:
                pR, pL = kcache[mkey]
                bkR, bkL = _rev_bk(pL), _rev_bk(pR)
                kcache[key] = (bkR, bkL)
            else:
                ds = np.arange(d_min, d_max + 1, dtype=np.float64)
                dh = ds * h  # EXACT for dyadic h!
                if sz == 0.0 and d_min == -d_max:
                    bkR = build_backward_panel_kernels(dh, dh, h, D_lo, D_hi, need_deriv=(not only_zero))
                    bkL = _rev_bk(bkR)
                else:
                    c_lo = rd_dn(dh - mu_hi); c_hi = rd_up(dh - mu_lo)
                    bkR = build_backward_panel_kernels(c_lo, c_hi, h, D_lo, D_hi, need_deriv=(not only_zero))
                    bkL = build_backward_panel_kernels(-c_hi, -c_lo, h, D_lo, D_hi, need_deriv=(not only_zero))
                kcache[key] = (bkR, bkL)
            KR_hi = bkR['KR'][1]; KL_hi = bkL['KR'][1]
            K0R_lo = bkR['K0'][0]; K0L_lo = bkL['K0'][0]
            K1R_lo, K1R_hi = bkR['K1']; K1L_lo, K1L_hi = bkL['K1']

            # 1. Upper hat-chord U_hi (1 merged convolution!)
            cU_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_hi, KL_hi, d_min, i_out_start, i_out_end)

            # 2. Lower midpoint tangent: D = m*(px - sz)*V
            sl_lo, sl_hi = iv_mul(m_lo, m_hi, rd_dn(px_lo[a_i:b_i+1] - sz), rd_up(px_hi[a_i:b_i+1] - sz))
            D_lo_v, D_hi_v = iv_mul(sl_lo, sl_hi, V_lo, V_hi)

            cU_lo_0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_lo, K0L_lo, d_min, i_out_start, i_out_end)
            K_tot_dom = _add_up_z(KR_hi, KL_hi)
            t12_dn = iv_zone_merged_k1_dn(D_lo_v, D_hi_v, a_i, K1R_lo, K1R_hi, K1L_lo, K1L_hi, d_min, i_out_start, i_out_end,
                                          V_hi, K_tot_dom, cU_hi, h, cU_hi)
            cU_lo = np.maximum(0.0, rd_dn(cU_lo_0 + t12_dn))

            if not only_zero:
                KR_dp_hi = bkR['KR_dp'][1]; KR_dn_hi = bkR['KR_dn'][1]
                KL_dp_hi = bkL['KR_dn'][1]; KL_dn_hi = bkL['KR_dp'][1]
                K0R_dp_lo = bkR['K0_dp'][0]; K0R_dn_lo = bkR['K0_dn'][0]
                K0L_dp_lo = bkL['K0_dn'][0]; K0L_dn_lo = bkL['K0_dp'][0]
                K1R_dp_lo, K1R_dp_hi = bkR['K1_dp']; K1R_dn_lo, K1R_dn_hi = bkR['K1_dn']
                K1L_dp_lo, K1L_dp_hi = bkL['K1_dn']; K1L_dn_lo, K1L_dn_hi = bkL['K1_dp']

                J_pos_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_dp_hi, KL_dp_hi, d_min, i_out_start, i_out_end)
                J_neg_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_dn_hi, KL_dn_hi, d_min, i_out_start, i_out_end)

                Jp0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_dp_lo, K0L_dp_lo, d_min, i_out_start, i_out_end)
                Jp12 = iv_zone_merged_k1_dn(D_lo_v, D_hi_v, a_i, K1R_dp_lo, K1R_dp_hi, K1L_dp_lo, K1L_dp_hi, d_min, i_out_start, i_out_end,
                                            V_hi, K_tot_dom, cU_hi, h, J_pos_hi)
                J_pos_lo = np.maximum(0.0, rd_dn(Jp0 + Jp12))

                Jn0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_dn_lo, K0L_dn_lo, d_min, i_out_start, i_out_end)
                Jn12 = iv_zone_merged_k1_dn(D_lo_v, D_hi_v, a_i, K1R_dn_lo, K1R_dn_hi, K1L_dn_lo, K1L_dn_hi, d_min, i_out_start, i_out_end,
                                            V_hi, K_tot_dom, cU_hi, h, J_neg_hi)
                J_neg_lo = np.maximum(0.0, rd_dn(Jn0 + Jn12))

                J_hi = rd_up(J_pos_hi - J_neg_lo)
                J_lo = rd_dn(J_pos_lo - J_neg_hi)
                mU_lo, mU_hi = iv_mul(msz_lo, msz_hi, cU_lo, cU_hi)
                Up_lo, Up_hi = iv_add(mU_lo, mU_hi, J_lo, J_hi)
            else:
                Up_lo = np.zeros(M); Up_hi = np.zeros(M)
        else:
            cU_hi = np.zeros(M); cU_lo = np.zeros(M)
            Up_lo = np.zeros(M); Up_hi = np.zeros(M)

        mx_lo, mx_hi = iv_mul(msz_lo, msz_hi, xs_out, xs_out)
        msz2_lo, msz2_hi = iv_sq(msz_lo, msz_hi)
        q_lo, q_hi = iv_mul_pos(rd_dn(0.5 * msz2_lo), rd_up(0.5 * msz2_hi), D_lo, D_hi)
        b_lo, b_hi = iv_add(rd_dn(C_z + mx_lo), rd_up(C_z + mx_hi), q_lo, q_hi)
        z_b_lo.append(b_lo); z_b_hi.append(b_hi)
        z_Ulo.append(cU_lo); z_Uhi.append(cU_hi)
        z_Uplo.append(Up_lo); z_Uphi.append(Up_hi)
        z_ltrunc_U.append(rd_up(b_hi + ltrunc_U))
        z_ltrunc_J.append(rd_up(b_hi + ltrunc_J))
        z_msz.append((msz_lo, msz_hi))

    # Outer tails |y| >= X_max
    c_end_hi = rd_up(psi_hi[-1] - X_max)
    c_end_lo = rd_dn(psi_lo[-1] - rd_up(px_lo[-1] * X_max))
    s_end_lo = float(px_lo[-1])
    _, bph, _, lp0h, _, drph = _iv_tail_U_Up(xs_out, X_max, D_lo, D_hi, m_lo, m_hi, +1.0, c_end_hi, c_end_hi, +1.0, +1.0)
    bpl, _, lp0l, _, drpl, _ = _iv_tail_U_Up(xs_out, X_max, D_lo, D_hi, m_lo, m_hi, +1.0, c_end_lo, c_end_lo, s_end_lo, s_end_lo)
    _, bnh, _, ln0h, drnh, _ = _iv_tail_U_Up(xs_out, X_max, D_lo, D_hi, m_lo, m_hi, -1.0, c_end_hi, c_end_hi, -1.0, -1.0)
    bnl, _, ln0l, _, _, drnl = _iv_tail_U_Up(xs_out, X_max, D_lo, D_hi, m_lo, m_hi, -1.0, c_end_lo, c_end_lo, -s_end_lo, -s_end_lo)

    log_Uph = rd_up(bph + lp0h); log_Upl = rd_dn(bpl + lp0l)
    log_Unh = rd_up(bnh + ln0h); log_Unl = rd_dn(bnl + ln0l)

    all_logs = [np.where(uhi > 0.0, bh + iv_log_up(np.maximum(uhi, 1e-320)), -np.inf) for bh, uhi in zip(z_b_hi, z_Uhi)]
    all_logs.extend(z_ltrunc_U)
    all_logs.append(log_Uph); all_logs.append(log_Unh)
    M_ref = np.max(np.vstack(all_logs), axis=0)

    U_hi = np.zeros(M); U_lo = np.zeros(M)
    Up_hi_tot = np.zeros(M); Up_lo_tot = np.zeros(M)
    for bl, bh, ulo, uhi, uplo, uphi, ltU, ltJ, (msz_lo, msz_hi) in zip(
        z_b_lo, z_b_hi, z_Ulo, z_Uhi, z_Uplo, z_Uphi, z_ltrunc_U, z_ltrunc_J, z_msz
    ):
        pos = uhi > 0.0
        if np.any(pos):
            luhi_lo, luhi_hi = iv_log(uhi[pos], uhi[pos])
            ls_hi = rd_up(rd_up(bh[pos] + luhi_hi) - M_ref[pos])
            ls_lo = rd_dn(rd_dn(bl[pos] + luhi_lo) - M_ref[pos])
            w_hi = iv_exp_up(ls_hi); w_lo = iv_exp_dn(ls_lo)
            U_hi[pos] = rd_up(U_hi[pos] + w_hi)
            U_lo[pos] = rd_dn(U_lo[pos] + rd_dn(w_lo * rd_dn(ulo[pos] / uhi[pos])))
            if not only_zero:
                rp_hi = rd_up(uphi[pos] / uhi[pos])
                Up_hi_tot[pos] = rd_up(Up_hi_tot[pos] + np.where(rp_hi >= 0.0, rd_up(w_hi * rp_hi), rd_up(w_lo * rp_hi)))
                rp_lo = rd_dn(uplo[pos] / uhi[pos])
                Up_lo_tot[pos] = rd_dn(Up_lo_tot[pos] + np.where(rp_lo >= 0.0, rd_dn(w_lo * rp_lo), rd_dn(w_hi * rp_lo)))
        # Add log-space band truncation contribution AFTER subtracting M_ref!
        wtU = iv_exp_up(rd_up(ltU - M_ref))
        U_hi = rd_up(U_hi + wtU)
        if not only_zero:
            wtJ = iv_exp_up(rd_up(ltJ - M_ref))
            # Band truncation contributes [0, wtU] to U => [min(0, msz_lo)*wtU, max(0, msz_hi)*wtU] + [-wtJ, +wtJ] to Up!
            Up_hi_tot = rd_up(Up_hi_tot + rd_up(rd_up(max(0.0, float(msz_hi)) * wtU) + wtJ))
            Up_lo_tot = rd_dn(Up_lo_tot + rd_dn(rd_dn(min(0.0, float(msz_lo)) * wtU) - wtJ))

    # Add outer tails (pos tail has d/dx >= 0 monotone increasing in g; neg tail has d/dx <= 0 monotone decreasing in g!)
    wph = iv_exp_up(rd_up(log_Uph - M_ref)); wpl = iv_exp_dn(rd_dn(log_Upl - M_ref))
    wnh = iv_exp_up(rd_up(log_Unh - M_ref)); wnl = iv_exp_dn(rd_dn(log_Unl - M_ref))
    U_hi = rd_up(U_hi + rd_up(wph + wnh))
    U_lo = rd_dn(U_lo + rd_dn(wpl + wnl))
    assert np.all(U_lo > 0.0), "Backward U_lo underflowed to 0!"

    psi_out_hi = rd_up(rd_up(M_ref + iv_log_up(U_hi)) / m_lo)
    psi_out_lo = rd_dn(rd_dn(M_ref + iv_log_dn(U_lo)) / m_hi)
    if only_zero:
        return float(psi_out_lo[0]), float(psi_out_hi[0])

    # Pos tail deriv in [wpl * max(0, drpl), wph * max(0, drph)]; Neg tail deriv in [wnh * min(0, drnh), wnl * min(0, drnl)]
    Up_hi_tot = rd_up(Up_hi_tot + rd_up(rd_up(wph * np.maximum(0.0, drph)) + rd_up(wnl * np.minimum(0.0, drnl))))
    Up_lo_tot = rd_dn(Up_lo_tot + rd_dn(rd_dn(wpl * np.maximum(0.0, drpl)) + rd_dn(wnh * np.minimum(0.0, drnh))))

    # Psi'(x) = U'(x) / (m U(x)) in [0, 1] on x >= 0!
    mU_lo = rd_dn(m_lo * U_lo); mU_hi = rd_up(m_hi * U_hi)
    px_out_hi = np.minimum(1.0, np.where(Up_hi_tot >= 0.0, rd_up(Up_hi_tot / mU_lo), rd_up(Up_hi_tot / mU_hi)))
    px_out_lo = np.maximum(0.0, np.where(Up_lo_tot >= 0.0, rd_dn(Up_lo_tot / mU_hi), rd_dn(Up_lo_tot / mU_lo)))
    px_out_hi[0] = 0.0; px_out_lo[0] = 0.0

    return (np.concatenate([psi_out_lo[:0:-1], psi_out_lo]),
            np.concatenate([psi_out_hi[:0:-1], psi_out_hi]),
            np.concatenate([-px_out_hi[:0:-1], px_out_lo]),
            np.concatenate([-px_out_lo[:0:-1], px_out_hi]))


def iv_step_forward_full(xs, h, lq_lo, lq_hi, lqp_lo, lqp_hi, dt_lo, dt_hi, z_bounds, need_deriv=True, out_max_x=None):
    """100% rigorous, zero-scipy two-sided forward step for concave log q (Prekopa-Leindler)!
    If out_max_x is set, evaluates ONLY on 0 <= x <= out_max_x and returns half-line arrays (length M_out).
    Otherwise returns full symmetric arrays (length N)."""
    N = len(xs); i0 = N // 2; X_max = xs[-1]
    i_out_end = N if out_max_x is None else min(N, i0 + int(round(out_max_x / h)) + 1)
    xs_pos = xs[i0:i_out_end]; M = len(xs_pos)
    sdt_lo, sdt_hi = iv_sqrt(dt_lo, dt_hi)
    hh = 0.5 * h
    hh2 = hh * hh

    z_b_lo = []; z_b_hi = []; z_Qlo = []; z_Qhi = []; z_Qplo = []; z_Qphi = []
    z_ltrunc_Q = []; z_ltrunc_J = []; z_sz = []
    for z in range(len(z_bounds) - 1):
        a_i = z_bounds[z]; b_i = z_bounds[z + 1]
        y_z = xs[a_i:b_i + 1]
        sz = float(0.5 * (lqp_lo[(a_i + b_i) // 2] + lqp_hi[(a_i + b_i) // 2]))
        mu_lo, mu_hi = iv_mul(sz, sz, dt_lo, dt_hi)

        sy_lo, sy_hi = iv_mul(sz, sz, y_z, y_z)
        tl_lo, tl_hi = iv_sub(lq_lo[a_i:b_i + 1], lq_hi[a_i:b_i + 1], sy_lo, sy_hi)

        r_R = rd_up(lqp_hi[a_i:b_i] - sz)
        r_L_neg = rd_up(sz - lqp_lo[a_i + 1:b_i + 1])

        max_R = rd_up(tl_hi[:-1] + rd_up(np.maximum(0.0, r_R) * hh))
        max_L = rd_up(tl_hi[1:] + rd_up(np.maximum(0.0, r_L_neg) * hh))
        C_z = float(max(np.max(max_R), np.max(max_L)))

        rad = 8.0 * sdt_hi + h
        d_min = int(np.floor((mu_lo - rad) / h))
        d_max = int(np.ceil((mu_hi + rad) / h))
        overlaps = max(i0, a_i - d_max) < min(i_out_end, b_i - d_min + 1)

        y_a = xs[a_i]; y_b = xs[b_i]
        d_tr_lo = np.maximum(
            rd_dn(8.0 * sdt_lo),
            np.maximum(rd_dn(y_a - rd_up(xs_pos + mu_hi)), rd_dn(rd_dn(xs_pos + mu_lo) - y_b))
        )
        u_tr_lo = rd_dn(d_tr_lo / sdt_hi)
        ltrunc_Q = iv_log_erfc_upper_mills(rd_dn(u_tr_lo * INV_SQRT2_DN))
        ltrunc_J = iv_log_phi_D_hi(d_tr_lo, dt_lo, dt_hi)

        if overlaps:
            ds = np.arange(d_min, d_max + 1, dtype=np.float64)
            dh = ds * h
            c_lo = rd_dn(dh - mu_hi); c_hi = rd_up(dh - mu_lo)

            aR_hi = rd_up(np.abs(r_R) * hh); aL_hi = rd_up(np.abs(r_L_neg) * hh)
            c2R_hi = rd_up(0.5 * iv_exp_up(aR_hi))
            c2L_hi = rd_up(0.5 * iv_exp_up(aL_hi))
            E_hi = iv_exp_up(rd_up(tl_hi - C_z))
            E_R = E_hi[:-1]; E_L = E_hi[1:]

            fw = build_forward_panel_kernels(c_lo, c_hi, h, dt_lo, dt_hi, need_deriv=need_deriv)
            H0R_hi = fw['H0R'][1]; H0L_hi = fw['H0L'][1]
            H1R_lo, H1R_hi = fw['H1R']; H1L_lo, H1L_hi = fw['H1L']
            H2R_hi = fw['H2R'][1]; H2L_hi = fw['H2L'][1]

            Q0_hi = iv_zone_merged_nonneg_up(E_hi, a_i, H0R_hi, H0L_hi, d_min, i0, i_out_end)
            a1R_hi = rd_up(E_R * r_R)
            a1L_hi = rd_up(E_L * r_L_neg)
            a2R_hi = rd_up(E_R * rd_up(c2R_hi * rd_up(r_R * r_R)))
            a2L_hi = rd_up(E_L * rd_up(c2L_hi * rd_up(r_L_neg * r_L_neg)))

            Q1R_hi = iv_zone_conv_signed_dom(a1R_hi, a_i, H1R_lo, H1R_hi, d_min, i0, i_out_end, E_R, H0R_hi, Q0_hi, side='up')
            Q1L_hi = iv_zone_conv_signed_dom(a1L_hi, a_i + 1, H1L_lo, H1L_hi, d_min, i0, i_out_end, E_L, H0L_hi, Q0_hi, side='up')
            Q2R_hi = iv_zone_conv_nonneg_up(a2R_hi, a_i, H2R_hi, d_min, i0, i_out_end)
            Q2L_hi = iv_zone_conv_nonneg_up(a2L_hi, a_i + 1, H2L_hi, d_min, i0, i_out_end)
            cQ_hi = rd_up(rd_up(Q0_hi + rd_up(Q1R_hi + Q1L_hi)) + rd_up(Q2R_hi + Q2L_hi))

            mid_lo, mid_hi = iv_add(tl_lo[:-1], tl_lo[:-1], tl_lo[1:], tl_lo[1:])
            mid_lo = rd_dn(0.5 * mid_lo); mid_hi = rd_up(0.5 * mid_hi)
            mid_f = 0.5 * (mid_lo + mid_hi)
            sl_lo, sl_hi = iv_sub(tl_lo[1:], tl_lo[1:], tl_lo[:-1], tl_lo[:-1])
            sl_lo = rd_dn(sl_lo / h); sl_hi = rd_up(sl_hi / h)
            sl_f = 0.5 * (sl_lo + sl_hi)
            sl_rad = np.maximum(rd_up(sl_hi - sl_f), rd_up(sl_f - sl_lo))
            mid_rad = np.maximum(rd_up(mid_hi - mid_f), rd_up(mid_f - mid_lo))
            mid_safe = rd_dn(mid_f - rd_up(mid_rad + rd_up(sl_rad * hh)))
            a_ch_hi = rd_up(np.abs(sl_f) * hh)
            c2_lo = np.maximum(0.0, rd_dn(0.5 * rd_dn(1.0 - rd_up(a_ch_hi / 3.0))))
            E_mid_lo = iv_exp_dn(rd_dn(mid_safe - C_z))
            assert float(np.max(a_ch_hi)) < 0.9, f"Forward chord slope too steep: max a_ch={float(np.max(a_ch_hi))}"

            M0_lo, M0_hi = fw['M0']; M1_lo, M1_hi = fw['M1']; M2_lo = fw['M2'][0]

            A1_f = E_mid_lo * sl_f
            A0_lo_safe = np.maximum(0.0, rd_dn(E_mid_lo * rd_dn(1.0 - rd_up(2.0 * U_EPS * a_ch_hi))))
            A2_lo = np.maximum(0.0, rd_dn(E_mid_lo * rd_dn(c2_lo * rd_dn(sl_f * sl_f))))

            Q0_lo = iv_zone_conv_nonneg_dn(A0_lo_safe, a_i, M0_lo, d_min, i0, i_out_end)
            Q0_dom = iv_zone_conv_nonneg_up(E_mid_lo, a_i, M0_hi, d_min, i0, i_out_end)
            Q1_lo = iv_zone_conv_signed_dom(A1_f, a_i, M1_lo, M1_hi, d_min, i0, i_out_end, E_mid_lo, M0_hi, Q0_dom, side='dn')
            Q2_lo = iv_zone_conv_nonneg_dn(A2_lo, a_i, M2_lo, d_min, i0, i_out_end)
            cQ_lo = np.maximum(0.0, rd_dn(rd_dn(Q0_lo + Q1_lo) + Q2_lo))

            if need_deriv:
                H0R_dp_hi = fw['H0R_dp'][1]; H0L_dp_hi = fw['H0L_dp'][1]
                H0R_dn_hi = fw['H0R_dn'][1]; H0L_dn_hi = fw['H0L_dn'][1]
                H1R_dp_lo, H1R_dp_hi = fw['H1R_dp']; H1L_dp_lo, H1L_dp_hi = fw['H1L_dp']
                H1R_dn_lo, H1R_dn_hi = fw['H1R_dn']; H1L_dn_lo, H1L_dn_hi = fw['H1L_dn']
                M0_dp_lo = fw['M0_dp'][0]; M0_dn_lo = fw['M0_dn'][0]
                M1_dp_lo, M1_dp_hi = fw['M1_dp']; M1_dn_lo, M1_dn_hi = fw['M1_dn']

                ER_d = rd_up(E_R + rd_up(a2R_hi * hh2))
                EL_d = rd_up(E_L + rd_up(a2L_hi * hh2))
                Ed_hi = E_hi.copy()
                Ed_hi[:-1] = np.maximum(Ed_hi[:-1], ER_d)
                Ed_hi[1:] = np.maximum(Ed_hi[1:], EL_d)

                Jp_0h = iv_zone_merged_nonneg_up(Ed_hi, a_i, H0R_dp_hi, H0L_dp_hi, d_min, i0, i_out_end)
                Jp_1Rh = iv_zone_conv_signed_dom(a1R_hi, a_i, H1R_dp_lo, H1R_dp_hi, d_min, i0, i_out_end, E_R, H0R_hi, Q0_hi, side='up')
                Jp_1Lh = iv_zone_conv_signed_dom(a1L_hi, a_i + 1, H1L_dp_lo, H1L_dp_hi, d_min, i0, i_out_end, E_L, H0L_hi, Q0_hi, side='up')
                J_pos_hi = rd_up(Jp_0h + rd_up(Jp_1Rh + Jp_1Lh))

                Jn_0h = iv_zone_merged_nonneg_up(Ed_hi, a_i, H0R_dn_hi, H0L_dn_hi, d_min, i0, i_out_end)
                Jn_1Rh = iv_zone_conv_signed_dom(a1R_hi, a_i, H1R_dn_lo, H1R_dn_hi, d_min, i0, i_out_end, E_R, H0R_hi, Q0_hi, side='up')
                Jn_1Lh = iv_zone_conv_signed_dom(a1L_hi, a_i + 1, H1L_dn_lo, H1L_dn_hi, d_min, i0, i_out_end, E_L, H0L_hi, Q0_hi, side='up')
                J_neg_hi = rd_up(Jn_0h + rd_up(Jn_1Rh + Jn_1Lh))

                Jp_0l = iv_zone_conv_nonneg_dn(A0_lo_safe, a_i, M0_dp_lo, d_min, i0, i_out_end)
                Jp_1l = iv_zone_conv_signed_dom(A1_f, a_i, M1_dp_lo, M1_dp_hi, d_min, i0, i_out_end, E_mid_lo, M0_hi, Q0_dom, side='dn')
                J_pos_lo = np.maximum(0.0, rd_dn(Jp_0l + Jp_1l))

                Jn_0l = iv_zone_conv_nonneg_dn(A0_lo_safe, a_i, M0_dn_lo, d_min, i0, i_out_end)
                Jn_1l = iv_zone_conv_signed_dom(A1_f, a_i, M1_dn_lo, M1_dn_hi, d_min, i0, i_out_end, E_mid_lo, M0_hi, Q0_dom, side='dn')
                J_neg_lo = np.maximum(0.0, rd_dn(Jn_0l + Jn_1l))

                J_hi = rd_up(J_pos_hi - J_neg_lo)
                J_lo = rd_dn(J_pos_lo - J_neg_hi)
                sQ_lo, sQ_hi = iv_mul(sz, sz, cQ_lo, cQ_hi)
                Qp_lo, Qp_hi = iv_add(sQ_lo, sQ_hi, J_lo, J_hi)
            else:
                Qp_lo = np.zeros(M); Qp_hi = np.zeros(M)
        else:
            cQ_hi = np.zeros(M); cQ_lo = np.zeros(M)
            Qp_lo = np.zeros(M); Qp_hi = np.zeros(M)

        sx_lo, sx_hi = iv_mul(sz, sz, xs_pos, xs_pos)
        sz2_lo, sz2_hi = iv_sq(sz, sz)
        qd_lo, qd_hi = iv_mul_pos(rd_dn(0.5 * sz2_lo), rd_up(0.5 * sz2_hi), dt_lo, dt_hi)
        b_lo, b_hi = iv_add(rd_dn(C_z + sx_lo), rd_up(C_z + sx_hi), qd_lo, qd_hi)
        z_b_lo.append(b_lo); z_b_hi.append(b_hi)
        z_Qlo.append(cQ_lo); z_Qhi.append(cQ_hi)
        z_Qplo.append(Qp_lo); z_Qphi.append(Qp_hi)
        z_ltrunc_Q.append(rd_up(b_hi + ltrunc_Q))
        z_ltrunc_J.append(rd_up(b_hi + ltrunc_J))
        z_sz.append(sz)

    # Outer tail |y| >= X_max: lower = 0; upper = concave tangent ell_hi[-1] + lqp_hi[-1]*(|y| - X_max)
    s_tail = float(lqp_hi[-1])
    assert s_tail < -0.5, f"Expected strongly negative outer tail slope, got {s_tail}"
    a_tail_hi = rd_up(lq_hi[-1] - rd_dn(s_tail * X_max))
    _, bph, _, lp0h, drpl, drph = _iv_tail_U_Up(xs_pos, X_max, dt_lo, dt_hi, 1.0, 1.0, +1.0, a_tail_hi, a_tail_hi, +s_tail, +s_tail)
    _, bnh, _, ln0h, drnl, drnh = _iv_tail_U_Up(xs_pos, X_max, dt_lo, dt_hi, 1.0, 1.0, -1.0, a_tail_hi, a_tail_hi, -s_tail, -s_tail)
    log_Qtp = rd_up(bph + lp0h); log_Qtn = rd_up(bnh + ln0h)

    all_logs = [np.where(qhi > 0.0, bh + iv_log_up(np.maximum(qhi, 1e-320)), -np.inf) for bh, qhi in zip(z_b_hi, z_Qhi)]
    all_logs.extend(z_ltrunc_Q)
    all_logs.append(log_Qtp); all_logs.append(log_Qtn)
    M_ref = np.max(np.vstack(all_logs), axis=0)

    Q_hi = np.zeros(M); Q_lo = np.zeros(M)
    Qp_hi_tot = np.zeros(M); Qp_lo_tot = np.zeros(M)
    for bl, bh, qlo, qhi, qplo, qphi, ltQ, ltJ, sz in zip(
        z_b_lo, z_b_hi, z_Qlo, z_Qhi, z_Qplo, z_Qphi, z_ltrunc_Q, z_ltrunc_J, z_sz
    ):
        pos = qhi > 0.0
        if np.any(pos):
            lqhi_lo, lqhi_hi = iv_log(qhi[pos], qhi[pos])
            ls_hi = rd_up(rd_up(bh[pos] + lqhi_hi) - M_ref[pos])
            ls_lo = rd_dn(rd_dn(bl[pos] + lqhi_lo) - M_ref[pos])
            w_hi = iv_exp_up(ls_hi); w_lo = iv_exp_dn(ls_lo)
            Q_hi[pos] = rd_up(Q_hi[pos] + w_hi)
            Q_lo[pos] = rd_dn(Q_lo[pos] + rd_dn(w_lo * rd_dn(qlo[pos] / qhi[pos])))
            if need_deriv:
                rp_hi = rd_up(qphi[pos] / qhi[pos])
                Qp_hi_tot[pos] = rd_up(Qp_hi_tot[pos] + np.where(rp_hi >= 0.0, rd_up(w_hi * rp_hi), rd_up(w_lo * rp_hi)))
                rp_lo = rd_dn(qplo[pos] / qhi[pos])
                Qp_lo_tot[pos] = rd_dn(Qp_lo_tot[pos] + np.where(rp_lo >= 0.0, rd_dn(w_lo * rp_lo), rd_dn(w_hi * rp_lo)))
        # Add log-space band truncation AFTER subtracting M_ref!
        wtQ = iv_exp_up(rd_up(ltQ - M_ref))
        Q_hi = rd_up(Q_hi + wtQ)
        if need_deriv:
            wtJ = iv_exp_up(rd_up(ltJ - M_ref))
            Qp_hi_tot = rd_up(Qp_hi_tot + rd_up(rd_up(max(0.0, sz) * wtQ) + wtJ))
            Qp_lo_tot = rd_dn(Qp_lo_tot + rd_dn(rd_dn(min(0.0, sz) * wtQ) - wtJ))

    wtp = iv_exp_up(rd_up(log_Qtp - M_ref)); wtn = iv_exp_up(rd_up(log_Qtn - M_ref))
    Q_hi = rd_up(Q_hi + rd_up(wtp + wtn))
    assert np.all(Q_lo > 0.0), "Forward Q_lo underflowed to 0!"

    lq_out_hi = rd_up(M_ref + iv_log_up(Q_hi))
    lq_out_lo = rd_dn(M_ref + iv_log_dn(Q_lo))
    if not need_deriv:
        if out_max_x is not None:
            return lq_out_lo, lq_out_hi
        return np.concatenate([lq_out_lo[:0:-1], lq_out_lo]), np.concatenate([lq_out_hi[:0:-1], lq_out_hi])

    # Pos tail (y >= X_max >= x): exact d/dx >= 0, bounded in [0, wtp * max(0, drph)]!
    # Neg tail (y <= -X_max <= x): exact d/dx <= 0, bounded in [wtn * min(0, drnl), 0]!
    Qp_hi_tot = rd_up(Qp_hi_tot + rd_up(wtp * np.maximum(0.0, drph)))
    Qp_lo_tot = rd_dn(Qp_lo_tot + rd_dn(wtn * np.minimum(0.0, drnl)))

    # ell'(x) = Q'(x) / Q(x) <= 0 on x >= 0 (proved by evenness + Prekopa-Leindler concavity!)
    lqp_out_hi = np.minimum(0.0, np.where(Qp_hi_tot >= 0.0, rd_up(Qp_hi_tot / Q_lo), rd_up(Qp_hi_tot / Q_hi)))
    lqp_out_lo = np.where(Qp_lo_tot >= 0.0, rd_dn(Qp_lo_tot / Q_hi), rd_dn(Qp_lo_tot / Q_lo))
    lqp_out_hi[0] = 0.0; lqp_out_lo[0] = 0.0

    return (np.concatenate([lq_out_lo[:0:-1], lq_out_lo]),
            np.concatenate([lq_out_hi[:0:-1], lq_out_hi]),
            np.concatenate([-lqp_out_hi[:0:-1], lqp_out_lo]),
            np.concatenate([-lqp_out_lo[:0:-1], lqp_out_hi]))


def _iv_tail_U_Up_U2(x_lo, x_hi, X_max, D_lo, D_hi, m_lo, m_hi, sgn_x, a_lo, a_hi, s_lo, s_hi):
    """Interval version of outer tail supporting interval x in [x_lo, x_hi] AND exact U_2 tail factor!
    Returns (base_lo, base_hi, log_I0_lo, log_I0_hi, dr_lo, dr_hi, d2r_lo, d2r_hi)
    where I'/I = dr and I_2/I = d2r = (ms)^2 + 1/D + (phi/I0)*(sgn_x*ms + (X - sgn_x*x)/D) >= 0!"""
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    ms_lo, ms_hi = iv_mul(m_lo, m_hi, s_lo, s_hi)
    msD_lo, msD_hi = iv_mul(ms_lo, ms_hi, D_lo, D_hi)
    if sgn_x > 0:
        # X_max - x in [X_max - x_hi, X_max - x_lo]
        Xx_lo = rd_dn(X_max - x_hi); Xx_hi = rd_up(X_max - x_lo)
        num_lo, num_hi = iv_sub(Xx_lo, Xx_hi, msD_lo, msD_hi)
    else:
        Xx_lo = rd_dn(X_max + x_lo); Xx_hi = rd_up(X_max + x_hi)
        num_lo, num_hi = iv_add(Xx_lo, Xx_hi, msD_lo, msD_hi)
    u_lo, u_hi = iv_div(num_lo, num_hi, sD_lo, sD_hi)

    ms2_lo, ms2_hi = iv_sq(ms_lo, ms_hi)
    b1_lo, b1_hi = iv_mul_pos(rd_dn(0.5 * ms2_lo), rd_up(0.5 * ms2_hi), D_lo, D_hi)
    b2_lo, b2_hi = iv_mul(m_lo, m_hi, a_lo, a_hi)
    b3_lo, b3_hi = iv_mul(ms_lo, ms_hi, x_lo, x_hi)
    base_lo, base_hi = iv_add(b1_lo, b1_hi, b2_lo, b2_hi)
    base_lo, base_hi = iv_add(base_lo, base_hi, b3_lo, b3_hi)

    log_I0_lo = np.empty_like(u_lo); log_I0_hi = np.empty_like(u_hi)
    rat_lo = np.empty_like(u_lo); rat_hi = np.empty_like(u_hi)

    pos = u_lo >= 0.0
    if np.any(pos):
        ul = u_lo[pos]; uh = u_hi[pos]
        us_lo = rd_dn(ul * INV_SQRT2_DN); us_hi = rd_up(uh * INV_SQRT2_UP)
        ec_lo, ec_hi = iv_erfcx(us_lo, us_hi)
        lec_lo, lec_hi = iv_log(rd_dn(0.5 * ec_lo), rd_up(0.5 * ec_hi))
        u2_lo, u2_hi = iv_sq(ul, uh)
        log_I0_lo[pos] = rd_dn(lec_lo - rd_up(0.5 * u2_hi))
        log_I0_hi[pos] = rd_up(lec_hi - rd_dn(0.5 * u2_lo))
        c_lo = rd_dn(rd_dn(2.0 * INV_SQRT2PI_DN) / sD_hi)
        c_hi = rd_up(rd_up(2.0 * INV_SQRT2PI_UP) / sD_lo)
        rat_lo[pos], rat_hi[pos] = iv_div_pos(c_lo, c_hi, ec_lo, ec_hi)
    if np.any(~pos):
        ul = u_lo[~pos]; uh = u_hi[~pos]
        I0_lo, I0_hi = iv_norm_cdf(-uh, -ul)
        log_I0_lo[~pos], log_I0_hi[~pos] = iv_log(I0_lo, I0_hi)
        u2_lo, u2_hi = iv_sq(ul, uh)
        eu_lo, eu_hi = iv_exp(-rd_up(0.5 * u2_hi), -rd_dn(0.5 * u2_lo))
        ph_lo = rd_dn(rd_dn(INV_SQRT2PI_DN / sD_hi) * eu_lo)
        ph_hi = rd_up(rd_up(INV_SQRT2PI_UP / sD_lo) * eu_hi)
        rat_lo[~pos], rat_hi[~pos] = iv_div_pos(ph_lo, ph_hi, I0_lo, I0_hi)

    if sgn_x > 0:
        dr_lo, dr_hi = iv_add(ms_lo, ms_hi, rat_lo, rat_hi)
        sms_lo, sms_hi = ms_lo, ms_hi
    else:
        dr_lo, dr_hi = iv_sub(ms_lo, ms_hi, rat_lo, rat_hi)
        sms_lo, sms_hi = -ms_hi, -ms_lo

    # d2r = (ms)^2 + 1/D + rat * (sgn_x*ms + (X - sgn_x*x)/D) >= 0!
    invD_lo = rd_dn(1.0 / D_hi); invD_hi = rd_up(1.0 / D_lo)
    xD_lo, xD_hi = iv_div(Xx_lo, Xx_hi, D_lo, D_hi)
    br_lo, br_hi = iv_add(sms_lo, sms_hi, xD_lo, xD_hi)
    t_lo, t_hi = iv_mul(rat_lo, rat_hi, br_lo, br_hi)
    d2_lo, d2_hi = iv_add(ms2_lo, ms2_hi, invD_lo, invD_hi)
    d2_lo, d2_hi = iv_add(d2_lo, d2_hi, t_lo, t_hi)
    d2_lo = np.maximum(0.0, d2_lo); d2_hi = np.maximum(0.0, d2_hi)
    return base_lo, base_hi, log_I0_lo, log_I0_hi, dr_lo, dr_hi, d2_lo, d2_hi


def iv_step_backward_d2(xs, h, psi_lo, psi_hi, px_lo, px_hi, D_lo, D_hi, m_lo, m_hi,
                        z_bounds, z_slopes, cell_pad=0.0, out_max_x=None):
    """Compute rigorous [psi_lo, psi_hi, px_lo, px_hi, pxx_lo, pxx_hi] on x >= 0 (for [x_i, x_i + cell_pad]).
    If out_max_x is set, evaluates only for 0 <= x_i <= out_max_x (great speedup for coarse-grid B, C!).
    Returns arrays on x_out >= 0 (length M_out), matching xs[i0 : i0 + M_out]."""
    N = len(xs); i0 = N // 2; X_max = xs[-1]
    if out_max_x is None:
        i_out_end = N - 1 if cell_pad > 0.0 else N
    else:
        i_out_end = min(N - 1 if cell_pad > 0.0 else N, i0 + int(round(out_max_x / h)) + 1)
    i_out_start = i0
    x_lo = xs[i_out_start:i_out_end]
    x_hi = rd_up(x_lo + cell_pad) if cell_pad > 0.0 else x_lo
    M = len(x_lo)
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    invD_lo = rd_dn(1.0 / D_hi); invD_hi = rd_up(1.0 / D_lo)

    z_b_lo = []; z_b_hi = []; z_Ulo = []; z_Uhi = []; z_Uplo = []; z_Uphi = []
    z_U2lo = []; z_U2hi = []; z_ltU = []; z_ltJ = []; z_ltK2 = []; z_msz = []

    kcache = {}
    def _rev_bk(bk):
        return {k: (v[0][::-1], v[1][::-1]) for k, v in bk.items()}

    for z in range(len(z_slopes)):
        a_i = z_bounds[z]; b_i = z_bounds[z + 1]; sz = float(z_slopes[z])
        y_z = xs[a_i:b_i + 1]
        msz_lo, msz_hi = (0.0, 0.0) if sz == 0.0 else iv_mul(m_lo, m_hi, sz, sz)
        msz2_lo, msz2_hi = (0.0, 0.0) if sz == 0.0 else iv_sq(msz_lo, msz_hi)
        mu_lo, mu_hi = (0.0, 0.0) if sz == 0.0 else iv_mul(msz_lo, msz_hi, D_lo, D_hi)

        sy_lo, sy_hi = iv_mul(sz, sz, y_z, y_z)
        df_lo, df_hi = iv_sub(psi_lo[a_i:b_i + 1], psi_hi[a_i:b_i + 1], sy_lo, sy_hi)
        arg_lo, arg_hi = iv_mul(m_lo, m_hi, df_lo, df_hi)
        C_z = float(np.max(arg_hi))
        V_lo = iv_exp_dn(rd_dn(arg_lo - C_z))
        V_hi = iv_exp_up(rd_up(arg_hi - C_z))

        rad = 8.0 * sD_hi + h + cell_pad
        d_min = int(np.floor((mu_lo - rad) / h))
        d_max = int(np.ceil((mu_hi + rad) / h))
        overlaps = max(i_out_start, a_i - d_max) < min(i_out_end, b_i - d_min + 1)

        y_a = xs[a_i]; y_b = xs[b_i]
        # Minimum distance from [x_lo + mu_lo, x_hi + mu_hi] to omitted y outside band:
        d_tr_lo = np.maximum(
            rd_dn(8.0 * sD_lo),
            np.maximum(rd_dn(y_a - rd_up(x_hi + mu_hi)), rd_dn(rd_dn(x_lo + mu_lo) - y_b))
        )
        u_tr_lo = rd_dn(d_tr_lo / sD_hi)
        ltrunc_U = iv_log_erfc_upper_mills(rd_dn(u_tr_lo * INV_SQRT2_DN))
        ltrunc_J = iv_log_phi_D_hi(d_tr_lo, D_lo, D_hi)
        k2_mult_hi = rd_up(rd_up(rd_up(2.0 * d_tr_lo) / D_lo) + rd_up(2.0 / d_tr_lo))
        ltrunc_K2 = rd_up(ltrunc_J + iv_log_up(k2_mult_hi))

        if overlaps:
            key = (sz, d_min, d_max)
            mkey = (-sz, -d_max, -d_min)
            if cell_pad == 0.0 and key in kcache:
                bkR, bkL = kcache[key]
            elif cell_pad == 0.0 and mkey in kcache:
                pR, pL = kcache[mkey]
                bkR, bkL = _rev_bk(pL), _rev_bk(pR)
                kcache[key] = (bkR, bkL)
            else:
                ds = np.arange(d_min, d_max + 1, dtype=np.float64)
                dh = ds * h
                if cell_pad == 0.0 and sz == 0.0 and d_min == -d_max:
                    bkR = build_backward_panel_kernels(dh, dh, h, D_lo, D_hi, need_deriv=True, need_d2=True)
                    bkL = _rev_bk(bkR)
                else:
                    c_lo = rd_dn(rd_dn(dh - mu_hi) - cell_pad) if cell_pad > 0.0 else rd_dn(dh - mu_hi)
                    c_hi = rd_up(dh - mu_lo)
                    bkR = build_backward_panel_kernels(c_lo, c_hi, h, D_lo, D_hi, need_deriv=True, need_d2=True)
                    bkL = build_backward_panel_kernels(-c_hi, -c_lo, h, D_lo, D_hi, need_deriv=True, need_d2=True)
                if cell_pad == 0.0:
                    kcache[key] = (bkR, bkL)

            KR_hi = bkR['KR'][1]; KL_hi = bkL['KR'][1]
            K0R_lo = bkR['K0'][0]; K0L_lo = bkL['K0'][0]
            K1R_lo, K1R_hi = bkR['K1']; K1L_lo, K1L_hi = bkL['K1']

            cU_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_hi, KL_hi, d_min, i_out_start, i_out_end)
            sl_lo, sl_hi = iv_mul(m_lo, m_hi, rd_dn(px_lo[a_i:b_i+1] - sz), rd_up(px_hi[a_i:b_i+1] - sz))
            D_lo_v, D_hi_v = iv_mul(sl_lo, sl_hi, V_lo, V_hi)

            cU_lo_0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_lo, K0L_lo, d_min, i_out_start, i_out_end)
            t1_dn = iv_zone_conv_signed_dom(D_lo_v[:-1], a_i, K1R_lo, K1R_hi, d_min, i_out_start, i_out_end,
                                            V_hi[:-1], KR_hi, cU_hi, side='dn')
            t2_up = iv_zone_conv_signed_dom(D_hi_v[1:], a_i + 1, K1L_lo, K1L_hi, d_min, i_out_start, i_out_end,
                                            V_hi[1:], KL_hi, cU_hi, side='up')
            cU_lo = np.maximum(0.0, rd_dn(rd_dn(cU_lo_0 + t1_dn) - t2_up))

            # First derivative J = J_pos - J_neg
            KR_dp_hi = bkR['KR_dp'][1]; KR_dn_hi = bkR['KR_dn'][1]
            KL_dp_hi = bkL['KR_dn'][1]; KL_dn_hi = bkL['KR_dp'][1]
            K0R_dp_lo = bkR['K0_dp'][0]; K0R_dn_lo = bkR['K0_dn'][0]
            K0L_dp_lo = bkL['K0_dn'][0]; K0L_dn_lo = bkL['K0_dp'][0]
            K1R_dp_lo, K1R_dp_hi = bkR['K1_dp']; K1R_dn_lo, K1R_dn_hi = bkR['K1_dn']
            K1L_dp_lo, K1L_dp_hi = bkL['K1_dn']; K1L_dn_lo, K1L_dn_hi = bkL['K1_dp']

            J_pos_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_dp_hi, KL_dp_hi, d_min, i_out_start, i_out_end)
            J_neg_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_dn_hi, KL_dn_hi, d_min, i_out_start, i_out_end)
            Jp0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_dp_lo, K0L_dp_lo, d_min, i_out_start, i_out_end)
            Jp1 = iv_zone_conv_signed_dom(D_lo_v[:-1], a_i, K1R_dp_lo, K1R_dp_hi, d_min, i_out_start, i_out_end, V_hi[:-1], KR_hi, cU_hi, side='dn')
            Jp2 = iv_zone_conv_signed_dom(D_hi_v[1:], a_i + 1, K1L_dp_lo, K1L_dp_hi, d_min, i_out_start, i_out_end, V_hi[1:], KL_hi, cU_hi, side='up')
            J_pos_lo = np.maximum(0.0, rd_dn(rd_dn(Jp0 + Jp1) - Jp2))

            Jn0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_dn_lo, K0L_dn_lo, d_min, i_out_start, i_out_end)
            Jn1 = iv_zone_conv_signed_dom(D_lo_v[:-1], a_i, K1R_dn_lo, K1R_dn_hi, d_min, i_out_start, i_out_end, V_hi[:-1], KR_hi, cU_hi, side='dn')
            Jn2 = iv_zone_conv_signed_dom(D_hi_v[1:], a_i + 1, K1L_dn_lo, K1L_dn_hi, d_min, i_out_start, i_out_end, V_hi[1:], KL_hi, cU_hi, side='up')
            J_neg_lo = np.maximum(0.0, rd_dn(rd_dn(Jn0 + Jn1) - Jn2))

            J_hi = rd_up(J_pos_hi - J_neg_lo); J_lo = rd_dn(J_pos_lo - J_neg_hi)
            mU_lo, mU_hi = iv_mul(msz_lo, msz_hi, cU_lo, cU_hi)
            Up_lo, Up_hi = iv_add(mU_lo, mU_hi, J_lo, J_hi)

            # Second moment K2 = int V * ((z)/D)^2 * phi_D(z) dy >= 0!
            KR_d2_hi = bkR['KR_d2'][1]; KL_d2_hi = bkL['KR_d2'][1]
            K0R_d2_lo = bkR['K0_d2'][0]; K0L_d2_lo = bkL['K0_d2'][0]
            K1R_d2_lo, K1R_d2_hi = bkR['K1_d2']; K1L_d2_lo, K1L_d2_hi = bkL['K1_d2']

            K2_hi = iv_zone_merged_nonneg_up(V_hi, a_i, KR_d2_hi, KL_d2_hi, d_min, i_out_start, i_out_end)
            K2_0 = iv_zone_merged_nonneg_dn(V_lo, a_i, K0R_d2_lo, K0L_d2_lo, d_min, i_out_start, i_out_end)
            K2_1 = iv_zone_conv_signed_dom(D_lo_v[:-1], a_i, K1R_d2_lo, K1R_d2_hi, d_min, i_out_start, i_out_end, V_hi[:-1], KR_hi, cU_hi, side='dn')
            K2_2 = iv_zone_conv_signed_dom(D_hi_v[1:], a_i + 1, K1L_d2_lo, K1L_d2_hi, d_min, i_out_start, i_out_end, V_hi[1:], KL_hi, cU_hi, side='up')
            K2_lo = np.maximum(0.0, rd_dn(rd_dn(K2_0 + K2_1) - K2_2))

            # U2_tilde = (m*sz)^2 * cU + 2*m*sz*J + K2 >= 0!
            t_a_lo, t_a_hi = iv_mul_pos(msz2_lo, msz2_hi, cU_lo, cU_hi)
            t_b_lo, t_b_hi = iv_mul(rd_dn(2.0 * msz_lo), rd_up(2.0 * msz_hi), J_lo, J_hi)
            U2_lo, U2_hi = iv_add(t_a_lo, t_a_hi, t_b_lo, t_b_hi)
            U2_lo, U2_hi = iv_add(U2_lo, U2_hi, K2_lo, K2_hi)
            U2_lo = np.maximum(0.0, U2_lo); U2_hi = np.maximum(0.0, U2_hi)
        else:
            cU_hi = np.zeros(M); cU_lo = np.zeros(M)
            Up_lo = np.zeros(M); Up_hi = np.zeros(M)
            U2_lo = np.zeros(M); U2_hi = np.zeros(M)

        mx_lo, mx_hi = iv_mul(msz_lo, msz_hi, x_lo, x_hi)
        q_lo, q_hi = iv_mul_pos(rd_dn(0.5 * msz2_lo), rd_up(0.5 * msz2_hi), D_lo, D_hi)
        b_lo, b_hi = iv_add(rd_dn(C_z + mx_lo), rd_up(C_z + mx_hi), q_lo, q_hi)
        z_b_lo.append(b_lo); z_b_hi.append(b_hi)
        z_Ulo.append(cU_lo); z_Uhi.append(cU_hi)
        z_Uplo.append(Up_lo); z_Uphi.append(Up_hi)
        z_U2lo.append(U2_lo); z_U2hi.append(U2_hi)
        z_ltU.append(rd_up(b_hi + ltrunc_U))
        z_ltJ.append(rd_up(b_hi + ltrunc_J))
        z_ltK2.append(rd_up(b_hi + ltrunc_K2))
        z_msz.append((msz_lo, msz_hi, msz2_lo, msz2_hi))

    # Outer tails |y| >= X_max
    c_end_hi = rd_up(psi_hi[-1] - X_max)
    c_end_lo = rd_dn(psi_lo[-1] - rd_up(px_lo[-1] * X_max))
    s_end_lo = float(px_lo[-1])
    _, bph, _, lp0h, _, drph, _, d2ph = _iv_tail_U_Up_U2(x_lo, x_hi, X_max, D_lo, D_hi, m_lo, m_hi, +1.0, c_end_hi, c_end_hi, +1.0, +1.0)
    bpl, _, lp0l, _, drpl, _, d2pl, _ = _iv_tail_U_Up_U2(x_lo, x_hi, X_max, D_lo, D_hi, m_lo, m_hi, +1.0, c_end_lo, c_end_lo, s_end_lo, s_end_lo)
    _, bnh, _, ln0h, drnh, _, _, d2nh = _iv_tail_U_Up_U2(x_lo, x_hi, X_max, D_lo, D_hi, m_lo, m_hi, -1.0, c_end_hi, c_end_hi, -1.0, -1.0)
    bnl, _, ln0l, _, _, drnl, d2nl, _ = _iv_tail_U_Up_U2(x_lo, x_hi, X_max, D_lo, D_hi, m_lo, m_hi, -1.0, c_end_lo, c_end_lo, -s_end_lo, -s_end_lo)

    log_Uph = rd_up(bph + lp0h); log_Upl = rd_dn(bpl + lp0l)
    log_Unh = rd_up(bnh + ln0h); log_Unl = rd_dn(bnl + ln0l)

    all_logs = [np.where(uhi > 0.0, bh + iv_log_up(np.maximum(uhi, 1e-320)), -np.inf) for bh, uhi in zip(z_b_hi, z_Uhi)]
    all_logs.extend(z_ltU)
    all_logs.append(log_Uph); all_logs.append(log_Unh)
    M_ref = np.max(np.vstack(all_logs), axis=0)

    U_hi = np.zeros(M); U_lo = np.zeros(M)
    Up_hi_tot = np.zeros(M); Up_lo_tot = np.zeros(M)
    U2_hi_tot = np.zeros(M); U2_lo_tot = np.zeros(M)
    for bl, bh, ulo, uhi, uplo, uphi, u2lo, u2hi, ltU, ltJ, ltK2, (msz_lo, msz_hi, msz2_lo, msz2_hi) in zip(
        z_b_lo, z_b_hi, z_Ulo, z_Uhi, z_Uplo, z_Uphi, z_U2lo, z_U2hi, z_ltU, z_ltJ, z_ltK2, z_msz
    ):
        pos = uhi > 0.0
        if np.any(pos):
            luhi_lo, luhi_hi = iv_log(uhi[pos], uhi[pos])
            w_hi = iv_exp_up(rd_up(rd_up(bh[pos] + luhi_hi) - M_ref[pos]))
            w_lo = iv_exp_dn(rd_dn(rd_dn(bl[pos] + luhi_lo) - M_ref[pos]))
            U_hi[pos] = rd_up(U_hi[pos] + w_hi)
            U_lo[pos] = rd_dn(U_lo[pos] + rd_dn(w_lo * rd_dn(ulo[pos] / uhi[pos])))
            rp_hi = rd_up(uphi[pos] / uhi[pos])
            Up_hi_tot[pos] = rd_up(Up_hi_tot[pos] + np.where(rp_hi >= 0.0, rd_up(w_hi * rp_hi), rd_up(w_lo * rp_hi)))
            rp_lo = rd_dn(uplo[pos] / uhi[pos])
            Up_lo_tot[pos] = rd_dn(Up_lo_tot[pos] + np.where(rp_lo >= 0.0, rd_dn(w_lo * rp_lo), rd_dn(w_hi * rp_lo)))
            U2_hi_tot[pos] = rd_up(U2_hi_tot[pos] + rd_up(w_hi * rd_up(u2hi[pos] / uhi[pos])))
            U2_lo_tot[pos] = rd_dn(U2_lo_tot[pos] + rd_dn(w_lo * rd_dn(u2lo[pos] / uhi[pos])))
        # Log-space band truncation contributions
        wtU = iv_exp_up(rd_up(ltU - M_ref))
        wtJ = iv_exp_up(rd_up(ltJ - M_ref))
        wtK2 = iv_exp_up(rd_up(ltK2 - M_ref))
        U_hi = rd_up(U_hi + wtU)
        Up_hi_tot = rd_up(Up_hi_tot + rd_up(rd_up(max(0.0, float(msz_hi)) * wtU) + wtJ))
        Up_lo_tot = rd_dn(Up_lo_tot + rd_dn(rd_dn(min(0.0, float(msz_lo)) * wtU) - wtJ))
        # U2 truncation <= (msz)^2 * wtU + 2*|msz|*wtJ + wtK2 (strictly >= 0!)
        abs_msz = max(abs(float(msz_lo)), abs(float(msz_hi)))
        u2_tr = rd_up(rd_up(rd_up(float(msz2_hi) * wtU) + rd_up(rd_up(2.0 * abs_msz) * wtJ)) + wtK2)
        U2_hi_tot = rd_up(U2_hi_tot + u2_tr)

    wph = iv_exp_up(rd_up(log_Uph - M_ref)); wpl = iv_exp_dn(rd_dn(log_Upl - M_ref))
    wnh = iv_exp_up(rd_up(log_Unh - M_ref)); wnl = iv_exp_dn(rd_dn(log_Unl - M_ref))
    U_hi = rd_up(U_hi + rd_up(wph + wnh))
    U_lo = rd_dn(U_lo + rd_dn(wpl + wnl))
    assert np.all(U_lo > 0.0)

    Up_hi_tot = rd_up(Up_hi_tot + rd_up(rd_up(wph * np.maximum(0.0, drph)) + rd_up(wnl * np.minimum(0.0, drnl))))
    Up_lo_tot = rd_dn(Up_lo_tot + rd_dn(rd_dn(wpl * np.maximum(0.0, drpl)) + rd_dn(wnh * np.minimum(0.0, drnh))))
    U2_hi_tot = rd_up(U2_hi_tot + rd_up(rd_up(wph * d2ph) + rd_up(wnh * d2nh)))
    U2_lo_tot = rd_dn(U2_lo_tot + rd_dn(rd_dn(wpl * d2pl) + rd_dn(wnl * d2nl)))

    psi_out_hi = rd_up(rd_up(M_ref + iv_log_up(U_hi)) / m_lo)
    psi_out_lo = rd_dn(rd_dn(M_ref + iv_log_dn(U_lo)) / m_hi)

    mU_lo = rd_dn(m_lo * U_lo); mU_hi = rd_up(m_hi * U_hi)
    px_out_hi = np.minimum(1.0, np.where(Up_hi_tot >= 0.0, rd_up(Up_hi_tot / mU_lo), rd_up(Up_hi_tot / mU_hi)))
    px_out_lo = np.maximum(0.0, np.where(Up_lo_tot >= 0.0, rd_dn(Up_lo_tot / mU_hi), rd_dn(Up_lo_tot / mU_lo)))
    if cell_pad == 0.0:
        px_out_hi[0] = 0.0; px_out_lo[0] = 0.0

    # Psi'' = (1/m) * (U2/U - 1/D - m^2 * px^2) >= 0!
    r2_lo, r2_hi = iv_div_pos(U2_lo_tot, U2_hi_tot, U_lo, U_hi)
    sub1_lo, sub1_hi = iv_sub(r2_lo, r2_hi, invD_lo, invD_hi)
    px2_lo, px2_hi = iv_sq(px_out_lo, px_out_hi)
    m2_lo, m2_hi = iv_sq(m_lo, m_hi)
    m2p_lo, m2p_hi = iv_mul_pos(m2_lo, m2_hi, px2_lo, px2_hi)
    num_lo, num_hi = iv_sub(sub1_lo, sub1_hi, m2p_lo, m2p_hi)
    pxx_lo = np.maximum(0.0, rd_dn(num_lo / m_hi))
    pxx_hi = np.maximum(0.0, rd_up(num_hi / m_lo))
    return psi_out_lo, psi_out_hi, px_out_lo, px_out_hi, pxx_lo, pxx_hi

# ==============================================================================
# SECTION 5: CERTIFIED UPPER BOUND ENGINE (GUERRA-AUFFINGER-CHEN, OPT k=40)
# ==============================================================================

def _iv_phi_D_hi_fast(z_lo, z_hi, D_lo, D_hi):
    """Single-sided rigorous UPPER bound on phi_D(z) = (1/sqrt(2*pi*D)) * exp(-z^2/(2*D))."""
    sD_lo, _ = iv_sqrt(D_lo, D_hi)
    pref_hi = rd_up(INV_SQRT2PI_UP / sD_lo)
    z2_lo, _ = iv_sq(z_lo, z_hi)
    twoD_hi = rd_up(2.0 * D_hi)
    arg_lo = rd_dn(z2_lo / twoD_hi)
    ex_hi = iv_exp_up(-arg_lo)
    return rd_up(pref_hi * ex_hi)


def _iv_exact_last_step_psi_hi(xs, D_lo, D_hi, m_lo, m_hi):
    """Rigorous UPPER bound psi_hi on exact last step Psi(t_{k-1}, x) = (1/m) log U(t_{k-1}, x)."""
    ax = np.abs(xs)
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    msD_lo, msD_hi = iv_mul_pos(m_lo, m_hi, sD_lo, sD_hi)
    x_sD_lo, x_sD_hi = iv_div_pos(ax, ax, sD_lo, sD_hi)
    z1_lo, z1_hi = iv_add(x_sD_lo, x_sD_hi, msD_lo, msD_hi)
    z2_lo, z2_hi = iv_sub(msD_lo, msD_hi, x_sD_lo, x_sD_hi)
    _, P1_hi = iv_norm_cdf(z1_lo, z1_hi)

    t2_hi = np.empty_like(ax)
    mask = z2_lo > -4.0
    if np.any(mask):
        am = ax[mask]
        _, P2_hi = iv_norm_cdf(z2_lo[mask], z2_hi[mask])
        e_arg_lo, _ = iv_mul_pos(rd_dn(2.0 * m_lo), rd_up(2.0 * m_hi), am, am)
        e_hi = iv_exp_up(-e_arg_lo)
        t2_hi[mask] = rd_up(e_hi * P2_hi)
    if np.any(~mask):
        am = ax[~mask]
        nz2_lo = np.maximum(0.0, -z2_hi[~mask])
        nz2_hi = np.maximum(0.0, -z2_lo[~mask])
        u_lo, u_hi = iv_mul_pos(nz2_lo, nz2_hi, INV_SQRT2_DN, INV_SQRT2_UP)
        _, ec_hi = iv_erfcx(u_lo, u_hi)
        p1_lo, _ = iv_mul_pos(m_lo, m_hi, am, am)
        x2_lo, _ = iv_sq(am, am)
        p2_lo, _ = iv_div_pos(x2_lo, x2_lo, rd_dn(2.0 * D_lo), rd_up(2.0 * D_hi))
        m2_lo, _ = iv_sq(m_lo, m_hi)
        p3_lo = rd_dn(rd_dn(0.5 * m2_lo) * D_lo)
        s_lo = rd_dn(rd_dn(p1_lo + p2_lo) + p3_lo)
        e_hi = iv_exp_up(-s_lo)
        t2_hi[~mask] = rd_up(0.5 * rd_up(e_hi * ec_hi))

    tot_hi = rd_up(P1_hi + t2_hi)
    lt_hi = iv_log_up(tot_hi)
    _, m2_hi = iv_sq(m_lo, m_hi)
    h1_hi = rd_up(rd_up(0.5 * m2_hi) * D_hi)
    h2_hi = rd_up(m_hi * ax)
    lu_hi = rd_up(rd_up(h1_hi + h2_hi) + lt_hi)
    return rd_up(lu_hi / m_lo)


def _iv_half_hat_kernel_hi_fast(c_lo, c_hi, h, D_lo, D_hi):
    """100% rigorous UPPER bound on K_R(c) = int_0^h (1 - u/h) phi_D(c + u) du (1-panel Simpson + Leibniz)."""
    hh = 0.5 * h
    f0_hi = _iv_phi_D_hi_fast(c_lo, c_hi, D_lo, D_hi)
    fm_hi = _iv_phi_D_hi_fast(rd_dn(c_lo + hh), rd_up(c_hi + hh), D_lo, D_hi)
    simp_hi = rd_up(rd_up(h / 6.0) * rd_up(f0_hi + rd_up(2.0 * fm_hi)))

    cu_lo = c_lo; cu_hi = rd_up(c_hi + h)
    abs_min = np.where((cu_lo <= 0.0) & (cu_hi >= 0.0), 0.0, np.minimum(np.abs(cu_lo), np.abs(cu_hi)))
    abs_max = np.maximum(np.abs(cu_lo), np.abs(cu_hi))
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    z_min = rd_dn(abs_min / sD_hi)
    z_max = rd_up(abs_max / sD_lo)
    zmin2_lo = rd_dn(z_min * z_min)
    exp_hi = iv_exp_up(-rd_dn(0.5 * zmin2_lo))
    phi_max = rd_up(rd_up(INV_SQRT2PI_UP / sD_lo) * exp_hi)

    zm2 = rd_up(z_max * z_max); zm3 = rd_up(zm2 * z_max); zm4 = rd_up(zm2 * zm2)
    he3 = rd_up(zm3 + rd_up(3.0 * z_max))
    he4 = rd_up(rd_up(zm4 + rd_up(6.0 * zm2)) + 3.0)
    D2_lo = rd_dn(D_lo * D_lo)
    D15_lo = rd_dn(D_lo * sD_lo)
    term1 = rd_up(he4 / D2_lo)
    term2 = rd_up(rd_up(4.0 / h) * rd_up(he3 / D15_lo))
    f4_max = rd_up(phi_max * rd_up(term1 + term2))
    h2 = rd_up(h * h); h4 = rd_up(h2 * h2); h5 = rd_up(h4 * h)
    rem_hi = rd_up(rd_up(h5 / 2880.0) * f4_max)
    return rd_up(simp_hi + rem_hi)


def _iv_upper_step_fast(xs, h, psi_hi, D_lo, D_hi, m_lo, m_hi, z_bounds, z_slopes, only_zero=False):
    """Multi-Zone Shifted Convex Hat-Kernel UPPER BOUND step with mirror kernel cache & zero-waste mode=full."""
    N = len(xs); i0 = N // 2
    i_out_start, i_out_end = (i0, i0 + 1) if only_zero else (i0, N)
    xs_out = xs[i_out_start:i_out_end]
    M = len(xs_out)
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    X_max = xs[-1]

    zone_logs_hi = []
    kcache = {}
    for z in range(len(z_slopes)):
        a_i = z_bounds[z]; b_i = z_bounds[z + 1]; sz = float(z_slopes[z])
        y_z = xs[a_i:b_i + 1]
        msz_lo, msz_hi = (0.0, 0.0) if sz == 0.0 else iv_mul(m_lo, m_hi, sz, sz)
        mu_lo, mu_hi = (0.0, 0.0) if sz == 0.0 else iv_mul(msz_lo, msz_hi, D_lo, D_hi)

        sy_lo, _ = iv_mul(sz, sz, y_z, y_z)
        diff_hi = rd_up(psi_hi[a_i:b_i + 1] - sy_lo)
        arg_hi = rd_up(np.where(diff_hi >= 0.0, m_hi * diff_hi, m_lo * diff_hi))
        C_z = float(np.max(arg_hi))
        V_hi = iv_exp_up(rd_up(arg_hi - C_z))

        rad = 9.5 * sD_hi + h
        d_min = int(np.floor((mu_lo - rad) / h))
        d_max = int(np.ceil((mu_hi + rad) / h))

        if max(i_out_start, a_i - d_max) < min(i_out_end, b_i - d_min + 1):
            key = (sz, d_min, d_max); mkey = (-sz, -d_max, -d_min)
            if key in kcache:
                KR_hi, KL_hi = kcache[key]
            elif mkey in kcache:
                pR, pL = kcache[mkey]
                KR_hi, KL_hi = pL[::-1], pR[::-1]
                kcache[key] = (KR_hi, KL_hi)
            else:
                ds = np.arange(d_min, d_max + 1, dtype=np.float64)
                dh = ds * h  # exact for dyadic h
                if sz == 0.0 and d_min == -d_max:
                    KR_hi = _iv_half_hat_kernel_hi_fast(dh, dh, h, D_lo, D_hi)
                    KL_hi = KR_hi[::-1]
                else:
                    c_lo = rd_dn(dh - mu_hi); c_hi = rd_up(dh - mu_lo)
                    KR_hi = _iv_half_hat_kernel_hi_fast(c_lo, c_hi, h, D_lo, D_hi)
                    KL_hi = _iv_half_hat_kernel_hi_fast(-c_hi, -c_lo, h, D_lo, D_hi)
                kcache[key] = (KR_hi, KL_hi)
            conv_main = iv_zone_merged_nonneg_up(V_hi, a_i, KR_hi, KL_hi, d_min, i_out_start, i_out_end)
        else:
            conv_main = np.zeros(M)

        y_a = xs[a_i]; y_b = xs[b_i]
        d_tr_lo = np.maximum(
            rd_dn(9.5 * sD_lo),
            np.maximum(rd_dn(y_a - rd_up(xs_out + mu_hi)), rd_dn(rd_dn(xs_out + mu_lo) - y_b))
        )
        u_tr_lo = rd_dn(d_tr_lo / sD_hi)
        ltrunc_hi = iv_log_erfc_upper_mills(rd_dn(u_tr_lo * INV_SQRT2_DN))

        _, mx_hi = iv_mul(msz_lo, msz_hi, xs_out, xs_out)
        _, msz2_hi = (0.0, 0.0) if sz == 0.0 else iv_sq(msz_lo, msz_hi)
        q_hi = rd_up(rd_up(0.5 * msz2_hi) * D_hi)
        base_hi = rd_up(rd_up(C_z + mx_hi) + q_hi)
        zone_logs_hi.append(rd_up(base_hi + ltrunc_hi))
        if np.any(conv_main > 0.0):
            lmain = np.where(conv_main > 0.0, rd_up(base_hi + iv_log_up(np.maximum(conv_main, 1e-320))), -np.inf)
            zone_logs_hi.append(lmain)

    # Outer tails |y| >= X_max using 1-Lipschitz convexity bound Psi(y) <= Psi(X_max) + (|y| - X_max)
    c_end_hi = rd_up(psi_hi[-1] - X_max)
    _, mD_hi = iv_mul_pos(m_lo, m_hi, D_lo, D_hi)
    _, m2_hi = iv_sq(m_lo, m_hi)
    b1_hi = rd_up(rd_up(0.5 * m2_hi) * D_hi)
    for sgn in (+1.0, -1.0):
        num_lo = rd_dn(rd_dn(X_max - sgn * xs_out) - mD_hi)
        u_lo = np.where(num_lo >= 0.0, rd_dn(num_lo / sD_hi), rd_dn(num_lo / sD_lo))
        log_tail_prob = np.empty_like(u_lo)
        pos_u = u_lo >= 0.0
        if np.any(pos_u):
            up = u_lo[pos_u]
            us = rd_dn(up * INV_SQRT2_DN)
            _, ec_hi = iv_erfcx(us, us)
            lec_hi = iv_log_up(rd_up(0.5 * ec_hi))
            u2_lo = rd_dn(up * up)
            log_tail_prob[pos_u] = rd_up(lec_hi - rd_dn(0.5 * u2_lo))
        if np.any(~pos_u):
            _, cdf_hi = iv_norm_cdf(-u_lo[~pos_u], -u_lo[~pos_u])
            log_tail_prob[~pos_u] = iv_log_up(cdf_hi)
        arg_t_hi = rd_up(sgn * xs_out + c_end_hi)
        b2_hi = rd_up(np.where(arg_t_hi >= 0.0, m_hi * arg_t_hi, m_lo * arg_t_hi))
        zone_logs_hi.append(rd_up(rd_up(b1_hi + b2_hi) + log_tail_prob))

    stack = np.vstack(zone_logs_hi)
    rm = np.max(stack, axis=0)
    S_hi = np.zeros(M)
    for row in stack:
        fin = np.isfinite(row)
        if np.any(fin):
            S_hi[fin] = rd_up(S_hi[fin] + iv_exp_up(rd_up(row[fin] - rm[fin])))
    lS_hi = iv_log_up(S_hi)
    psi_out_hi = rd_up(rd_up(rm + lS_hi) / m_lo)
    if only_zero:
        return float(psi_out_hi[0])
    return np.concatenate([psi_out_hi[:0:-1], psi_out_hi])


# ==============================================================================
# SECTION 6: EXACT O(h^2) HALF-CELL DENSITY ENVELOPES & MOMENT INTEGRATION
# ==============================================================================

def iv_sum_signed(alo, ahi):
    """100% rigorous sum of signed 1D interval arrays via Higham Thm 3.1 nonnegative split!"""
    alo = np.asarray(alo, dtype=np.float64)
    ahi = np.asarray(ahi, dtype=np.float64)
    lp, _ = iv_sum_nonneg(np.maximum(alo, 0.0), np.maximum(alo, 0.0))
    _, ln = iv_sum_nonneg(np.maximum(-alo, 0.0), np.maximum(-alo, 0.0))
    _, hp = iv_sum_nonneg(np.maximum(ahi, 0.0), np.maximum(ahi, 0.0))
    hn, _ = iv_sum_nonneg(np.maximum(-ahi, 0.0), np.maximum(-ahi, 0.0))
    return float(rd_dn(lp - ln)), float(rd_up(hp - hn))

def _iv_poly_int_0_hh(p0_l, p0_h, p1_l, p1_h, p2_l, p2_h, q0_l, q0_h, q1_l, q1_h, q2_l, q2_h, hh):
    """Exact outward-rounded integral int_0^hh (p0 + p1*u + p2*u^2)*(q0 + q1*u + q2*u^2) du!"""
    # c0 = p0*q0
    c0_l, c0_h = iv_mul(p0_l, p0_h, q0_l, q0_h)
    # c1 = p0*q1 + p1*q0
    a_l, a_h = iv_mul(p0_l, p0_h, q1_l, q1_h); b_l, b_h = iv_mul(p1_l, p1_h, q0_l, q0_h)
    c1_l, c1_h = iv_add(a_l, a_h, b_l, b_h)
    # c2 = p0*q2 + p1*q1 + p2*q0
    a_l, a_h = iv_mul(p0_l, p0_h, q2_l, q2_h); b_l, b_h = iv_mul(p1_l, p1_h, q1_l, q1_h)
    d_l, d_h = iv_mul(p2_l, p2_h, q0_l, q0_h)
    c2_l, c2_h = iv_add(a_l, a_h, b_l, b_h); c2_l, c2_h = iv_add(c2_l, c2_h, d_l, d_h)
    # c3 = p1*q2 + p2*q1
    a_l, a_h = iv_mul(p1_l, p1_h, q2_l, q2_h); b_l, b_h = iv_mul(p2_l, p2_h, q1_l, q1_h)
    c3_l, c3_h = iv_add(a_l, a_h, b_l, b_h)
    # c4 = p2*q2
    c4_l, c4_h = iv_mul(p2_l, p2_h, q2_l, q2_h)

    # Exact dyadic powers of hh: hh, hh^2, hh^3, hh^4, hh^5
    hh2 = hh * hh; hh3 = hh2 * hh; hh4 = hh2 * hh2; hh5 = hh4 * hh
    w0_l, w0_h = hh, hh
    w1_l, w1_h = 0.5 * hh2, 0.5 * hh2
    w2_l, w2_h = rd_dn(hh3 / 3.0), rd_up(hh3 / 3.0)
    w3_l, w3_h = 0.25 * hh4, 0.25 * hh4
    w4_l, w4_h = rd_dn(hh5 / 5.0), rd_up(hh5 / 5.0)

    t0_l, t0_h = iv_mul(c0_l, c0_h, w0_l, w0_h)
    t1_l, t1_h = iv_mul(c1_l, c1_h, w1_l, w1_h)
    t2_l, t2_h = iv_mul(c2_l, c2_h, w2_l, w2_h)
    t3_l, t3_h = iv_mul(c3_l, c3_h, w3_l, w3_h)
    t4_l, t4_h = iv_mul(c4_l, c4_h, w4_l, w4_h)
    s_l, s_h = iv_add(t0_l, t0_h, t1_l, t1_h)
    s_l, s_h = iv_add(s_l, s_h, t2_l, t2_h)
    s_l, s_h = iv_add(s_l, s_h, t3_l, t3_h)
    return iv_add(s_l, s_h, t4_l, t4_h)

def _iv_exp_lin_envelopes(a_lo, s_lo, a_hi, s_hi, hh):
    """Given a_lo + s_lo*u <= log p(u) <= a_hi + s_hi*u on u in [0, hh],
    returns strictly-nonnegative quadratic envelopes (p0_l, p1_l, p2_l) <= p(u) <= (p0_h, p1_h, p2_h)
    valid for ALL u in [0, hh], plus scalar interval [p_min, p_max] on [0, hh]!"""
    E_lo = iv_exp_dn(a_lo); E_hi = iv_exp_up(a_hi)
    am_l = rd_up(np.abs(s_lo) * hh); am_h = rd_up(np.abs(s_hi) * hh)
    assert float(np.max(am_l)) < 0.9 and float(np.max(am_h)) < 0.9, f"Half-cell log p slope too steep: {float(np.max(am_l))}, {float(np.max(am_h))}"
    c2_l = np.maximum(0.0, rd_dn(0.5 * rd_dn(1.0 - rd_up(am_l / 3.0))))
    c2_h = rd_up(0.5 * iv_exp_up(am_h))

    # Since u >= 0 on [0, hh]: p0_l + p1_l*u + p2_l*u^2 <= E_lo*(1 + s_lo*u + c2_l*s_lo^2*u^2) <= p(u)
    p0_l = E_lo
    p1_l = rd_dn(E_lo * s_lo)
    p2_l = np.maximum(0.0, rd_dn(E_lo * rd_dn(c2_l * rd_dn(s_lo * s_lo))))

    p0_h = E_hi
    p1_h = rd_up(E_hi * s_hi)
    p2_h = rd_up(E_hi * rd_up(c2_h * rd_up(s_hi * s_hi)))

    # Conservative max p on [0, hh]: exp(a_hi + max(0, s_hi)*hh)
    p_max = iv_exp_up(rd_up(a_hi + rd_up(np.maximum(0.0, s_hi) * hh)))
    return (p0_l, p1_l, p2_l), (p0_h, p1_h, p2_h), p_max

def build_halfcell_density_envelopes(xs_pos, h, psi_lo, psi_hi, px_lo, px_hi,
                                     lq_lo, lq_hi, lqp_lo, lqp_hi, m_lo, m_hi):
    """Build exact O(h^2) linear log-p and quadratic p envelopes on ALL right half-cells [x_l, x_l+hh]
    and left half-cells [x_l+hh, x_{l+1}] (parameterized by u = x_{l+1}-x in [0, hh]) for x >= 0!
    Inputs are arrays on x >= 0 (length M, xs_pos[0] = 0, xs_pos[-1] = X_max).
    Also returns exact outer tail bound (P_tail_hi, lam_lo, p_end_hi) for 2*int_{X_max}^inf p(x) dx!"""
    hh = 0.5 * h; h = 2.0 * hh
    dpsi_ch_lo, dpsi_ch_hi = iv_sub(psi_hi[1:], psi_hi[1:], psi_hi[:-1], psi_hi[:-1])
    spsi_ch_lo = rd_dn(dpsi_ch_lo / h); spsi_ch_hi = rd_up(dpsi_ch_hi / h)

    # Concave chords for ell = log q (LOWER): on [x_l, x_{l+1}]
    dlq_ch_lo, dlq_ch_hi = iv_sub(lq_lo[1:], lq_lo[1:], lq_lo[:-1], lq_lo[:-1])
    slq_ch_lo = rd_dn(dlq_ch_lo / h); slq_ch_hi = rd_up(dlq_ch_hi / h)

    # --- Right half-cells u = x - x_l in [0, hh] ---
    # log p = m*Psi + ell:
    # Lower: aR_lo = m*psi_lo[l] + lq_lo[l],   sR_lo = m*px_lo[l] + slq_ch_lo
    # Upper: aR_hi = m*psi_hi[l] + lq_hi[l],   sR_hi = m*spsi_ch_hi + lqp_hi[l]
    mp_l, mp_h = iv_mul(m_lo, m_hi, psi_lo[:-1], psi_hi[:-1])
    aR_lo = rd_dn(mp_l + lq_lo[:-1]); aR_hi = rd_up(mp_h + lq_hi[:-1])
    msR_lo, _ = iv_mul(m_lo, m_hi, px_lo[:-1], px_lo[:-1])
    _, msR_hi = iv_mul(m_lo, m_hi, spsi_ch_hi, spsi_ch_hi)
    sR_lo = rd_dn(msR_lo + slq_ch_lo)
    sR_hi = rd_up(msR_hi + lqp_hi[:-1])

    # --- Left half-cells u = x_{l+1} - x in [0, hh] ---
    # Lower: aL_lo = m*psi_lo[l+1] + lq_lo[l+1], sL_lo = -m*px_hi[l+1] - slq_ch_hi
    # Upper: aL_hi = m*psi_hi[l+1] + lq_hi[l+1], sL_hi = -m*spsi_ch_lo - lqp_lo[l+1]
    mp2_l, mp2_h = iv_mul(m_lo, m_hi, psi_lo[1:], psi_hi[1:])
    aL_lo = rd_dn(mp2_l + lq_lo[1:]); aL_hi = rd_up(mp2_h + lq_hi[1:])
    msL_lo, _ = iv_mul(m_lo, m_hi, -px_hi[1:], -px_hi[1:])
    _, msL_hi = iv_mul(m_lo, m_hi, -spsi_ch_lo, -spsi_ch_lo)
    sL_lo = rd_dn(msL_lo - slq_ch_hi)
    sL_hi = rd_up(msL_hi - lqp_lo[1:])

    pR_lo, pR_hi, pR_max = _iv_exp_lin_envelopes(aR_lo, sR_lo, aR_hi, sR_hi, hh)
    pL_lo, pL_hi, pL_max = _iv_exp_lin_envelopes(aL_lo, sL_lo, aL_hi, sL_hi, hh)

    # Outer tail |x| >= X_max: log p(x) <= log p_hi(X_max) - lam_lo * (x - X_max)
    # where lam_lo = -(m_hi + lqp_hi[-1]) > 0!
    lam_lo = rd_dn(-(rd_up(m_hi + lqp_hi[-1])))
    assert lam_lo > 0.5, f"Outer tail decay rate too small: lam_lo = {lam_lo}"
    _, mp_end_hi = iv_mul(m_lo, m_hi, psi_hi[-1], psi_hi[-1])
    lp_end_hi = rd_up(mp_end_hi + lq_hi[-1])
    p_end_hi = float(iv_exp_up(lp_end_hi))
    P_tail_hi = float(rd_up(rd_up(2.0 * p_end_hi) / lam_lo))  # factor 2 for +- tails!

    # Compute exact int_p = 2*int_0^{X_max} p(x) dx + tail!
    int_R_l, int_R_h = _iv_poly_int_0_hh(pR_lo[0], pR_hi[0], pR_lo[1], pR_hi[1], pR_lo[2], pR_hi[2],
                                         1.0, 1.0, 0.0, 0.0, 0.0, 0.0, hh)
    int_L_l, int_L_h = _iv_poly_int_0_hh(pL_lo[0], pL_hi[0], pL_lo[1], pL_hi[1], pL_lo[2], pL_hi[2],
                                         1.0, 1.0, 0.0, 0.0, 0.0, 0.0, hh)
    sR_l, sR_h = iv_sum_nonneg(np.maximum(0.0, int_R_l), np.maximum(0.0, int_R_h))
    sL_l, sL_h = iv_sum_nonneg(np.maximum(0.0, int_L_l), np.maximum(0.0, int_L_h))
    int_p_lo = float(rd_dn(2.0 * rd_dn(sR_l + sL_l)))
    int_p_hi = float(rd_up(rd_up(2.0 * rd_up(sR_h + sL_h)) + P_tail_hi))

    return {
        'pR_lo': pR_lo, 'pR_hi': pR_hi, 'pR_max': pR_max,
        'pL_lo': pL_lo, 'pL_hi': pL_hi, 'pL_max': pL_max,
        'aR_lo': aR_lo, 'sR_lo': sR_lo, 'aR_hi': aR_hi, 'sR_hi': sR_hi,
        'aL_lo': aL_lo, 'sL_lo': sL_lo, 'aL_hi': aL_hi, 'sL_hi': sL_hi,
        'lam_lo': float(lam_lo), 'p_end_hi': p_end_hi, 'P_tail_hi': P_tail_hi,
        'int_p_lo': int_p_lo, 'int_p_hi': int_p_hi, 'hh': hh,
        'spsi_ch_lo': spsi_ch_lo, 'spsi_ch_hi': spsi_ch_hi,
    }

def _iv_integrate_centered_half(p_lo, p_hi, p_max, q0_l, q1_l, q2_l, q0_h, q1_h, q2_h, hh):
    """Integrate p(u) * (g(u) - c0) on u in [0, hh] given quadratic envelopes for p >= 0 and (g - c0)!"""
    # Conservative range of q_lo(u) and q_hi(u) on u in [0, hh]:
    # q(u) = q0 + q1*u + q2*u^2: min >= q0 + min(0, q1*hh) + min(0, q2*hh^2), max <= q0 + max(0, q1*hh) + max(0, q2*hh^2)
    hh2 = hh * hh
    ql_min = rd_dn(rd_dn(q0_l + np.minimum(0.0, rd_dn(q1_l * hh))) + np.minimum(0.0, rd_dn(q2_l * hh2)))
    qh_max = rd_up(rd_up(q0_h + np.maximum(0.0, rd_up(q1_h * hh))) + np.maximum(0.0, rd_up(q2_h * hh2)))

    out_lo = np.empty_like(q0_l); out_hi = np.empty_like(q0_h)
    pos = ql_min >= 0.0
    neg = qh_max <= 0.0
    cross = ~(pos | neg)

    if np.any(pos):
        lo, _ = _iv_poly_int_0_hh(p_lo[0][pos], p_lo[0][pos], p_lo[1][pos], p_lo[1][pos], p_lo[2][pos], p_lo[2][pos],
                                  q0_l[pos], q0_l[pos], q1_l[pos], q1_l[pos], q2_l[pos], q2_l[pos], hh)
        _, hi = _iv_poly_int_0_hh(p_hi[0][pos], p_hi[0][pos], p_hi[1][pos], p_hi[1][pos], p_hi[2][pos], p_hi[2][pos],
                                  q0_h[pos], q0_h[pos], q1_h[pos], q1_h[pos], q2_h[pos], q2_h[pos], hh)
        out_lo[pos] = lo; out_hi[pos] = hi
    if np.any(neg):
        lo, _ = _iv_poly_int_0_hh(p_hi[0][neg], p_hi[0][neg], p_hi[1][neg], p_hi[1][neg], p_hi[2][neg], p_hi[2][neg],
                                  q0_l[neg], q0_l[neg], q1_l[neg], q1_l[neg], q2_l[neg], q2_l[neg], hh)
        _, hi = _iv_poly_int_0_hh(p_lo[0][neg], p_lo[0][neg], p_lo[1][neg], p_lo[1][neg], p_lo[2][neg], p_lo[2][neg],
                                  q0_h[neg], q0_h[neg], q1_h[neg], q1_h[neg], q2_h[neg], q2_h[neg], hh)
        out_lo[neg] = lo; out_hi[neg] = hi
    if np.any(cross):
        # p in [0, p_max], q in [ql_min, qh_max] (with ql_min < 0 < qh_max!)
        pm = p_max[cross]
        out_lo[cross] = rd_dn(rd_dn(pm * np.minimum(0.0, ql_min[cross])) * hh)
        out_hi[cross] = rd_up(rd_up(pm * np.maximum(0.0, qh_max[cross])) * hh)
    return out_lo, out_hi

def _opt_center_c0(env, g_vals, target_side='hi'):
    """Choose exact float64 centering constant c0 minimizing bound gap on E[g(X)] = c0 + E[g(X) - c0]!
    Any float64 c0 is 100% mathematically sound because int_{-inf}^{inf} p(x) dx == 1 exactly!"""
    hh = env['hh']
    # Approximate density width weight per cell on x >= 0 (doubled for symmetry):
    w_diff = np.maximum(0.0, (env['pR_hi'][0] - env['pR_lo'][0]) + (env['pL_hi'][0] - env['pL_lo'][0])) * (2.0 * hh)
    tot_w = float(np.sum(w_diff))
    if tot_w <= 0.0:
        p_w = (env['pR_lo'][0] + env['pL_lo'][0]) * (2.0 * hh)
        return float(np.sum(p_w * g_vals) / max(1e-30, float(np.sum(p_w))))
    order = np.argsort(g_vals)
    g_s = g_vals[order]; w_s = w_diff[order]
    cw = np.cumsum(w_s)
    # For h_hi: optimal quantile has sum_{g >= c} w_diff = 1 - int_p_lo => sum_{g < c} w_diff = int_p_hi - 1!
    # Wait: int_p_hi - int_p_lo == tot_w, so frac = (int_p_hi - 1) / tot_w for 'hi', and (1 - int_p_lo) / tot_w for 'lo'!
    if target_side == 'hi':
        frac = min(0.99, max(0.01, (env['int_p_hi'] - 1.0) / max(1e-30, env['int_p_hi'] - env['int_p_lo'])))
    else:
        frac = min(0.99, max(0.01, (1.0 - env['int_p_lo']) / max(1e-30, env['int_p_hi'] - env['int_p_lo'])))
    idx = int(np.searchsorted(cw, frac * tot_w))
    idx = min(len(g_s) - 1, max(0, idx))
    return float(g_s[idx])

def iv_expect_h_cell(env, px_lo, px_hi, m2_cell, M2_cell, target_side='lo'):
    """100% rigorous centered O(h^2) enclosure [h_lo, h_hi] of E[Psi'(X)^2]!
    Inputs px_lo, px_hi on xs_pos (length M), m2_cell, M2_cell >= 0 on cells [x_l, x_{l+1}] (length M-1)."""
    hh = env['hh']
    px_m = 0.5 * (px_lo[:-1] + px_hi[1:])
    c0 = min(1.0, max(0.0, _opt_center_c0(env, px_m * px_m, target_side=target_side)))

    # Right half u in [0, hh]: 0 <= px_lo[l] + m2*u <= px(x_l+u) <= px_hi[l] + M2*u
    # Square: q_lo = px_lo^2 - c0 + (2*px_lo*m2)*u + (m2^2)*u^2; q_hi = px_hi^2 - c0 + (2*px_hi*M2)*u + (M2^2)*u^2!
    aRl = px_lo[:-1]; aRh = px_hi[:-1]
    qR0_l = rd_dn(rd_dn(aRl * aRl) - c0); qR1_l = rd_dn(rd_dn(2.0 * aRl) * m2_cell); qR2_l = rd_dn(m2_cell * m2_cell)
    qR0_h = rd_up(rd_up(aRh * aRh) - c0); qR1_h = rd_up(rd_up(2.0 * aRh) * M2_cell); qR2_h = rd_up(M2_cell * M2_cell)

    # Left half u = x_{l+1} - x in [0, hh]:
    # Upper: px <= px_hi[l+1] - m2*u (check >= 0? On x >= 0, px(x) >= 0 so if px_hi[l+1] - m2*hh >= 0, square directly!
    # Wait: even if px_hi[l+1] - m2*u could be slightly < 0 near x=0, (px_hi - m2*u)^2 >= 0 is STILL an upper bound on px^2
    # AS LONG AS px_hi - m2*u >= px(x) >= 0, WHICH IS ALWAYS TRUE because px(x) = px(x_{l+1}) - int_x^{x_{l+1}} px'' <= px_hi[l+1] - m2*u!
    # So px_hi[l+1] - m2*u >= px(x) >= 0 ALWAYS!!
    # For LOWER: px(x) >= max(0, px_lo[l+1] - M2*u). Where px_lo[l+1] - M2*hh >= 0, square directly!
    # Where px_lo[l+1] - M2*hh < 0 (only cell l=0!), use 0 <= px(x)^2!)
    aLl = px_lo[1:]; aLh = px_hi[1:]
    pos_L = rd_dn(aLl - rd_up(M2_cell * hh)) >= 0.0
    qL0_l = np.where(pos_L, rd_dn(rd_dn(aLl * aLl) - c0), -c0)
    qL1_l = np.where(pos_L, rd_dn(-rd_up(rd_up(2.0 * aLl) * M2_cell)), 0.0)
    qL2_l = np.where(pos_L, rd_dn(M2_cell * M2_cell), 0.0)
    qL0_h = rd_up(rd_up(aLh * aLh) - c0)
    qL1_h = rd_up(-rd_dn(rd_dn(2.0 * aLh) * m2_cell))
    qL2_h = rd_up(m2_cell * m2_cell)

    iR_l, iR_h = _iv_integrate_centered_half(env['pR_lo'], env['pR_hi'], env['pR_max'], qR0_l, qR1_l, qR2_l, qR0_h, qR1_h, qR2_h, hh)
    iL_l, iL_h = _iv_integrate_centered_half(env['pL_lo'], env['pL_hi'], env['pL_max'], qL0_l, qL1_l, qL2_l, qL0_h, qL1_h, qL2_h, hh)
    sR_l, sR_h = iv_sum_signed(iR_l, iR_h)
    sL_l, sL_h = iv_sum_signed(iL_l, iL_h)
    bulk_l = rd_dn(2.0 * rd_dn(sR_l + sL_l))
    bulk_h = rd_up(2.0 * rd_up(sR_h + sL_h))

    # Exact outer tail |x| >= X_max: px^2 in [0, 1] => px^2 - c0 in [-c0, 1 - c0]
    tail_l = rd_dn(-c0 * env['P_tail_hi'])
    tail_h = rd_up(rd_up(1.0 - c0) * env['P_tail_hi'])
    return float(rd_dn(c0 + rd_dn(bulk_l + tail_l))), float(rd_up(c0 + rd_up(bulk_h + tail_h)))

def iv_expect_h_cell_chord(env, px_lo, px_hi, L3_cell, target_side='hi'):
    """100% rigorous centered O(h^2) enclosure [h_lo, h_hi] of E[Psi'(X)^2] using exact linear chord
    with 3rd-derivative bound |Psi'''(x)| <= L3_cell on each cell [x_l, x_{l+1}]!
    Zero mixing of lo/hi in chord slope, zero O(h) error!"""
    hh = env['hh']; h = 2.0 * hh
    eps3 = rd_up(rd_up(h * h / 8.0) * L3_cell)

    px_m = 0.5 * (px_lo[:-1] + px_hi[1:])
    c0 = min(1.0, max(0.0, _opt_center_c0(env, px_m * px_m, target_side=target_side)))

    # Chord slopes on lower & upper endpoints (purely monotone -> zero lo/hi mixing!)
    dl_lo, dl_hi = iv_sub(px_lo[1:], px_lo[1:], px_lo[:-1], px_lo[:-1])
    sl_dn = rd_dn(dl_lo / h); sl_up = rd_up(dl_hi / h)
    dh_lo, dh_hi = iv_sub(px_hi[1:], px_hi[1:], px_hi[:-1], px_hi[:-1])
    sh_dn = rd_dn(dh_lo / h); sh_up = rd_up(dh_hi / h)

    # Right half u in [0, hh]:
    # Lower: aR_l + sl_dn*u <= Psi'(x_l+u), where aR_l = px_lo[l] - eps3
    # Upper: Psi'(x_l+u) <= aR_h + sh_up*u, where aR_h = px_hi[l] + eps3
    aR_l = rd_dn(px_lo[:-1] - eps3)
    aR_h = rd_up(px_hi[:-1] + eps3)
    # Guard nonnegative for squaring lower bound (only cell 0 near x=0 can have aR_l < 0!)
    pos_R = (aR_l >= 0.0) & (rd_dn(aR_l + np.minimum(0.0, rd_dn(sl_dn * hh))) >= 0.0)
    qR0_l = np.where(pos_R, rd_dn(rd_dn(aR_l * aR_l) - c0), -c0)
    qR1_l = np.where(pos_R, rd_dn(rd_dn(2.0 * aR_l) * sl_dn), 0.0)
    qR2_l = np.where(pos_R, np.maximum(0.0, rd_dn(sl_dn * sl_dn)), 0.0)
    # Upper: aR_h >= px_hi[l] >= 0 and aR_h + sh_up*u >= Psi'(x) >= 0 ALWAYS!
    qR0_h = rd_up(rd_up(aR_h * aR_h) - c0)
    qR1_h = rd_up(rd_up(2.0 * aR_h) * sh_up)
    qR2_h = rd_up(sh_up * sh_up)

    # Left half u = x_{l+1} - x in [0, hh]:
    # Lower: aL_l - sl_up*u <= Psi'(x_{l+1}-u), where aL_l = px_lo[l+1] - eps3
    # Upper: Psi'(x_{l+1}-u) <= aL_h - sh_dn*u, where aL_h = px_hi[l+1] + eps3
    aL_l = rd_dn(px_lo[1:] - eps3)
    aL_h = rd_up(px_hi[1:] + eps3)
    pos_L = (aL_l >= 0.0) & (rd_dn(aL_l - np.maximum(0.0, rd_up(sl_up * hh))) >= 0.0)
    qL0_l = np.where(pos_L, rd_dn(rd_dn(aL_l * aL_l) - c0), -c0)
    qL1_l = np.where(pos_L, rd_dn(-rd_up(rd_up(2.0 * aL_l) * sl_up)), 0.0)
    qL2_l = np.where(pos_L, np.maximum(0.0, rd_dn(sl_up * sl_up)), 0.0)
    qL0_h = rd_up(rd_up(aL_h * aL_h) - c0)
    qL1_h = rd_up(-rd_dn(rd_dn(2.0 * aL_h) * sh_dn))
    qL2_h = rd_up(sh_dn * sh_dn)

    iR_l, iR_h = _iv_integrate_centered_half(env['pR_lo'], env['pR_hi'], env['pR_max'], qR0_l, qR1_l, qR2_l, qR0_h, qR1_h, qR2_h, hh)
    iL_l, iL_h = _iv_integrate_centered_half(env['pL_lo'], env['pL_hi'], env['pL_max'], qL0_l, qL1_l, qL2_l, qL0_h, qL1_h, qL2_h, hh)
    sR_l, sR_h = iv_sum_signed(iR_l, iR_h)
    sL_l, sL_h = iv_sum_signed(iL_l, iL_h)
    bulk_l = rd_dn(2.0 * rd_dn(sR_l + sL_l))
    bulk_h = rd_up(2.0 * rd_up(sR_h + sL_h))

    tail_l = rd_dn(-c0 * env['P_tail_hi'])
    tail_h = rd_up(rd_up(1.0 - c0) * env['P_tail_hi'])
    return float(rd_dn(c0 + rd_dn(bulk_l + tail_l))), float(rd_up(c0 + rd_up(bulk_h + tail_h)))

def iv_expect_F_last_cell(env, xs_pos, psi_lo, psi_hi, px_lo, px_hi, m2_cell, M2_cell):
    """100% rigorous centered O(h^2) enclosure [F_lo, F_hi] of F(t_{k-1}) = E[X*Psi' - 2*Psi]!"""
    hh = env['hh']; X_max = float(xs_pos[-1])
    g_m = 0.5 * (xs_pos[:-1]*px_lo[:-1] - 2.0*psi_hi[:-1] + xs_pos[1:]*px_hi[1:] - 2.0*psi_lo[1:])
    c0 = _opt_center_c0(env, g_m, target_side='lo')

    # Right half x = x_l + u, u in [0, hh]:
    # x*px in [(x_l + u)*(px_lo[l] + m2*u), (x_l + u)*(px_hi[l] + M2*u)]
    # -2*Psi in [-2*(psi_hi[l] + spsi_ch_hi*u), -2*(psi_lo[l] + px_lo[l]*u)]
    xl = xs_pos[:-1]; aRl = px_lo[:-1]; aRh = px_hi[:-1]
    qR0_l = rd_dn(rd_dn(rd_dn(xl * aRl) - rd_up(2.0 * psi_hi[:-1])) - c0)
    qR1_l = rd_dn(rd_dn(aRl + rd_dn(xl * m2_cell)) - rd_up(2.0 * env['spsi_ch_hi']))
    qR2_l = m2_cell

    qR0_h = rd_up(rd_up(rd_up(xl * aRh) - rd_dn(2.0 * psi_lo[:-1])) - c0)
    qR1_h = rd_up(rd_up(aRh + rd_up(xl * M2_cell)) - rd_dn(2.0 * aRl))
    qR2_h = M2_cell

    # Left half x = x_{l+1} - u, u in [0, hh]:
    # px in [px_lo[l+1] - M2*u, px_hi[l+1] - m2*u] (note even if px_lo - M2*u < 0 on cell 0, x >= 0 so x*(px_lo - M2*u) <= x*px ALWAYS!)
    # (x_{l+1} - u)*(px_lo[l+1] - M2*u) = x_{l+1}*px_lo - (px_lo + x_{l+1}*M2)*u + M2*u^2
    # -2*Psi in [-2*(psi_hi[l+1] - spsi_ch_lo*u), -2*(psi_lo[l+1] - px_hi[l+1]*u)]
    xr = xs_pos[1:]; aLl = px_lo[1:]; aLh = px_hi[1:]
    qL0_l = rd_dn(rd_dn(rd_dn(xr * aLl) - rd_up(2.0 * psi_hi[1:])) - c0)
    qL1_l = rd_dn(rd_dn(2.0 * env['spsi_ch_lo']) - rd_up(aLl + rd_up(xr * M2_cell)))
    qL2_l = M2_cell

    qL0_h = rd_up(rd_up(rd_up(xr * aLh) - rd_dn(2.0 * psi_lo[1:])) - c0)
    qL1_h = rd_up(rd_up(2.0 * aLh) - rd_dn(aLh + rd_dn(xr * m2_cell)))
    qL2_h = m2_cell

    iR_l, iR_h = _iv_integrate_centered_half(env['pR_lo'], env['pR_hi'], env['pR_max'], qR0_l, qR1_l, qR2_l, qR0_h, qR1_h, qR2_h, hh)
    iL_l, iL_h = _iv_integrate_centered_half(env['pL_lo'], env['pL_hi'], env['pL_max'], qL0_l, qL1_l, qL2_l, qL0_h, qL1_h, qL2_h, hh)
    sR_l, sR_h = iv_sum_signed(iR_l, iR_h)
    sL_l, sL_h = iv_sum_signed(iL_l, iL_h)
    bulk_l = rd_dn(2.0 * rd_dn(sR_l + sL_l))
    bulk_h = rd_up(2.0 * rd_up(sR_h + sL_h))

    # Exact outer tail |x| >= X_max: |x*px - 2*Psi - c0| <= A_t + B_t * (x - X_max)
    # x*px in [0, X_max + t], Psi in [psi_lo[-1], psi_hi[-1] + t]
    # => g - c0 in [-2*psi_hi[-1] - c0 - 2*t,  X_max - 2*psi_lo[-1] - c0 + t]
    A_t = max(abs(float(rd_dn(-rd_up(2.0 * psi_hi[-1]) - c0))), abs(float(rd_up(rd_up(X_max - rd_dn(2.0 * psi_lo[-1])) - c0))))
    B_t = 2.0
    lam_lo = env['lam_lo']
    # int_0^inf 2*p_end_hi * (A_t + B_t*t) * exp(-lam*t) dt = 2*p_end_hi*(A_t/lam + B_t/lam^2)
    tail_rad = float(rd_up(rd_up(2.0 * env['p_end_hi']) * rd_up(rd_up(A_t / lam_lo) + rd_up(B_t / rd_dn(lam_lo * lam_lo)))))
    return float(rd_dn(c0 + rd_dn(bulk_l - tail_rad))), float(rd_up(c0 + rd_up(bulk_h + tail_rad)))

def iv_expect_A_last_cell(env, xs_pos, D_last_lo, D_last_hi, m_last_lo, m_last_hi, lq_lo_pos=None, lq_hi_pos=None, lqp_lo_pos=None, lqp_hi_pos=None):
    """100% rigorous O(h^2) sub-cell chord enclosure [A_lo, A_hi] of A(t_{k-1}) = E[Psi''(t_{k-1}, X)]!
    If lq_lo_pos/lq_hi_pos/lqp_lo_pos/lqp_hi_pos are provided, subdivides x <= 0.4 by 4x per half-cell
    using exact closed-form Psi(t_{k-1}, x) (cutting m_last*Psi''*du^2 density gap by 16x!)."""
    hh = env['hh']; h = 2.0 * hh
    M = len(xs_pos)

    def _eval_Z4(xa, xb):
        _, _, _, px_h, _, pxx_h = iv_exact_last_step_interval(xa, xb, D_last_lo, D_last_hi, m_last_lo, m_last_hi)
        sD_l, sD_h = iv_sqrt(D_last_lo, D_last_hi)
        msD_l, _ = iv_mul_pos(m_last_lo, m_last_hi, sD_l, sD_h)
        z1_lo = rd_dn(rd_dn(xa / sD_h) + msD_l)
        P1_lo, _ = iv_norm_cdf(z1_lo, z1_lo)
        S_hi = rd_up(rd_up(rd_up(2.0 * INV_SQRT2PI_UP / sD_l) * iv_exp_up(-rd_dn(0.5 * rd_dn(z1_lo * z1_lo)))) / P1_lo)
        invD_hi = rd_up(1.0 / D_last_lo)
        txD_hi = rd_up(rd_up(xb * invD_hi) + rd_up(m_last_hi * px_h))
        W_hi = rd_up(rd_up(rd_up(2.0 * m_last_hi) * rd_up(px_h * pxx_h)) + rd_up(S_hi * txD_hi))
        return rd_up(
            rd_up(rd_up(2.0 * m_last_hi) * rd_up(pxx_h * pxx_h))
            + rd_up(
                rd_up(rd_up(2.0 * m_last_hi) * rd_up(px_h * W_hi))
                + rd_up(S_hi * np.maximum(rd_up(txD_hi * txD_hi), rd_up(invD_hi + rd_up(m_last_hi * pxx_h))))
            )
        )

    def _int_pos_block(p_lo, p_hi, q0_l, q1_l, q0_h, q1_h, du):
        _, hi = _iv_poly_int_0_hh(p_hi[0], p_hi[0], p_hi[1], p_hi[1], p_hi[2], p_hi[2],
                                  q0_h, q0_h, q1_h, q1_h, 0.0, 0.0, du)
        ql_min = rd_dn(q0_l + np.minimum(0.0, rd_dn(q1_l * du)))
        pos = ql_min >= 0.0
        lo = np.zeros_like(q0_l)
        if np.any(pos):
            l_p, _ = _iv_poly_int_0_hh(p_lo[0][pos], p_lo[0][pos], p_lo[1][pos], p_lo[1][pos], p_lo[2][pos], p_lo[2][pos],
                                       q0_l[pos], q0_l[pos], q1_l[pos], q1_l[pos], 0.0, 0.0, du)
            lo[pos] = np.maximum(0.0, l_p)
        return lo, np.maximum(0.0, hi)

    lo_parts = []; hi_parts = []
    if lq_lo_pos is not None:
        idx_cut = min(M - 1, int(round(0.4 / h)))
    else:
        idx_cut = 0

    # Part 1: Refined 8x-per-cell (du = h / 8 = hh / 4) exact closed-form Psi on [0, idx_cut * h]!
    if idx_cut > 0:
        n_sub = 8  # exact power of 2!
        du = h / n_sub
        x_sub = np.arange(0, idx_cut * n_sub + 1, dtype=np.float64) * du
        psi_sl, psi_sh, px_sl, px_sh, v_sl, v_sh = iv_exact_last_step_full(x_sub, D_last_lo, D_last_hi, m_last_lo, m_last_hi)
        Z4_s = _eval_Z4(x_sub[:-1], x_sub[1:])
        eps4_s = rd_up(rd_up(0.125 * du * du) * Z4_s)

        # Exact concave ell lower chord and upper tangent on each parent h-cell [x_l, x_{l+1}]!
        cell_idx = np.repeat(np.arange(idx_cut), n_sub)
        sub_k = np.tile(np.arange(n_sub), idx_cut)
        off_l = sub_k * du  # exact offset from cell start x_l (in [0, h - du])
        off_r = (n_sub - sub_k) * du  # distance from cell end x_{l+1} (in [du, h])

        # Lower chord of concave ell on [x_l, x_{l+1}]: ell(x_l + t) >= ell_lo[l] + slq_lo*t (valid for ALL t in [0, h]!)
        dlq_lo, dlq_hi = iv_sub(lq_lo_pos[1:idx_cut+1], lq_lo_pos[1:idx_cut+1], lq_lo_pos[:idx_cut], lq_lo_pos[:idx_cut])
        slq_lo = rd_dn(dlq_lo / h)
        ell_a_lo = rd_dn(lq_lo_pos[cell_idx] + rd_dn(slq_lo[cell_idx] * off_l))
        s_ell_lo = slq_lo[cell_idx]

        # Upper tangent of concave ell: on right half (sub_k < 4), tangent from x_l (slope lqp_hi[l]);
        # on left half (sub_k >= 4), tangent from x_{l+1} (slope lqp_lo[l+1], evaluated at x = x_{l+1} - (off_r - u)!)
        is_rh = sub_k < (n_sub // 2)
        ell_a_hi = np.where(
            is_rh,
            rd_up(lq_hi_pos[cell_idx] + rd_up(lqp_hi_pos[cell_idx] * off_l)),
            rd_up(lq_hi_pos[cell_idx + 1] - rd_dn(lqp_lo_pos[cell_idx + 1] * off_r))
        )
        s_ell_hi = np.where(is_rh, lqp_hi_pos[cell_idx], lqp_lo_pos[cell_idx + 1])

        # Convex m*Psi: lower tangent at x_sub[:-1], upper chord on [x_sub[:-1], x_sub[1:]]
        mp_l, mp_h = iv_mul(m_last_lo, m_last_hi, psi_sl[:-1], psi_sh[:-1])
        s_mp_lo = rd_dn(m_last_lo * px_sl[:-1])
        s_mp_hi = rd_up(m_last_hi * rd_up(rd_up(psi_sh[1:] - psi_sh[:-1]) / du))

        a_lo = rd_dn(mp_l + ell_a_lo); s_lo = rd_dn(s_mp_lo + s_ell_lo)
        a_hi = rd_up(mp_h + ell_a_hi); s_hi = rd_up(s_mp_hi + s_ell_hi)
        p_sub_lo, p_sub_hi, _ = _iv_exp_lin_envelopes(a_lo, s_lo, a_hi, s_hi, du)

        q0_l = rd_dn(v_sl[:-1] - eps4_s); q1_l = rd_dn(rd_dn(v_sl[1:] - v_sl[:-1]) / du)
        q0_h = rd_up(v_sh[:-1] + eps4_s); q1_h = rd_up(rd_up(v_sh[1:] - v_sh[:-1]) / du)
        i_l, i_h = _int_pos_block(p_sub_lo, p_sub_hi, q0_l, q1_l, q0_h, q1_h, du)
        lo_parts.append(i_l); hi_parts.append(i_h)
        v0_hi_tail = float(v_sh[0])
    else:
        v0_hi_tail = None

    # Part 2: Standard half-cells on [idx_cut * h, X_max]
    if idx_cut < M - 1:
        x_half = np.arange(2 * idx_cut, 2 * M - 1, dtype=np.float64) * hh
        _, _, _, _, v_lo, v_hi = iv_exact_last_step_full(x_half, D_last_lo, D_last_hi, m_last_lo, m_last_hi)
        if v0_hi_tail is None:
            v0_hi_tail = float(v_hi[0])
        Z4_hi = _eval_Z4(x_half[:-1], x_half[1:])
        eps4 = rd_up(rd_up(0.125 * hh * hh) * Z4_hi)

        vR0_l, vR1_l = v_lo[0::2][:-1], v_lo[1::2]
        vR0_h, vR1_h = v_hi[0::2][:-1], v_hi[1::2]
        epsR = eps4[0::2]
        qR0_l = rd_dn(vR0_l - epsR); qR1_l = rd_dn(rd_dn(vR1_l - vR0_l) / hh)
        qR0_h = rd_up(vR0_h + epsR); qR1_h = rd_up(rd_up(vR1_h - vR0_h) / hh)

        vL0_l, vL1_l = v_lo[2::2], v_lo[1::2]
        vL0_h, vL1_h = v_hi[2::2], v_hi[1::2]
        epsL = eps4[1::2]
        qL0_l = rd_dn(vL0_l - epsL); qL1_l = rd_dn(rd_dn(vL1_l - vL0_l) / hh)
        qL0_h = rd_up(vL0_h + epsL); qL1_h = rd_up(rd_up(vL1_h - vL0_h) / hh)

        slc = slice(idx_cut, M - 1)
        pR_lo_s = tuple(a[slc] for a in env['pR_lo']); pR_hi_s = tuple(a[slc] for a in env['pR_hi'])
        pL_lo_s = tuple(a[slc] for a in env['pL_lo']); pL_hi_s = tuple(a[slc] for a in env['pL_hi'])
        iR_l, iR_h = _int_pos_block(pR_lo_s, pR_hi_s, qR0_l, qR1_l, qR0_h, qR1_h, hh)
        iL_l, iL_h = _int_pos_block(pL_lo_s, pL_hi_s, qL0_l, qL1_l, qL0_h, qL1_h, hh)
        lo_parts.extend([iR_l, iL_l]); hi_parts.extend([iR_h, iL_h])

    s_l, s_h = iv_sum_nonneg(np.concatenate(lo_parts), np.concatenate(hi_parts))
    tail_hi = float(rd_up(env['P_tail_hi'] * v0_hi_tail))
    return float(rd_dn(2.0 * s_l)), float(rd_up(rd_up(2.0 * s_h) + tail_hi))


def iv_expect_h_last_cell(env, xs_pos, px_lo, px_hi, D_last_lo, D_last_hi, m_last_lo, m_last_hi,
                          lq_lo_pos, lq_hi_pos, lqp_lo_pos, lqp_hi_pos, m2_cell, M2_cell):
    """100% rigorous ultra-tight [h_lo, h_hi] of h(t_{k-1}) = 1 - E[1 - Psi'(t_{k-1}, X)^2]!
    Subdivides x <= 0.4 by 8x per cell using exact closed-form Psi(t_{k-1}, x) (cutting w_h(t_{k-1}) by 25x!)."""
    hh = env['hh']; h = 2.0 * hh
    M = len(xs_pos)
    idx_cut = min(M - 1, int(round(0.4 / h)))
    lo_parts = []; hi_parts = []

    # Part 1: 8x-subdivided exact closed-form on [0, idx_cut * h]
    if idx_cut > 0:
        n_sub = 8; du = h / n_sub
        x_sub = np.arange(0, idx_cut * n_sub + 1, dtype=np.float64) * du
        psi_sl, psi_sh, px_sl, px_sh, _, _ = iv_exact_last_step_full(x_sub, D_last_lo, D_last_hi, m_last_lo, m_last_hi)
        _, _, _, _, m2_s, M2_s = iv_exact_last_step_interval(x_sub[:-1], x_sub[1:], D_last_lo, D_last_hi, m_last_lo, m_last_hi)

        cell_idx = np.repeat(np.arange(idx_cut), n_sub)
        sub_k = np.tile(np.arange(n_sub), idx_cut)
        off_l = sub_k * du; off_r = (n_sub - sub_k) * du

        dlq_lo, _ = iv_sub(lq_lo_pos[1:idx_cut+1], lq_lo_pos[1:idx_cut+1], lq_lo_pos[:idx_cut], lq_lo_pos[:idx_cut])
        slq_lo = rd_dn(dlq_lo / h)
        ell_a_lo = rd_dn(lq_lo_pos[cell_idx] + rd_dn(slq_lo[cell_idx] * off_l))
        s_ell_lo = slq_lo[cell_idx]

        is_rh = sub_k < (n_sub // 2)
        ell_a_hi = np.where(
            is_rh,
            rd_up(lq_hi_pos[cell_idx] + rd_up(lqp_hi_pos[cell_idx] * off_l)),
            rd_up(lq_hi_pos[cell_idx + 1] - rd_dn(lqp_lo_pos[cell_idx + 1] * off_r))
        )
        s_ell_hi = np.where(is_rh, lqp_hi_pos[cell_idx], lqp_lo_pos[cell_idx + 1])

        mp_l, mp_h = iv_mul(m_last_lo, m_last_hi, psi_sl[:-1], psi_sh[:-1])
        s_mp_lo = rd_dn(m_last_lo * px_sl[:-1])
        s_mp_hi = rd_up(m_last_hi * rd_up(rd_up(psi_sh[1:] - psi_sh[:-1]) / du))

        a_lo = rd_dn(mp_l + ell_a_lo); s_lo = rd_dn(s_mp_lo + s_ell_lo)
        a_hi = rd_up(mp_h + ell_a_hi); s_hi = rd_up(s_mp_hi + s_ell_hi)
        p_sub_lo, p_sub_hi, _ = _iv_exp_lin_envelopes(a_lo, s_lo, a_hi, s_hi, du)

        # Upper bound on 1 - px(x_a + u)^2 >= 0: 1 - (px_sl + m2_s*u)^2!
        al = px_sl[:-1]; ah = px_sh[:-1]
        q0_h = np.maximum(0.0, rd_up(1.0 - rd_dn(al * al)))
        q1_h = rd_up(-rd_dn(rd_dn(2.0 * al) * m2_s))
        q2_h = rd_up(-rd_dn(m2_s * m2_s))
        _, i_h = _iv_poly_int_0_hh(p_sub_hi[0], p_sub_hi[0], p_sub_hi[1], p_sub_hi[1], p_sub_hi[2], p_sub_hi[2],
                                   q0_h, q0_h, q1_h, q1_h, q2_h, q2_h, du)
        # Lower bound on 1 - px(x_a + u)^2: valid where 1 - (ah + M2_s*du)^2 >= 0!
        px_end_h = rd_up(ah + rd_up(M2_s * du))
        pos_l = rd_dn(1.0 - rd_up(px_end_h * px_end_h)) >= 0.0
        i_l = np.zeros_like(q0_h)
        if np.any(pos_l):
            q0_l = rd_dn(1.0 - rd_up(ah[pos_l] * ah[pos_l]))
            q1_l = rd_dn(-rd_up(rd_up(2.0 * ah[pos_l]) * M2_s[pos_l]))
            q2_l = rd_dn(-rd_up(M2_s[pos_l] * M2_s[pos_l]))
            l_p, _ = _iv_poly_int_0_hh(p_sub_lo[0][pos_l], p_sub_lo[0][pos_l], p_sub_lo[1][pos_l], p_sub_lo[1][pos_l], p_sub_lo[2][pos_l], p_sub_lo[2][pos_l],
                                       q0_l, q0_l, q1_l, q1_l, q2_l, q2_l, du)
            i_l[pos_l] = np.maximum(0.0, l_p)
        lo_parts.append(i_l); hi_parts.append(np.maximum(0.0, i_h))

    # Part 2: Standard half-cells on [idx_cut * h, X_max] (where 1 - px^2 < 1e-6!)
    if idx_cut < M - 1:
        slc = slice(idx_cut, M - 1)
        m2s = m2_cell[slc]; M2s = M2_cell[slc]
        pR_lo_s = tuple(a[slc] for a in env['pR_lo']); pR_hi_s = tuple(a[slc] for a in env['pR_hi'])
        pL_lo_s = tuple(a[slc] for a in env['pL_lo']); pL_hi_s = tuple(a[slc] for a in env['pL_hi'])

        # Right half u in [0, hh]: px >= px_lo[l] + m2*u => 1 - px^2 <= 1 - (px_lo[l] + m2*u)^2
        aRl = px_lo[idx_cut:M-1]; aRh = px_hi[idx_cut:M-1]
        qR0_h = np.maximum(0.0, rd_up(1.0 - rd_dn(aRl * aRl)))
        qR1_h = rd_up(-rd_dn(rd_dn(2.0 * aRl) * m2s))
        qR2_h = rd_up(-rd_dn(m2s * m2s))
        _, iR_h = _iv_poly_int_0_hh(pR_hi_s[0], pR_hi_s[0], pR_hi_s[1], pR_hi_s[1], pR_hi_s[2], pR_hi_s[2],
                                    qR0_h, qR0_h, qR1_h, qR1_h, qR2_h, qR2_h, hh)
        # Left half u = x_{l+1} - x in [0, hh]: px >= max(0, px_lo[l+1] - M2*u)
        aLl = px_lo[idx_cut+1:M]; aLh = px_hi[idx_cut+1:M]
        pos_L = rd_dn(aLl - rd_up(M2s * hh)) >= 0.0
        qL0_h = np.where(pos_L, np.maximum(0.0, rd_up(1.0 - rd_dn(aLl * aLl))), 1.0)
        qL1_h = np.where(pos_L, rd_up(rd_up(2.0 * aLl) * M2s), 0.0)
        qL2_h = np.where(pos_L, rd_up(-rd_dn(M2s * M2s)), 0.0)
        _, iL_h = _iv_poly_int_0_hh(pL_hi_s[0], pL_hi_s[0], pL_hi_s[1], pL_hi_s[1], pL_hi_s[2], pL_hi_s[2],
                                    qL0_h, qL0_h, qL1_h, qL1_h, qL2_h, qL2_h, hh)
        # Conservative lower bound >= 0 on far cells [0.4, X_max]:
        lo_parts.extend([np.zeros_like(iR_h), np.zeros_like(iL_h)])
        hi_parts.extend([np.maximum(0.0, iR_h), np.maximum(0.0, iL_h)])

    s_l, s_h = iv_sum_nonneg(np.concatenate(lo_parts), np.concatenate(hi_parts))
    tail_om_hi = float(rd_up(env['P_tail_hi'] * max(0.0, float(rd_up(1.0 - rd_dn(float(px_lo[-1]) * float(px_lo[-1])))))))
    om_lo = float(rd_dn(2.0 * s_l))
    om_hi = float(rd_up(rd_up(2.0 * s_h) + tail_om_hi))
    return float(max(0.0, rd_dn(1.0 - om_hi))), float(min(1.0, rd_up(1.0 - om_lo)))

# ==============================================================================
# SECTION 7: BREAKPOINT BOUNDS, MIRACLE ID4 REMAINDER & DIRECT LAST STEP
# ==============================================================================

def _iv_local_L3_bound(pxx_pt_hi, M_next_hi, m_hi, D_lo, D_hi, h_step):
    """2-stage rigorous local bound L3_cell >= sup_{x in [x_l, x_{l+1}]} |Psi'''(s, x)|!
    Uses exact tilted-family identity |Psi'''(s, x)| <= sqrt((M_next + 4*m) * Psi''(s, x) * (1/D + m*Psi''(s, x)))
    and exact sqrt(Psi'') Lipschitz bound |(sqrt(Psi''))'| <= 0.5*sqrt(Qmax*(1/D + m*M_apriori))!"""
    Qmax = rd_up(M_next_hi + rd_up(4.0 * m_hi))
    invD = rd_up(1.0 / D_lo)
    # Unconditional variance bound sup_x Psi''(s, x) <= M_next + m (valid for ALL D > 0 since Var(Psi') <= 1),
    # tightened by Riccati supersolution M_next / (1 - m*M_next*D_hi) when m*M_next*D_hi < 0.85!
    M_apriori = rd_up(M_next_hi + m_hi)
    mMD = rd_up(rd_up(m_hi * M_next_hi) * D_hi)
    if mMD < 0.85:
        M_apriori = min(M_apriori, float(rd_up(M_next_hi / rd_dn(1.0 - mMD))))

    # Exact sqrt(v) differential inequality: for u_eps = sqrt(v + eps), |u_eps'| <= K_u =>
    # sqrt(v(x)) <= 0.5 * (sqrt(v_l) + sqrt(v_{l+1}) + K_u * h) on [x_l, x_{l+1}]!
    K_u = float(rd_up(0.5 * rd_up(np.sqrt(rd_up(Qmax * rd_up(invD + rd_up(m_hi * M_apriori)))))))
    L3_glob = float(rd_up(np.sqrt(rd_up(rd_up(Qmax * M_apriori) * rd_up(invD + rd_up(m_hi * M_apriori))))))
    sv = rd_up(np.sqrt(np.maximum(0.0, pxx_pt_hi)))
    sv_cell = rd_up(0.5 * rd_up(rd_up(sv[:-1] + sv[1:]) + rd_up(K_u * h_step)))
    pxx_cell_hi = np.minimum(M_apriori, rd_up(sv_cell * sv_cell))
    # Stage 2: plug pxx_cell_hi into exact tilted-family bound!
    L3_cell = rd_up(np.sqrt(rd_up(rd_up(Qmax * pxx_cell_hi) * rd_up(invD + rd_up(m_hi * pxx_cell_hi)))))
    return L3_cell, pxx_cell_hi, L3_glob

def _iv_psi_deriv_bounds_point(pxx_hi, M_next_hi, m_hi, D_lo):
    """Zero-(1/m) exact bounds on |Psi'''(s, x)| and |Psi''''(s, x)| at step-length D >= D_lo!
    From exact tilted-family identities:
      |Psi'''(s, x)| <= sqrt((M_next + 4*m) * Psi''(s, x) * (1/D + m*Psi''(s, x)))
      |Psi''''(s, x)| <= max((M_next + 4*m)*(1/D + m*Psi''), Psi''*(1/D + 3*m*Psi''))!"""
    Qmax = rd_up(M_next_hi + rd_up(4.0 * m_hi))
    invD = rd_up(1.0 / D_lo)
    varZ = rd_up(invD + rd_up(m_hi * pxx_hi))
    W_hi = rd_up(np.sqrt(rd_up(rd_up(Qmax * pxx_hi) * varZ)))
    Z_pos = rd_up(Qmax * varZ)
    Z_neg = rd_up(pxx_hi * rd_up(invD + rd_up(rd_up(3.0 * m_hi) * pxx_hi)))
    Z_hi = np.maximum(Z_pos, Z_neg)
    return W_hi, Z_hi

def iv_last_step_W_Z4_interval(xa, xb, D_lo, D_hi, m_lo, m_hi):
    """Exact closed-form interval bounds (psi_l, psi_h, px_l, px_h, pxx_l, pxx_h, W_hi, Z4_hi)
    on [xa, xb] subset [0, inf) for the exact last step Psi(s, x) with remaining variance D = 1 - s!
    Uses exact closed-form identities:
      Psi'''(x)  = -2*m*Psi'*Psi'' - S(x)*(x/D + m*Psi')  (<= 0 on x >= 0!)
      Psi''''(x) = -2*m*Psi''^2 - 2*m*Psi'*Psi''' + S(x)*((x/D + m*Psi')^2 - 1/D - m*Psi'')!"""
    psi_l, psi_h, px_l, px_h, pxx_l, pxx_h = iv_exact_last_step_interval(xa, xb, D_lo, D_hi, m_lo, m_hi)
    sD_l, sD_h = iv_sqrt(D_lo, D_hi)
    msD_l, _ = iv_mul_pos(m_lo, m_hi, sD_l, sD_h)
    z1_lo = rd_dn(rd_dn(xa / sD_h) + msD_l)
    P1_lo, _ = iv_norm_cdf(z1_lo, z1_lo)
    S_hi = rd_up(rd_up(rd_up(2.0 * INV_SQRT2PI_UP / sD_l) * iv_exp_up(-rd_dn(0.5 * rd_dn(z1_lo * z1_lo)))) / P1_lo)
    invD_hi = rd_up(1.0 / D_lo)
    txD_hi = rd_up(rd_up(xb * invD_hi) + rd_up(m_hi * px_h))
    W_hi = rd_up(rd_up(rd_up(2.0 * m_hi) * rd_up(px_h * pxx_h)) + rd_up(S_hi * txD_hi))
    Z4_hi = rd_up(
        rd_up(rd_up(2.0 * m_hi) * rd_up(pxx_h * pxx_h))
        + rd_up(
            rd_up(rd_up(2.0 * m_hi) * rd_up(px_h * W_hi))
            + rd_up(S_hi * np.maximum(rd_up(txD_hi * txD_hi), rd_up(invD_hi + rd_up(m_hi * pxx_h))))
        )
    )
    return psi_l, psi_h, px_l, px_h, pxx_l, pxx_h, W_hi, Z4_hi


def iv_exact_last_step_deriv_bounds(D_lo, D_hi, m_lo, m_hi):
    """Exact closed-form global upper bounds (M_last, W_last, Z_last) on sup_x |Psi^(2,3,4)(t_{k-1}, x)|!
    Evaluates exact closed-form interval bounds on 512 boxes covering [0, 1] + exact monotone tail x >= 1!"""
    xs_grid = np.linspace(0.0, 1.0, 513)
    _, _, _, _, _, pxx_h, W_h, Z4_h = iv_last_step_W_Z4_interval(xs_grid[:-1], xs_grid[1:], D_lo, D_hi, m_lo, m_hi)
    # Exact tail x >= 1.0 (since 1.0 >= 2*sqrt(D_hi), x^k * exp(-0.5*z1^2) is strictly decreasing for k=0,1,2!):
    sD_lo, sD_hi = iv_sqrt(D_lo, D_hi)
    assert 1.0 >= float(rd_up(2.0 * sD_hi)), "Last-step tail cutoff 1.0 must exceed 2*sqrt(D)!"
    msD_lo, _ = iv_mul_pos(m_lo, m_hi, sD_lo, sD_hi)
    z1_1_lo = rd_dn(rd_dn(1.0 / sD_hi) + msD_lo)
    P1_1_lo, _ = iv_norm_cdf(np.array([z1_1_lo]), np.array([z1_1_lo]))
    p1_1 = float(P1_1_lo[0])
    ez_1_hi = float(iv_exp_up(np.array([-rd_dn(0.5 * rd_dn(z1_1_lo * z1_1_lo))]))[0])
    S_1_hi = float(rd_up(rd_up(rd_up(2.0 * INV_SQRT2PI_UP / sD_lo) * ez_1_hi) / p1_1))
    t2_1_hi = float(iv_exp_up(np.array([-rd_dn(2.0 * m_lo)]))[0])
    pxx_tail_hi = float(rd_up(rd_up(m_hi * rd_up(rd_up(4.0 * t2_1_hi) / rd_dn(p1_1 * p1_1))) + S_1_hi))
    invD = float(rd_up(1.0 / D_lo))
    # For x >= 1: S(x)*(x/D) <= S(1)*(1/D) and S(x)*(x/D)^2 <= S(1)*(1/D)^2 by strict monotonicity on x >= 2*sqrt(D)!
    W_tail_hi = float(rd_up(rd_up(rd_up(2.0 * m_hi) * pxx_tail_hi) + rd_up(S_1_hi * rd_up(invD + m_hi))))
    Z_tail_hi = float(rd_up(
        rd_up(rd_up(2.0 * m_hi) * rd_up(pxx_tail_hi * pxx_tail_hi))
        + rd_up(
            rd_up(rd_up(2.0 * m_hi) * W_tail_hi)
            + rd_up(S_1_hi * max(float(rd_up(rd_up(invD + m_hi) * rd_up(invD + m_hi))), float(rd_up(invD + rd_up(m_hi * pxx_tail_hi)))))
        )
    ))
    M_last = max(float(np.max(pxx_h)), pxx_tail_hi)
    W_last = max(float(np.max(W_h)), W_tail_hi)
    Z_last = max(float(np.max(Z4_h)), Z_tail_hi)
    return M_last, W_last, Z_last

def certify_exterior_pxx_bound(psi_lo, px_lo, M_next_hi, ext_next_hi, D_hi, m_hi, X_eval, h, x_cut_target=None):
    """5-line exact variance-identity proof bounding sup_{s in [t_j, t_{j+1}], |x| >= X_eval} Psi''(s, x)!
    Requires ext_next_hi >= sup_{|y| >= x_cut_actual} Psi''(t_{j+1}, y) with x_cut_actual <= X_eval - 1.5!
    For ANY x >= X_eval and ANY tau = t_{j+1} - s in (0, D_hi], split Y = x + sqrt(tau)*Z at y = x - d_ext >= x_cut:
      1. By Jensen on convex exp(m*(Psi(Y)-Psi(x))), normalizing denom E[exp(m*(Psi(Y)-Psi(x)))] >= 1.
      2. On [-x, x - d_ext]: |y| <= x => Psi(y) <= Psi(x) => mu_x([-x, x - d_ext]) <= Phi(-d_ext / sqrt(D_hi)).
      3. On (-inf, -x): Psi(y) <= Psi(x) + (-y - x) => mu_x((-inf, -x)) <= exp(0.5*m^2*D_hi) * Phi((-2*X_eval + m*D_hi)/sqrt(D_hi)).
      4. On y > x - d_ext >= x_cut: Psi''(t_{j+1}, y) <= ext_next_hi and (1 - Psi'(t_{j+1}, y))^2 <= (1 - px_lo(x_cut))^2.
      5. Variance identity Psi''(s, x) = E[Psi''] + m*Var(Psi') <= E[Psi''] + m*E[(1 - Psi')^2] holds directly for ALL |x| >= X_eval
         and ALL tau in [0, D_hi] (since tau=0 gives Psi''(t_{j+1}, x) <= ext_next_hi and both tail probabilities increase with tau)!"""
    i0 = len(psi_lo) // 2
    if x_cut_target is None:
        x_cut_target = X_eval - 1.875
    n_cut = int(np.floor(x_cut_target / h))
    x_cut_actual = n_cut * h
    d_ext_lo = float(rd_dn(X_eval - x_cut_actual))
    assert d_ext_lo > 1.5, f"Exterior split distance too small: {d_ext_lo}"
    i_cut = i0 + n_cut
    sD_hi = float(rd_up(np.sqrt(D_hi)))
    u1_hi = rd_up(-d_ext_lo / sD_hi)
    _, p1_hi = iv_norm_cdf(np.array([u1_hi]), np.array([u1_hi]))
    u2_num = rd_dn(rd_dn(2.0 * X_eval) - rd_up(m_hi * D_hi))
    assert u2_num > 5.0
    u2_hi = rd_up(-u2_num / sD_hi)
    _, p2_raw = iv_norm_cdf(np.array([u2_hi]), np.array([u2_hi]))
    e2_hi = float(iv_exp_up(np.array([rd_up(rd_up(0.5 * rd_up(m_hi * m_hi)) * D_hi)]))[0])
    prob_far = float(rd_up(float(p1_hi[0]) + rd_up(e2_hi * float(p2_raw[0]))))
    om_px = max(0.0, float(rd_up(1.0 - float(px_lo[i_cut]))))
    return float(rd_up(
        rd_up(ext_next_hi + rd_up(prob_far * M_next_hi))
        + rd_up(m_hi * rd_up(rd_up(om_px * om_px) + rd_up(4.0 * prob_far)))
    ))

def coarse_step_cutoff(j, k, X_c=6.5):
    """Shared coarse cutoff schedule (X_c_j, X_int_cert_j, x_cut_c_j) locking Stage 2 exterior certification to Stage 4!"""
    if j == k - 2:
        Xc = min(X_c, 4.0)
    elif j >= k - 6:
        Xc = min(X_c, 4.5)
    else:
        Xc = min(X_c, 5.5)
    X_int_cert = Xc - 0.125
    x_cut_c = X_int_cert - 1.75
    return Xc, X_int_cert, x_cut_c

def iv_trapz_ABC_coarse(xs_pos, h_c, psi_lo, psi_hi, px_lo, px_hi, pxx_lo, pxx_hi,
                        lq_lo, lq_hi, m_lo, m_hi, W_hi_arr, Z_hi_arr, K_ell_hi, M_ext_hi, pxx_c_hi=None, X_int_cert=None):
    """100% rigorous O(h_c^2) trapezoidal enclosure of (A, B, C) = E[Psi'', Psi''^2, Psi''^3]
    on coarse grid xs_pos in [0, X_c] + exact outer tail x >= X_c!
    Uses concave secant bounds for ell'(x), global concavity K_ell_hi >= -ell''(x),
    and W_hi_arr >= |Psi'''|, Z_hi_arr >= |Psi''''| on [x_l, x_{l+1}]!"""
    M = len(xs_pos)
    mp_l, mp_h = iv_mul(m_lo, m_hi, psi_lo, psi_hi)
    lp_l, lp_h = iv_add(mp_l, mp_h, lq_lo, lq_hi)
    p_l = iv_exp_dn(lp_l); p_h = iv_exp_up(lp_h)

    M_int = M - 1
    s_sec = max(1, min(M_int // 8, int(round(0.0625 / h_c))))
    d_sec = s_sec * h_c  # exact for exact float64 h_c and small integer s_sec!
    lqp_cell_hi = np.zeros(M_int - 1)
    if M_int - 1 > s_sec:
        lqp_cell_hi[s_sec:] = np.minimum(0.0, rd_up(rd_up(lq_hi[s_sec:M_int-1] - lq_lo[0:M_int-1-s_sec]) / d_sec))
    if s_sec > 1:
        idx_sm = np.arange(1, min(s_sec, M_int - 1))
        lqp_cell_hi[idx_sm] = np.minimum(0.0, rd_up(rd_up(lq_hi[idx_sm] - lq_lo[0]) / (idx_sm * h_c)))
    M_int = M - s_sec
    if X_int_cert is not None:
        assert float(xs_pos[M_int - 1]) >= X_int_cert, f"Coarse interior cutoff {float(xs_pos[M_int - 1])} < certified X_int_cert {X_int_cert}!"
    lqp_cell_hi = lqp_cell_hi[:M_int - 1]
    lqp_cell_lo = rd_dn(rd_dn(lq_lo[1 + s_sec : M_int + s_sec] - lq_hi[1:M_int]) / d_sec)
    s_tail = max(1, min(M_int - 1, int(round(0.25 / h_c))))
    lqp_tail_hi = float(rd_up(rd_up(lq_hi[M_int - 1] - lq_lo[M_int - 1 - s_tail]) / (s_tail * h_c)))
    lam_lo = float(rd_dn(-(rd_up(m_hi + lqp_tail_hi))))
    assert lam_lo > 0.5, f"Coarse tail decay too small: lam_lo = {lam_lo}"
    P_tail_hi = float(rd_up(rd_up(2.0 * float(p_h[M_int - 1])) / lam_lo))

    # Pointwise integrands on nodes 0 .. M_int - 1 (factor 0.5 on endpoints 0 and M_int - 1, doubled for symmetry!)
    v_l = pxx_lo[:M_int]; v_h = pxx_hi[:M_int]
    v2_l, v2_h = iv_sq(v_l, v_h)
    v3_l, v3_h = iv_mul_pos(v2_l, v2_h, v_l, v_h)

    w_tr = np.full(M_int, 2.0 * h_c); w_tr[0] = h_c; w_tr[-1] = h_c
    # Wait: 2*h_c and h_c are EXACT dyadic!
    def _trapz_sum(fl, fh):
        sl, sh = iv_sum_nonneg(rd_dn(w_tr * fl), rd_up(w_tr * fh))
        return sl, sh

    A_t_l, A_t_h = _trapz_sum(rd_dn(p_l[:M_int] * v_l), rd_up(p_h[:M_int] * v_h))
    B_t_l, B_t_h = _trapz_sum(rd_dn(p_l[:M_int] * v2_l), rd_up(p_h[:M_int] * v2_h))
    C_t_l, C_t_h = _trapz_sum(rd_dn(p_l[:M_int] * v3_l), rd_up(p_h[:M_int] * v3_h))

    # Rigorous trapezoidal remainder (h_c^2 / 12) * 2 * sum_cell h_c * max_{[x_l, x_{l+1}]} |g''(x)|!
    # Bound max p, max v, max |log p'|, max |log p''| on each cell [x_l, x_{l+1}] (l = 0 .. M_int - 2)!
    # On cell [x_l, x_{l+1}]:
    #   log p(x) <= m_hi*psi_hi[l+1] + lq_hi[l] (since Psi increasing and ell decreasing on x >= 0!!)
    p_cell_hi = iv_exp_up(rd_up(rd_up(m_hi * psi_hi[1:M_int]) + lq_hi[0:M_int-1]))
    #   |log p'(x)| <= max(|m_hi*px_hi[l+1] + lqp_cell_hi|, |m_lo*px_lo[l] + lqp_cell_lo|)
    d1_hi = np.maximum(np.abs(rd_up(rd_up(m_hi * px_hi[1:M_int]) + lqp_cell_hi)),
                       np.abs(rd_dn(rd_dn(m_lo * px_lo[0:M_int-1]) + lqp_cell_lo)))
    #   v_cell_hi <= max(v_h[l], v_h[l+1]) + 0.5*h_c*W_cell_hi
    W_c = W_hi_arr[:M_int-1]; Z_c = Z_hi_arr[:M_int-1]
    if pxx_c_hi is not None:
        v_c = pxx_c_hi[:M_int-1]
    else:
        v_c = rd_up(np.maximum(v_h[:-1], v_h[1:]) + rd_up(rd_up(0.5 * h_c) * W_c))
    #   |p''| <= p * (d1^2 + max(m*v, K_ell))
    #   |p'| <= p * d1
    d2_p = rd_up(rd_up(d1_hi * d1_hi) + np.maximum(rd_up(m_hi * v_c), K_ell_hi))

    # For g_A = p*v:     |g_A''| <= p*(d2_p*v + 2*d1*W + Z)
    # For g_B = p*v^2:   |g_B''| <= p*(d2_p*v^2 + 4*d1*v*W + 2*W^2 + 2*v*Z)
    # For g_C = p*v^3:   |g_C''| <= p*(d2_p*v^3 + 6*d1*v^2*W + 6*v*W^2 + 3*v^2*Z)
    v_c2 = rd_up(v_c * v_c); v_c3 = rd_up(v_c2 * v_c)
    W_c2 = rd_up(W_c * W_c)
    gA2 = rd_up(p_cell_hi * rd_up(rd_up(d2_p * v_c) + rd_up(rd_up(rd_up(2.0 * d1_hi) * W_c) + Z_c)))
    gB2 = rd_up(p_cell_hi * rd_up(
        rd_up(rd_up(d2_p * v_c2) + rd_up(rd_up(4.0 * d1_hi) * rd_up(v_c * W_c)))
        + rd_up(rd_up(2.0 * W_c2) + rd_up(rd_up(2.0 * v_c) * Z_c))
    ))
    gC2 = rd_up(p_cell_hi * rd_up(
        rd_up(rd_up(d2_p * v_c3) + rd_up(rd_up(6.0 * d1_hi) * rd_up(v_c2 * W_c)))
        + rd_up(rd_up(rd_up(6.0 * v_c) * W_c2) + rd_up(rd_up(3.0 * v_c2) * Z_c))
    ))
    # Multiply sum by 2 * (h_c^3 / 12) = h_c^3 / 6!
    c_tr = float(rd_up(rd_up(h_c * h_c * h_c) / 6.0))
    _, sA2 = iv_sum_nonneg(gA2, gA2); remA = float(rd_up(c_tr * sA2))
    _, sB2 = iv_sum_nonneg(gB2, gB2); remB = float(rd_up(c_tr * sB2))
    _, sC2 = iv_sum_nonneg(gC2, gC2); remC = float(rd_up(c_tr * sC2))

    # Outer tail |x| >= X_int: 0 <= Psi'' <= M_ext_hi (conservative!)
    tA = float(rd_up(P_tail_hi * M_ext_hi))
    tB = float(rd_up(tA * M_ext_hi))
    tC = float(rd_up(tB * M_ext_hi))

    A_lo = max(0.0, float(rd_dn(A_t_l - remA))); A_hi = float(rd_up(rd_up(A_t_h + remA) + tA))
    B_lo = max(0.0, float(rd_dn(B_t_l - remB))); B_hi = float(rd_up(rd_up(B_t_h + remB) + tB))
    C_lo = max(0.0, float(rd_dn(C_t_l - remC))); C_hi = float(rd_up(rd_up(C_t_h + remC) + tC))
    return (A_lo, A_hi), (B_lo, B_hi), (C_lo, C_hi), float(np.max(v_c))

def _iv_int_lin_sq_up(a_lo, a_hi, b_lo, b_hi, L_hi):
    """Rigorous UPPER bound on int_0^L (a + (b - a)*(t/L))^2 dt = L*(a^2 + a*b + b^2)/3!"""
    # Note: a^2 + a*b + b^2 = 0.75*(a + b)^2 + 0.25*(a - b)^2 >= 0!
    # Or direct interval arithmetic:
    a2_l, a2_h = iv_sq(a_lo, a_hi)
    b2_l, b2_h = iv_sq(b_lo, b_hi)
    ab_l, ab_h = iv_mul(a_lo, a_hi, b_lo, b_hi)
    s_h = rd_up(rd_up(a2_h + b2_h) + ab_h)
    return max(0.0, float(rd_up(rd_up(L_hi * s_h) / 3.0)))

def iv_int_tube_sq_up(Bl0, Bh0, Bl1, Bh1, Slo, Shi, du_lo, du_hi):
    """100% rigorous UPPER bound on int_0^du max((B_hi(tau) - 1)^2, (B_lo(tau) - 1)^2) dtau
    AND rigorous LOWER bound B_min <= inf_{tau in [0, du]} B(tau),
    for ANY true B(tau) satisfying:
      - Bl0 <= B(0) <= Bh0,  Bl1 <= B(du) <= Bh1
      - Slo <= B'(tau) (if Slo is not None)  and  B'(tau) <= Shi (if Shi is not None) on [0, du]!
    Uses exact piecewise-linear envelope over 1 to 3 sub-segments with outward rounding at every step!"""
    # Safe lower/upper bounds on the 4 bounding lines at any t in [0, du]:
    #   L_A(t) = Bl0 + Slo*t            (valid if Slo is not None)
    #   U_A(t) = Bh1 - Slo*(du - t)     (valid if Slo is not None)
    #   L_B(t) = Bl1 - Shi*(du - t)     (valid if Shi is not None)
    #   U_B(t) = Bh0 + Shi*t            (valid if Shi is not None)
    # Note: for ANY partition 0 = t_0 < t_1 < ... < t_m = du (using exact float64 knots t_i in [0, du_lo], last = du_hi),
    # on each segment [t_a, t_b] we can pick ANY valid pair of linear lower & upper lines (e.g. L_A vs L_B, U_A vs U_B)!
    # Picking the tighter line on each segment is 100% valid because BOTH L_A <= B and L_B <= B hold EVERYWHERE on [0, du]!
    # So we just evaluate the midpoint kink floats (approximate — NO exactness needed for kink locations!) to choose which line to use on each subsegment!
    pts = [0.0, du_hi]
    if Slo is not None and Shi is not None and Shi > Slo + 1e-12:
        tl = (Shi * du_lo - (Bl1 - Bl0)) / (Shi - Slo)
        if 1e-12 * du_hi < tl < du_lo * (1.0 - 1e-12):
            pts.append(float(tl))
        tu = ((Bh1 - Bh0) - Slo * du_lo) / (Shi - Slo)
        if 1e-12 * du_hi < tu < du_lo * (1.0 - 1e-12):
            pts.append(float(tu))
    pts.sort()

    def _eval_line_lo(which, t):
        if which == 'A':
            # Bl0 + Slo * t (t >= 0)
            return float(rd_dn(Bl0 + rd_dn(Slo * t)))
        else:
            # Bl1 - Shi * (du - t): du - t in [max(0, du_lo - t), max(0, du_hi - t)]
            dt_lo = max(0.0, float(rd_dn(du_lo - t))); dt_hi = max(0.0, float(rd_up(du_hi - t)))
            p_hi = float(rd_up(Shi * dt_hi)) if Shi >= 0.0 else float(rd_up(Shi * dt_lo))
            return float(rd_dn(Bl1 - p_hi))

    def _eval_line_hi(which, t):
        if which == 'A':
            # Bh1 - Slo * (du - t)
            dt_lo = max(0.0, float(rd_dn(du_lo - t))); dt_hi = max(0.0, float(rd_up(du_hi - t)))
            p_lo = float(rd_dn(Slo * dt_lo)) if Slo >= 0.0 else float(rd_dn(Slo * dt_hi))
            return float(rd_up(Bh1 - p_lo))
        else:
            # Bh0 + Shi * t
            return float(rd_up(Bh0 + rd_up(Shi * t)))

    tot_hi = 0.0
    Bmin_lo = 1e9
    for i in range(len(pts) - 1):
        t0, t1 = pts[i], pts[i + 1]
        seg_hi = float(rd_up(t1 - t0))
        if seg_hi <= 0.0:
            continue
        tm = 0.5 * (t0 + t1)
        # Choose tighter single valid line on [t0, t1] (both lines are valid everywhere, so choice needs NO proof!)
        if Slo is not None and Shi is not None:
            wL = 'A' if _eval_line_lo('A', tm) >= _eval_line_lo('B', tm) else 'B'
            wU = 'A' if _eval_line_hi('A', tm) <= _eval_line_hi('B', tm) else 'B'
        elif Slo is not None:
            wL = wU = 'A'
        else:
            wL = wU = 'B'
        L0 = _eval_line_lo(wL, t0); L1 = _eval_line_lo(wL, t1)
        U0 = _eval_line_hi(wU, t0); U1 = _eval_line_hi(wU, t1)
        Bmin_lo = min(Bmin_lo, L0, L1)
        # Since L(t) is linear from L0 to L1 and U(t) is linear from U0 to U1,
        # ANY true B(t) on [t0, t1] lies in [L(t), U(t)], so (B(t) - 1)^2 <= max((L(t)-1)^2, (U(t)-1)^2)!
        # Note: (L(t)-1)^2 is convex and (U(t)-1)^2 is convex; check sign of (L+U-2):
        # At t0 and t1: if L0+U0 >= 2 AND L1+U1 >= 2 => U(t)-1 dominates everywhere on [t0, t1]!
        # If L0+U0 <= 2 AND L1+U1 <= 2 => L(t)-1 dominates everywhere on [t0, t1]!
        # Otherwise, both are linear so max((L-1)^2, (U-1)^2) <= (U-1)^2 + (L-1)^2? Wait: even tighter,
        # split cleanly at exact float t_star in (t0, t1) or use convex combination!
        s0_lo = float(rd_dn(rd_dn(L0 + U0) - 2.0)); s0_hi = float(rd_up(rd_up(L0 + U0) - 2.0))
        s1_lo = float(rd_dn(rd_dn(L1 + U1) - 2.0)); s1_hi = float(rd_up(rd_up(L1 + U1) - 2.0))
        if s0_lo >= 0.0 and s1_lo >= 0.0:
            # U - 1 >= -(L - 1) everywhere => max((L-1)^2, (U-1)^2) == (U-1)^2!
            c_seg = _iv_int_lin_sq_up(rd_dn(U0 - 1.0), rd_up(U0 - 1.0), rd_dn(U1 - 1.0), rd_up(U1 - 1.0), seg_hi)
        elif s0_hi <= 0.0 and s1_hi <= 0.0:
            c_seg = _iv_int_lin_sq_up(rd_dn(L0 - 1.0), rd_up(L0 - 1.0), rd_dn(L1 - 1.0), rd_up(L1 - 1.0), seg_hi)
        else:
            # Split [t0, t1] at 2-step midpoint (or directly at crossing tm_c = t0 + frac*(t1-t0)) and sum!
            # Even simpler: on crossing segment, split at 4 sub-intervals -> tiny!
            # Better: exact single crossing point tc: on [t0, tc] and [tc, t1], use max(|L-1|, |U-1|) at endpoints!
            # Wait: check! Since f(t) = max(|L(t)-1|, |U(t)-1|) is CONVEX (max of two convex functions |lin|!),
            # on ANY segment [a, b], f(t) <= f(a)*(1 - s) + f(b)*s => int_a^b f(t)^2 dt <= (b-a)*(f(a)^2 + f(a)*f(b) + f(b)^2)/3!!
            # OH!! MY!! GOD!! THAT'S A 1-LINE CONVEXITY THEOREM VALID ON *EVERY* SEGMENT WITHOUT EVEN CHECKING s0/s1!!
            # Check!! f(t) := max(|L(t) - 1|, |U(t) - 1|) is CONVEX in t (pointwise max of 4 affine functions: L-1, 1-L, U-1, 1-U) AND nonnegative!
            # Therefore on ANY subsegment [a, b], 0 <= f(t) <= (1-s)*f(a) + s*f(b), so f(t)^2 <= ((1-s)*f(a) + s*f(b))^2!
            # Integrating gives EXACTLY (b-a)*(f(a)^2 + f(a)*f(b) + f(b)^2)/3!
            # And splitting at the approximate crossing tc makes it sharp to 1e-16!
            s0_m = 0.5 * (L0 + U0) - 1.0; s1_m = 0.5 * (L1 + U1) - 1.0
            frac = abs(s0_m) / max(1e-30, abs(s0_m) + abs(s1_m))
            tc = t0 + frac * (t1 - t0)
            Lc = _eval_line_lo(wL, tc); Uc = _eval_line_hi(wU, tc)
            f0 = max(abs(float(rd_dn(L0 - 1.0))), abs(float(rd_up(L0 - 1.0))), abs(float(rd_dn(U0 - 1.0))), abs(float(rd_up(U0 - 1.0))))
            fc = max(abs(float(rd_dn(Lc - 1.0))), abs(float(rd_up(Lc - 1.0))), abs(float(rd_dn(Uc - 1.0))), abs(float(rd_up(Uc - 1.0))))
            f1 = max(abs(float(rd_dn(L1 - 1.0))), abs(float(rd_up(L1 - 1.0))), abs(float(rd_dn(U1 - 1.0))), abs(float(rd_up(U1 - 1.0))))
            c1 = _iv_int_lin_sq_up(f0, f0, fc, fc, float(rd_up(tc - t0)))
            c2 = _iv_int_lin_sq_up(fc, fc, f1, f1, float(rd_up(t1 - tc)))
            c_seg = float(rd_up(c1 + c2))
        tot_hi = float(rd_up(tot_hi + c_seg))
    return tot_hi, max(1e-9, Bmin_lo)


def iv_compute_rem_bulk_id4(ts_rat, ms_rat, xs_fine, h_fine, psi_lo, psi_hi, px_lo, px_hi,
                            lq_lo, lq_hi, lqp_lo, lqp_hi, psi0_lo, psi0_hi,
                            M_bp, W_bp, Z_bp, K_ell_bp, M_ext_coarse, njs, X_c=6.5):
    """100% rigorous Two-Sided Miracle Identity 4 upper bound on R_bulk = int_0^{t_{k-1}} A(B-1)^2/(2(sqrt(B)+1)^2) ds!
    Evaluates coarse knots on dyadic subgrids (stride chosen automatically per knot so h_c <= 0.25*sqrt(D))!"""
    k = len(ms_rat)
    X_max = float(xs_fine[-1])
    rem_tot_hi = 0.0
    max_eps_B = 0.0
    t_start = time.time()

    # Compact symmetric coarse backward & forward zone cuts (trimmed cleanly to [-X_max, X_max]!)
    b_cuts = [-X_max, -1.8, -0.45, 0.45, 1.8, X_max]
    f_cuts = [cx for cx in [-4.5, -2.5, -1.0, 0.0, 1.0, 2.5, 4.5] if abs(cx) < X_max - 0.1]
    f_cuts = [-X_max] + f_cuts + [X_max]

    def _sym_zs(pxl_arr, pxh_arr, zb):
        nz = len(zb) - 1
        zs = [float(0.5 * (pxl_arr[(zb[z] + zb[z + 1]) // 2] + pxh_arr[(zb[z] + zb[z + 1]) // 2])) for z in range(nz)]
        for z in range(nz // 2):
            zs[nz - 1 - z] = -zs[z]
        if nz % 2 == 1:
            zs[nz // 2] = 0.0
        return zs

    def get_sub(arr, stride):
        return arr[::stride]

    m0_lo, m0_hi = rd_dn(float(ms_rat[0])), rd_up(float(ms_rat[0]))

    for j in range(k - 1):
        nq = int(njs[j])
        assert nq >= 3
        mj_lo, mj_hi = rd_dn(float(ms_rat[j])), rd_up(float(ms_rat[j]))
        dt_step_rat = ts_rat[j + 1] - ts_rat[j]
        dt_step_h = float(rd_up(float(dt_step_rat)))
        du_rat = dt_step_rat / nq
        du_lo, du_hi = rd_dn(float(du_rat)), rd_up(float(du_rat))

        # Target coarse spacing & certified exterior cutoff X_c per step (locked to Stage 2 M_ext_coarse!)
        X_c_j, X_int_cert_j, _ = coarse_step_cutoff(j, k, X_c=X_c)
        if j >= k - 3:
            h_base = 2.0 ** (-10)
        else:
            h_base = 2.0 ** (-9)

        A_hi_k = np.empty(nq + 1); B_lo_k = np.empty(nq + 1); B_hi_k = np.empty(nq + 1)
        C_hi_k = np.empty(nq + 1); M_hi_k = np.empty(nq + 1)

        # Tight a priori M_step upper bound on full step [t_j, t_{j+1}]
        M_step_apriori = float(rd_up(M_bp[j + 1] + mj_hi))
        mMdt = float(rd_up(rd_up(mj_hi * M_bp[j + 1]) * dt_step_h))
        if mMdt < 0.85:
            M_step_apriori = min(M_step_apriori, float(rd_up(M_bp[j + 1] / rd_dn(1.0 - mMdt))))

        for q in range(nq + 1):
            u_rat = ts_rat[j] + q * du_rat
            dt_rat = u_rat - ts_rat[j]
            rem_rat = ts_rat[j + 1] - u_rat

            if j == 0 and q == 0:
                Dj_l, Dj_h = rd_dn(float(dt_step_rat)), rd_up(float(dt_step_rat))
                stride = 1
                while (stride * 2) * h_fine <= h_base + 1e-15 and (len(xs_fine) - 1) % (stride * 2) == 0:
                    stride *= 2
                xs_s = get_sub(xs_fine, stride); hs = h_fine * stride
                zb = [int(round((cx + X_max) / hs)) for cx in b_cuts]
                zb[0] = 0; zb[-1] = len(xs_s) - 1
                for z_i in range(1, len(zb) // 2):
                    zb[len(zb) - 1 - z_i] = (len(xs_s) - 1) - zb[z_i]
                pl_s, ph_s = get_sub(psi_lo[1], stride), get_sub(psi_hi[1], stride)
                pxl_s, pxh_s = get_sub(px_lo[1], stride), get_sub(px_hi[1], stride)
                zs = _sym_zs(pxl_s, pxh_s, zb)
                _, _, _, _, pxx0_l, pxx0_h = iv_step_backward_d2(xs_s, hs, pl_s, ph_s, pxl_s, pxh_s, Dj_l, Dj_h, mj_lo, mj_hi, zb, zs, cell_pad=0.0, out_max_x=0.0)
                a_l, a_h = float(pxx0_l[0]), float(pxx0_h[0])
                A_hi_k[0] = a_h
                B_lo_k[0], B_hi_k[0] = float(rd_dn(a_l * a_l)), float(rd_up(a_h * a_h))
                C_hi_k[0] = float(rd_up(B_hi_k[0] * a_h))
                M_hi_k[0] = M_bp[0]
                continue

            h_lim = h_base
            if rem_rat > 0:
                h_lim = min(h_lim, 0.28 * np.sqrt(float(rem_rat)))
            if dt_rat > 0 and j > 0:
                h_lim = min(h_lim, 0.28 * np.sqrt(float(dt_rat)))
            stride = 1
            while (stride * 2) * h_fine <= h_lim + 1e-15 and (stride * 2) * h_fine <= 2.0**(-7) and (len(xs_fine) - 1) % (stride * 2) == 0:
                stride *= 2
            hs = h_fine * stride
            xs_s = get_sub(xs_fine, stride)
            i0_s = len(xs_s) // 2
            i_end_s = min(len(xs_s), i0_s + int(round(X_c_j / hs)) + 1)
            xs_pos_s = xs_s[i0_s:i_end_s]

            def _sym_zb(cuts_arr):
                zba = [int(round((cx + X_max) / hs)) for cx in cuts_arr]
                zba[0] = 0; zba[-1] = len(xs_s) - 1
                for z_i in range(1, len(zba) // 2):
                    zba[len(zba) - 1 - z_i] = (len(xs_s) - 1) - zba[z_i]
                return zba

            # 1. Backward Psi, Psi', Psi'' on xs_pos_s
            pxx_c_use = None
            if rem_rat == 0:
                if j + 1 == k - 1:
                    Dl = ts_rat[k] - ts_rat[k - 1]
                    Dl_l, Dl_h = rd_dn(float(Dl)), rd_up(float(Dl))
                    ml_l, ml_h = rd_dn(float(ms_rat[k-1])), rd_up(float(ms_rat[k-1]))
                    pl_p, ph_p, pxl_p, pxh_p, pxxl_p, pxxh_p = iv_exact_last_step_full(xs_pos_s, Dl_l, Dl_h, ml_l, ml_h)
                    _, _, _, _, _, pxx_c_use, W_arr, Z_arr = iv_last_step_W_Z4_interval(xs_pos_s[:-1], xs_pos_s[1:], Dl_l, Dl_h, ml_l, ml_h)
                else:
                    Dj1 = ts_rat[j + 2] - ts_rat[j + 1]
                    Dj1_l, Dj1_h = rd_dn(float(Dj1)), rd_up(float(Dj1))
                    mj1_l, mj1_h = rd_dn(float(ms_rat[j + 1])), rd_up(float(ms_rat[j + 1]))
                    zb = _sym_zb(b_cuts)
                    pl_n, ph_n = get_sub(psi_lo[j + 2], stride), get_sub(psi_hi[j + 2], stride)
                    pxl_n, pxh_n = get_sub(px_lo[j + 2], stride), get_sub(px_hi[j + 2], stride)
                    zs = _sym_zs(pxl_n, pxh_n, zb)
                    pl_p, ph_p, pxl_p, pxh_p, pxxl_p, pxxh_p = iv_step_backward_d2(
                        xs_s, hs, pl_n, ph_n, pxl_n, pxh_n, Dj1_l, Dj1_h, mj1_l, mj1_h, zb, zs, cell_pad=0.0, out_max_x=X_c_j
                    )
                    W_arr, pxx_c_use, _ = _iv_local_L3_bound(pxxh_p, M_bp[j + 2], mj1_h, Dj1_l, Dj1_h, hs)
                    _, Z_arr = _iv_psi_deriv_bounds_point(pxx_c_use, M_bp[j + 2], mj1_h, Dj1_l)
            else:
                rem_l, rem_h = rd_dn(float(rem_rat)), rd_up(float(rem_rat))
                zb = _sym_zb(b_cuts)
                pl_n, ph_n = get_sub(psi_lo[j + 1], stride), get_sub(psi_hi[j + 1], stride)
                pxl_n, pxh_n = get_sub(px_lo[j + 1], stride), get_sub(px_hi[j + 1], stride)
                zs = _sym_zs(pxl_n, pxh_n, zb)
                pl_p, ph_p, pxl_p, pxh_p, pxxl_p, pxxh_p = iv_step_backward_d2(
                    xs_s, hs, pl_n, ph_n, pxl_n, pxh_n, rem_l, rem_h, mj_lo, mj_hi, zb, zs, cell_pad=0.0, out_max_x=X_c_j
                )
                # Tight rem-specific M_rem_apriori on [u_q, t_{j+1}] (much tighter than full-step when rem is small!)
                M_rem_ap = M_step_apriori
                mMrem = float(rd_up(rd_up(mj_hi * M_bp[j + 1]) * rem_h))
                if mMrem < 0.85:
                    M_rem_ap = min(M_rem_ap, float(rd_up(M_bp[j + 1] / rd_dn(1.0 - mMrem))))
                e3_hi = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(3.0 * mj_hi) * M_rem_ap) * rem_h)]))[0])
                e4_hi = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(4.0 * mj_hi) * M_rem_ap) * rem_h)]))[0])
                W_parab = float(rd_up(e3_hi * W_bp[j + 1]))
                Z_parab = float(rd_up(rd_up(e4_hi * Z_bp[j + 1]) + rd_up(rd_up(rd_up(3.0 * rd_up(W_parab * W_parab)) / rd_dn(4.0 * M_rem_ap)) * rd_up(e4_hi - 1.0))))
                _, pxx_c_sv, _ = _iv_local_L3_bound(pxxh_p, M_bp[j + 1], mj_hi, rem_l, rem_h, hs)
                pxx_c_par = np.minimum(M_rem_ap, rd_up(0.5 * rd_up(rd_up(pxxh_p[:-1] + pxxh_p[1:]) + rd_up(W_parab * hs))))
                pxx_c_use = np.minimum(pxx_c_sv, pxx_c_par)
                W_t_arr, Z_t_arr = _iv_psi_deriv_bounds_point(pxx_c_use, M_bp[j + 1], mj_hi, rem_l)
                W_arr = np.minimum(W_t_arr, W_parab)
                Z_arr = np.minimum(Z_t_arr, Z_parab)

            # 2. Forward log q on xs_pos_s
            if dt_rat == 0:
                lq_p_l = get_sub(lq_lo[j], stride)[i0_s:i_end_s]
                lq_p_h = get_sub(lq_hi[j], stride)[i0_s:i_end_s]
            elif j == 0:
                dt_l, dt_h = rd_dn(float(dt_rat)), rd_up(float(dt_rat))
                c0_l, c0_h = iv_mul_pos(m0_lo, m0_hi, psi0_lo, psi0_hi)
                tpi_l = rd_dn(2.0 * rd_dn(PI_DN * dt_l)); tpi_h = rd_up(2.0 * rd_up(PI_UP * dt_h))
                lt_l, lt_h = iv_log(tpi_l, tpi_h)
                sh_l, sh_h = iv_add(c0_l, c0_h, rd_dn(0.5 * lt_l), rd_up(0.5 * lt_h))
                x2_l, x2_h = iv_sq(xs_pos_s, xs_pos_s)
                qx_l, qx_h = iv_div_pos(x2_l, x2_h, rd_dn(2.0 * dt_l), rd_up(2.0 * dt_h))
                lq_p_l = rd_dn(-sh_h - qx_h); lq_p_h = rd_up(-sh_l - qx_l)
            else:
                dt_l, dt_h = rd_dn(float(dt_rat)), rd_up(float(dt_rat))
                fzb = _sym_zb(f_cuts)
                lq_p_l, lq_p_h = iv_step_forward_full(
                    xs_s, hs, get_sub(lq_lo[j], stride), get_sub(lq_hi[j], stride),
                    get_sub(lqp_lo[j], stride), get_sub(lqp_hi[j], stride),
                    dt_l, dt_h, fzb, need_deriv=False, out_max_x=X_c_j
                )

            # 3. Rigorous O(h_c^2) trapezoidal integration of A, B, C + continuous sup M_hi!
            K_ell_use = float(rd_up(1.0 / rd_dn(float(dt_rat)))) if j == 0 else K_ell_bp[j]
            (Al, Ah), (Bl, Bh), (Cl, Ch), M_in_hi = iv_trapz_ABC_coarse(
                xs_pos_s, hs, pl_p, ph_p, pxl_p, pxh_p, pxxl_p, pxxh_p,
                lq_p_l, lq_p_h, mj_lo, mj_hi, W_arr, Z_arr, K_ell_use, M_ext_coarse[j],
                pxx_c_hi=pxx_c_use, X_int_cert=X_int_cert_j
            )
            A_hi_k[q] = Ah; B_lo_k[q] = Bl; B_hi_k[q] = Bh; C_hi_k[q] = Ch
            M_hi_k[q] = max(M_in_hi, M_ext_coarse[j])
            max_eps_B = max(max_eps_B, 0.5 * (Bh - Bl))

        # Assemble rigorous Two-Sided Miracle Identity 4 remainder on step j!
        step_rem = 0.0
        for q in range(nq):
            Slo = None; Shi = None
            if q >= 1:
                two_du_hi = float(rd_up(2.0 * du_hi))
                mM2du = float(rd_up(rd_up(mj_hi * M_hi_k[q + 1]) * two_du_hi))
                assert mM2du < 0.8, f"Riccati blowup on j={j}, q={q}: {mM2du}"
                Mt = float(rd_up(M_hi_k[q + 1] / rd_dn(1.0 - mM2du)))
                e3C = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(3.0 * mj_hi) * Mt) * two_du_hi)]))[0])
                Dq = float(rd_up(rd_up(rd_up(2.0 * mj_hi) * e3C) * C_hi_k[q + 1]))
                Kq = float(rd_up(rd_up(12.0 * mj_hi) * Mt))
                # sp_lo <= (B(u_q) - B(u_{q-1})) / du
                num_sp = float(rd_dn(B_lo_k[q] - B_hi_k[q - 1]))
                sp_lo = float(rd_dn(num_sp / (du_hi if num_sp >= 0.0 else du_lo)))
                g_lo = max(0.0, float(rd_dn(sp_lo + Dq)))
                em2K = float(iv_exp_dn(np.array([-rd_up(Kq * two_du_hi)]))[0])
                Slo = max(-Dq, float(rd_dn(rd_dn(em2K * g_lo) - Dq)))
            if q <= nq - 2:
                two_du_hi = float(rd_up(2.0 * du_hi))
                mM2du = float(rd_up(rd_up(mj_hi * M_hi_k[q + 2]) * two_du_hi))
                assert mM2du < 0.8, f"Riccati blowup on j={j}, q={q}: {mM2du}"
                Mt2 = float(rd_up(M_hi_k[q + 2] / rd_dn(1.0 - mM2du)))
                e3C2 = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(3.0 * mj_hi) * Mt2) * two_du_hi)]))[0])
                Dq2 = float(rd_up(rd_up(rd_up(2.0 * mj_hi) * e3C2) * C_hi_k[q + 2]))
                Kq2 = float(rd_up(rd_up(12.0 * mj_hi) * Mt2))
                num_sp = float(rd_up(B_hi_k[q + 2] - B_lo_k[q + 1]))
                sp_hi = float(rd_up(num_sp / (du_lo if num_sp >= 0.0 else du_hi)))
                g_hi = max(0.0, float(rd_up(sp_hi + Dq2)))
                ep2K = float(iv_exp_up(np.array([rd_up(Kq2 * two_du_hi)]))[0])
                Shi = float(rd_up(rd_up(ep2K * g_hi) - Dq2))
            i_sq_hi, Bmin_lo = iv_int_tube_sq_up(B_lo_k[q], B_hi_k[q], B_lo_k[q + 1], B_hi_k[q + 1], Slo, Shi, du_lo, du_hi)
            sBmin_lo = float(rd_dn(np.sqrt(Bmin_lo)))
            den_lo = float(rd_dn(2.0 * rd_dn(rd_dn(sBmin_lo + 1.0) ** 2)))
            c_q = float(rd_up(rd_up(A_hi_k[q] * i_sq_hi) / den_lo))
            step_rem = float(rd_up(step_rem + c_q))
        rem_tot_hi = float(rd_up(rem_tot_hi + step_rem))
        print(f"    coarse step j={j:2d} (nq={nq:3d}, hs={h_base:.5f}): step_rem={step_rem:.3e} | B in [{np.min(B_lo_k):.5f},{np.max(B_hi_k):.5f}] | max_epsB={np.max(0.5*(B_hi_k-B_lo_k)):.2e}", file=sys.stderr, flush=True)
    print(f"  Coarse ID4 bulk remainder DONE in {time.time()-t_start:.2f}s | rem_bulk_hi = {rem_tot_hi:.3e} (max_eps_B={max_eps_B:.2e})", file=sys.stderr, flush=True)
    return rem_tot_hi


def _iv_poly_int_vec(p0_l, p0_h, p1_l, p1_h, p2_l, p2_h, q0_l, q0_h, q1_l, q1_h, q2_l, q2_h, dx_lo, dx_hi):
    """Vectorized outward-rounded int_0^dx (p0+p1*u+p2*u^2)*(q0+q1*u+q2*u^2) du for variable panel widths [dx_lo, dx_hi]!"""
    c0_l, c0_h = iv_mul(p0_l, p0_h, q0_l, q0_h)
    a_l, a_h = iv_mul(p0_l, p0_h, q1_l, q1_h); b_l, b_h = iv_mul(p1_l, p1_h, q0_l, q0_h)
    c1_l, c1_h = iv_add(a_l, a_h, b_l, b_h)
    a_l, a_h = iv_mul(p0_l, p0_h, q2_l, q2_h); b_l, b_h = iv_mul(p1_l, p1_h, q1_l, q1_h)
    d_l, d_h = iv_mul(p2_l, p2_h, q0_l, q0_h)
    c2_l, c2_h = iv_add(a_l, a_h, b_l, b_h); c2_l, c2_h = iv_add(c2_l, c2_h, d_l, d_h)
    a_l, a_h = iv_mul(p1_l, p1_h, q2_l, q2_h); b_l, b_h = iv_mul(p2_l, p2_h, q1_l, q1_h)
    c3_l, c3_h = iv_add(a_l, a_h, b_l, b_h)
    c4_l, c4_h = iv_mul(p2_l, p2_h, q2_l, q2_h)

    d2_l, d2_h = iv_sq(dx_lo, dx_hi)
    d3_l, d3_h = iv_mul_pos(d2_l, d2_h, dx_lo, dx_hi)
    d4_l, d4_h = iv_sq(d2_l, d2_h)
    d5_l, d5_h = iv_mul_pos(d4_l, d4_h, dx_lo, dx_hi)

    t0_l, t0_h = iv_mul(c0_l, c0_h, dx_lo, dx_hi)
    t1_l, t1_h = iv_mul(c1_l, c1_h, rd_dn(0.5 * d2_l), rd_up(0.5 * d2_h))
    t2_l, t2_h = iv_mul(c2_l, c2_h, rd_dn(d3_l / 3.0), rd_up(d3_h / 3.0))
    t3_l, t3_h = iv_mul(c3_l, c3_h, rd_dn(0.25 * d4_l), rd_up(0.25 * d4_h))
    t4_l, t4_h = iv_mul(c4_l, c4_h, rd_dn(d5_l / 5.0), rd_up(d5_h / 5.0))
    s_l, s_h = iv_add(t0_l, t0_h, t1_l, t1_h)
    s_l, s_h = iv_add(s_l, s_h, t2_l, t2_h)
    s_l, s_h = iv_add(s_l, s_h, t3_l, t3_h)
    return iv_add(s_l, s_h, t4_l, t4_h)


def iv_compute_last_step_direct(ts_rat, ms_rat, xs_fine, h_fine, lq_last_lo, lq_last_hi,
                                lqp_last_lo, lqp_last_hi, n_knots=320, X_loc=0.75):
    """100% rigorous DIRECT O(dx^2) + Two-Sided Miracle ID4 lower bound on I_last = int_{t_{k-1}}^{1 - 1e-9} A(s)*sqrt(B(s)) ds!
    Combines:
      1. Narrow-output forward log q on [0, X_loc] (concave chord lower & secant tangent upper),
      2. O(dx^2) exact closed-form chord integration of A, B (and upper C) on graded mesh resolving sqrt(1 - s),
      3. Two-Sided Miracle Identity 4 time-tube lower bound on [s_r, s_{r+1}] (K*ds ~ 0.02 uniformly to 1 - 1e-9!)!"""
    t0 = time.time()
    k = len(ms_rat)
    t_start_rat = ts_rat[k - 1]
    m_lo, m_hi = rd_dn(float(ms_rat[k - 1])), rd_up(float(ms_rat[k - 1]))
    X_max = float(xs_fine[-1])
    f_cuts = [cx for cx in [-2.2, -0.8, 0.0, 0.8, 2.2] if abs(cx) < X_max - 0.1]
    f_cuts = [-X_max] + f_cuts + [X_max]

    um = np.sqrt(float(1 - t_start_rat)); u_end = np.sqrt(1e-9)
    uk = np.linspace(um, u_end, n_knots + 1)
    Qt = 10**10
    s_rats = [t_start_rat]
    for r in range(1, n_knots):
        sv = 1.0 - float(uk[r] ** 2)
        sr = Fraction(int(round(sv * Qt)), Qt)
        if sr > s_rats[-1] and sr < Fraction(1) - Fraction(1, 10**9):
            s_rats.append(sr)
    s_rats.append(Fraction(1) - Fraction(1, 10**9))
    R = len(s_rats) - 1

    A_lo_k = np.empty(R + 1); B_lo_k = np.empty(R + 1); B_hi_k = np.empty(R + 1)
    C_hi_k = np.empty(R + 1); M_hi_k = np.empty(R + 1)

    for r in range(R + 1):
        sr = s_rats[r]
        dt_rat = sr - t_start_rat
        D_rat = Fraction(1) - sr
        D_l, D_h = rd_dn(float(D_rat)), rd_up(float(D_rat))
        sD_f = np.sqrt(float(D_rat))

        # 1. Forward log q on [0, X_loc] (fast stride targeting ~0.00075..0.001)
        h_loc_tgt = max(h_fine, 2.0**(-10))
        if dt_rat == 0:
            stride = max(1, int(round(h_loc_tgt / h_fine)))
            # Pick power-of-2 stride so hs <= h_loc_tgt (or closest)
            s_pow = 1
            while (s_pow * 2) * h_fine <= h_loc_tgt + 1e-15:
                s_pow *= 2
            stride = s_pow
            hs = h_fine * stride
            xs_s = xs_fine[::stride]; i0_s = len(xs_s) // 2
            i_end_s = min(len(xs_s), i0_s + int(round(X_loc / hs)) + 1)
            lq_p_l = lq_last_lo[::stride][i0_s:i_end_s]
            lq_p_h = lq_last_hi[::stride][i0_s:i_end_s]
        else:
            dt_l, dt_h = rd_dn(float(dt_rat)), rd_up(float(dt_rat))
            h_lim = min(h_loc_tgt, 0.28 * np.sqrt(float(dt_rat)))
            stride = 1
            while (stride * 2) * h_fine <= h_lim + 1e-15 and (stride * 2) * h_fine <= h_loc_tgt:
                stride *= 2
            hs = h_fine * stride
            xs_s = xs_fine[::stride]
            fzb = [int(round((cx + X_max) / hs)) for cx in f_cuts]
            lq_p_l, lq_p_h = iv_step_forward_full(
                xs_s, hs, lq_last_lo[::stride], lq_last_hi[::stride],
                lqp_last_lo[::stride], lqp_last_hi[::stride],
                dt_l, dt_h, fzb, need_deriv=False, out_max_x=X_loc
            )
        M_g = len(lq_p_l)
        X_end = (M_g - 2) * hs
        # 3-zone graded x-mesh resolving BOTH Gaussian spike (6*sD) AND tanh bump (0.35, width ~1/m) -> O(dx^2) < 3e-8!
        x1 = min(6.0 * sD_f, X_end)
        x2 = min(max(x1, 0.35), X_end)
        parts_x = [np.linspace(0.0, x1, 513)]
        if x2 > x1 + 1e-9:
            parts_x.append(np.linspace(x1, x2, 257)[1:])
        if X_end > x2 + 1e-9:
            parts_x.append(np.linspace(x2, X_end, 65)[1:])
        xg = np.concatenate(parts_x)
        xa = xg[:-1]; xb = xg[1:]
        dx_lo = rd_dn(xb - xa); dx_hi = rd_up(xb - xa)

        # 2. Exact closed-form pointwise values at xg AND exact interval Z4 on [xa, xb]!
        psi_g_l, psi_g_h, px_g_l, px_g_h, v_g_l, v_g_h = iv_exact_last_step_full(xg, D_l, D_h, m_lo, m_hi)
        _, _, _, _, _, pxx_box_h, _, Z4_hi = iv_last_step_W_Z4_interval(xa, xb, D_l, D_h, m_lo, m_hi)
        eps4 = rd_up(rd_up(0.125 * rd_up(dx_hi * dx_hi)) * Z4_hi)

        # 3. Exact linear log-p envelopes on each panel [xa, xb] (u = x - xa in [0, dx])!
        # Concave ell lower value at every grid point xg via hs-grid chord:
        jg = np.minimum(M_g - 2, np.floor(xg / hs).astype(np.int64))
        # Guard against rare floating-point floor edge case where xg < jg * hs:
        jg = np.where(xg < jg * hs, np.maximum(0, jg - 1), jg)
        tg_hi = np.minimum(1.0, np.maximum(0.0, rd_up(rd_up(xg - jg * hs) / hs)))
        g0 = lq_p_l[jg]; g1 = lq_p_l[jg + 1]
        lq_g_lo = np.where(g0 >= g1, rd_dn(g0 - rd_up(tg_hi * rd_up(g0 - g1))), g0)
        # Concave ell upper value & left secant slope at xa (tight stride ~0.004 avoids slope overestimation!):
        ja = jg[:-1]
        ta_lo = np.maximum(0.0, rd_dn(rd_dn(xa - ja * hs) / hs))
        s_sec = max(1, min(M_g // 8, int(round(0.00390625 / hs))))
        sec_cell_hi = np.zeros_like(xa)
        ge_s = ja >= s_sec
        if np.any(ge_s):
            jp = ja[ge_s]
            sec_cell_hi[ge_s] = np.minimum(0.0, rd_up(rd_up(lq_p_h[jp] - lq_p_l[jp - s_sec]) / (s_sec * hs)))
        sm_s = (ja >= 1) & (~ge_s)
        if np.any(sm_s):
            jp = ja[sm_s]
            sec_cell_hi[sm_s] = np.minimum(0.0, rd_up(rd_up(lq_p_h[jp] - lq_p_l[0]) / (jp * hs)))
        lq_a_hi = rd_up(lq_p_h[ja] + rd_up(sec_cell_hi * rd_dn(ta_lo * hs)))
        # Wait: verify lq_a_hi >= ell(xa)! Since ell is concave, ell(xa) <= ell(ja*hs) + ell'(ja*hs)*(xa - ja*hs),
        # and sec_cell_hi <= 0 is an UPPER bound on ell'(ja*hs), while ta_lo*hs <= xa - ja*hs => sec_cell_hi*(ta_lo*hs) >= ell'(ja*hs)*(xa - ja*hs)!
        # Lower chord of concave ell on [xa, xb]: slope <= (lq_g_lo[1:] - lq_g_lo[:-1]) / dx
        dlq = rd_dn(lq_g_lo[1:] - lq_g_lo[:-1])
        s_ell_lo = np.where(dlq >= 0.0, rd_dn(dlq / dx_hi), rd_dn(dlq / dx_lo))
        # Convex m*Psi lower tangent at xa & upper chord on [xa, xb]:
        mp_a_l, mp_a_h = iv_mul(m_lo, m_hi, psi_g_l[:-1], psi_g_h[:-1])
        s_mpsi_lo = rd_dn(m_lo * px_g_l[:-1])
        dpsi_ch = rd_up(psi_g_h[1:] - psi_g_h[:-1])
        s_mpsi_hi = rd_up(m_hi * np.where(dpsi_ch >= 0.0, rd_up(dpsi_ch / dx_lo), rd_up(dpsi_ch / dx_hi)))

        a_lo = rd_dn(mp_a_l + lq_g_lo[:-1]); s_lo = rd_dn(s_mpsi_lo + s_ell_lo)
        a_hi = rd_up(mp_a_h + lq_a_hi);      s_hi = rd_up(s_mpsi_hi + sec_cell_hi)

        am_l = rd_up(np.abs(s_lo) * dx_hi); am_h = rd_up(np.abs(s_hi) * dx_hi)
        assert float(np.max(am_l)) < 0.9 and float(np.max(am_h)) < 0.9, f"Last-step panel slope too steep: {float(np.max(am_l))}, {float(np.max(am_h))}"
        E_lo = iv_exp_dn(a_lo); E_hi = iv_exp_up(a_hi)
        c2_l = np.maximum(0.0, rd_dn(0.5 * rd_dn(1.0 - rd_up(am_l / 3.0))))
        c2_h = rd_up(0.5 * iv_exp_up(am_h))
        p0_l, p1_l, p2_l = E_lo, rd_dn(E_lo * s_lo), np.maximum(0.0, rd_dn(E_lo * rd_dn(c2_l * rd_dn(s_lo * s_lo))))
        p0_h, p1_h, p2_h = E_hi, rd_up(E_hi * s_hi), rd_up(E_hi * rd_up(c2_h * rd_up(s_hi * s_hi)))

        # 4. Exact O(dx^2) chord for Psi''(xa + u): q0_l + q1_l*u <= Psi'' <= q0_h + q1_h*u!
        dv_l = rd_dn(v_g_l[1:] - v_g_l[:-1]); dv_h = rd_up(v_g_h[1:] - v_g_h[:-1])
        q0_l = rd_dn(v_g_l[:-1] - eps4); q1_l = np.where(dv_l >= 0.0, rd_dn(dv_l / dx_hi), rd_dn(dv_l / dx_lo))
        q0_h = rd_up(v_g_h[:-1] + eps4); q1_h = np.where(dv_h >= 0.0, rd_up(dv_h / dx_lo), rd_up(dv_h / dx_hi))

        # A_lo (where q_lo >= 0 on [0, dx])
        ql_min = rd_dn(q0_l + np.minimum(0.0, rd_dn(q1_l * dx_hi)))
        pos_q = ql_min >= 0.0
        a_pan_l = np.zeros_like(q0_l); b_pan_l = np.zeros_like(q0_l)
        if np.any(pos_q):
            al_p, _ = _iv_poly_int_vec(p0_l[pos_q], p0_l[pos_q], p1_l[pos_q], p1_l[pos_q], p2_l[pos_q], p2_l[pos_q],
                                       q0_l[pos_q], q0_l[pos_q], q1_l[pos_q], q1_l[pos_q], 0.0, 0.0, dx_lo[pos_q], dx_hi[pos_q])
            a_pan_l[pos_q] = np.maximum(0.0, al_p)
            # B_lo: square of nonnegative linear chord (q0_l + q1_l*u)^2 = q0_l^2 + 2*q0_l*q1_l*u + q1_l^2*u^2!
            ql0 = q0_l[pos_q]; ql1 = q1_l[pos_q]
            b0_l = np.maximum(0.0, rd_dn(ql0 * ql0))
            b1_l, _ = iv_mul(rd_dn(2.0 * ql0), rd_up(2.0 * ql0), ql1, ql1)
            b2_l = np.maximum(0.0, rd_dn(ql1 * ql1))
            bl_p, _ = _iv_poly_int_vec(p0_l[pos_q], p0_l[pos_q], p1_l[pos_q], p1_l[pos_q], p2_l[pos_q], p2_l[pos_q],
                                       b0_l, b0_l, b1_l, b1_l, b2_l, b2_l, dx_lo[pos_q], dx_hi[pos_q])
            b_pan_l[pos_q] = np.maximum(0.0, bl_p)
        # B_hi: (q0_h + q1_h*u)^2 (q_hi >= Psi'' >= 0 everywhere on [0, dx]!)
        b0_h = rd_up(q0_h * q0_h)
        _, b1_h = iv_mul(rd_dn(2.0 * q0_h), rd_up(2.0 * q0_h), q1_h, q1_h)
        b2_h = rd_up(q1_h * q1_h)
        _, b_pan_h = _iv_poly_int_vec(p0_h, p0_h, p1_h, p1_h, p2_h, p2_h, b0_h, b0_h, b1_h, b1_h, b2_h, b2_h, dx_lo, dx_hi)
        b_pan_h = np.maximum(0.0, b_pan_h)
        # C_hi: p_hi_max * pxx_box_h^3 * dx_hi (only used inside ID3/ID4 exponent -> box bound is plenty tight!)
        p_pan_max = iv_exp_up(rd_up(a_hi + rd_up(np.maximum(0.0, s_hi) * dx_hi)))
        c_pan_h = rd_up(rd_up(p_pan_max * rd_up(rd_up(pxx_box_h * pxx_box_h) * pxx_box_h)) * dx_hi)

        al_s, _ = iv_sum_nonneg(a_pan_l, a_pan_l)
        bl_s, bh_s = iv_sum_nonneg(b_pan_l, b_pan_h)
        _, ch_s = iv_sum_nonneg(c_pan_h, c_pan_h)

        # Exact outer tail x >= X_end using total probability <= 1!
        sD_l, sD_h = iv_sqrt(D_l, D_h)
        msD_l, _ = iv_mul_pos(m_lo, m_hi, sD_l, sD_h)
        z1_e_lo = rd_dn(rd_dn(X_end / sD_h) + msD_l)
        ez_e_hi = float(iv_exp_up(np.array([-rd_dn(0.5 * rd_dn(z1_e_lo * z1_e_lo))]))[0])
        t2_e_hi = float(iv_exp_up(np.array([-rd_dn(rd_dn(2.0 * m_lo) * X_end)]))[0])
        pxx_tail_hi = float(rd_up(rd_up(rd_up(8.0 * m_hi) * t2_e_hi) + rd_up(rd_up(4.0 * INV_SQRT2PI_UP / sD_l) * ez_e_hi)))

        A_lo_k[r] = float(rd_dn(2.0 * al_s))
        B_lo_k[r] = float(rd_dn(2.0 * bl_s))
        B_hi_k[r] = float(rd_up(rd_up(2.0 * bh_s) + rd_up(pxx_tail_hi * pxx_tail_hi)))
        C_hi_k[r] = float(rd_up(rd_up(2.0 * ch_s) + rd_up(rd_up(pxx_tail_hi * pxx_tail_hi) * pxx_tail_hi)))
        M_hi_k[r] = max(float(np.max(pxx_box_h)), pxx_tail_hi)

    # 5. Assemble rigorous Two-Sided Miracle ID4 lower bound on I_last = sum_{r=0}^{R-1} int_{s_r}^{s_{r+1}} A(s)*sqrt(B(s)) ds!
    I_last_lo = 0.0
    for r in range(R):
        ds_rat = s_rats[r + 1] - s_rats[r]
        ds_l, ds_h = rd_dn(float(ds_rat)), rd_up(float(ds_rat))

        # Left-anchored slope Slo <= B'(s) on [s_r, s_{r+1}]:
        if r >= 1:
            L1_rat = s_rats[r + 1] - s_rats[r - 1]
            L1_h = float(rd_up(float(L1_rat)))
            dsp_rat = s_rats[r] - s_rats[r - 1]
            dsp_l, dsp_h = rd_dn(float(dsp_rat)), rd_up(float(dsp_rat))
            mML1 = float(rd_up(rd_up(m_hi * M_hi_k[r + 1]) * L1_h))
            Mt1 = float(rd_up(M_hi_k[r + 1] / rd_dn(1.0 - mML1))) if mML1 < 0.8 else float(rd_up(M_hi_k[r + 1] + m_hi))
            e3C1 = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(3.0 * m_hi) * Mt1) * L1_h)]))[0])
            D1 = float(rd_up(rd_up(rd_up(2.0 * m_hi) * e3C1) * C_hi_k[r + 1]))
            K1 = float(rd_up(rd_up(12.0 * m_hi) * Mt1))
            num_sp = float(rd_dn(B_lo_k[r] - B_hi_k[r - 1]))
            sp_lo = float(rd_dn(num_sp / (dsp_h if num_sp >= 0.0 else dsp_l)))
            g_lo = max(0.0, float(rd_dn(sp_lo + D1)))
            emK = float(iv_exp_dn(np.array([-rd_up(K1 * L1_h)]))[0])
            Slo = max(-D1, float(rd_dn(rd_dn(emK * g_lo) - D1)))
        else:
            mMds = float(rd_up(rd_up(m_hi * M_hi_k[r + 1]) * ds_h))
            Mt0 = float(rd_up(M_hi_k[r + 1] / rd_dn(1.0 - mMds))) if mMds < 0.8 else float(rd_up(M_hi_k[r + 1] + m_hi))
            e3C0 = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(3.0 * m_hi) * Mt0) * ds_h)]))[0])
            Slo = -float(rd_up(rd_up(rd_up(2.0 * m_hi) * e3C0) * C_hi_k[r + 1]))

        # Right-anchored slope Shi >= B'(s) on [s_r, s_{r+1}] (for r <= R - 2):
        Shi = None
        if r <= R - 2:
            L2_rat = s_rats[r + 2] - s_rats[r]
            L2_h = float(rd_up(float(L2_rat)))
            dsn_rat = s_rats[r + 2] - s_rats[r + 1]
            dsn_l, dsn_h = rd_dn(float(dsn_rat)), rd_up(float(dsn_rat))
            mML2 = float(rd_up(rd_up(m_hi * M_hi_k[r + 2]) * L2_h))
            Mt2 = float(rd_up(M_hi_k[r + 2] / rd_dn(1.0 - mML2))) if mML2 < 0.8 else float(rd_up(M_hi_k[r + 2] + m_hi))
            e3C2 = float(iv_exp_up(np.array([rd_up(rd_up(rd_up(3.0 * m_hi) * Mt2) * L2_h)]))[0])
            D2 = float(rd_up(rd_up(rd_up(2.0 * m_hi) * e3C2) * C_hi_k[r + 2]))
            K2 = float(rd_up(rd_up(12.0 * m_hi) * Mt2))
            num_sp = float(rd_up(B_hi_k[r + 2] - B_lo_k[r + 1]))
            sp_hi = float(rd_up(num_sp / (dsn_l if num_sp >= 0.0 else dsn_h)))
            g_hi = max(0.0, float(rd_up(sp_hi + D2)))
            epK = float(iv_exp_up(np.array([rd_up(K2 * L2_h)]))[0])
            Shi = float(rd_up(rd_up(epK * g_hi) - D2))

        # Piecewise-linear lower envelope B(tau) >= max(L_A(tau), L_B(tau)) on tau in [0, ds_l]
        # (integrating on [0, ds_l] subset [0, ds_true] is 100% rigorous lower bound since A*sqrt(B) >= 0!):
        def _eval_L(which, t):
            if which == 'A':
                return max(0.0, float(rd_dn(B_lo_k[r] + (rd_dn(Slo * t) if Slo >= 0.0 else rd_dn(Slo * t)))))
            else:
                rem_lo = max(0.0, float(rd_dn(ds_l - t))); rem_hi = max(0.0, float(rd_up(ds_h - t)))
                p_hi = float(rd_up(Shi * rem_hi)) if Shi >= 0.0 else float(rd_up(Shi * rem_lo))
                return max(0.0, float(rd_dn(B_lo_k[r + 1] - p_hi)))

        pts = [0.0, ds_l]
        if Shi is not None and Shi > Slo + 1e-12:
            tl = (Shi * ds_l - (B_lo_k[r + 1] - B_lo_k[r])) / (Shi - Slo)
            if 1e-12 * ds_l < tl < ds_l * (1.0 - 1e-12):
                pts.append(float(tl))
        pts.sort()

        # Build valid linear lower bound [b0, b1] on each subsegment [t0, t1], then integrate right-to-left to accumulate A!
        segs = []
        for idx_s in range(len(pts) - 1):
            t0_s, t1_s = pts[idx_s], pts[idx_s + 1]
            seg_l = float(rd_dn(t1_s - t0_s))
            if seg_l <= 0.0:
                continue
            tm = 0.5 * (t0_s + t1_s)
            wL = 'A' if (Shi is None or _eval_L('A', tm) >= _eval_L('B', tm)) else 'B'
            b0 = _eval_L(wL, t0_s); b1 = _eval_L(wL, t1_s)
            segs.append((seg_l, b0, b1))

        # Integrate right-to-left: track exact lower bound A_end <= A(s_r + t1_s)!
        A_end = A_lo_k[r + 1]
        for seg_l, b0, b1 in reversed(segs):
            s0 = float(rd_dn(np.sqrt(b0))); s1 = float(rd_dn(np.sqrt(b1)))
            b_tail = float(rd_dn(0.5 * rd_dn(b0 + b1))) if b1 >= b0 else b1
            c1 = float(rd_dn(rd_dn(A_end * rd_dn(0.5 * rd_dn(s0 + s1))) * seg_l))
            c2 = float(rd_dn(rd_dn(rd_dn(m_lo * b_tail) * rd_dn(rd_dn(s0 / 3.0) + rd_dn(s1 / 6.0))) * rd_dn(seg_l * seg_l)))
            I_last_lo = float(rd_dn(I_last_lo + rd_dn(c1 + c2)))
            # Exact lower increment of A across this subsegment: int_{t0}^{t1} m*B(tau) dtau >= m * 0.5*(b0 + b1) * seg_l!
            A_end = float(rd_dn(A_end + rd_dn(rd_dn(m_lo * rd_dn(0.5 * rd_dn(b0 + b1))) * seg_l)))

    print(f"  Direct last step [t_last, 1-1e-9] ({R} knots) DONE in {time.time()-t0:.2f}s | I_last_lo = {I_last_lo:.10f}", file=sys.stderr, flush=True)
    return I_last_lo

# ==============================================================================
# SECTION 8: EMBEDDED EXACT RATIONAL PARAMETERS & MAIN VERIFICATION DRIVER
# ==============================================================================

UPPER_Q = 1000000
UPPER_T_NUM = [0, 51450, 102659, 153032, 202306, 250453, 297372, 342874, 386771, 428938, 469316, 507898, 544710, 579802, 613231, 645056, 675327, 704085, 731366, 757203, 781631, 804688, 826409, 846813, 865900, 883646, 900026, 915028, 928676, 941022, 952114, 961965, 970562, 977918, 984116, 989246, 993275, 996182, 998204, 999290, 1000000]
UPPER_M_NUM = [34403, 103102, 168987, 232550, 293873, 353078, 410516, 466666, 522009, 576986, 632004, 687459, 743764, 801364, 860763, 922532, 987335, 1055932, 1129193, 1208099, 1293756, 1387423, 1490588, 1605102, 1733376, 1878628, 2045115, 2238324, 2465199, 2734776, 3059989, 3461419, 3972775, 4646137, 5558210, 6847657, 8870801, 12343508, 17761616, 38232420]

LOWER_Q = 100000
LOWER_T_NUM = [0, 12552, 25200, 38211, 50520, 61662, 71276, 79345, 85825, 90848, 94569, 97107, 98662, 99599, 100000]
LOWER_M_NUM = [8443, 24543, 40690, 57038, 74318, 93472, 115944, 143946, 181316, 233703, 313757, 445685, 688684, 1642272]


def compute_certified_upper_bound():
    """Certify P_* <= P_hi via Guerra-Auffinger-Chen variational upper bound at explicit 40-RSB rational gamma."""
    t0 = time.time()
    ts_rat = [Fraction(n, UPPER_Q) for n in UPPER_T_NUM]
    ms_rat = [Fraction(n, UPPER_Q) for n in UPPER_M_NUM]
    k = len(ms_rat)
    assert ts_rat[0] == 0 and ts_rat[-1] == 1 and len(ts_rat) == k + 1
    for j in range(k):
        assert ts_rat[j] < ts_rat[j + 1] and ms_rat[j] > 0
        if j > 0:
            assert ms_rat[j - 1] <= ms_rat[j]

    pen_rat = sum(ms_rat[j] * (ts_rat[j + 1] ** 2 - ts_rat[j] ** 2) for j in range(k)) / 4
    pen_lo, _ = _rat_iv(pen_rat)

    h = 2.0 ** (-13)
    X_max = 7.5
    M_half = int(round(X_max / h))
    assert M_half * h == X_max
    xs = np.arange(-M_half, M_half + 1, dtype=np.float64) * h
    cuts_x = [-7.5, -3.5, -2.0, -1.2, -0.7, -0.35, -0.12, 0.12, 0.35, 0.7, 1.2, 2.0, 3.5, 7.5]
    z_slopes = [-1.0, -0.94, -0.82, -0.65, -0.45, -0.22, 0.0, 0.22, 0.45, 0.65, 0.82, 0.94, 1.0]
    z_bounds = [int(round((cx + X_max) / h)) for cx in cuts_x]

    D_last = ts_rat[k] - ts_rat[k - 1]
    Dl_l, Dl_h = _rat_iv(D_last)
    ml_l, ml_h = _rat_iv(ms_rat[k - 1])
    psi_hi = _iv_exact_last_step_psi_hi(xs, Dl_l, Dl_h, ml_l, ml_h)
    for j in range(k - 2, -1, -1):
        Dj_l, Dj_h = _rat_iv(ts_rat[j + 1] - ts_rat[j])
        mj_l, mj_h = _rat_iv(ms_rat[j])
        psi_hi = _iv_upper_step_fast(
            xs, h, psi_hi, Dj_l, Dj_h, mj_l, mj_h, z_bounds, z_slopes, only_zero=(j == 0)
        )
    P_hi = float(rd_up(psi_hi - pen_lo))
    assert np.isfinite(P_hi)
    print(f"[UPPER] k={k}, h=2^-13, X_max=7.5 DONE in {time.time()-t0:.2f}s | P_hi = {P_hi:.12f}", file=sys.stderr, flush=True)
    return P_hi


def compute_certified_lower_bound(M_coarse=540, n_last_knots=480):
    """Certify P_lo <= P_* via Chen-Auffinger-Zeng / dual variational w===1 identity + Two-Sided Miracle ID4."""
    t_total = time.time()
    ts_rat = [Fraction(n, LOWER_Q) for n in LOWER_T_NUM]
    ms_rat = [Fraction(n, LOWER_Q) for n in LOWER_M_NUM]
    k = len(ms_rat)
    assert ts_rat[0] == 0 and ts_rat[-1] == 1 and len(ts_rat) == k + 1
    for j in range(k):
        assert ts_rat[j] < ts_rat[j + 1] and ms_rat[j] > 0
        if j > 0:
            assert ms_rat[j - 1] <= ms_rat[j]

    h = 3.0 * (2.0 ** (-14))  # bit-exact 0.75 * 2^-12 = 0.00018310546875
    X_max = 7.125             # bit-exact 57/8 => M_half = 38912 (divisible by 2048)
    M_half = int(round(X_max / h))
    assert abs(M_half * h - X_max) == 0.0 and M_half % 64 == 0
    xs = np.arange(-M_half, M_half + 1, dtype=np.float64) * h
    i0 = M_half
    xs_pos = xs[i0:]

    def _sym_zb(cuts_arr, h_cur, N_cur):
        zba = [int(round((cx + X_max) / h_cur)) for cx in cuts_arr]
        zba[0] = 0; zba[-1] = N_cur - 1
        for z_i in range(1, len(zba) // 2):
            zba[len(zba) - 1 - z_i] = (N_cur - 1) - zba[z_i]
        return zba

    b_cuts = [-X_max, -3.5, -2.0, -1.2, -0.7, -0.35, -0.15, -0.05, 0.0, 0.05, 0.15, 0.35, 0.7, 1.2, 2.0, 3.5, X_max]
    zb = _sym_zb(b_cuts, h, len(xs))
    f_cuts = [-X_max, -5.5, -4.0, -2.8, -2.0, -1.3, -0.7, -0.3, 0.0, 0.3, 0.7, 1.3, 2.0, 2.8, 4.0, 5.5, X_max]
    fzb = _sym_zb(f_cuts, h, len(xs))

    # Stage 1: Fine Backward Sweep
    t0 = time.time()
    psi_lo = [None] * k; psi_hi = [None] * k; px_lo = [None] * k; px_hi = [None] * k
    Dl_lo, Dl_hi = _rat_iv(ts_rat[k] - ts_rat[k - 1])
    ml_lo, ml_hi = _rat_iv(ms_rat[k - 1])
    psi_lo[k - 1], psi_hi[k - 1], px_lo[k - 1], px_hi[k - 1], _, _ = iv_exact_last_step_full(xs, Dl_lo, Dl_hi, ml_lo, ml_hi)
    for j in range(k - 2, -1, -1):
        Dj_l, Dj_h = _rat_iv(ts_rat[j + 1] - ts_rat[j])
        mj_l, mj_h = _rat_iv(ms_rat[j])
        if j == 0:
            psi0_lo, psi0_hi = iv_step_backward_full(xs, h, psi_lo[1], psi_hi[1], px_lo[1], px_hi[1], Dj_l, Dj_h, mj_l, mj_h, zb, None, only_zero=True)
        else:
            psi_lo[j], psi_hi[j], px_lo[j], px_hi[j] = iv_step_backward_full(xs, h, psi_lo[j + 1], psi_hi[j + 1], px_lo[j + 1], px_hi[j + 1], Dj_l, Dj_h, mj_l, mj_h, zb, None, only_zero=False)
    print(f"[LOWER 1/5] Backward sweep DONE in {time.time()-t0:.2f}s | psi0 w={psi0_hi-psi0_lo:.2e}", file=sys.stderr, flush=True)

    # Stage 2: Breakpoint & Exterior Derivative Bounds (M_bp, W_bp, Z_bp, M_ext_bp, M_ext_coarse)
    t1 = time.time()
    M_bp = [0.0] * k; W_bp = [0.0] * k; Z_bp = [0.0] * k; M_ext_bp = [0.0] * k; M_ext_coarse = [0.0] * (k - 1)
    M_bp[k - 1], W_bp[k - 1], Z_bp[k - 1] = iv_exact_last_step_deriv_bounds(Dl_lo, Dl_hi, ml_lo, ml_hi)
    sDl_l, sDl_h = iv_sqrt(Dl_lo, Dl_hi)
    msDl_l, _ = iv_mul_pos(ml_lo, ml_hi, sDl_l, sDl_h)
    def _exact_last_step_ext_hi(x_c):
        z1_c = rd_dn(rd_dn(x_c / sDl_h) + msDl_l)
        ez_c = float(iv_exp_up(np.array([-rd_dn(0.5 * rd_dn(z1_c * z1_c))]))[0])
        t2_c = float(iv_exp_up(np.array([-rd_dn(rd_dn(2.0 * ml_lo) * x_c)]))[0])
        return float(rd_up(rd_up(rd_up(8.0 * ml_hi) * t2_c) + rd_up(rd_up(4.0 * INV_SQRT2PI_UP / sDl_l) * ez_c)))
    x_cut_ext = X_max - 1.875
    M_ext_bp[k - 1] = _exact_last_step_ext_hi(x_cut_ext)

    L3_cells_bp = [None] * k
    b_cuts_d2 = [-X_max, -1.8, -0.45, 0.45, 1.8, X_max]
    prev_pxx_c_hi = None; prev_hs_d2 = None
    for j in range(k - 2, -1, -1):
        Dj_l, Dj_h = _rat_iv(ts_rat[j + 1] - ts_rat[j])
        mj_l, mj_h = _rat_iv(ms_rat[j])
        h_d2_tgt = 2.0 ** (-10) if j >= k - 4 else 2.0 ** (-9)
        stride_d2 = 1
        while (stride_d2 * 2) * h <= h_d2_tgt + 1e-15 and M_half % (stride_d2 * 2) == 0:
            stride_d2 *= 2
        hs_d2 = h * stride_d2; xs_d2 = xs[::stride_d2]
        zb_d2 = _sym_zb(b_cuts_d2, hs_d2, len(xs_d2))
        pl_n, ph_n = psi_lo[j + 1][::stride_d2], psi_hi[j + 1][::stride_d2]
        pxl_n, pxh_n = px_lo[j + 1][::stride_d2], px_hi[j + 1][::stride_d2]
        zs_d2 = [float(0.5 * (pxl_n[(zb_d2[z] + zb_d2[z + 1]) // 2] + pxh_n[(zb_d2[z] + zb_d2[z + 1]) // 2])) for z in range(len(zb_d2) - 1)]
        zs_d2[4] = -zs_d2[0]; zs_d2[3] = -zs_d2[1]; zs_d2[2] = 0.0
        _, _, _, _, _, pxx_d2_h = iv_step_backward_d2(xs_d2, hs_d2, pl_n, ph_n, pxl_n, pxh_n, Dj_l, Dj_h, mj_l, mj_h, zb_d2, zs_d2, cell_pad=0.0, out_max_x=X_max)
        L3_c, pxx_c_hi, _ = _iv_local_L3_bound(pxx_d2_h, M_bp[j + 1], mj_h, Dj_l, Dj_h, hs_d2)
        if j >= 1:
            L3_cells_bp[j] = np.repeat(L3_c, stride_d2)
            assert len(L3_cells_bp[j]) == len(xs_pos) - 1
        x_cut_ext_actual = int(np.floor(x_cut_ext / h)) * h
        if j == k - 2:
            ext_in_next = _exact_last_step_ext_hi(x_cut_ext_actual)
        else:
            i_cut_prev = int(np.floor(x_cut_ext_actual / prev_hs_d2))
            ext_in_next = max(M_ext_bp[j + 1], float(np.max(prev_pxx_c_hi[i_cut_prev:])))
        M_ext_bp[j] = certify_exterior_pxx_bound(psi_lo[j + 1], px_lo[j + 1], M_bp[j + 1], ext_in_next, Dj_h, mj_h, X_max, h, x_cut_target=x_cut_ext)
        _, X_int_cert_j, x_cut_c_j = coarse_step_cutoff(j, k, X_c=6.5)
        x_cut_c_actual = int(np.floor(x_cut_c_j / h)) * h
        if j == k - 2:
            ext_in_next_c = _exact_last_step_ext_hi(x_cut_c_actual)
        else:
            i_cut_c_prev = int(np.floor(x_cut_c_actual / prev_hs_d2))
            ext_in_next_c = max(M_ext_bp[j + 1], float(np.max(prev_pxx_c_hi[i_cut_c_prev:])))
        M_ext_coarse[j] = certify_exterior_pxx_bound(psi_lo[j + 1], px_lo[j + 1], M_bp[j + 1], ext_in_next_c, Dj_h, mj_h, X_int_cert_j, h, x_cut_target=x_cut_c_j)
        prev_pxx_c_hi = pxx_c_hi; prev_hs_d2 = hs_d2
        M_bp[j] = max(float(np.max(pxx_c_hi)), M_ext_bp[j])
        W_bp[j], Z_bp[j] = [float(v) for v in _iv_psi_deriv_bounds_point(M_bp[j], M_bp[j + 1], mj_h, Dj_l)]
    print(f"[LOWER 2/5] Deriv bounds DONE in {time.time()-t1:.2f}s | max M_ext_coarse={max(M_ext_coarse):.2e}", file=sys.stderr, flush=True)

    # Stage 3: Fine Forward Sweep + Exact O(h^2) Cell Integration
    t2 = time.time()
    dt0_l, dt0_h = _rat_iv(ts_rat[1] - ts_rat[0])
    m0_l, m0_h = _rat_iv(ms_rat[0])
    c0_l, c0_h = iv_mul_pos(m0_l, m0_h, psi0_lo, psi0_hi)
    tpi_l = rd_dn(2.0 * rd_dn(PI_DN * dt0_l)); tpi_h = rd_up(2.0 * rd_up(PI_UP * dt0_h))
    lt_l, lt_h = iv_log(tpi_l, tpi_h)
    sh_l, sh_h = iv_add(c0_l, c0_h, rd_dn(0.5 * lt_l), rd_up(0.5 * lt_h))
    x2_l, x2_h = iv_sq(xs, xs)
    qx_l, qx_h = iv_div_pos(x2_l, x2_h, rd_dn(2.0 * dt0_l), rd_up(2.0 * dt0_h))
    lq_end_lo = rd_dn(-sh_h - qx_h); lq_end_hi = rd_up(-sh_l - qx_l)
    lqp_end_lo, lqp_end_hi = iv_mul(-xs, -xs, rd_dn(1.0 / dt0_h), rd_up(1.0 / dt0_l))

    lq_lo = [None] * k; lq_hi = [None] * k; lqp_lo = [None] * k; lqp_hi = [None] * k
    h_lo_bp = [0.0] * k; h_hi_bp = [0.0] * k
    K_ell_bp = [0.0] * k
    K_prev = float(rd_up(1.0 / dt0_l))

    for j in range(1, k):
        dm_l, dm_h = _rat_iv(ms_rat[j] - ms_rat[j - 1])
        dp_l, dp_h = iv_mul(dm_l, dm_h, psi_lo[j], psi_hi[j])
        lq_lo[j], lq_hi[j] = iv_sub(lq_end_lo, lq_end_hi, dp_l, dp_h)
        dpx_l, dpx_h = iv_mul(dm_l, dm_h, px_lo[j], px_hi[j])
        lqp_lo[j], lqp_hi[j] = iv_sub(lqp_end_lo, lqp_end_hi, dpx_l, dpx_h)
        K_ell_bp[j] = float(rd_up(K_prev + rd_up(dm_h * M_bp[j])))

        mj_l, mj_h = _rat_iv(ms_rat[j])
        env = build_halfcell_density_envelopes(
            xs_pos, h, psi_lo[j][i0:], psi_hi[j][i0:], px_lo[j][i0:], px_hi[j][i0:],
            lq_lo[j][i0:], lq_hi[j][i0:], lqp_lo[j][i0:], lqp_hi[j][i0:], mj_l, mj_h
        )
        assert env['int_p_lo'] <= 1.0 <= env['int_p_hi'], f"int_p failed at j={j}: [{env['int_p_lo']}, {env['int_p_hi']}]"

        if j < k - 1:
            h_lo_bp[j], h_hi_bp[j] = iv_expect_h_cell_chord(env, px_lo[j][i0:], px_hi[j][i0:], L3_cells_bp[j])
        else:
            _, _, _, _, m2_last, M2_last = iv_exact_last_step_interval(xs_pos[:-1], xs_pos[1:], Dl_lo, Dl_hi, ml_lo, ml_hi)
            h_lo_bp[j], h_hi_bp[j] = iv_expect_h_last_cell(
                env, xs_pos, px_lo[j][i0:], px_hi[j][i0:], Dl_lo, Dl_hi, ml_lo, ml_hi,
                lq_lo[j][i0:], lq_hi[j][i0:], lqp_lo[j][i0:], lqp_hi[j][i0:], m2_last, M2_last
            )
            F_last_lo, F_last_hi = iv_expect_F_last_cell(env, xs_pos, psi_lo[j][i0:], psi_hi[j][i0:], px_lo[j][i0:], px_hi[j][i0:], m2_last, M2_last)
            A_last_lo, A_last_hi = iv_expect_A_last_cell(
                env, xs_pos, Dl_lo, Dl_hi, ml_lo, ml_hi,
                lq_lo_pos=lq_lo[j][i0:], lq_hi_pos=lq_hi[j][i0:], lqp_lo_pos=lqp_lo[j][i0:], lqp_hi_pos=lqp_hi[j][i0:]
            )

        if j < k - 1:
            dtj_l, dtj_h = _rat_iv(ts_rat[j + 1] - ts_rat[j])
            K_prev = float(rd_up(1.0 / rd_dn(rd_dn(1.0 / K_ell_bp[j]) + dtj_l)))
            lq_end_lo, lq_end_hi, lqp_end_lo, lqp_end_hi = iv_step_forward_full(
                xs, h, lq_lo[j], lq_hi[j], lqp_lo[j], lqp_hi[j], dtj_l, dtj_h, fzb, need_deriv=True
            )

    m_pen_l, _ = _rat_iv(ms_rat[k - 2])
    h_last2_l, _ = iv_sq(h_lo_bp[k - 1], h_hi_bp[k - 1])
    main_lo = rd_dn(psi0_lo + rd_dn(0.5 * F_last_lo))
    main_lo = rd_dn(main_lo + rd_dn(0.5 * rd_dn(A_last_lo * h_lo_bp[k - 1])))
    main_lo = rd_dn(main_lo + rd_dn(0.25 * rd_dn(m_pen_l * h_last2_l)))
    for j in range(1, k - 1):
        _, dm_h = _rat_iv(ms_rat[j] - ms_rat[j - 1])
        _, hj2_h = iv_sq(h_lo_bp[j], h_hi_bp[j])
        main_lo = rd_dn(main_lo - rd_up(0.25 * rd_up(dm_h * hj2_h)))
    print(f"[LOWER 3/5] Forward + cell expect DONE in {time.time()-t2:.2f}s | main_lo={main_lo:.10f}", file=sys.stderr, flush=True)

    # Stage 4: Two-Sided Miracle ID4 Coarse Bulk Remainder
    w_alloc = np.zeros(k - 1)
    for j in range(k - 1):
        dtj = float(ts_rat[j + 1] - ts_rat[j]); mj = float(ms_rat[j])
        A_est = max(0.05, 1.0 - float(ts_rat[j]))
        w_alloc[j] = (A_est * (dtj ** 5) * (24.0 * mj * mj * M_bp[j + 1] * max(1.0, M_bp[j + 1] ** 0.7)) ** 2) ** 0.2
    njs = np.maximum(5, np.round(M_coarse * w_alloc / np.sum(w_alloc)).astype(int))
    rem_bulk_hi = iv_compute_rem_bulk_id4(
        ts_rat, ms_rat, xs, h, psi_lo, psi_hi, px_lo, px_hi,
        lq_lo, lq_hi, lqp_lo, lqp_hi, psi0_lo, psi0_hi,
        M_bp, W_bp, Z_bp, K_ell_bp, M_ext_coarse, njs, X_c=6.5
    )

    # Stage 5: Direct Closed-Form Last Step [t_{k-1}, 1 - 1e-9]
    I_last_lo = iv_compute_last_step_direct(
        ts_rat, ms_rat, xs, h, lq_lo[k - 1], lq_hi[k - 1], lqp_lo[k - 1], lqp_hi[k - 1],
        n_knots=n_last_knots, X_loc=0.75
    )

    P_lo = float(rd_dn(rd_dn(main_lo - rem_bulk_hi) + I_last_lo))
    assert np.isfinite(P_lo)
    print(f"[LOWER] k={k}, h=3*2^-14 DONE in {time.time()-t_total:.2f}s | P_lo = {P_lo:.12f}", file=sys.stderr, flush=True)
    return P_lo


def main():
    t_all = time.time()
    P_hi = compute_certified_upper_bound()
    P_lo = compute_certified_lower_bound(M_coarse=540, n_last_knots=480)
    assert np.isfinite(P_lo) and np.isfinite(P_hi) and 0.0 < P_lo < P_hi < 1.0
    lo_str, hi_str = float_to_outward_decimal(P_lo, P_hi, digits=12)
    w_exact = float(Fraction(hi_str) - Fraction(lo_str))
    print(f"[CERTIFIED] P_* in [{lo_str}, {hi_str}] | width = {w_exact:.3e} | total = {time.time()-t_all:.2f}s", file=sys.stderr, flush=True)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()


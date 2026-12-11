#!/usr/bin/env python3
"""Certified lower bound for the critical density lambda_c of the planar Gilbert disk model.

Proves lambda_c >= 4/5 = 0.8000 (improving the refereed Kong & Yeh 2007 lower bound
4/(3*sqrt(3)) ~= 0.769800 by > +0.0302) via:
  1. Uniformly marked Poisson point process + minimum-mark-sum shortest paths;
  2. Restricted lens A_i* = B_{1/2}(x_i) cap B_1(x_{i-1}) cap B_1(x_{i+1}) having
     pointwise multiplicity <= 2 everywhere along any chordless path;
  3. Zero-loss void factorization via 0 < g'(t) < 1/2 for g(t) = -log((1 - e^{-t})/t);
  4. Exact 3-variable monotonicity of Area(B_{1/2}(0) cap B_1(-r1,0) cap B_1(r2 e^{i phi}))
     and closed-form Green's theorem arc decomposition;
  5. Finite-grid Collatz-Wielandt operator upper bound T_hi @ v <= rho * v with rho < 1,
     verified entirely in outward-rounded IEEE-754 interval arithmetic with ZERO libm
     transcendentals (all constants and 1D tables from 50-digit mpmath.iv; all vectorized
     transcendentals from proved alternating Taylor + Higham Theorem 5.1 Horner bounds).

Output (last line of stdout): {"interval": ["0.8000", "3.372"]}
(upper endpoint 3.372 is the permitted refereed bound stated in the problem brief).
"""

import json
import sys
import time
import numpy as np
import mpmath as mp


# ==============================================================================
# 1. Exact IEEE-754 outward-rounded interval primitives (ZERO libm transcendentals)
# ==============================================================================

_U = 2.0 ** (-53)          # IEEE-754 binary64 unit roundoff
_TINY = 2.0 ** (-900)      # Strict subnormal safety pad (>> 2^{-1074})
_E_UP = 1.0 + 4.0 * _U     # For x >= 0: x * _E_UP + _TINY > nextafter(x, +inf)
_E_DN = 1.0 - 4.0 * _U     # For x >= 0: max(0, x * _E_DN - _TINY) < nextafter(x, -inf)


def _dn(x):
    """Strict lower bound <= nextafter(x, -inf) for any finite float64 with |x| < 1e200."""
    return x - (np.abs(x) * (4.0 * _U) + _TINY)


def _up(x):
    """Strict upper bound >= nextafter(x, +inf) for any finite float64 with |x| < 1e200."""
    return x + (np.abs(x) * (4.0 * _U) + _TINY)


def _dn_pos(x):
    """Strict nonnegative lower bound <= nextafter(x, -inf) for finite x >= 0."""
    return np.maximum(0.0, x * _E_DN - _TINY)


def _up_pos(x):
    """Strict upper bound >= nextafter(x, +inf) for finite x >= 0."""
    return x * _E_UP + _TINY


def iv_const(mp_iv_val):
    """Convert a high-precision mpmath.iv interval to a guaranteed enclosing float64 pair (lo, hi)."""
    lo = float(mp_iv_val.a)
    while mp.mpf(lo) > mp_iv_val.a:
        lo = float(np.nextafter(lo, -np.inf))
    hi = float(mp_iv_val.b)
    while mp.mpf(hi) < mp_iv_val.b:
        hi = float(np.nextafter(hi, np.inf))
    assert mp.mpf(lo) <= mp_iv_val.a and mp.mpf(hi) >= mp_iv_val.b
    return lo, hi


def iv_add(a_lo, a_hi, b_lo, b_hi):
    return _dn(a_lo + b_lo), _up(a_hi + b_hi)


def iv_sub(a_lo, a_hi, b_lo, b_hi):
    return _dn(a_lo - b_hi), _up(a_hi - b_lo)


def iv_mul_nonneg(a_lo, a_hi, b_lo, b_hi):
    return _dn_pos(a_lo * b_lo), _up_pos(a_hi * b_hi)


def iv_mul(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    return _dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))), _up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))


def iv_div_pos(a_lo, a_hi, b_lo, b_hi):
    """Interval division [a_lo, a_hi] / [b_lo, b_hi] with b_lo > 0."""
    q1 = a_lo / b_hi
    q2 = a_lo / b_lo
    q3 = a_hi / b_hi
    q4 = a_hi / b_lo
    return _dn(np.minimum(np.minimum(q1, q2), np.minimum(q3, q4))), _up(np.maximum(np.maximum(q1, q2), np.maximum(q3, q4)))


def iv_sqrt_nonneg(x_lo, x_hi):
    lo = np.where(x_lo <= 0.0, 0.0, _dn_pos(np.sqrt(np.maximum(0.0, x_lo))))
    hi = np.where(x_hi <= 0.0, 0.0, _up_pos(np.sqrt(np.maximum(0.0, x_hi))))
    return lo, hi


# High-precision constants from 50-digit mpmath.iv
mp.mp.dps = 50
mp.iv.dps = 50

PI_LO, PI_HI = iv_const(mp.iv.pi)
TWO_PI_LO, TWO_PI_HI = iv_const(2 * mp.iv.pi)
HALF_PI_LO, HALF_PI_HI = iv_const(mp.iv.pi / 2)
SIXTH_PI_LO, SIXTH_PI_HI = iv_const(mp.iv.pi / 6)
SQRT3_LO, SQRT3_HI = iv_const(mp.iv.sqrt(3))

# Exact float64-rounded Taylor coefficients (verified with Higham Theorem 5.1 error bounds!)
_SIN_C = [float(mp.mpf((-1) ** k) / mp.factorial(2 * k + 1)) for k in range(5)]  # 1, -1/6, 1/120, -1/5040, 1/362880
_ATAN_C = [float(mp.mpf((-1) ** m) / (2 * m + 1)) for m in range(7)]             # 1, -1/3, ..., 1/13
_PHI_C = [float(mp.mpf((-1) ** m) / mp.factorial(m + 1)) for m in range(11)]     # 1, -1/2, ..., 1/11!

# Proved total error bounds (analytic remainder + coefficient rounding + Higham Theorem 5.1 Horner roundoff):
# 1. sin(x) for |x| <= 0.55:
#    - Analytic remainder <= 0.55^11 / 11! < 3.49e-11
#    - Coeff + Horner roundoff (d=5 in x^2, plus final *x) <= (12*u + u) * sinh(0.55) < 9e-16
#    => Total error <= 4.0e-11 (we use conservative pad 1.0e-10).
_SIN_PAD = 1.0e-10

# 2. atan(z) for |z| <= 0.275:
#    - Analytic remainder <= 0.275^15 / 15 < 2.60e-10
#    - Coeff + Horner roundoff (d=7 in z^2, plus final *z) <= (16*u + u) * atanh(0.275) < 6e-16
#    => Total error <= 2.7e-10 (we use conservative pad 5.0e-10).
_ATAN_PAD = 5.0e-10

# 3. phi(x) = (1 - e^{-x})/x for x in [0, 1.0]:
#    - Even-index partial sum P_10(x) >= phi(x) analytically (alternating series with decreasing terms)!
#    - Coeff + Horner roundoff <= (21*u + u) * (e^1 - 1) < 5e-15
#    => phi(x) <= fl(P_10(x)) + 1.0e-12 strictly!
_PHI_PAD = 1.0e-12


def iv_sin_small_pt(x):
    """Rigorous enclosure (lo, hi) of sin(x) for exact float64 array x with |x| <= 0.55."""
    assert np.all(np.abs(x) <= 0.55), "iv_sin_small_pt argument exceeds 0.55"
    x2 = x * x
    p = (((_SIN_C[4] * x2 + _SIN_C[3]) * x2 + _SIN_C[2]) * x2 + _SIN_C[1]) * x2 + _SIN_C[0]
    val = x * p
    return val - _SIN_PAD, val + _SIN_PAD


def _iv_atan_tiny_pt(z):
    """Rigorous enclosure (lo, hi) of arctan(z) for exact float64 array z with |z| <= 0.275."""
    assert np.all(np.abs(z) <= 0.275), "_iv_atan_tiny_pt argument exceeds 0.275"
    z2 = z * z
    p = (((((_ATAN_C[6] * z2 + _ATAN_C[5]) * z2 + _ATAN_C[4]) * z2 + _ATAN_C[3]) * z2 + _ATAN_C[2]) * z2 + _ATAN_C[1]) * z2 + _ATAN_C[0]
    val = z * p
    return val - _ATAN_PAD, val + _ATAN_PAD


def _iv_atan_unit_pt(u):
    """Rigorous enclosure of arctan(u) for exact float64 array u in [0, 1]."""
    assert np.all((u >= 0.0) & (u <= 1.0))
    big = u > 0.268
    lo = np.empty_like(u)
    hi = np.empty_like(u)
    if np.any(~big):
        lo[~big], hi[~big] = _iv_atan_tiny_pt(u[~big])
    if np.any(big):
        ub = u[big]
        # z = (sqrt(3)*u - 1) / (sqrt(3) + u) in [-0.0001, 2 - sqrt(3)] subset [-0.27, 0.27]
        num_lo, num_hi = iv_sub(*iv_mul_nonneg(ub, ub, SQRT3_LO, SQRT3_HI), 1.0, 1.0)
        den_lo, den_hi = iv_add(SQRT3_LO, SQRT3_HI, ub, ub)
        z_lo, z_hi = iv_div_pos(num_lo, num_hi, den_lo, den_hi)
        # Since 0 < atan'(z) <= 1, atan([z_lo, z_hi]) subset [atan_lo(z_mid) - rad, atan_hi(z_mid) + rad]!
        z_mid = 0.5 * (z_lo + z_hi)
        rad = _up_pos(np.maximum(z_hi - z_mid, z_mid - z_lo))
        am_lo, am_hi = _iv_atan_tiny_pt(z_mid)
        az_lo, az_hi = _dn(am_lo - rad), _up(am_hi + rad)
        lo[big], hi[big] = iv_add(SIXTH_PI_LO, SIXTH_PI_HI, az_lo, az_hi)
    return lo, hi


def iv_atan_nonneg(y_lo, y_hi):
    """Rigorous enclosure of arctan([y_lo, y_hi]) for y_lo >= 0.
    Uses MVT (0 < atan'(y) <= 1) to reduce to a single midpoint evaluation!"""
    assert np.all(y_lo >= 0.0) and np.all(y_lo <= y_hi)
    y_mid = 0.5 * (y_lo + y_hi)
    rad = _up_pos(np.maximum(y_hi - y_mid, y_mid - y_lo))

    gt1 = y_mid > 1.0
    lo = np.empty_like(y_mid)
    hi = np.empty_like(y_mid)
    if np.any(~gt1):
        lo[~gt1], hi[~gt1] = _iv_atan_unit_pt(y_mid[~gt1])
    if np.any(gt1):
        yg = y_mid[gt1]
        u_lo = _dn_pos(1.0 / yg)
        u_hi = np.minimum(1.0, _up_pos(1.0 / yg))
        u_mid = 0.5 * (u_lo + u_hi)
        u_rad = _up_pos(np.maximum(u_hi - u_mid, u_mid - u_lo))
        am_lo, am_hi = _iv_atan_unit_pt(u_mid)
        au_lo, au_hi = _dn(am_lo - u_rad), _up(am_hi + u_rad)
        lo[gt1], hi[gt1] = iv_sub(HALF_PI_LO, HALF_PI_HI, au_lo, au_hi)

    return np.maximum(0.0, _dn(lo - rad)), _up(hi + rad)


def iv_acos_unit(c_lo, c_hi, need_lo=True, need_hi=True):
    """Rigorous enclosure of arccos([c_lo, c_hi]) on [-1, 1] (strictly decreasing).
    Set need_lo/need_hi to False to skip an unused endpoint."""
    c_lo = np.clip(c_lo, -1.0, 1.0)
    c_hi = np.maximum(c_lo, np.clip(c_hi, -1.0, 1.0))

    def _pt(c):
        neg = c < 0.0
        lo = np.empty_like(c)
        hi = np.empty_like(c)
        if np.any(~neg):
            cp = c[~neg]
            n_lo, n_hi = iv_sub(1.0, 1.0, cp, cp)
            n_lo = np.maximum(0.0, n_lo)
            d_lo, d_hi = iv_add(1.0, 1.0, cp, cp)
            q_lo, q_hi = iv_div_pos(n_lo, n_hi, d_lo, d_hi)
            s_lo, s_hi = iv_sqrt_nonneg(np.maximum(0.0, q_lo), np.maximum(0.0, q_hi))
            a_lo, a_hi = iv_atan_nonneg(s_lo, s_hi)
            lo[~neg] = _dn_pos(2.0 * a_lo)
            hi[~neg] = _up_pos(2.0 * a_hi)
        if np.any(neg):
            cn = c[neg]
            n2_lo, n2_hi = iv_add(1.0, 1.0, cn, cn)
            n2_lo = np.maximum(0.0, n2_lo)
            d2_lo, d2_hi = iv_sub(1.0, 1.0, cn, cn)
            q2_lo, q2_hi = iv_div_pos(n2_lo, n2_hi, d2_lo, d2_hi)
            s2_lo, s2_hi = iv_sqrt_nonneg(np.maximum(0.0, q2_lo), np.maximum(0.0, q2_hi))
            a2_lo, a2_hi = iv_atan_nonneg(s2_lo, s2_hi)
            t2_lo, t2_hi = _dn_pos(2.0 * a2_lo), _up_pos(2.0 * a2_hi)
            m_lo, m_hi = iv_sub(PI_LO, PI_HI, t2_lo, t2_hi)
            lo[neg] = np.maximum(0.0, m_lo)
            hi[neg] = m_hi
        return lo, hi

    res_lo = _pt(c_hi)[0] if need_lo else None
    res_hi = np.minimum(PI_HI, _pt(c_lo)[1]) if need_hi else None
    return res_lo, res_hi


def iv_phi_ub(x_lo):
    """Rigorous UPPER bound on phi(x) = (1 - exp(-x)) / x for x >= x_lo in [0, 1.0]."""
    x = np.maximum(0.0, x_lo)
    assert np.all(x <= 1.0), "iv_phi_ub argument exceeds 1.0"
    p = _PHI_C[10]
    for m in range(9, -1, -1):
        p = p * x + _PHI_C[m]
    return np.minimum(1.0, p + _PHI_PAD)


def run_interval_selftest():
    """Verify all zero-libm vectorized interval primitives against 50-digit mpmath.mp."""
    xs = np.linspace(-0.54, 0.54, 217)
    slo, shi = iv_sin_small_pt(xs)
    for x, a, b in zip(xs, slo, shi):
        ref = mp.sin(mp.mpf(float(x)))
        assert mp.mpf(float(a)) <= ref <= mp.mpf(float(b)), f"sin fail at {x}"

    ys = np.array([0.0, 1e-8, 0.1, 0.267, 0.268, 0.269, 0.5, 0.999, 1.0, 1.001, 2.5, 10.0, 1e4])
    alo, ahi = iv_atan_nonneg(ys, ys)
    for y, a, b in zip(ys, alo, ahi):
        ref = mp.atan(mp.mpf(float(y)))
        assert mp.mpf(float(a)) <= ref <= mp.mpf(float(b)), f"atan fail at {y}"

    cs = np.array([-1.0, -0.999999, -0.5, -1e-7, 0.0, 1e-7, 0.5, 0.999999, 1.0])
    clo, chi = iv_acos_unit(cs, cs)
    for c, a, b in zip(cs, clo, chi):
        ref = mp.acos(mp.mpf(float(c)))
        assert mp.mpf(float(a)) <= ref <= mp.mpf(float(b)), f"acos fail at {c}"

    ps = np.linspace(0.0, 1.0, 101)
    pub = iv_phi_ub(ps)
    for x, u in zip(ps, pub):
        ref = mp.mpf(1) if x == 0.0 else (1 - mp.exp(-mp.mpf(float(x)))) / mp.mpf(float(x))
        assert ref <= mp.mpf(float(u)), f"phi_ub fail at {x}"


# ==============================================================================
# 2. High-precision 1D table precomputation in 50-digit mpmath.iv
# ==============================================================================

def mp_iv_acos(x):
    """Exact 50-digit mpmath.iv arccos(x) using only mp.iv.atan2 and mp.iv.sqrt."""
    a = max(mp.mpf(-1), x.a)
    b = min(mp.mpf(1), x.b)
    if a > b:
        a = b = max(mp.mpf(-1), min(mp.mpf(1), a))

    def _pt(v):
        ivv = mp.iv.mpf(v)
        if v >= 1:
            return mp.iv.mpf(0)
        if v <= -1:
            return mp.iv.pi
        return mp.iv.atan2(mp.iv.sqrt(1 - ivv * ivv), ivv)

    return mp.iv.mpf([_pt(b).a, _pt(a).b])


def precompute_tables(r_hi, Nphi):
    """Compute all 1D radial & angular tables rigorously in 50-digit mpmath.iv."""
    Nr = len(r_hi)
    S_hi = np.zeros(Nr, dtype=np.float64)
    h0_lo = np.zeros(Nr, dtype=np.float64)
    h0_hi = np.zeros(Nr, dtype=np.float64)
    h1_lo = np.zeros(Nr, dtype=np.float64)
    h1_hi = np.zeros(Nr, dtype=np.float64)

    R0 = mp.iv.mpf("0.5")
    for i in range(Nr):
        r = mp.iv.mpf(float(r_hi[i]))
        if r.a > mp.mpf("0.5"):
            c0 = (r * r + R0 * R0 - 1) / (2 * r * R0)
            c1 = (r * r + 1 - R0 * R0) / (2 * r)
            rad = (-r + R0 + 1) * (r + R0 - 1) * (r - R0 + 1) * (r + R0 + 1)
            lens = R0 * R0 * mp_iv_acos(c0) + mp_iv_acos(c1) - mp.iv.mpf("0.5") * mp.iv.sqrt(rad)
            _, S_hi[i] = iv_const(mp.iv.pi / 4 - lens)
            h0_lo[i], h0_hi[i] = iv_const(mp_iv_acos((r * r - mp.iv.mpf("0.75")) / r))
            h1_lo[i], h1_hi[i] = iv_const(mp_iv_acos((r * r + mp.iv.mpf("0.75")) / (2 * r)))

    p_lo_lo = np.zeros(Nphi, dtype=np.float64)
    p_lo_hi = np.zeros(Nphi, dtype=np.float64)
    p_hi_hi = np.zeros(Nphi, dtype=np.float64)
    cp_lo = np.zeros(Nphi, dtype=np.float64)
    cp_hi = np.zeros(Nphi, dtype=np.float64)
    sp_lo = np.zeros(Nphi, dtype=np.float64)
    sp_hi = np.zeros(Nphi, dtype=np.float64)
    for k in range(Nphi):
        pk = mp.iv.pi * k / Nphi
        pk1 = mp.iv.pi * (k + 1) / Nphi
        p_lo_lo[k], p_lo_hi[k] = iv_const(pk)
        _, p_hi_hi[k] = iv_const(pk1)
        cp_lo[k], cp_hi[k] = iv_const(mp.iv.cos(pk))
        sp_lo[k], sp_hi[k] = iv_const(mp.iv.sin(pk))

    return S_hi, h0_lo, h0_hi, h1_lo, h1_hi, p_lo_lo, p_lo_hi, p_hi_hi, cp_lo, cp_hi, sp_lo, sp_hi


# ==============================================================================
# 3. Rigorous lower bound on 3-disk intersection area A(r1, r2, phi)
# ==============================================================================

def _iv_q_bounds(r_exact, t):
    """Rigorous enclosure (q_lo, q_hi) of q(t) = 0.5 * (t - r * sin(t)) for |t| <= 0.55, r in (0.5, 1].
    Note q'(t) = 0.5 * (1 - r * cos(t)) >= 0, so q is strictly non-decreasing in t."""
    s_lo, s_hi = iv_sin_small_pt(t)
    rs_lo, rs_hi = iv_mul(r_exact, r_exact, s_lo, s_hi)
    d_lo, d_hi = iv_sub(t, t, rs_lo, rs_hi)
    return _dn(0.5 * d_lo), _up(0.5 * d_hi)


def iv_3disk_area_lb(r1, h0_1_lo, h0_1_hi, h1_0_lo, h1_0_hi,
                     r2, h0_2_lo, h0_2_hi, h2_0_lo, h2_0_hi,
                     phi_lo, phi_hi, cp_lo, cp_hi, sp_lo, sp_hi,
                     active_mask=None):
    """Rigorous LOWER bound on Area(B_{1/2}(0) cap B_1(-r1, 0) cap B_1(r2 e^{i phi}))
    for exact float64 r1 in (0.5, 1], exact float64 vector r2 in (0.5, 1],
    and angular interval [phi_lo, phi_hi]. If active_mask is given, evaluates only on
    active entries (setting inactive entries to 0.0)."""
    r2_b, h0_2_b, h2_0_b, plo_b, phi_b, cpl_b, cph_b, spl_b, sph_b = np.broadcast_arrays(
        r2, h0_2_lo, h2_0_lo, phi_lo, phi_hi, cp_lo, cp_hi, sp_lo, sp_hi
    )
    out = np.zeros(r2_b.shape, dtype=np.float64)
    if active_mask is not None:
        idx = np.nonzero(active_mask)
        if len(idx[0]) == 0:
            return out
        r2v = r2_b[idx]
        h0_2v = h0_2_b[idx]
        h2_0v = h2_0_b[idx]
        plov = plo_b[idx]
        phiv = phi_b[idx]
        cplv = cpl_b[idx]
        cphv = cph_b[idx]
        splv = spl_b[idx]
        sphv = sph_b[idx]
    else:
        r2v = r2_b.ravel()
        h0_2v = h0_2_b.ravel()
        h2_0v = h2_0_b.ravel()
        plov = plo_b.ravel()
        phiv = phi_b.ravel()
        cplv = cpl_b.ravel()
        cphv = cph_b.ravel()
        splv = spl_b.ravel()
        sphv = sph_b.ravel()

    # 1. Pair (1, 2): c1 = (-r1, 0), c2 = (r2 cos phi, r2 sin phi)
    rc_lo, rc_hi = iv_mul(r2v, r2v, cplv, cphv)
    dx_lo, dx_hi = iv_add(r1, r1, rc_lo, rc_hi)
    dy_lo, dy_hi = iv_mul_nonneg(r2v, r2v, splv, sphv)
    valid = dx_lo > 0.05
    dx_lo_s = np.where(valid, dx_lo, 1.0)
    dx_hi_s = np.where(valid, dx_hi, 1.0)
    dy_lo_s = np.where(valid, dy_lo, 0.0)
    dy_hi_s = np.where(valid, dy_hi, 0.0)

    dx2_lo, dx2_hi = iv_mul_nonneg(dx_lo_s, dx_hi_s, dx_lo_s, dx_hi_s)
    dy2_lo, dy2_hi = iv_mul_nonneg(dy_lo_s, dy_hi_s, dy_lo_s, dy_hi_s)
    d2_lo, d2_hi = iv_add(dx2_lo, dx2_hi, dy2_lo, dy2_hi)
    d12_lo, d12_hi = iv_sqrt_nonneg(d2_lo, d2_hi)

    # psi12 = arctan(dy / dx) in [0, pi/2)
    rat_lo, rat_hi = iv_div_pos(dy_lo_s, dy_hi_s, dx_lo_s, dx_hi_s)
    psi_lo, psi_hi = iv_atan_nonneg(np.maximum(0.0, rat_lo), np.maximum(0.0, rat_hi))

    # Only h12_lo = lower bound of arccos(d12 / 2) is needed!
    u_hi = np.minimum(1.0, _up_pos(0.5 * d12_hi))
    h12_lo, _ = iv_acos_unit(u_hi, u_hi, need_lo=True, need_hi=False)
    h12_lo = np.where(d12_hi >= 2.0, 0.0, h12_lo)

    # 2. Circle 0 contribution (all 3 shifts -2pi, 0, +2pi)
    a1_hi = _up(PI_HI - h0_1_lo)
    b1_lo = _dn(PI_LO + h0_1_lo)
    a2_hi = _up(phiv - h0_2v)
    b2_lo = _dn(plov + h0_2v)
    A0_lo = np.zeros_like(dx_lo_s)
    for s_lo_sh, s_hi_sh in (
        (_up(a2_hi - TWO_PI_LO), _dn(b2_lo - TWO_PI_HI)),
        (a2_hi, b2_lo),
        (_up(a2_hi + TWO_PI_HI), _dn(b2_lo + TWO_PI_LO)),
    ):
        lo0 = np.maximum(a1_hi, s_lo_sh)
        hi0 = np.minimum(b1_lo, s_hi_sh)
        dt0 = np.where(hi0 > lo0, _dn_pos(hi0 - lo0), 0.0)
        A0_lo = _dn_pos(A0_lo + _dn_pos(0.125 * dt0))

    # 3. Circle 1 contribution (sh = 0 only; angles in [-h1_0, +h1_0] subset [-pi/6, +pi/6])
    lo1_hi = np.maximum(-h1_0_lo, _up(psi_hi - h12_lo))
    hi1_lo = np.minimum(h1_0_lo, _dn(psi_lo + h12_lo))
    act1 = (hi1_lo > lo1_hi) & valid
    A1_lo = np.zeros_like(dx_lo_s)
    if np.any(act1):
        q1_hi_lo, _ = _iv_q_bounds(r1, hi1_lo[act1])
        _, q1_lo_hi = _iv_q_bounds(r1, lo1_hi[act1])
        A1_lo[act1] = np.maximum(0.0, _dn(q1_hi_lo - q1_lo_hi))

    # 4. Circle 2 contribution (shifted v = t - phi, sh = 0 only; v in [-h2_0, +h2_0] subset [-pi/6, +pi/6])
    pmp_lo, pmp_hi = iv_sub(psi_lo, psi_hi, plov, phiv)
    vlo_hi = np.maximum(-h2_0v, _up(pmp_hi - h12_lo))
    vhi_lo = np.minimum(h2_0v, _dn(pmp_lo + h12_lo))
    act2 = (vhi_lo > vlo_hi) & valid
    A2_lo = np.zeros_like(dx_lo_s)
    if np.any(act2):
        r2_a = r2v[act2]
        q2_hi_lo, _ = _iv_q_bounds(r2_a, vhi_lo[act2])
        _, q2_lo_hi = _iv_q_bounds(r2_a, vlo_hi[act2])
        A2_lo[act2] = np.maximum(0.0, _dn(q2_hi_lo - q2_lo_hi))

    A_lo = np.where(valid, _dn_pos(_dn_pos(A0_lo + A1_lo) + A2_lo), 0.0)
    if active_mask is not None:
        out[idx] = A_lo
    else:
        out = A_lo.reshape(r2_b.shape)
    return out


# ==============================================================================
# 4. Build upper-bounding matrix T_hi and certify Collatz-Wielandt rho_hi < 1
# ==============================================================================

def certify_lower_bound(lam_num=4, lam_den=5, N_low=512, N_high=1024, Nphi=512):
    t0 = time.time()
    run_interval_selftest()
    print(f"[selftest] All zero-libm interval primitives verified vs 50-digit mpmath ({time.time()-t0:.2f}s)", file=sys.stderr)

    lam_iv = mp.iv.mpf(lam_num) / mp.iv.mpf(lam_den)
    lam_lo, lam_hi = iv_const(lam_iv)

    # Exact dyadic radial grid: step 2^{-10} on [0, 1/2], step 2^{-11} on [1/2, 1]
    edges_low = np.arange(N_low, dtype=np.float64) / float(2 * N_low)
    edges_high = 0.5 + np.arange(N_high + 1, dtype=np.float64) / float(2 * N_high)
    edges = np.concatenate([edges_low, edges_high])
    r_lo = edges[:-1]
    r_hi = edges[1:]
    Nr = len(r_lo)
    assert Nr == N_low + N_high
    r_area_hi = _up_pos(0.5 * _up_pos(_up_pos(r_hi * r_hi) - _dn_pos(r_lo * r_lo)))

    t1 = time.time()
    (S_hi, h0_lo, h0_hi, h1_lo, h1_hi,
     p_lo_lo, p_lo_hi, p_hi_hi, cp_lo, cp_hi, sp_lo, sp_hi) = precompute_tables(r_hi, Nphi)
    print(f"[tables] 50-digit mpmath.iv 1D tables built for Nr={Nr}, Nphi={Nphi} ({time.time()-t1:.2f}s)", file=sys.stderr)

    # Rigorous UPPER bound on phi_max(r1_hi, r2_hi) = arccos((1 - r1^2 - r2^2) / (2 r1 r2))
    r1h = r_hi[:, None]
    r2h = r_hi[None, :]
    r1sq = r1h * r1h
    r2sq = r2h * r2h
    num_lo, num_hi = iv_sub(1.0, 1.0, _dn_pos(r1sq + r2sq), _up_pos(r1sq + r2sq))
    den_lo = _dn_pos(2.0 * _dn_pos(r1h * r2h))
    den_hi = _up_pos(2.0 * _up_pos(r1h * r2h))
    cm_lo, _ = iv_div_pos(num_lo, num_hi, den_lo, den_hi)
    active_pair = (r1h + r2h) > 1.0
    _, pmax_hi = iv_acos_unit(np.where(active_pair, cm_lo, 1.0), np.where(active_pair, cm_lo, 1.0),
                              need_lo=False, need_hi=True)
    pmax_hi = np.where(active_pair, pmax_hi, 0.0)

    # Symmetric angular integral upper bound K_hi[i, j] >= 2 * int_0^{phi_max(r_i, r_j)} phi(lam * A) dphi
    K_hi = np.zeros((Nr, Nr), dtype=np.float64)

    # 1. Simple region (i < N_low or j < N_low): A(r_i, r_j, phi) = pi/4 - S(r_i) - S(r_j) independent of phi!
    pi4_lo, _ = iv_const(mp.iv.pi / 4)
    A_simple_lo = np.maximum(0.0, _dn(_dn(pi4_lo - S_hi[:, None]) - S_hi[None, :]))
    phi_simple_hi = iv_phi_ub(_dn_pos(lam_lo * A_simple_lo))
    low_mask = (np.arange(Nr)[:, None] < N_low) | (np.arange(Nr)[None, :] < N_low)
    K_hi[low_mask] = _up_pos(2.0 * _up_pos(pmax_hi[low_mask] * phi_simple_hi[low_mask]))

    # 2. High region (i >= N_low and j >= N_low): symmetric in (i, j), compute upper triangle j >= i!
    sum_fac_phi = _up_pos(1.0 + 2.0 * Nphi * _U)
    t2 = time.time()
    for i in range(N_low, Nr):
        js = np.arange(i, Nr)
        pm_row = pmax_hi[i, js]
        max_pm = float(np.max(pm_row))
        if max_pm <= 0.0:
            continue
        kmax = min(Nphi, int(np.searchsorted(p_lo_lo, max_pm, side="right")))
        if kmax == 0:
            continue

        top = np.minimum(p_hi_hi[None, :kmax], pm_row[:, None])
        act = top > p_lo_lo[None, :kmax]
        ov_hi = np.where(act, _up_pos(top - p_lo_lo[None, :kmax]), 0.0)

        A_lb = iv_3disk_area_lb(
            r_hi[i], h0_lo[i], h0_hi[i], h1_lo[i], h1_hi[i],
            r_hi[js, None], h0_lo[js, None], h0_hi[js, None], h1_lo[js, None], h1_hi[js, None],
            p_lo_lo[None, :kmax], p_lo_hi[None, :kmax],
            cp_lo[None, :kmax], cp_hi[None, :kmax],
            sp_lo[None, :kmax], sp_hi[None, :kmax],
            active_mask=act,
        )
        phi_hi = iv_phi_ub(_dn_pos(lam_lo * A_lb))
        terms_hi = np.where(act, _up_pos(phi_hi * ov_hi), 0.0)
        row_sum_hi = _up_pos(np.sum(terms_hi, axis=1) * sum_fac_phi)
        vals_hi = _up_pos(2.0 * row_sum_hi)
        K_hi[i, js] = vals_hi
        K_hi[js, i] = vals_hi

    print(f"[kernel] Built rigorous K_hi ({Nr}x{Nr}) in {time.time()-t2:.2f}s", file=sys.stderr)

    # Full operator upper bound T_hi[i, j] >= lam * K_hi[i, j] * r_area[j]
    T_hi = _up_pos(_up_pos(lam_hi * K_hi) * r_area_hi[None, :])
    assert np.all(np.isfinite(T_hi)) and np.all(T_hi >= 0.0)

    # Approximate Perron-Frobenius right eigenvector v > 0 (heuristic search; verified rigorously below!)
    v = np.ones(Nr, dtype=np.float64)
    for _ in range(60):
        v = T_hi @ v
        v /= np.max(v)
    assert np.all(np.isfinite(v)) and np.all(v > 0.0)

    # Rigorous Collatz-Wielandt certification: compute (T_hi @ v)_hi with ZERO FMA + Higham Theorem 3.1!
    sum_fac_r = _up_pos(1.0 + 2.0 * Nr * _U)
    prod_hi = _up_pos(T_hi * v[None, :])
    Tv_hi = _up_pos(np.sum(prod_hi, axis=1) * sum_fac_r)
    ratios_hi = _up_pos(Tv_hi / v)
    rho_hi = float(np.max(ratios_hi))

    # Independent cross-check of worst row in pure 50-digit mpmath.iv!
    worst_idx = int(np.argmax(ratios_hi))
    mp_sum = mp.iv.mpf(0)
    for j in range(Nr):
        mp_sum += mp.iv.mpf(float(T_hi[worst_idx, j])) * mp.iv.mpf(float(v[j]))
    mp_ratio = mp_sum / mp.iv.mpf(float(v[worst_idx]))
    assert mp_ratio.b <= mp.mpf(rho_hi), "Higham matvec bound violated vs mpmath.iv!"

    print(
        f"[cert] lam={lam_num}/{lam_den} ({float(lam_num)/lam_den:.6f}): "
        f"rho_hi={rho_hi:.10f} (< 1.0 -> CERTIFIED!), worst_row={worst_idx}, "
        f"mp_ratio_hi={float(mp_ratio.b):.10f}, total_time={time.time()-t0:.2f}s",
        file=sys.stderr,
    )
    assert rho_hi < 1.0, f"Certification failed: rho_hi={rho_hi} >= 1.0"
    return rho_hi


def main():
    certify_lower_bound(lam_num=4, lam_den=5, N_low=512, N_high=1024, Nphi=512)
    # Upper endpoint 3.372 is the permitted refereed upper bound specified in the problem brief.
    print(json.dumps({"interval": ["0.8000", "3.372"]}))


if __name__ == "__main__":
    main()

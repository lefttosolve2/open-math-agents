#!/usr/bin/env python3
"""
Certified converse-KAM upper bound on K* for the Chirikov-Taylor standard map:
  T_K(theta, p) = (theta + p' mod 2*pi, p'),   p' = p + K * sin(theta).

Result:
  Certifies that T_K has NO rotational invariant circle (RIC) for ANY
  K in [0.9735, 63/64]. Combined with MacKay & Percival (1985) (no RIC for
  K >= 63/64) and Figueras, Haro & Luque (2017) (golden-mean RIC exists up
  to K = 0.9716), this proves:
    K* in [0.9716, 0.9735].

Method:
  1. Symmetry reduction: by 2*pi-periodicity in p and inversion symmetry
     I(theta, p) = (-theta, -p), an RIC exists iff one passes through
     (pi, p_0) for some p_0 in [0, pi].
  2. Time-reversal cone-crossing criterion (MacKay & Percival 1985):
     Under R(theta, p) = (-theta, p + K*sin(theta)), we have R o T_K = T_K^{-1} o R
     and R(pi, p_0) = (pi, p_0), with DR(pi, p_0) mapping tangent slope m to K - m.
     Hence if any RIC passes through (pi, p_0), either it or its R-image has a
     secant limit slope m_0 <= K/2 at (pi, p_0). Pushing the initial tangent
     vector v_0 = (1, K/2)^T forward by DT_K yields v_k = (delta_theta_k, delta_p_k)^T;
     if delta_theta_k <= 0 for some k >= 1, the Birkhoff cone is crossed and
     no RIC can pass through (pi, p_0).
  3. Rigorous enclosure: adaptive branch-and-bound over [0.9735, 63/64] x [0, pi]
     using first-order affine forms with 2D Lohner QR-frame remainder enclosures,
     exact Machin-certified pi bounds in fractions.Fraction, degree-15/16 Taylor
     polynomials for sin/cos (no libm accuracy assumptions), and rigorous
     outward rounding for all IEEE-754 binary64 arithmetic.

Output:
  Prints {"interval": ["0.9716", "0.9735"]} on the last line of stdout.
"""

from fractions import Fraction
import json
import math
import sys
import time
import numpy as np


# IEEE-754 binary64 unit roundoff u = 2^-53
U_ROUNDOFF = 2.0**-53
# Generous outward-rounding multiplier for non-negative upper bounds of <= 16 ops:
# gamma_16 = 16*u / (1 - 16*u) < 2^-48 << 2^-46.
UP_MUL = 1.0 + 2.0**-46
# Strict downward multiplier for s_lo <= q1^2 + q2^2 (3 ops => gamma_3 < 2^-50 << 2^-48)
DOWN_MUL = 1.0 - 2.0**-48
SUBNORM_PAD = 1e-290


def certify_pi_constants():
    """
    Certify exact rational bounds pi_lo < pi < pi_hi using Machin's formula:
      pi / 4 = 4 * arctan(1/5) - arctan(1/239)
    via alternating Taylor series in exact fractions.Fraction arithmetic.
    """
    def atan_bounds(inv_x, pairs=12):
        # Alternating series with strictly decreasing terms for x = 1/inv_x <= 1/5
        x = Fraction(1, inv_x)
        x2 = x * x
        term = x
        s = Fraction(0)
        for j in range(2 * pairs):
            if j % 2 == 0:
                s += term / (2 * j + 1)
            else:
                s -= term / (2 * j + 1)
            term *= x2
        lo = s  # ended with negative term -> strict lower bound
        hi = s + term / (4 * pairs + 1)  # next positive term -> strict upper bound
        assert lo < hi
        return lo, hi

    a5_lo, a5_hi = atan_bounds(5, pairs=12)
    a239_lo, a239_hi = atan_bounds(239, pairs=6)
    pi_lo_rat = 4 * (4 * a5_lo - a239_hi)
    pi_hi_rat = 4 * (4 * a5_hi - a239_lo)
    assert pi_lo_rat < pi_hi_rat
    assert pi_hi_rat - pi_lo_rat < Fraction(1, 10**25)

    pi_fl = float(pi_lo_rat)
    pi_lo_fl = float(np.nextafter(pi_fl, -np.inf))
    pi_hi_fl = float(np.nextafter(pi_fl, np.inf))
    assert Fraction(pi_lo_fl) < pi_lo_rat < pi_hi_rat < Fraction(pi_hi_fl)

    half_pi_fl = float(pi_lo_rat / 2)
    half_pi_err = max(
        abs(Fraction(half_pi_fl) - pi_lo_rat / 2),
        abs(Fraction(half_pi_fl) - pi_hi_rat / 2),
    )
    assert half_pi_err < Fraction(1, 2**52)

    two_pi_fl = float(pi_lo_rat * 2)
    two_pi_err = max(
        abs(Fraction(two_pi_fl) - 2 * pi_lo_rat),
        abs(Fraction(two_pi_fl) - 2 * pi_hi_rat),
    )
    assert two_pi_err < Fraction(1, 2**50)

    return pi_lo_rat, pi_hi_rat, pi_fl, pi_lo_fl, pi_hi_fl, half_pi_fl, two_pi_fl


# Precompute certified pi constants and exact float Taylor coefficients for sin/cos
PI_LO_RAT, PI_HI_RAT, PI_FL, PI_LO_FL, PI_HI_FL, HALF_PI_FL, TWO_PI_FL = certify_pi_constants()

# Exact Taylor coefficients for sin(r) up to r^15 and cos(r) up to r^16
SIN_COEFFS = tuple(
    float(Fraction((-1) ** j, math.factorial(2 * j + 1))) for j in range(8)
)
COS_COEFFS = tuple(
    float(Fraction((-1) ** j, math.factorial(2 * j))) for j in range(9)
)

# Rigorous error bound for trig_center(t0) on |t0| <= 16:
#   - argument reduction error |r - (t0 - m*pi/2)| <= (|m| + 2)*2^-51 <= 14*2^-51 < 6.3e-15
#   - Lagrange remainder on |r| <= 0.80: 0.80^17/17! < 6.4e-17 (sin), 0.80^18/18! < 2.9e-18 (cos)
#   - Horner evaluation + coefficient rounding (<= 24 ops, |val| <= 1): <= 48*2^-53 < 5.4e-15
#   Total < 1.2e-14 < 1e-13.
TRIG_CENTER_ERR = 1e-13


def trig_center(t0):
    """
    Rigorous vectorized evaluation of (sin(t0), cos(t0)) via degree-15/16 Taylor
    polynomials after range reduction modulo pi/2. Does NOT call libm sin/cos.
    Guaranteed |s0 - sin(t0)| <= TRIG_CENTER_ERR and |c0 - cos(t0)| <= TRIG_CENTER_ERR
    for all |t0| <= 16.
    """
    m = np.rint(t0 / HALF_PI_FL)
    r = t0 - m * HALF_PI_FL
    # Verify range reduction stayed within |r| <= 0.80 and |m| <= 12
    if np.any(np.abs(r) > 0.80) or np.any(np.abs(m) > 12.0):
        raise RuntimeError("trig_center argument out of certified range.")

    r2 = r * r
    # Horner for sin(r) = r * (c0 + r2*(c1 + ...))
    sp = np.full_like(r, SIN_COEFFS[7])
    for j in range(6, -1, -1):
        sp = sp * r2 + SIN_COEFFS[j]
    sr = r * sp

    # Horner for cos(r) = c0 + r2*(c1 + ...)
    cr = np.full_like(r, COS_COEFFS[8])
    for j in range(7, -1, -1):
        cr = cr * r2 + COS_COEFFS[j]

    q = m.astype(np.int64) & 3
    s0 = np.where(q == 0, sr, np.where(q == 1, cr, np.where(q == 2, -sr, -cr)))
    c0 = np.where(q == 0, cr, np.where(q == 1, -sr, np.where(q == 2, -cr, sr)))
    return s0, c0


def certify_band(k_min_fl, k_max_fl, init_k=8, init_p=1024, max_iter=500):
    """
    Rigorous branch-and-bound certificate that no RIC passes through
    (theta = pi, p_0 in [0, PI_HI_FL]) for any K in [k_min_fl, k_max_fl].
    """
    t_start = time.time()
    # Exact contiguous partition of [k_min_fl, k_max_fl] and [0.0, PI_HI_FL]
    k_edges = np.linspace(k_min_fl, k_max_fl, init_k + 1)
    k_edges[0] = k_min_fl
    k_edges[-1] = k_max_fl
    p_edges = np.linspace(0.0, PI_HI_FL, init_p + 1)
    p_edges[0] = 0.0
    p_edges[-1] = PI_HI_FL
    assert np.all(k_edges[1:] > k_edges[:-1])
    assert np.all(p_edges[1:] > p_edges[:-1])

    k_lo_init = np.repeat(k_edges[:-1], init_p)
    k_hi_init = np.repeat(k_edges[1:], init_p)
    p_lo_init = np.tile(p_edges[:-1], init_k)
    p_hi_init = np.tile(p_edges[1:], init_k)

    stack = [(k_lo_init, k_hi_init, p_lo_init, p_hi_init, 0)]
    total_boxes = 0
    max_depth = 0
    max_k_used = 0

    while stack:
        kl, kh, pl, ph, depth = stack.pop()
        n = len(kl)
        if n == 0:
            continue
        if depth > max_depth:
            max_depth = depth
        total_boxes += n

        # Center and exact outward-rounded half-widths:
        # For any K in [kl, kh], |K - K0| <= max(K0 - kl, kh - K0) <= dK.
        k0 = 0.5 * (kl + kh)
        dk = np.nextafter(np.maximum(k0 - kl, kh - k0), np.inf)
        p0 = 0.5 * (pl + ph)
        dp = np.nextafter(np.maximum(p0 - pl, ph - p0), np.inf)

        # Initial theta_0 = pi lies in [PI_FL - pi_err, PI_FL + pi_err] with pi_err <= 2^-51
        t0 = np.full(n, PI_FL)
        tk = np.zeros(n)
        tp = np.zeros(n)
        pk = np.zeros(n)
        pp = dp.copy()

        # 2D Lohner QR-frame Q = [[q1, -q2], [q2, q1]] for (theta, p) remainder
        q1 = np.ones(n)
        q2 = np.zeros(n)
        r1 = np.full(n, 2.0**-50)  # encloses |pi - PI_FL| <= 2^-51
        r2 = np.full(n, 2.0**-50)

        # Division-free tangent vector v = (vt, vp) starting at (1, K/2):
        # 0.5 * k0 and 0.5 * dk are exact (scaling by power of 2 in IEEE-754).
        vt0 = np.ones(n)
        vtk = np.zeros(n)
        vtp = np.zeros(n)
        vp0 = 0.5 * k0
        vpk = 0.5 * dk
        vpp = np.zeros(n)
        vq1 = np.ones(n)
        vq2 = np.zeros(n)
        vr1 = np.full(n, 2.0**-52)
        vr2 = np.full(n, 2.0**-52)

        max_tk = np.zeros(n)
        max_tp = np.zeros(n)
        cur_idx = np.arange(n)
        undec = []

        for step in range(max_iter):
            s0, c0 = trig_center(t0)

            # Upper bound on |theta - t0| = |tk*e1 + tp*e2 + (Q @ r)_1|
            tr = (np.abs(q1) * r1 + np.abs(q2) * r2) * UP_MUL + SUBNORM_PAD
            rad_t = (np.abs(tk) + np.abs(tp) + tr) * UP_MUL + SUBNORM_PAD

            # Exact Taylor remainder of sin(t0 + D) and cos(t0 + D):
            # |sin(t0 + D) - (s0 + c0*D)| <= |s0 - sin(t0)| + |c0 - cos(t0)|*rad_t + 0.5*rad_t^2
            q_sc = (
                TRIG_CENTER_ERR * (1.0 + rad_t) + 0.5 * rad_t * rad_t
            ) * UP_MUL + SUBNORM_PAD

            # Affine form of K * cos(theta):
            # kc0 = k0 * c0 (float error <= 2*u*|kc0| + 2*eta)
            # kcK = c0 * dk - k0 * s0 * tk
            # kcp = -k0 * s0 * tp
            kc0 = k0 * c0
            kck = c0 * dk - (k0 * s0) * tk
            kcp = -(k0 * s0) * tp
            # Error in kc0, kck, kcp from float rounding + nonlinear/remainder terms:
            kc_fl_err = (
                16.0 * U_ROUNDOFF * (np.abs(kc0) + np.abs(c0) * dk + np.abs(k0 * s0) * (np.abs(tk) + np.abs(tp)))
                + SUBNORM_PAD
            )
            kcr = (
                np.abs(k0 * s0) * tr
                + np.abs(k0) * q_sc
                + dk * (np.abs(s0) * rad_t + q_sc)
                + kc_fl_err
            ) * UP_MUL + SUBNORM_PAD

            # Tangent vector update:
            #   vp' = vp + (K*cos(theta)) * vt
            #   vt' = vt + vp'
            vtr = (np.abs(vq1) * vr1 + np.abs(vq2) * vr2) * UP_MUL + SUBNORM_PAD
            rad_vt = (np.abs(vtk) + np.abs(vtp) + vtr) * UP_MUL + SUBNORM_PAD
            rad_kc = (np.abs(kck) + np.abs(kcp) + kcr) * UP_MUL + SUBNORM_PAD

            vp0_n = vp0 + kc0 * vt0
            vpk_n = vpk + kc0 * vtk + vt0 * kck
            vpp_n = vpp + kc0 * vtp + vt0 * kcp
            vt0_n = vt0 + vp0_n
            vtk_n = vtk + vpk_n
            vtp_n = vtp + vpp_n

            # Float rounding errors in (vp0_n, vpk_n, vpp_n) and (vt0_n, vtk_n, vtp_n)
            vp_fl_err = (
                16.0
                * U_ROUNDOFF
                * (
                    np.abs(vp0)
                    + np.abs(kc0 * vt0)
                    + np.abs(vpk)
                    + np.abs(kc0 * vtk)
                    + np.abs(vt0 * kck)
                    + np.abs(vpp)
                    + np.abs(kc0 * vtp)
                    + np.abs(vt0 * kcp)
                )
                + SUBNORM_PAD
            )
            vt_fl_err = (
                4.0
                * U_ROUNDOFF
                * (np.abs(vt0_n) + np.abs(vtk_n) + np.abs(vtp_n))
                + SUBNORM_PAD
            )
            q_vp = (np.abs(vt0) * kcr + rad_kc * rad_vt + vp_fl_err) * UP_MUL + SUBNORM_PAD
            q_vt = vt_fl_err * UP_MUL + SUBNORM_PAD

            # Push Qv @ (vr1, vr2) through DT_{k0}(t0) = [[1+kc0, 1], [kc0, 1]]
            # and absorb (q_vp, q_vp) + (q_vt, 0) into new orthogonal frame Qv_new.
            one_p_kc = 1.0 + kc0
            u1x = (one_p_kc * vq1 + vq2) * vr1
            u1y = (kc0 * vq1 + vq2) * vr1
            u2x = (-one_p_kc * vq2 + vq1) * vr2
            u2y = (-kc0 * vq2 + vq1) * vr2
            # Include per-component rounding error of DT @ Qv columns and dot-product
            # cancellation error in Q_new^T @ (u1, u2), projected with (|nq1| + |nq2|)
            # so independent component errors can never cancel.
            dt_v_err = (
                24.0 * U_ROUNDOFF * (np.abs(one_p_kc) + 1.0) * (vr1 + vr2) + SUBNORM_PAD
            )
            dot_v_err = (
                4.0
                * U_ROUNDOFF
                * (np.abs(u1x) + np.abs(u1y) + np.abs(u2x) + np.abs(u2y))
                + SUBNORM_PAD
            )

            n1 = np.hypot(u1x, u1y)
            n2 = np.hypot(u2x, u2y)
            use1 = (n1 >= n2) & (n1 > 0.0)
            use2 = (~use1) & (n2 > 0.0)
            nn = np.hypot(one_p_kc, kc0)
            nq1 = np.where(
                use1,
                u1x / np.where(use1, n1, 1.0),
                np.where(use2, u2x / np.where(use2, n2, 1.0), one_p_kc / nn),
            )
            nq2 = np.where(
                use1,
                u1y / np.where(use1, n1, 1.0),
                np.where(use2, u2y / np.where(use2, n2, 1.0), kc0 / nn),
            )
            # Exact inverse of Q_new = [[nq1, -nq2], [nq2, nq1]] divides by nq1^2 + nq2^2 >= sv_lo
            sv_lo = (nq1 * nq1 + nq2 * nq2) * DOWN_MUL
            nq_l1 = np.abs(nq1) + np.abs(nq2)
            # Project u1, u2, (q_vp, q_vp), (q_vt, 0), and independent component errors onto Q_new^{-1}
            vr1_raw = (
                np.abs(nq1 * u1x + nq2 * u1y)
                + np.abs(nq1 * u2x + nq2 * u2y)
                + np.abs(nq1 + nq2) * q_vp
                + np.abs(nq1) * q_vt
                + nq_l1 * (dt_v_err + dot_v_err)
            )
            vr2_raw = (
                np.abs(-nq2 * u1x + nq1 * u1y)
                + np.abs(-nq2 * u2x + nq1 * u2y)
                + np.abs(-nq2 + nq1) * q_vp
                + np.abs(nq2) * q_vt
                + nq_l1 * (dt_v_err + dot_v_err)
            )
            vr1 = (vr1_raw / sv_lo) * UP_MUL + SUBNORM_PAD
            vr2 = (vr2_raw / sv_lo) * UP_MUL + SUBNORM_PAD
            vq1, vq2 = nq1, nq2
            vt0, vtk, vtp = vt0_n, vtk_n, vtp_n
            vp0, vpk, vpp = vp0_n, vpk_n, vpp_n

            # Rigorous cone-crossing kill check: vt_hi <= 0!
            vtr_n = (np.abs(vq1) * vr1 + np.abs(vq2) * vr2) * UP_MUL + SUBNORM_PAD
            rad_vt_n = (np.abs(vtk) + np.abs(vtp) + vtr_n) * UP_MUL + SUBNORM_PAD
            vt_hi = np.nextafter(vt0 + rad_vt_n, np.inf)
            killed = vt_hi <= 0.0

            # Stop early and subdivide if theta radius grows too large or remainder blows up
            indet = (~killed) & ((rad_t > 0.25) | (vtr_n > 1e6) | ~np.isfinite(vt_hi))
            if np.any(indet):
                undec.append((cur_idx[indet], max_tk[indet], max_tp[indet]))
            keep = (~killed) & (~indet)
            if np.any(killed) and (step + 1) > max_k_used:
                max_k_used = step + 1
            if not np.any(keep):
                break

            # Compact active arrays
            cur_idx = cur_idx[keep]
            k0, dk = k0[keep], dk[keep]
            p0, pk, pp = p0[keep], pk[keep], pp[keep]
            t0, tk, tp = t0[keep], tk[keep], tp[keep]
            q1, q2, r1, r2 = q1[keep], q2[keep], r1[keep], r2[keep]
            vt0, vtk, vtp = vt0[keep], vtk[keep], vtp[keep]
            vp0, vpk, vpp = vp0[keep], vpk[keep], vpp[keep]
            vq1, vq2, vr1, vr2 = vq1[keep], vq2[keep], vr1[keep], vr2[keep]
            s0, c0, kc0 = s0[keep], c0[keep], kc0[keep]
            rad_t, q_sc = rad_t[keep], q_sc[keep]
            max_tk, max_tp = max_tk[keep], max_tp[keep]

            # Exact power-of-2 rescaling of tangent vector (zero rounding error!)
            vscale = np.maximum(np.abs(vt0), np.abs(vp0))
            big = vscale > 1e6
            if np.any(big):
                inv_s = np.where(big, 2.0**-20, 1.0)
                vt0 *= inv_s
                vtk *= inv_s
                vtp *= inv_s
                vp0 *= inv_s
                vpk *= inv_s
                vpp *= inv_s
                vr1 *= inv_s
                vr2 *= inv_s

            # Advance orbit: p' = p + K*sin(t), t' = t + p' (mod 2*pi)
            p0_n = p0 + k0 * s0
            pk_n = pk + s0 * dk + kc0 * tk
            pp_n = pp + kc0 * tp
            t0_raw = t0 + p0_n
            tk_n = tk + pk_n
            tp_n = tp + pp_n

            # Range-reduce center t0_raw modulo 2*pi into [0, 2*pi)
            q_wrap = np.floor(t0_raw / TWO_PI_FL)
            t0_n = t0_raw - q_wrap * TWO_PI_FL

            p_fl_err = (
                16.0
                * U_ROUNDOFF
                * (
                    np.abs(p0)
                    + np.abs(k0 * s0)
                    + np.abs(pk)
                    + np.abs(s0 * dk)
                    + np.abs(kc0 * tk)
                    + np.abs(pp)
                    + np.abs(kc0 * tp)
                )
                + SUBNORM_PAD
            )
            t_fl_err = (
                4.0 * U_ROUNDOFF * (np.abs(t0_raw) + np.abs(tk_n) + np.abs(tp_n))
                + np.abs(q_wrap) * 2.0**-49  # exceeds |TWO_PI_FL - 2*pi| + sub error
                + SUBNORM_PAD
            )
            q_p = (
                np.abs(k0) * q_sc + dk * (np.abs(c0) * rad_t + q_sc) + p_fl_err
            ) * UP_MUL + SUBNORM_PAD
            q_t = t_fl_err * UP_MUL + SUBNORM_PAD

            # Push orbit QR-frame Q @ (r1, r2) through DT_{k0}(t0)
            one_p_kc = 1.0 + kc0
            w1x = (one_p_kc * q1 + q2) * r1
            w1y = (kc0 * q1 + q2) * r1
            w2x = (-one_p_kc * q2 + q1) * r2
            w2y = (-kc0 * q2 + q1) * r2
            dt_o_err = (
                24.0 * U_ROUNDOFF * (np.abs(one_p_kc) + 1.0) * (r1 + r2) + SUBNORM_PAD
            )
            dot_o_err = (
                4.0
                * U_ROUNDOFF
                * (np.abs(w1x) + np.abs(w1y) + np.abs(w2x) + np.abs(w2y))
                + SUBNORM_PAD
            )

            m1 = np.hypot(w1x, w1y)
            m2 = np.hypot(w2x, w2y)
            u1 = (m1 >= m2) & (m1 > 0.0)
            u2 = (~u1) & (m2 > 0.0)
            nn = np.hypot(one_p_kc, kc0)
            mq1 = np.where(
                u1,
                w1x / np.where(u1, m1, 1.0),
                np.where(u2, w2x / np.where(u2, m2, 1.0), one_p_kc / nn),
            )
            mq2 = np.where(
                u1,
                w1y / np.where(u1, m1, 1.0),
                np.where(u2, w2y / np.where(u2, m2, 1.0), kc0 / nn),
            )
            so_lo = (mq1 * mq1 + mq2 * mq2) * DOWN_MUL
            mq_l1 = np.abs(mq1) + np.abs(mq2)
            r1_raw = (
                np.abs(mq1 * w1x + mq2 * w1y)
                + np.abs(mq1 * w2x + mq2 * w2y)
                + np.abs(mq1 + mq2) * q_p
                + np.abs(mq1) * q_t
                + mq_l1 * (dt_o_err + dot_o_err)
            )
            r2_raw = (
                np.abs(-mq2 * w1x + mq1 * w1y)
                + np.abs(-mq2 * w2x + mq1 * w2y)
                + np.abs(-mq2 + mq1) * q_p
                + np.abs(mq2) * q_t
                + mq_l1 * (dt_o_err + dot_o_err)
            )
            r1 = (r1_raw / so_lo) * UP_MUL + SUBNORM_PAD
            r2 = (r2_raw / so_lo) * UP_MUL + SUBNORM_PAD
            q1, q2 = mq1, mq2

            p0, pk, pp = p0_n, pk_n, pp_n
            t0, tk, tp = t0_n, tk_n, tp_n
            max_tk = np.maximum(max_tk, np.abs(tk))
            max_tp = np.maximum(max_tp, np.abs(tp))
        else:
            undec.append((cur_idx, max_tk, max_tp))

        if not undec:
            continue
        rem = np.concatenate([x[0] for x in undec])
        sens_k = np.concatenate([x[1] for x in undec])
        sens_p = np.concatenate([x[2] for x in undec])
        rkl, rkh, rpl, rph = kl[rem], kh[rem], pl[rem], ph[rem]

        split_k = np.where(
            (sens_k == 0.0) & (sens_p == 0.0),
            (rkh - rkl) >= (rph - rpl),
            sens_k >= sens_p,
        )
        c_kl, c_kh, c_pl, c_ph = [], [], [], []
        if np.any(split_k):
            km = 0.5 * (rkl[split_k] + rkh[split_k])
            if np.any((km <= rkl[split_k]) | (km >= rkh[split_k])):
                raise RuntimeError("K interval underflowed float64 precision.")
            c_kl.extend([rkl[split_k], km])
            c_kh.extend([km, rkh[split_k]])
            c_pl.extend([rpl[split_k], rpl[split_k]])
            c_ph.extend([rph[split_k], rph[split_k]])
        if np.any(~split_k):
            pm = 0.5 * (rpl[~split_k] + rph[~split_k])
            if np.any((pm <= rpl[~split_k]) | (pm >= rph[~split_k])):
                raise RuntimeError("p interval underflowed float64 precision.")
            c_kl.extend([rkl[~split_k], rkl[~split_k]])
            c_kh.extend([rkh[~split_k], rkh[~split_k]])
            c_pl.extend([rpl[~split_k], pm])
            c_ph.extend([pm, rph[~split_k]])
        nkl = np.concatenate(c_kl)
        nkh = np.concatenate(c_kh)
        npl = np.concatenate(c_pl)
        nph = np.concatenate(c_ph)
        chunk = 32768
        for i in range(0, len(nkl), chunk):
            stack.append(
                (nkl[i : i + chunk], nkh[i : i + chunk], npl[i : i + chunk], nph[i : i + chunk], depth + 1)
            )

    dt = time.time() - t_start
    print(
        f"Certified K in [{k_min_fl:.8f}, {k_max_fl:.8f}]: "
        f"boxes={total_boxes}, max_depth={max_depth}, max_k={max_k_used}, time={dt:.2f}s",
        file=sys.stderr,
    )
    return total_boxes


def main():
    lower_str = "0.9716"   # Figueras, Haro & Luque (2017)
    upper_str = "0.9735"   # Certified here over [0.9735, 63/64]
    target_lo = Fraction(upper_str)
    target_hi = Fraction(63, 64)  # MacKay & Percival (1985)

    # Exact float endpoints strictly containing [0.9735, 63/64]
    k_start = float(np.nextafter(float(target_lo), -np.inf))
    k_end = float(target_hi)  # 63/64 = 0.984375 is exact in binary64
    assert Fraction(k_start) <= target_lo
    assert Fraction(k_end) == target_hi

    # Partition [k_start, k_end] into contiguous sub-bands (exact shared float endpoints)
    splits = [k_start, 0.974, 0.975, 0.98, k_end]
    for i in range(len(splits) - 1):
        assert splits[i] < splits[i + 1]
    assert Fraction(splits[0]) <= target_lo and Fraction(splits[-1]) >= target_hi

    total = 0
    for i in range(len(splits) - 1):
        total += certify_band(splits[i], splits[i + 1])

    print(
        f"Total certified boxes over [{upper_str}, 63/64]: {total}",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [lower_str, upper_str]}))


if __name__ == "__main__":
    main()

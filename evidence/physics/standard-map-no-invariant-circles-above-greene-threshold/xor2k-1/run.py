#!/usr/bin/env python3
"""Certified rigorous converse-KAM upper bound for the Chirikov-Taylor standard map.

Proves via outward-rounded IEEE-754 interval arithmetic and Lohner 2D QR rotated-rectangle
enclosures that the standard map
    T_K(theta, p) = (theta + p', p'),   p' = p + K * sin(theta),   (theta, p) in T x R
has NO rotational invariant circle (RIC) for ANY K in [977/1000, 63/64] = [0.977, 0.984375].

Combined with MacKay & Percival (1985) (no RIC for K >= 63/64) and Figueras, Haro & Luque
(2017) (golden RIC exists up to K = 0.9716 = 2429/2500), this certifies:
    K* in [2429/2500, 977/1000] = [0.9716, 0.977].

Theorem summary (complete self-contained proof in README.md):
1. Symmetry reduction to theta = pi, p in [0, pi]:
   Every RIC Gamma = {(theta, f(theta))} shifts vertically by 2*pi*k so f(pi) in [-pi, pi],
   and central inversion S(theta, p) = (-theta, -p) commutes with T_K and maps (pi, p) to
   (pi, -p) on T x R. Hence T_K has an RIC iff it has an RIC passing through z_0 = (pi, p_0)
   for some p_0 in [0, pi].
2. Secant-slope strict positivity (no differentiability assumed on f):
   By Birkhoff's theorem, f is Lipschitz and theta -> theta_n(theta) is an orientation-
   preserving circle homeomorphism lift for every n in Z. Taking any convergent left-hand
   secant slope limit m_0^- at theta = pi, the tangent iterates (a_n, b_n)^T = DT_K^n(z_0)(1, m_0^-)^T
   satisfy a_n >= 0 for all n in Z. Since a_{n+1} = b_n and a_{n-1} = -b_n whenever a_n = 0
   (with det DT_K^n = 1 => b_n != 0), we must have a_n(m_0^-) > 0 STRICTLY for all n in Z.
3. Reversibility averaging at theta = pi:
   The involution R(theta, p) = (-theta, p + K*sin(theta)) satisfies R o T_K = T_K^{-1} o R
   and maps Gamma to another RIC R(Gamma) = {(phi, f(-phi) - K*sin(phi))} passing through
   the same point z_0 = (pi, p_0) with right-hand secant slope limit K - m_0^-. Thus
   a_n(K - m_0^-) > 0 for all n in Z as well. Because m -> a_n(m) is affine,
       alpha_n := [DT_K^n(pi, p_0) (1, K/2)^T]_theta = (a_n(m_0^-) + a_n(K - m_0^-)) / 2 > 0
   strictly for EVERY n >= 1.
4. One-sided slope-ratio kill criterion (zero tangent wrapping):
   Setting m_n = beta_n / alpha_n with m_0 = K/2, we have alpha_{n+1}/alpha_n = d_n :=
   1 + K*cos(theta_n) + m_n and m_{n+1} = 1 - 1/d_n while alpha_1, ..., alpha_n > 0.
   Because d_n and 1 - 1/d_n are strictly increasing in m_n (for d_n > 0), propagating a
   rigorous upper bound m_hi on m_n for all surviving points in a box (K, p_0) yields:
   if d_hi = 1 + (K*cos(theta_n))_hi + m_hi <= 0 at ANY step n >= 1, then EVERY point
   (K, p_0) in that box has alpha_k <= 0 for some 1 <= k <= n, so NO RIC can pass through
   (pi, p_0) for any (K, p_0) in the box.
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

# Claimed certified rational endpoints:
# Lower bound: Figueras, Haro & Luque (2017), K* >= 0.9716 = 2429/2500.
# Upper bound: Certified here by covering the full continuum [B_CLAIM, 63/64] x [0, pi].
A_CLAIM = Fraction(2429, 2500)
B_CLAIM = Fraction(977, 1000)
MP_UPPER = Fraction(63, 64)

TWO_PI = 2.0 * math.pi
TWO_PI_LO = math.nextafter(TWO_PI, 0.0)
PI_HI = math.nextafter(math.pi, 4.0)
U = 2.0**-53  # IEEE-754 binary64 unit roundoff
EPS_TRIG = 1e-14  # > 90 ULPs conservative bound on libm sin/cos in [-4, 4]


def sanity_check_constants_and_kam() -> None:
    """Verify exact rational containment of float constants and non-triviality at K = 0.5."""
    # Exact rational checks on pi and 2*pi enclosures
    assert Fraction(PI_HI) > Fraction(314159265358979324, 10**17), "PI_HI must exceed pi"
    assert abs(Fraction(TWO_PI) - 2 * Fraction(314159265358979323846, 10**20)) < Fraction(1, 10**15)
    assert Fraction(TWO_PI_LO) < 2 * Fraction(3141592653589793238, 10**18)

    # Exact rational containment of [B_CLAIM, 63/64] inside float interval [K_lo_f, K_hi_f]
    k_lo_f = math.nextafter(float(B_CLAIM), -math.inf)
    k_hi_f = float(MP_UPPER)
    assert Fraction(k_lo_f) <= B_CLAIM, "Float K_lo must be <= exact B_CLAIM"
    assert Fraction(k_hi_f) >= MP_UPPER, "Float K_hi must be >= exact 63/64"

    # Non-triviality check: at K = 0.5 (well below K*), KAM circles exist and MUST survive!
    K = 0.5
    survived = 0
    for i in range(401):
        p = math.pi * i / 400.0
        th = math.pi
        a, b = 1.0, 0.5 * K
        ok = True
        for _ in range(120):
            c = K * math.cos(th)
            b = c * a + b
            a = a + b
            if a <= 0.0:
                ok = False
                break
            p = p + K * math.sin(th)
            th = th + p
        if ok:
            survived += 1
    assert survived >= 100, f"Sanity failure at K=0.5: only {survived}/401 survived"


def certify_continuum(
    k_lo_exact: Fraction,
    k_hi_exact: Fraction,
    k_scale: float = 0.5,
    max_rounds: int = 36,
    chunk_size: int = 65536,
) -> tuple[int, int, float]:
    """Certify that no RIC exists for any K in [k_lo_exact, k_hi_exact]."""
    t0 = time.monotonic()

    # Strictly outward float endpoints containing [k_lo_exact, k_hi_exact]
    k_lo_f = math.nextafter(float(k_lo_exact), -math.inf)
    k_hi_f = float(k_hi_exact)
    if Fraction(k_hi_f) < k_hi_exact:
        k_hi_f = math.nextafter(k_hi_f, math.inf)
    assert Fraction(k_lo_f) <= k_lo_exact and Fraction(k_hi_f) >= k_hi_exact

    # Exact gap-free initial cover of [0, pi] (p_edges[-1] = PI_HI > pi)
    R0 = 1024
    p_edges = np.linspace(0.0, PI_HI, R0 + 1, dtype=np.float64)
    p_edges[0] = 0.0
    p_edges[-1] = PI_HI

    k0s = np.full(R0, k_lo_f, dtype=np.float64)
    k1s = np.full(R0, k_hi_f, dtype=np.float64)
    p0s = p_edges[:-1].copy()
    p1s = p_edges[1:].copy()

    tot_boxes = 0
    for rd in range(1, max_rounds + 1):
        M_tot = len(k0s)
        if M_tot == 0:
            return tot_boxes, rd - 1, time.monotonic() - t0
        tot_boxes += M_tot
        max_N = min(280, 22 + 10 * rd)
        alive_all = np.zeros(M_tot, dtype=bool)

        for start in range(0, M_tot, chunk_size):
            end = min(M_tot, start + chunk_size)
            ks0 = k0s[start:end]
            ks1 = k1s[start:end]
            ps0 = p0s[start:end]
            ps1 = p1s[start:end]
            M = end - start

            # Outward half-widths around float center so [k0-dK, k0+dK] >= [ks0, ks1]
            k0 = 0.5 * (ks0 + ks1)
            dK = np.maximum(np.nextafter(ks1 - k0, np.inf), np.nextafter(k0 - ks0, np.inf))
            p0 = 0.5 * (ps0 + ps1)
            dp = np.maximum(np.nextafter(ps1 - p0, np.inf), np.nextafter(p0 - ps0, np.inf))

            # Initial state at theta_0 = pi (|pi - float(pi)| < 1.3e-16 < 1e-15 = r1)
            th = np.full(M, math.pi, dtype=np.float64)
            pv = p0.copy()
            q1x = np.ones(M, dtype=np.float64)
            q1y = np.zeros(M, dtype=np.float64)
            r1 = np.full(M, 1e-15, dtype=np.float64)
            r2 = dp.copy()
            jt = np.zeros(M, dtype=np.float64)
            jp = np.zeros(M, dtype=np.float64)
            m_hi = np.nextafter(0.5 * ks1, np.inf)
            alive = np.ones(M, dtype=bool)

            for n in range(1, max_N + 1):
                if not np.any(alive):
                    break
                q2x = -q1y
                q2y = q1x

                # Rigorous upper bound R_th on |theta_n - th| (mod 2*pi)
                R_th = (np.abs(jt) * dK + np.abs(q1x) * r1 + np.abs(q2x) * r2) * (1.0 + 16.0 * U) + 1e-15

                # Since |th| <= pi + 1e-12, cos reaches +1 on [th - R_th, th + R_th] iff
                # R_th >= pi or 0 in [lo, hi] or +-2*pi in [lo, hi].
                lo = np.nextafter(th - R_th, -np.inf)
                hi = np.nextafter(th + R_th, np.inf)
                has_max = (R_th >= math.pi) | (np.abs(th) <= R_th) | (hi >= TWO_PI_LO) | (lo <= -TWO_PI_LO)
                c_hi = np.where(has_max, 1.0, np.minimum(1.0, np.maximum(np.cos(lo), np.cos(hi)) + EPS_TRIG))
                Kc_hi = np.nextafter(np.where(c_hi >= 0.0, ks1 * c_hi, ks0 * c_hi), np.inf)
                d_hi = np.nextafter(np.nextafter(1.0 + Kc_hi, np.inf) + m_hi, np.inf)

                # Kill every box where d_hi <= 0 (guarantees alpha_n <= 0 for all (K, p_0) in box)
                alive &= d_hi > 0.0
                if not np.any(alive):
                    break

                inv_d_lo = np.nextafter(1.0 / np.where(alive, d_hi, 1.0), -np.inf)
                m_hi = np.where(alive, np.nextafter(1.0 - inv_d_lo, np.inf), -1e9)
                if n == max_N:
                    break

                # Lohner 2D orthogonal-frame propagation
                blown = (~alive) | (R_th > 1.5)
                s0 = np.sin(th)
                c0 = np.cos(th)
                kc = k0 * c0

                # Center orbit update with mod 2*pi reduction keeping |th| <= pi
                ks_val = k0 * s0
                pv_new = pv + ks_val
                th_raw = th + pv_new
                m_wrap = np.round(th_raw / TWO_PI)
                th_new = th_raw - m_wrap * TWO_PI

                # Explicit rigorous bounds on center rounding, Taylor remainder, and linear rounding
                e_cen_p = 8.0 * U * (np.abs(pv_new) + np.abs(pv) + np.abs(ks_val)) + k0 * EPS_TRIG + 1e-30
                e_cen_th = 8.0 * U * (np.abs(th_raw) + np.abs(th_new) + np.abs(m_wrap) * 7.0) + np.abs(m_wrap) * 1e-14
                rem_sin = np.where(blown, 10.0, 0.5 * R_th * R_th * (1.0 + 8.0 * U))
                r_kick = np.where(
                    blown,
                    10.0,
                    k0 * rem_sin
                    + (k0 * EPS_TRIG + 4.0 * U * np.abs(kc)) * R_th
                    + dK * (np.abs(c0) * R_th + rem_sin + EPS_TRIG)
                    + e_cen_p,
                )

                # Linear action J = [[1 + kc, 1], [kc, 1]] on q1*r1, q2*r2, and (jt, jp)
                v1y = (kc * q1x + q1y) * r1
                v1x = q1x * r1 + v1y
                v2y = (kc * q2x + q2y) * r2
                v2x = q2x * r2 + v2y
                jp_new = jp + kc * jt + s0
                jt_new = jt + jp_new

                lin_scale = (
                    np.abs(v1x)
                    + np.abs(v1y)
                    + np.abs(v2x)
                    + np.abs(v2y)
                    + (np.abs(jt_new) + np.abs(jp_new) + np.abs(jt) + np.abs(jp) + 1.0) * dK
                    + 1.0
                )
                e_lin = 16.0 * U * lin_scale
                e_th_tot = e_cen_th + e_lin
                e_p_tot = e_lin

                # Re-align orthogonal basis Q' = [nq1, nq2] with the longer of v1, v2
                n1 = np.hypot(v1x, v1y)
                n2 = np.hypot(v2x, v2y)
                use1 = (n1 >= n2) & (n1 > 0.0)
                use2 = (~use1) & (n2 > 0.0)
                nq1x = np.where(use1, v1x / np.where(use1, n1, 1.0), np.where(use2, v2x / np.where(use2, n2, 1.0), 1.0))
                nq1y = np.where(use1, v1y / np.where(use1, n1, 1.0), np.where(use2, v2y / np.where(use2, n2, 1.0), 0.0))
                nq2x = -nq1y
                nq2y = nq1x

                # Exact inverse Q'^{-1} = (1 / delta) * Q'^T with certified lower bound delta_lo <= nq1x^2 + nq1y^2
                delta_lo = np.nextafter(
                    np.nextafter(nq1x * nq1x, -np.inf) + np.nextafter(nq1y * nq1y, -np.inf), -np.inf
                )
                inv_delta_hi = np.nextafter(1.0 / np.where(blown, 1.0, delta_lo), np.inf)

                nr1_num = (
                    np.abs(nq1x * v1x + nq1y * v1y)
                    + np.abs(nq1x * v2x + nq1y * v2y)
                    + np.abs(nq1x + nq1y) * r_kick
                    + np.abs(nq1x) * e_th_tot
                    + np.abs(nq1y) * e_p_tot
                )
                nr2_num = (
                    np.abs(nq2x * v1x + nq2y * v1y)
                    + np.abs(nq2x * v2x + nq2y * v2y)
                    + np.abs(nq2x + nq2y) * r_kick
                    + np.abs(nq2x) * e_th_tot
                    + np.abs(nq2y) * e_p_tot
                )
                nr1 = nr1_num * inv_delta_hi * (1.0 + 32.0 * U) + 1e-15
                nr2 = nr2_num * inv_delta_hi * (1.0 + 32.0 * U) + 1e-15

                q1x = np.where(blown, 1.0, nq1x)
                q1y = np.where(blown, 0.0, nq1y)
                r1 = np.where(blown, 10.0, nr1)
                r2 = np.where(blown, 10.0, nr2)
                jp = np.where(blown, 0.0, jp_new)
                jt = np.where(blown, 0.0, jt_new)
                pv = pv_new
                th = th_new

            alive_all[start:end] = alive

        idx = np.where(alive_all)[0]
        n_al = len(idx)
        print(
            f"round {rd:2d} (max_N={max_N:3d}): tested={M_tot:7d}, alive={n_al:7d}, elapsed={time.monotonic()-t0:.2f}s",
            file=sys.stderr,
        )
        if n_al == 0:
            return tot_boxes, rd, time.monotonic() - t0

        # Exact gap-free bisection of surviving boxes along dominant scaled axis
        sk0 = k0s[idx]
        sk1 = k1s[idx]
        sp0 = p0s[idx]
        sp1 = p1s[idx]
        sdk = (sk1 - sk0) * k_scale >= (sp1 - sp0)
        km = 0.5 * (sk0 + sk1)
        pm = 0.5 * (sp0 + sp1)
        # Ensure strict progress (never stall on 1-ULP boxes)
        assert np.all(np.where(sdk, (km > sk0) & (km < sk1), (pm > sp0) & (pm < sp1))), "Box reached float64 resolution"
        k0s = np.concatenate([sk0, np.where(sdk, km, sk0)])
        k1s = np.concatenate([np.where(sdk, km, sk1), sk1])
        p0s = np.concatenate([sp0, np.where(sdk, sp0, pm)])
        p1s = np.concatenate([np.where(sdk, sp1, pm), sp1])

    raise RuntimeError(f"Did not certify within {max_rounds} rounds ({len(k0s)} boxes remaining)")


def main() -> None:
    sanity_check_constants_and_kam()
    tot_boxes, rounds, elapsed = certify_continuum(B_CLAIM, MP_UPPER)
    print(
        f"CERTIFIED: no RIC for any K in [{B_CLAIM}, {MP_UPPER}] "
        f"({tot_boxes} boxes across {rounds} rounds in {elapsed:.2f}s)",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [f"{A_CLAIM.numerator}/{A_CLAIM.denominator}", f"{B_CLAIM.numerator}/{B_CLAIM.denominator}"]}))


if __name__ == "__main__":
    main()

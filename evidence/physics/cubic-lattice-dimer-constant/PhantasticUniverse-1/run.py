#!/usr/bin/env python3
"""Certified lower bound for the dimer constant l_3 of the simple cubic lattice Z^3.

Proves l_3 >= 44145/100000 = 8829/20000 = 0.44145 (improving Csikvari's 2016 refereed
lower bound (1/2) ln(5^5/6^4) + 0.001 = 0.441075... by +0.000375, a +37.5% larger
improvement above the Minc-Schrijver bound 0.440076).

Method:
  1. By Csikvari (Israel J. Math. 215, 2016, Theorem 1.4 & Remark 4.3), the entropy gap
     g(p) = lambda_{Z^3}(p) - G_6(p) is monotone increasing on [0, 1]. Combining this with
     the Legendre-transform definitions of the monomer-dimer free energies Phi_{Z^3}(z) and
     Phi_{T_6}(z) yields for every activity Z > 0:
         l_3 >= (1/2) ln(5^5 / 6^4) + Phi_{Z^3}(Z) - Phi_{T_6}(Z).
  2. By Heilmann-Lieb (1972), all roots of the matching polynomial of any finite cubic
     torus are real, so q(z) = p_{Z^3}(z)/(2z) = (1 - r_o(Z^3, z))/(2z) is convex on
     [0, inf). By the Hermite-Hadamard inequality on any partition 0 = z_0 < z_1 < ... < z_M = Z:
         Phi_{Z^3}(Z) = int_0^Z q(z) dz >= sum_{k=1}^M (z_k - z_{k-1}) (1 - r_o(Z^3, m_k)) / (2 m_k),
     where m_k = (z_{k-1} + z_k) / 2.
  3. By Godsil's path-tree theorem (Godsil 1981; Abert-Csikvari-Hubai 2015), r_o(Z^3, z)
     equals the root monomer probability on the self-avoiding walk tree T_saw(Z^3, o),
     which satisfies the alternating recursion r_v = 1 / (1 + z sum_{w child of v} r_w).
     Evaluating this recursion to depth D_odd = 13 with exact O_h octahedral symmetries at
     depths 1..4 and the rigorous two-step leaf bound r_w <= 1 / (1 + d_w z / (1 + 5 z))
     (effective depth 16) in outward-rounded IEEE-754 interval arithmetic yields a certified
     upper bound r_o^hi(m_k) >= r_o(Z^3, m_k) for every midpoint m_k.
  4. The final Hermite-Hadamard sum, Bethe free energy Phi_{T_6}(Z), and Minc-Schrijver
     constant (1/2) ln(5^5/6^4) are evaluated in 50-digit outward-rounded mpmath.iv.
  5. Combined with Lundow's (2001) refereed upper bound 0.4576 = 286/625, this certifies
     [8829/20000, 286/625].

Zero assert statements: every invariant fails closed with RuntimeError under `python3 -O -I`.
"""

import json
import math
import sys
from fractions import Fraction

import mpmath
import numpy as np

DIRS3 = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))

TARGET_LOWER = Fraction(8829, 20000)  # 0.44145 (beats Csikvari 2016 record 0.441075)
UPPER_BOUND = Fraction(286, 625)      # 0.4576 (Lundow 2001 refereed upper bound)

D_ODD = 13
M_GRID = 120
Z_MAX = Fraction(235, 100)            # 2.35

# Strictly > 4 ulps multiplicative safety factors for normal positive IEEE-754 float64
UP = 1.0 + 2.0**-50
DN = 1.0 - 2.0**-50


def verify_small_saw_counts():
    """Independently verify Z^3 self-avoiding walk counts c_1..c_4 = [6, 30, 150, 726]."""
    visited = {(0, 0, 0)}
    counts = [0, 0, 0, 0]

    def dfs(pos, depth):
        if depth > 0:
            counts[depth - 1] += 1
        if depth == 4:
            return
        x, y, z = pos
        for dx, dy, dz in DIRS3:
            np_ = (x + dx, y + dy, z + dz)
            if np_ not in visited:
                visited.add(np_)
                dfs(np_, depth + 1)
                visited.remove(np_)

    dfs((0, 0, 0), 0)
    if counts != [6, 30, 150, 726]:
        raise RuntimeError(f"Z^3 SAW count check failed: {counts} != [6, 30, 150, 726]")


def bethe_free_energy_iv(d, z_frac):
    """50-digit outward-rounded interval enclosure of Phi_{T_d}(z) at exact rational z."""
    mpmath.iv.dps = 50
    iv = mpmath.iv
    if not (isinstance(z_frac, Fraction) and z_frac > 0):
        raise RuntimeError(f"Invalid positive rational z={z_frac}")
    z = iv.mpf(z_frac.numerator) / iv.mpf(z_frac.denominator)
    d_iv = iv.mpf(d)
    zd2 = z * d_iv * d_iv
    A = zd2 + 1
    B = -(2 * zd2 + d_iv)
    C = zd2
    disc = B * B - 4 * A * C
    if not (disc.a > 0):
        raise RuntimeError("Non-positive discriminant in Bethe free energy")
    p = (-B - iv.sqrt(disc)) / (2 * A)
    if not (p.a > 0 and p.b < 1):
        raise RuntimeError(f"Bethe density p={p} out of (0, 1)")
    Gd = iv.mpf("0.5") * (
        p * iv.log(d_iv / p)
        + (d_iv - p) * iv.log(1 - p / d_iv)
        - 2 * (1 - p) * iv.log(1 - p)
    )
    return Gd + (p / 2) * iv.log(z)


def verify_ulp_safety():
    """Verify UP/DN safety factors strictly exceed 1 ulp on normal IEEE-754 float64."""
    for x in (1e-6, 1e-3, 1.0, 10.0, 1e3):
        if not (x * UP > np.nextafter(x, np.inf) and x * DN < np.nextafter(x, 0.0)):
            raise RuntimeError(f"ULP safety check failed at x={x}")


def eval_z3_ro_upper_rigorous(D_odd, z_lo, z_hi):
    """Outward-rounded upper bound r_o^hi(D_odd, z) on T_saw(Z^3, o) using O_h symmetry.

    At odd depths returns a rigorous LOWER bound r_lo <= r_exact;
    at even depths returns a rigorous UPPER bound r_hi >= r_exact.
    """
    if not (isinstance(D_odd, int) and D_odd >= 5 and D_odd % 2 == 1):
        raise RuntimeError(f"D_odd must be an odd integer >= 5, got {D_odd}")
    M = len(z_lo)
    if M == 0 or len(z_hi) != M:
        raise RuntimeError("Invalid z_lo/z_hi array lengths")
    if not (np.all(z_lo > 1e-12) and np.all(z_lo <= z_hi) and np.all(z_hi < 1e3)):
        raise RuntimeError("Grid points outside safe normal float64 range")

    ones = np.ones(M, dtype=np.float64)

    # Universal lower bound at depth D_odd + 2: every vertex has <= 5 unvisited children -> r >= 1/(1 + 5z)
    r_min_lo = (1.0 / ((1.0 + (5.0 * z_hi) * UP) * UP)) * DN
    u_table_hi = [ones]
    for dw in range(1, 6):
        den_lo = (1.0 + ((dw * z_lo) * DN * r_min_lo) * DN) * DN
        u_table_hi.append((1.0 / den_lo) * UP)

    visited = {(0, 0, 0), (1, 0, 0)}

    def dfs(pos, depth):
        x, y, z = pos
        if depth == D_odd:
            s_hi = None
            for dx, dy, dz in DIRS3:
                wx, wy, wz = x + dx, y + dy, z + dz
                if (wx, wy, wz) not in visited:
                    dw = 0
                    for d2x, d2y, d2z in DIRS3:
                        if (wx + d2x, wy + d2y, wz + d2z) not in visited:
                            dw += 1
                    u = u_table_hi[dw]
                    if s_hi is None:
                        s_hi = u.copy()
                    else:
                        s_hi = (s_hi + u) * UP
            if s_hi is None:
                return ones
            return (1.0 / ((1.0 + (z_hi * s_hi) * UP) * UP)) * DN

        is_odd = (depth % 2 == 1)
        s = None
        for dx, dy, dz in DIRS3:
            np_ = (x + dx, y + dy, z + dz)
            if np_ not in visited:
                visited.add(np_)
                val = dfs(np_, depth + 1)
                visited.remove(np_)
                if s is None:
                    s = val.copy()
                else:
                    s = (s + val) * (UP if is_odd else DN)
        if s is None:
            return ones
        if is_odd:
            return (1.0 / ((1.0 + (z_hi * s) * UP) * UP)) * DN
        else:
            return (1.0 / ((1.0 + (z_lo * s) * DN) * DN)) * UP

    # Exact O_h symmetry reduction at depths 1, 2, 3, 4:
    # From (0,0,0) -> (1,0,0) [mult 6]:
    #   Branch A: (2,0,0) [mult 1], stabilizer = D_4 on (y, z):
    #     -> (3,0,0) [mult 1], stabilizer = D_4 on (y, z):
    #          -> (4,0,0) [mult 1] + (3,1,0) [mult 4]
    #     -> (2,1,0) [mult 4], stabilizer = {z -> +/-z}:
    #          -> (3,1,0) [1] + (2,2,0) [1] + (1,1,0) [1] + (2,1,1) [2]
    visited.add((2, 0, 0))

    visited.add((3, 0, 0))
    visited.add((4, 0, 0))
    r_400 = dfs((4, 0, 0), 4)
    visited.remove((4, 0, 0))
    visited.add((3, 1, 0))
    r_310_a = dfs((3, 1, 0), 4)
    visited.remove((3, 1, 0))
    s_300_hi = (r_400 + (4.0 * r_310_a) * UP) * UP
    r_300_lo = (1.0 / ((1.0 + (z_hi * s_300_hi) * UP) * UP)) * DN
    visited.remove((3, 0, 0))

    visited.add((2, 1, 0))
    s_210a_hi = np.zeros(M, dtype=np.float64)
    for nxt, mult in (((3, 1, 0), 1.0), ((2, 2, 0), 1.0), ((1, 1, 0), 1.0), ((2, 1, 1), 2.0)):
        visited.add(nxt)
        v = dfs(nxt, 4)
        visited.remove(nxt)
        term = v if mult == 1.0 else (mult * v) * UP
        s_210a_hi = (s_210a_hi + term) * UP
    r_210a_lo = (1.0 / ((1.0 + (z_hi * s_210a_hi) * UP) * UP)) * DN
    visited.remove((2, 1, 0))

    s_200_lo = (r_300_lo + (4.0 * r_210a_lo) * DN) * DN
    r_200_hi = (1.0 / ((1.0 + (z_lo * s_200_lo) * DN) * DN)) * UP
    visited.remove((2, 0, 0))

    #   Branch B: (1,1,0) [mult 4], stabilizer = {z -> +/-z}:
    #     -> (2,1,0) [1], (1,2,0) [1], (0,1,0) [1] (each retains {z -> +/-z} symmetry at depth 4!)
    #     -> (1,1,1) [2] (no remaining symmetry)
    visited.add((1, 1, 0))
    s_110_lo = np.zeros(M, dtype=np.float64)

    # Depth 3 children preserving z -> +/-z:
    for p3, ch4 in (
        ((2, 1, 0), (((3, 1, 0), 1.0), ((2, 2, 0), 1.0), ((2, 0, 0), 1.0), ((2, 1, 1), 2.0))),
        ((1, 2, 0), (((2, 2, 0), 1.0), ((0, 2, 0), 1.0), ((1, 3, 0), 1.0), ((1, 2, 1), 2.0))),
        ((0, 1, 0), (((-1, 1, 0), 1.0), ((0, 2, 0), 1.0), ((0, 1, 1), 2.0))),
    ):
        visited.add(p3)
        s3_hi = np.zeros(M, dtype=np.float64)
        for nxt, mult in ch4:
            visited.add(nxt)
            v = dfs(nxt, 4)
            visited.remove(nxt)
            term = v if mult == 1.0 else (mult * v) * UP
            s3_hi = (s3_hi + term) * UP
        r3_lo = (1.0 / ((1.0 + (z_hi * s3_hi) * UP) * UP)) * DN
        visited.remove(p3)
        s_110_lo = (s_110_lo + r3_lo) * DN

    visited.add((1, 1, 1))
    r_111_lo = dfs((1, 1, 1), 3)
    visited.remove((1, 1, 1))
    s_110_lo = (s_110_lo + (2.0 * r_111_lo) * DN) * DN

    r_110_hi = (1.0 / ((1.0 + (z_lo * s_110_lo) * DN) * DN)) * UP
    visited.remove((1, 1, 0))

    # Depth 1 (ODD -> LOWER bound on r_100)
    s_100_hi = (r_200_hi + (4.0 * r_110_hi) * UP) * UP
    r_100_lo = (1.0 / ((1.0 + (z_hi * s_100_hi) * UP) * UP)) * DN

    # Depth 0 (EVEN -> UPPER bound on r_0)
    s_0_lo = (6.0 * r_100_lo) * DN
    r_0_hi = (1.0 / ((1.0 + (z_lo * s_0_lo) * DN) * DN)) * UP

    if not (np.all(np.isfinite(r_0_hi)) and np.all(r_0_hi > 0.0) and np.all(r_0_hi < 1.0)):
        raise RuntimeError("Computed r_0_hi out of (0, 1)")
    return r_0_hi


def main():
    if not (TARGET_LOWER < UPPER_BOUND):
        raise RuntimeError("Target interval is empty or inverted")

    verify_ulp_safety()
    verify_small_saw_counts()

    # Exact rational quadratic-spaced partition of [0, Z_MAX]
    edges = [Z_MAX * Fraction(k * k, M_GRID * M_GRID) for k in range(M_GRID + 1)]
    mids = [(edges[k] + edges[k + 1]) / 2 for k in range(M_GRID)]
    z_lo = np.array([np.nextafter(float(m), 0.0) for m in mids], dtype=np.float64)
    z_hi = np.array([np.nextafter(float(m), np.inf) for m in mids], dtype=np.float64)

    # Verify exact float64 enclosure of every rational midpoint in 50-digit mpmath.iv
    mpmath.iv.dps = 50
    iv = mpmath.iv
    for k, m in enumerate(mids):
        m_iv = iv.mpf(m.numerator) / iv.mpf(m.denominator)
        if not (iv.mpf(float(z_lo[k])) <= m_iv.a and iv.mpf(float(z_hi[k])) >= m_iv.b):
            raise RuntimeError(f"Midpoint {k} float64 enclosure failed")

    r_hi = eval_z3_ro_upper_rigorous(D_ODD, z_lo, z_hi)

    G6_1 = iv.mpf("0.5") * iv.log(iv.mpf(5**5) / iv.mpf(6**4))
    phi_cum = iv.mpf(0)
    best_l3_lo = iv.mpf(0)
    best_Z = Fraction(0)

    for k in range(M_GRID):
        dz = edges[k + 1] - edges[k]
        mid = mids[k]
        dz_iv = iv.mpf(dz.numerator) / iv.mpf(dz.denominator)
        mid_iv = iv.mpf(mid.numerator) / iv.mpf(mid.denominator)
        inc = dz_iv * (1 - iv.mpf(float(r_hi[k]))) / (2 * mid_iv)
        phi_cum = phi_cum + inc
        phi_t6 = bethe_free_energy_iv(6, edges[k + 1])
        l3_iv = G6_1 + phi_cum - phi_t6
        if l3_iv.a > best_l3_lo:
            best_l3_lo = l3_iv.a
            best_Z = edges[k + 1]

    target_iv = iv.mpf(TARGET_LOWER.numerator) / iv.mpf(TARGET_LOWER.denominator)
    if not (best_l3_lo >= target_iv.b):
        raise RuntimeError(
            f"Certified lower bound {mpmath.nstr(best_l3_lo, 10)} < target {TARGET_LOWER}"
        )

    print(
        f"Godsil SAW-tree (D_odd={D_ODD}, eff D={D_ODD+3}, M={M_GRID}) + Csikvari monotonicity "
        f"+ Heilmann-Lieb Hermite-Hadamard at Z={float(best_Z):.4f}: "
        f"l_3 >= {mpmath.nstr(best_l3_lo, 10)} >= {TARGET_LOWER} [CERTIFIED]",
        file=sys.stderr,
    )
    print(json.dumps([
        f"{TARGET_LOWER.numerator}/{TARGET_LOWER.denominator}",
        f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}",
    ]))


if __name__ == "__main__":
    main()

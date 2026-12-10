#!/usr/bin/env python3
"""Certified rational enclosure for the dimer constant l_3 of the simple cubic
lattice Z^3.

Lower bound (Schrijver 1998):
    Every 6-regular bipartite graph on 2m vertices has at least (5^5 / 6^4)^m
    perfect matchings (Schrijver, J. Combin. Theory Ser. B 72 (1998), 122-135).
    For Lambda_n = (Z/nZ)^3 (n even, 2m = n^3), this yields
        l_3 >= (1/2) * ln(3125 / 1296),
    evaluated from below in pure exact Fraction arithmetic.

Upper bound (Finner's inequality on 2 x 2 x n tubes + Collatz-Wielandt):
    Partition the periodic cubic torus Lambda_n (n even) into (n/2)^2
    vertex-disjoint 2 x 2 x n periodic tubes. Each 4-vertex slice of a tube
    forms a 4-cycle of internal edges, has 4 internal edges to the next slice,
    and has 8 external edges (2 per vertex, in the +/-x and +/-y directions)
    connecting to adjacent tubes. Every external edge connects two distinct
    tubes, so each external edge belongs to exactly 2 tubes.

    For a tube T of n slices (4n vertices), let g_T(omega_ext) be the number of
    internal matchings of T that cover exactly those vertices of T not already
    covered by omega_ext (0 if any vertex has two occupied external edges).
    By Finner's inequality (generalized Holder, p = 2),
        M(Lambda_n) = sum_{omega_ext} prod_T g_T(omega_ext)
                   <= prod_T ( sum_{omega_ext(T)} g_T(omega_ext(T))^2 )^{1/2}.
    Since sum_{omega_ext(T)} g_T(omega_ext(T))^2 = Tr(Q^n), where Q is the
    exact 256 x 256 nonnegative integer transfer matrix on two coupled copies
    of the 16-state slice boundary {0,1}^4, taking ln / n^3 as n -> inf gives
        l_3 <= ln(rho(Q)) / 8.

    We certify rho(Q) <= R in exact Fraction arithmetic via the Collatz-Wielandt
    theorem rho(Q) <= max_i (Q v)_i / v_i for a strictly positive integer vector v,
    and bound ln(R) / 8 from above in pure exact Fraction arithmetic.
"""

from fractions import Fraction
import json
import math


def ln_bounds(x: Fraction, terms: int = 20) -> tuple[Fraction, Fraction]:
    """Return exact rationals (lo, hi) with lo <= ln(x) <= hi for x > 0."""
    assert x > 0

    def ln_near_one(y: Fraction) -> tuple[Fraction, Fraction]:
        t = (y - 1) / (y + 1)
        t2 = t * t
        s = Fraction(0)
        p = t
        for j in range(terms):
            s += 2 * p / (2 * j + 1)
            p *= t2
        rem = 2 * abs(p) / ((2 * terms + 1) * (1 - t2))
        return s - rem, s + rem

    k = 0
    y = x
    three_halves = Fraction(3, 2)
    while y > Fraction(5, 4):
        y /= three_halves
        k += 1
    while y < Fraction(4, 5):
        y *= three_halves
        k -= 1

    ly_lo, ly_hi = ln_near_one(y)
    if k == 0:
        return ly_lo, ly_hi
    l32_lo, l32_hi = ln_near_one(three_halves)
    if k > 0:
        return k * l32_lo + ly_lo, k * l32_hi + ly_hi
    return k * l32_hi + ly_lo, k * l32_lo + ly_hi


def build_tube_squared_transfer() -> list[list[int]]:
    """Build the exact 256 x 256 integer matrix Q = sum_{ext} T(ext) kron T(ext)
    for one 4-vertex (2 x 2) slice of a 2 x 2 x n cubic tube.

    Each of the 4 vertices in a slice has 2 external edges (1 in x, 1 in y).
    For a valid perfect matching, at each vertex v in {0,1,2,3}, the 2 external
    edges can be in one of 3 valid states:
      - neither occupied (1 way, vertex v is free internally)
      - x-edge or y-edge occupied (2 ways, vertex v is externally matched).
    Thus external occupancy mask ext in 0..15 has multiplicity 2^(popcount(ext)).
    """
    # Internal 4-cycle edges of the 2 x 2 slice: (0,1), (1,2), (2,3), (3,0)
    # Precompute all valid internal matchings of the 4-cycle:
    # each matching covers a subset of {0,1,2,3}.
    cycle_edges = ((0, 1), (1, 2), (2, 3), (3, 0))
    # Map covered_mask -> number of 4-cycle matchings covering exactly covered_mask
    slice_matchings: dict[int, int] = {}
    for emask in range(1 << 4):
        used = 0
        ok = True
        for idx_e, (u, v) in enumerate(cycle_edges):
            if (emask >> idx_e) & 1:
                pair = (1 << u) | (1 << v)
                if used & pair:
                    ok = False
                    break
                used |= pair
        if ok:
            slice_matchings[used] = slice_matchings.get(used, 0) + 1

    q = [[0] * 256 for _ in range(256)]
    for ext in range(16):
        mult = 1 << ext.bit_count()
        # Build 16 x 16 slice transfer matrix T(ext)
        # in_mask (0..15): vertices already matched from previous slice (-z)
        # out_mask (0..15): vertices matched to next slice (+z)
        t = [[0] * 16 for _ in range(16)]
        for in_mask in range(16):
            if in_mask & ext:
                continue
            pre = in_mask | ext
            for cov, ways in slice_matchings.items():
                if pre & cov:
                    continue
                # All remaining uncovered vertices MUST match to the next slice (+z)
                out_mask = 15 ^ (pre | cov)
                t[in_mask][out_mask] += ways

        # Collect nonzero entries of T(ext) for fast Kronecker accumulation
        nz = [(i, j, t[i][j]) for i in range(16) for j in range(16) if t[i][j]]
        for i1, j1, v1 in nz:
            r0 = 16 * i1
            c0 = 16 * j1
            mv1 = mult * v1
            for i2, j2, v2 in nz:
                q[r0 + i2][c0 + j2] += mv1 * v2
    return q


def certify_upper_rho() -> Fraction:
    """Certify rho(Q) <= R in exact Fraction arithmetic via Collatz-Wielandt."""
    q = build_tube_squared_transfer()
    n = len(q)
    # Build sparse rows for fast power iteration and exact verification
    rows = [[(j, q[i][j]) for j in range(n) if q[i][j]] for i in range(n)]

    v = [1.0] * n
    for _ in range(200):
        nv = [sum(val * v[j] for j, val in row) for row in rows]
        mx = max(nv)
        inv = 1.0 / mx
        v = [x * inv for x in nv]

    scale = 10**9
    vi = [max(1, int(round(x * scale))) for x in v]

    rho_ub = Fraction(0, 1)
    for i, row in enumerate(rows):
        row_sum = sum(val * vi[j] for j, val in row)
        ratio = Fraction(row_sum, vi[i])
        if ratio > rho_ub:
            rho_ub = ratio
    return rho_ub


def main() -> None:
    lo_ln, _ = ln_bounds(Fraction(3125, 1296))
    lo_exact = lo_ln / 2

    rho_ub = certify_upper_rho()
    _, hi_ln = ln_bounds(rho_ub)
    hi_exact = hi_ln / 8

    denom = 10**9
    lo = Fraction(math.floor(lo_exact * denom), denom)
    hi = Fraction(math.ceil(hi_exact * denom), denom)
    assert lo <= lo_exact and hi >= hi_exact and lo < hi

    out = {
        "interval": [
            f"{lo.numerator}/{lo.denominator}",
            f"{hi.numerator}/{hi.denominator}",
        ]
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()

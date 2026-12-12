#!/usr/bin/env python3
"""Certified rational enclosure for the monomer-dimer entropy h_hc of the
honeycomb lattice.

Lower bound (supermultiplicativity):
    For any m, n >= 1, partitioning H(k*m, l*n) into k*l vertex-disjoint copies
    of H(m, n) yields M(k*m, l*n) >= M(m, n)^(k*l), so
        h_hc >= ln(M(m, n)) / (m * n).
    We compute M(8, 16) exactly by column-by-column dynamic programming in
    arbitrary-precision integer arithmetic, and bound ln(M(8, 16)) / 128 from
    below using mpmath interval arithmetic (mpmath.iv).

Upper bound (Finner's inequality on 2-row honeycomb strips + Collatz-Wielandt):
    Partition the periodic brick-wall torus H_per(2m, 2n) into m vertex-disjoint
    2-row periodic horizontal strips (chains of hexagons). Each 2-column cell of
    a strip has 4 vertices (top row u0, u1; bottom row v0, v1) with:
      - internal horizontal edges (u0, u1), (v0, v1), and outgoing horizontal
        edges (u1, u0'), (v1, v0') to the next cell;
      - 1 internal vertical rung (u0, v0);
      - 2 external vertical rungs: one leaving u1 upward (shared with the strip
        above) and one leaving v1 downward (shared with the strip below).
    Every external rung connects two distinct strips, so each external rung
    appears in exactly 2 strips.

    For a strip S of n cells (4n vertices), let g_S(omega_ext) be the number of
    matchings of S that do not cover any vertex incident to an occupied external
    rung in omega_ext. By Finner's inequality (generalized Holder, p = 2),
        M_per(2m, 2n) = sum_{omega_ext} prod_{r=1}^m g_{S_r}(omega_ext)
                     <= prod_{r=1}^m ( sum_{omega_ext(S)} g_S(omega_ext(S))^2 )^{1/2}.
    Since sum_{omega_ext(S)} g_S(omega_ext(S))^2 = Tr(Q^n) where Q is the exact
    16 x 16 nonnegative integer transfer matrix on two coupled copies of the
    4-state horizontal boundary {0,1}^2, taking ln / (4mn) as m, n -> inf gives
        h_hc <= ln(rho(Q)) / 8.

    We certify rho(Q) <= R in exact Fraction arithmetic via the Collatz-Wielandt
    theorem rho(Q) <= max_i (Q v)_i / v_i for a strictly positive integer vector v,
    and bound ln(R) / 8 from above using mpmath interval arithmetic (mpmath.iv).
"""

from fractions import Fraction
import json
import math


def ln_bounds(x: Fraction, terms: int = 20) -> tuple[Fraction, Fraction]:
    """Return exact rationals (lo, hi) with lo <= ln(x) <= hi for x > 0.

    Reduces x = (3/2)^k * y with y in [4/5, 5/4], then bounds ln(3/2) and ln(y)
    via the exact series ln((1+t)/(1-t)) = 2 * sum_{j>=0} t^{2j+1} / (2j+1)
    with |t| <= 1/5 and an exact geometric-series remainder bound.
    """
    assert x > 0

    def ln_near_one(y: Fraction) -> tuple[Fraction, Fraction]:
        t = (y - 1) / (y + 1)
        t2 = t * t
        # Partial sum S = 2 * sum_{j=0}^{terms-1} t^{2j+1} / (2j+1)
        s = Fraction(0)
        p = t
        for j in range(terms):
            s += 2 * p / (2 * j + 1)
            p *= t2
        # Remainder |R| <= 2 * |p| / ((2*terms + 1) * (1 - t^2))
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


def exact_matchings_brickwall(m: int, n: int) -> int:
    """Compute M(m, n), the exact number of matchings of H(m, n), by
    column-by-column DP in exact Python integers.
    """
    # State mask (m bits): bit i is 1 if vertex (i+1, j) is already matched
    # to the previous column (i+1, j-1).
    dp = {0: 1}
    for j in range(1, n + 1):
        # Vertical edges inside column j: (i, j)-(i+1, j) for i in 1..m-1 with (i+j) even
        v_edges = [i - 1 for i in range(1, m) if (i + j) % 2 == 0]
        # First, optionally match along vertical edges within column j
        for u in v_edges:
            bit_pair = (1 << u) | (1 << (u + 1))
            ndp = dict(dp)
            for mask, cnt in dp.items():
                if (mask & bit_pair) == 0:
                    nm = mask | bit_pair
                    ndp[nm] = ndp.get(nm, 0) + cnt
            dp = ndp
        if j == n:
            break
        # Next, choose which unmatched vertices in column j match horizontally to column j+1
        ndp: dict[int, int] = {}
        for mask, cnt in dp.items():
            free = ((1 << m) - 1) ^ mask
            # Iterate over all subsets of free
            sub = free
            while True:
                ndp[sub] = ndp.get(sub, 0) + cnt
                if sub == 0:
                    break
                sub = (sub - 1) & free
        dp = ndp
    return sum(dp.values())


def build_strip_squared_transfer() -> list[list[int]]:
    """Build the exact 16 x 16 integer matrix Q = sum_{xu, xv in {0,1}} T(xu, xv) kron T(xu, xv)
    for one 4-vertex cell of a 2-row honeycomb strip.
    """
    q = [[0] * 16 for _ in range(16)]
    for xu in (0, 1):
        for xv in (0, 1):
            t = [[0] * 4 for _ in range(4)]
            # State = 2 * eu + ev where eu=1 means u0 is already matched from left,
            # ev=1 means v0 is already matched from left.
            for eu in (0, 1):
                for ev in (0, 1):
                    # Internal edges in this cell:
                    #   rung0: (u0, v0)
                    #   hu:    (u0, u1)
                    #   hv:    (v0, v1)
                    # Outgoing edges to next cell:
                    #   eu2:   (u1, u0')
                    #   ev2:   (v1, v0')
                    for rung0 in (0, 1):
                        if rung0 and (eu or ev):
                            continue
                        u0_used = eu or rung0
                        v0_used = ev or rung0
                        for hu in (0, 1):
                            if hu and (u0_used or xu):
                                continue
                            u1_used = xu or hu
                            for hv in (0, 1):
                                if hv and (v0_used or xv):
                                    continue
                                v1_used = xv or hv
                                for eu2 in (0, 1):
                                    if eu2 and u1_used:
                                        continue
                                    for ev2 in (0, 1):
                                        if ev2 and v1_used:
                                            continue
                                        t[2 * eu + ev][2 * eu2 + ev2] += 1
            for i1 in range(4):
                for j1 in range(4):
                    v1 = t[i1][j1]
                    if not v1:
                        continue
                    for i2 in range(4):
                        for j2 in range(4):
                            v2 = t[i2][j2]
                            if v2:
                                q[4 * i1 + i2][4 * j1 + j2] += v1 * v2
    return q


def certify_upper_rho() -> Fraction:
    """Certify rho(Q) <= R in exact Fraction arithmetic via Collatz-Wielandt."""
    q = build_strip_squared_transfer()
    n = len(q)
    v = [1.0] * n
    for _ in range(200):
        nv = [sum(q[i][j] * v[j] for j in range(n)) for i in range(n)]
        mx = max(nv)
        v = [x / mx for x in nv]

    scale = 10**9
    vi = [max(1, int(round(x * scale))) for x in v]
    rho_ub = Fraction(0, 1)
    for i in range(n):
        row_sum = sum(q[i][j] * vi[j] for j in range(n))
        ratio = Fraction(row_sum, vi[i])
        if ratio > rho_ub:
            rho_ub = ratio
    return rho_ub


def main() -> None:
    # Sanity checks against problem statement values
    assert exact_matchings_brickwall(1, 2) == 2
    assert exact_matchings_brickwall(2, 3) == 18
    assert exact_matchings_brickwall(2, 5) == 148
    assert exact_matchings_brickwall(4, 4) == 2679

    m, n = 8, 16
    cnt = exact_matchings_brickwall(m, n)
    rho_ub = certify_upper_rho()

    # Convert to certified rational endpoints in pure exact Fraction arithmetic
    cnt_lo, _ = ln_bounds(Fraction(cnt, 1))
    _, rho_hi = ln_bounds(rho_ub)
    lo_exact = cnt_lo / (m * n)
    hi_exact = rho_hi / 8

    # Round outward to clean rationals with denominator 10^9
    denom = 10**9
    lo_num = math.floor(lo_exact * denom)
    hi_num = math.ceil(hi_exact * denom)
    lo = Fraction(lo_num, denom)
    hi = Fraction(hi_num, denom)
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

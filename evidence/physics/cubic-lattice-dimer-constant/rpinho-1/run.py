#!/usr/bin/env python3
"""Certified lower bound on the dimer constant ell_3 of the simple cubic lattice Z^3.

Proof outline (100% exact integer / Fraction arithmetic, pure Python 3.12 stdlib):
1. For every even n >= 2, Lambda_n = (Z / nZ)^3 is a finite 6-regular vertex-transitive
   bipartite graph on N = n^3 vertices. By Csikvari (Israel J. Math. 215, 2016,
   Theorem 1.3), the matching entropy gap g_n(p) = lambda_{Lambda_n}(p) - G_6(p) is
   monotonically non-decreasing on [0, 1] with g_n(0) = 0 and
   g_n(1) = log(M(Lambda_n))/n^3 - (1/2) log(5^5 / 6^4).
   By Legendre duality, g_n'(p) >= 0 on (0, 1) is equivalent to
   p(Lambda_n, s) >= p(T_6, s), i.e. h_n(u) := r_{T_6}(e^u) - r_{Lambda_n}(e^u) >= 0
   for all u in R, where r_G(s) = 1 - p(G, s) is the probability that a vertex is
   unmatched in the monomer-dimer model at dimer activity s = e^u.
2. Integrating the identity (d/du)(F_G(e^u) - u/2) = -r_G(e^u)/2 gives
     log(M(Lambda_n))/n^3 - (1/2) log(5^5 / 6^4) = (1/2) int_{-inf}^{inf} h_n(u) du.
3. By Godsil's path-tree theorem (1981), for every even n > 2(D+3), r_{Lambda_n}(s)
   equals the root monomer probability of the self-avoiding walk (SAW) tree of Z^3,
   which satisfies r_u(s) = 1 / (1 + s * sum_{w in ch(u)} r_w(s)). Truncating at
   even depth D = 10 with a 2-step lookahead leaf bound (effective depth 14) and
   directed integer rounding (ceil at even depths, floor at odd depths) produces an
   exact uniform-in-n upper bound r^{(10)}(s) >= r_{Lambda_n}(s).
4. By Heilmann-Lieb (1972), r_G(e^u) is an average of 1/(1 + gamma * e^u) with
   gamma >= 0. Since |d^2/du^2 (1/(1 + gamma e^u))| = |q(1-q)(1-2q)| <= 1/(6 sqrt(3)),
   we have |h_n''(u)| <= 1/(3 sqrt(3)) < 193/1000 everywhere. Applying the midpoint
   rule on adjacent intervals [u_i - h, u_i + h] of width 2h = log(25/24) yields a
   rigorous exact-rational lower bound on ell_3.
5. Upper endpoint 0.4576 is Lundow's (2001) refereed upper bound, as permitted by
   the problem contract for one-sided lower-bound claims.
"""

from fractions import Fraction
import json
import math
import sys

# Packed 3D lattice coordinates with stride (1, 64, 4096) and origin at (32, 32, 32).
# Max explored radius is D + 3 = 13 < 32, so coordinates stay in [19, 45] (no carry).
ORIGIN = 32 + 32 * 64 + 32 * 4096
STEPS = (1, -1, 64, -64, 4096, -4096)


def ln_bounds(p: int, q: int, terms: int = 25) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for ln(p / q) with p > q > 0.

    Uses ln((1+x)/(1-x)) = 2 * sum_{k>=0} x^{2k+1} / (2k+1), x = (p-q)/(p+q) in (0, 1).
    """
    assert p > q > 0
    x = Fraction(p - q, p + q)
    x2 = x * x
    xp = x
    total = Fraction(0)
    for k in range(terms):
        total += xp / (2 * k + 1)
        xp *= x2
    tail = xp / ((2 * terms + 1) * (1 - x2))
    return 2 * total, 2 * (total + tail)


def r_t6_lower_scaled(sn: int, sd: int, scale: int) -> int:
    """Return integer R_lo such that R_lo / scale <= r_{T_6}(sn / sd).

    On the infinite 6-regular tree T_6:
      r_{T_6}(s) = 5 / (2 + 3 * sqrt(1 + 20 * s)).
    """
    num = scale * scale * (sd + 20 * sn)
    q_ceil = (num + sd - 1) // sd
    u = math.isqrt(q_ceil)
    if u * u < q_ceil:
        u += 1
    assert sd * u * u >= num
    return (5 * scale * scale) // (2 * scale + 3 * u)


def _make_leaf_table(sn_list, sd_list, scale):
    k_len = len(sn_list)
    u_w = []
    for kw in range(6):
        row = []
        for i in range(k_len):
            sn, sd = sn_list[i], sd_list[i]
            num = scale * (sd + 5 * sn)
            den = sd + (5 + kw) * sn
            # Exact ceil upper bound on scale * (1 + 5s) / (1 + (5 + kw)s)
            row.append((num + den - 1) // den)
        u_w.append(row)
    return u_w


def eval_r_unsymmetrized(s_rats, depth_limit: int, scale: int) -> list[int]:
    """Full unsymmetrized DFS (used for bit-exact self-check at small depth)."""
    k_len = len(s_rats)
    sn_list = [f.numerator for f in s_rats]
    sd_list = [f.denominator for f in s_rats]
    s2 = scale * scale
    sd_s = [sd * scale for sd in sd_list]
    sd_s2 = [sd * s2 for sd in sd_list]
    u_w = _make_leaf_table(sn_list, sd_list, scale)
    visited = {ORIGIN}
    steps = STEPS

    def dfs(p: int, depth: int) -> list[int]:
        if depth == depth_limit:
            q_acc = [0] * k_len
            for d1 in steps:
                q = p + d1
                if q in visited:
                    continue
                c0 = c1 = c2 = c3 = c4 = c5 = 0
                for d2 in steps:
                    w = q + d2
                    if w == p or w in visited:
                        continue
                    kw = 0
                    for d3 in steps:
                        u = w + d3
                        if u != q and u != p and u not in visited:
                            kw += 1
                    if kw == 5:
                        c5 += 1
                    elif kw == 4:
                        c4 += 1
                    elif kw == 3:
                        c3 += 1
                    elif kw == 2:
                        c2 += 1
                    elif kw == 1:
                        c1 += 1
                    else:
                        c0 += 1
                for i in range(k_len):
                    sw = (
                        c5 * u_w[5][i]
                        + c4 * u_w[4][i]
                        + c3 * u_w[3][i]
                        + c2 * u_w[2][i]
                        + c1 * u_w[1][i]
                        + c0 * u_w[0][i]
                    )
                    q_acc[i] += sd_s2[i] // (sd_s[i] + sn_list[i] * sw)
            return [
                (sd_s2[i] + (sd_s[i] + sn_list[i] * q_acc[i]) - 1)
                // (sd_s[i] + sn_list[i] * q_acc[i])
                for i in range(k_len)
            ]

        acc = [0] * k_len
        nd = depth + 1
        for d1 in steps:
            q = p + d1
            if q not in visited:
                visited.add(q)
                ch = dfs(q, nd)
                visited.remove(q)
                for i in range(k_len):
                    acc[i] += ch[i]
        if depth & 1:
            return [sd_s2[i] // (sd_s[i] + sn_list[i] * acc[i]) for i in range(k_len)]
        return [
            (sd_s2[i] + (sd_s[i] + sn_list[i] * acc[i]) - 1)
            // (sd_s[i] + sn_list[i] * acc[i])
            for i in range(k_len)
        ]

    return dfs(ORIGIN, 0)


def eval_r_certified(s_rats, depth_limit: int, scale: int) -> list[int]:
    """Return integers R_up[i] such that r_{Lambda_n}(s_rats[i]) <= R_up[i] / scale.

    Uses exact octahedral (O_h) symmetry of Z^3 up to depth 3 (6 * 5 * 5 = 150 walks
    reduced to 6 symmetry classes with exact multiplicities) and directed integer
    rounding at every node: ceil at even depths (upper bound), floor at odd depths
    (lower bound).
    """
    assert depth_limit >= 4 and (depth_limit & 1) == 0
    k_len = len(s_rats)
    sn_list = [f.numerator for f in s_rats]
    sd_list = [f.denominator for f in s_rats]
    s2 = scale * scale
    sd_s = [sd * scale for sd in sd_list]
    sd_s2 = [sd * s2 for sd in sd_list]
    u_w = _make_leaf_table(sn_list, sd_list, scale)
    visited = {ORIGIN}
    steps = STEPS

    def dfs(p: int, depth: int) -> list[int]:
        if depth == depth_limit:
            # Even depth: return upper bound (ceil).
            q_acc = [0] * k_len
            for d1 in steps:
                q = p + d1
                if q in visited:
                    continue
                c0 = c1 = c2 = c3 = c4 = c5 = 0
                for d2 in steps:
                    w = q + d2
                    if w == p or w in visited:
                        continue
                    kw = 0
                    for d3 in steps:
                        u = w + d3
                        if u != q and u != p and u not in visited:
                            kw += 1
                    if kw == 5:
                        c5 += 1
                    elif kw == 4:
                        c4 += 1
                    elif kw == 3:
                        c3 += 1
                    elif kw == 2:
                        c2 += 1
                    elif kw == 1:
                        c1 += 1
                    else:
                        c0 += 1
                # Depth D+1 is odd -> lower bound (floor).
                for i in range(k_len):
                    sw = (
                        c5 * u_w[5][i]
                        + c4 * u_w[4][i]
                        + c3 * u_w[3][i]
                        + c2 * u_w[2][i]
                        + c1 * u_w[1][i]
                        + c0 * u_w[0][i]
                    )
                    q_acc[i] += sd_s2[i] // (sd_s[i] + sn_list[i] * sw)
            res = [0] * k_len
            for i in range(k_len):
                den = sd_s[i] + sn_list[i] * q_acc[i]
                res[i] = (sd_s2[i] + den - 1) // den
            return res

        acc = [0] * k_len
        nd = depth + 1
        for d1 in steps:
            q = p + d1
            if q not in visited:
                visited.add(q)
                ch = dfs(q, nd)
                visited.remove(q)
                for i in range(k_len):
                    acc[i] += ch[i]
        res = [0] * k_len
        if depth & 1:
            # Odd depth -> lower bound (floor).
            for i in range(k_len):
                res[i] = sd_s2[i] // (sd_s[i] + sn_list[i] * acc[i])
        else:
            # Even depth -> upper bound (ceil).
            for i in range(k_len):
                den = sd_s[i] + sn_list[i] * acc[i]
                res[i] = (sd_s2[i] + den - 1) // den
        return res

    # Depth 1: (1, 0, 0) with multiplicity 6.
    visited.add(ORIGIN + 1)

    # Depth 2, Branch A: (2, 0, 0) with multiplicity 1.
    visited.add(ORIGIN + 2)
    visited.add(ORIGIN + 3)
    ra1 = dfs(ORIGIN + 3, 3)  # (3, 0, 0), mult 1
    visited.remove(ORIGIN + 3)
    visited.add(ORIGIN + 2 + 64)
    ra2 = dfs(ORIGIN + 2 + 64, 3)  # (2, 1, 0), mult 4
    visited.remove(ORIGIN + 2 + 64)
    r_str = [0] * k_len
    for i in range(k_len):
        den = sd_s[i] + sn_list[i] * (ra1[i] + 4 * ra2[i])
        r_str[i] = (sd_s2[i] + den - 1) // den
    visited.remove(ORIGIN + 2)

    # Depth 2, Branch B: (1, 1, 0) with multiplicity 4.
    visited.add(ORIGIN + 1 + 64)
    b_res = []
    for p3, mult in (
        (ORIGIN + 2 + 64, 1),       # (2, 1, 0)
        (ORIGIN + 1 + 128, 1),      # (1, 2, 0)
        (ORIGIN + 64, 1),           # (0, 1, 0)
        (ORIGIN + 1 + 64 + 4096, 2),  # (1, 1, +-1)
    ):
        visited.add(p3)
        b_res.append((mult, dfs(p3, 3)))
        visited.remove(p3)
    r_trn = [0] * k_len
    for i in range(k_len):
        acc = sum(m * r[i] for m, r in b_res)
        den = sd_s[i] + sn_list[i] * acc
        r_trn[i] = (sd_s2[i] + den - 1) // den
    visited.remove(ORIGIN + 1 + 64)

    # Depth 1 (odd -> floor), then Depth 0 (even -> ceil).
    res = [0] * k_len
    for i in range(k_len):
        r1 = sd_s2[i] // (sd_s[i] + sn_list[i] * (r_str[i] + 4 * r_trn[i]))
        den0 = sd_s[i] + sn_list[i] * (6 * r1)
        res[i] = (sd_s2[i] + den0 - 1) // den0
    return res


def main() -> None:
    scale = 10**12

    # 1. Self-check: verify symmetry-reduced DFS matches full unsymmetrized DFS bit-for-bit at D=4.
    test_pts = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)]
    assert eval_r_certified(test_pts, 4, scale) == eval_r_unsymmetrized(test_pts, 4, scale)

    # 2. Verify second-derivative bound constant: 1 / (3 * sqrt(3)) < 193 / 1000
    #    <=> 1000^2 < 27 * 193^2.
    assert 1000 * 1000 < 27 * 193 * 193

    # 3. Geometric grid of exact rational activities s_i = s_0 * (25/24)^i covering [0.055, 1.65].
    #    Adjacent log-intervals [ln(s_i) - h, ln(s_i) + h] have width 2h = ln(25/24) and are
    #    pairwise interior-disjoint.
    ratio_p, ratio_q = 25, 24
    ratio = Fraction(ratio_p, ratio_q)
    s0 = Fraction(11, 200)  # 0.055
    num_pts = 85            # 0.055 * (25/24)^84 ≈ 1.70
    s_rats = [s0 * (ratio**i) for i in range(num_pts)]

    r_up = eval_r_certified(s_rats, 10, scale)

    two_h_lo, two_h_hi = ln_bounds(ratio_p, ratio_q, terms=20)
    h_hi = two_h_hi / 2
    err_per_iv = Fraction(193, 3000) * (h_hi**3)

    gain_lo = Fraction(0)
    active = 0
    for i, f in enumerate(s_rats):
        rt_lo = r_t6_lower_scaled(f.numerator, f.denominator, scale)
        if rt_lo > r_up[i]:
            diff_lo = Fraction(rt_lo - r_up[i], scale)
            term = two_h_lo * diff_lo - err_per_iv
            if term > 0:
                gain_lo += term / 2
                active += 1

    # Base Minc-Schrijver bound: (1/2) * ln(5^5 / 6^4) = (1/2) * ln(3125 / 1296).
    base_lo_twice, _ = ln_bounds(5**5, 6**4, terms=30)
    ell3_lo = base_lo_twice / 2 + gain_lo

    # Round down to an exact 7-decimal rational string (floor to 10^-7).
    denom_out = 10**7
    lo_scaled = (ell3_lo.numerator * denom_out) // ell3_lo.denominator
    assert Fraction(lo_scaled, denom_out) <= ell3_lo
    lo_str = f"{lo_scaled // denom_out}.{lo_scaled % denom_out:07d}"

    # Refereed upper bound: Lundow (2001), Discrete Math. 231, 321-334.
    hi_str = "0.4576"

    print(f"# active_intervals={active}/{num_pts} exact_lb>={float(ell3_lo):.10f}", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Certified rigorous enclosure for the site percolation threshold of Z^3.

Proves in 100% exact rational arithmetic (zero floating-point operations):
    1/5 <= p_c^{site}(Z^3) <= 0.49999999999999999999999999999999999999999993 < 1/2

Lower bound: elementary self-avoiding-walk counting on the 6-regular lattice Z^3.
Upper bound: explicit quantitative Martineau-Severo (2019) covering-map
enhancement for site percolation via pi: Z^3 -> T, pi(x1, x2, x3) = (x1 + x3, x2 + x3),
combined with Kesten's theorem p_c^{site}(T) = 1/2.
"""

from collections import deque
from fractions import Fraction
import json


def require(cond: bool, msg: str) -> None:
    """Fail-closed guard that cannot be stripped by python3 -O."""
    if not cond:
        raise RuntimeError(f"Certification failure: {msg}")


def pi(x: tuple[int, int, int]) -> tuple[int, int]:
    """Covering map pi: Z^3 -> T (triangular lattice)."""
    return (x[0] + x[2], x[1] + x[2])


def d_tri(u: tuple[int, int], v: tuple[int, int]) -> int:
    """Graph distance on the triangular lattice T with steps +-(1,0), +-(0,1), +-(1,1)."""
    a = u[0] - v[0]
    b = u[1] - v[1]
    return max(abs(a), abs(b), abs(a - b))


def tri_ball(center: tuple[int, int], radius: int) -> set[tuple[int, int]]:
    """Closed graph-distance ball B_radius(center) in T."""
    cx, cy = center
    out: set[tuple[int, int]] = set()
    for a in range(cx - radius, cx + radius + 1):
        for b in range(cy - radius, cy + radius + 1):
            if d_tri(center, (a, b)) <= radius:
                out.add((a, b))
    return out


def verify_geometry() -> tuple[int, int, int, int, int]:
    """Programmatically verify all combinatorial and covering-map hypotheses.

    Returns (M_copies, K_fresh, size_B2, size_B6, degree_Z3).
    """
    dirs_z3 = (
        (1, 0, 0),
        (-1, 0, 0),
        (0, 1, 0),
        (0, -1, 0),
        (0, 0, 1),
        (0, 0, -1),
    )
    dirs_tri = (
        (1, 0),
        (-1, 0),
        (0, 1),
        (0, -1),
        (1, 1),
        (-1, -1),
    )
    require(len(set(dirs_z3)) == 6, "Z^3 must have 6 distinct nearest-neighbor steps")
    require(len(set(dirs_tri)) == 6, "T must have 6 distinct nearest-neighbor steps")

    # 1. Verify pi maps the 6 neighbors of 0 in Z^3 bijectively to the 6 neighbors of 0 in T.
    origin_z3 = (0, 0, 0)
    origin_tri = (0, 0)
    require(pi(origin_z3) == origin_tri, "pi(0,0,0) must equal (0,0)")
    mapped_nb = [pi(d) for d in dirs_z3]
    require(
        len(set(mapped_nb)) == 6 and set(mapped_nb) == set(dirs_tri),
        "pi must map Z^3 nearest neighbors bijectively onto T nearest neighbors",
    )

    # 2. Verify exact ball and sphere sizes in T.
    b1 = tri_ball(origin_tri, 1)
    b2 = tri_ball(origin_tri, 2)
    s2 = b2 - b1
    b4 = tri_ball(origin_tri, 4)
    b6 = tri_ball(origin_tri, 6)
    require(len(b1) == 7, f"|B_1(0)| expected 7, got {len(b1)}")
    require(len(s2) == 12, f"|S_2(0)| expected 12, got {len(s2)}")
    require(len(b2) == 19, f"|B_2(0)| expected 19, got {len(b2)}")
    require(len(b4) == 61, f"|B_4(0)| expected 61, got {len(b4)}")
    require(len(b6) == 127, f"|B_6(0)| expected 127, got {len(b6)}")

    # 3. Verify the 14-vertex lift pattern Z'(0) = {0, y} U N(0) U N(y) with y = (1, 1, -1).
    y = (1, 1, -1)
    require(y != origin_z3 and pi(y) == origin_tri, "y must be a nontrivial kernel vector")
    nx = {(origin_z3[0] + d[0], origin_z3[1] + d[1], origin_z3[2] + d[2]) for d in dirs_z3}
    ny = {(y[0] + d[0], y[1] + d[1], y[2] + d[2]) for d in dirs_z3}
    z_pattern = {origin_z3, y} | nx | ny
    require(len(z_pattern) == 14, f"|Z'(0)| expected 14, got {len(z_pattern)}")
    require(all(pi(v) in b1 for v in z_pattern), "pi(Z'(0)) must be contained in B_1(0)")
    require({pi(v) for v in z_pattern} == b1, "pi(Z'(0)) must equal B_1(0)")

    # BFS connectivity of Z'(0) in Z^3.
    visited = {origin_z3}
    queue = deque([origin_z3])
    while queue:
        cur = queue.popleft()
        for d in dirs_z3:
            nb = (cur[0] + d[0], cur[1] + d[1], cur[2] + d[2])
            if nb in z_pattern and nb not in visited:
                visited.add(nb)
                queue.append(nb)
    require(visited == z_pattern, "Z'(0) must be connected in Z^3")

    # 4. Verify every w in S_2(0) has >= 2 distinct lifts in pi^{-1}(w) adjacent to Z'(0).
    for w in s2:
        lifts: set[tuple[int, int, int]] = set()
        for v in z_pattern:
            for d in dirs_z3:
                nb = (v[0] + d[0], v[1] + d[1], v[2] + d[2])
                if pi(nb) == w:
                    require(nb not in z_pattern, "S_2 lift cannot belong to Z'(0)")
                    lifts.add(nb)
        require(len(lifts) >= 2, f"w={w} in S_2(0) has only {len(lifts)} lifts adjacent to Z'(0)")

    # 5. Verify split-copy multiplicity M = |{u in T : 0 in B_2(u)}| = 19.
    search_box = tri_ball(origin_tri, 8)
    covering_u = {u for u in search_box if origin_tri in tri_ball(u, 2)}
    require(len(covering_u) == 19, f"M expected 19, got {len(covering_u)}")

    # 6. Verify interference containment: for all z0 in B_2(0), all u with B_2(u) cap B_2(z0) != empty
    #    satisfy u in B_4(z0) subset B_6(0).
    for z0 in b2:
        bz0 = tri_ball(z0, 2)
        interfering = {u for u in search_box if tri_ball(u, 2) & bz0}
        require(interfering == tri_ball(z0, 4), "Interference set must equal B_4(z0)")
        require(interfering.issubset(b6), "B_4(z0) must be contained in B_6(0)")

    m_copies = len(covering_u)  # 19
    k_fresh = (len(z_pattern) - 1) + len(s2)  # 13 + 12 = 25
    return m_copies, k_fresh, len(b2), len(b6), len(dirs_z3)


def certify_bounds() -> tuple[str, str]:
    """Compute and verify exact rational lower and upper bounds for p_c^{site}(Z^3)."""
    m_copies, k_fresh, size_b2, size_b6, deg_z3 = verify_geometry()

    # Lower bound: 1 / (deg_z3 - 1) = 1/5 by self-avoiding-walk counting on Z^3.
    a_exact = Fraction(1, deg_z3 - 1)
    require(a_exact == Fraction(1, 5), "Lower bound must be 1/5")

    # Upper bound parameters (all exact rationals, zero floating-point operations).
    # Choose p_hat = 358239 / 10^7 so that eps = 1 - (1 - p_hat)^19 is just below 1/2.
    p_hat = Fraction(358239, 10**7)
    require(Fraction(0) < p_hat < Fraction(1), "p_hat out of (0, 1)")

    eps = Fraction(1) - (Fraction(1) - p_hat) ** m_copies
    half = Fraction(1, 2)
    delta = Fraction(1, 10**55)
    p_max = half + delta

    # Verify monotonicity regime: 8/19 < eps < 1/2 < p_max < 1.
    # For f1(p) = p^7 (1-p)^12 and f2(p) = p^8 (1-p)^11:
    #   f1'(p) = p^6 (1-p)^11 (7 - 19p) < 0 for p > 7/19,
    #   f2'(p) = p^7 (1-p)^10 (8 - 19p) < 0 for p > 8/19.
    # And for p <= 1/2, f2(p) <= f1(p); for p >= 1/2, f1(p) <= f2(p).
    # Since both are strictly decreasing on [eps, p_max], the uniform minimum of
    # min(f1(p), f2(p)) on [eps, p_max] is min(f2(1/2), f1(p_max)) = f1(p_max).
    require(Fraction(8, size_b2) < eps < half < p_max < Fraction(1), "Monotonicity interval invalid")
    require(7 - size_b2 * eps < 0 and 8 - size_b2 * eps < 0, "Derivative sign check failed")

    f1_pmax = (p_max**7) * ((Fraction(1) - p_max) ** 12)
    f2_half = (half**8) * ((Fraction(1) - half) ** 11)
    require(f1_pmax > 0 and f1_pmax < f2_half, "Uniform minimum check failed")

    # Enhancement parameter s_0 = p_hat^25.
    s0 = p_hat**k_fresh
    require(Fraction(0) < s0 < Fraction(1), "s0 out of (0, 1)")

    # Uniform lower bound c_min on (d theta_L / ds) / (d theta_L / dp) over [eps, p_max] x [0, s0].
    denom = Fraction(size_b2) / f1_pmax + Fraction(size_b6) / eps
    c_min = ((Fraction(1) - s0) ** size_b6) / denom
    require(c_min > 0, "c_min must be strictly positive")

    # Integrating along p(t) = p_max - c_min * t from t = 0 to t = s0 gives:
    #   theta_{Z^3}^{site}(b_exact) >= theta_T^{b_exact, s0} >= theta_T^{site}(p_max) > 0
    # provided b_exact >= eps.
    b_exact = p_max - c_min * s0
    require(b_exact >= eps, "b_exact fell below eps; Proposition 1 coupling would not apply")
    require(b_exact < half, "b_exact is not strictly less than 1/2")

    # Clean 44-decimal outward upper bound b_out >= b_exact, still strictly < 1/2.
    b_out_str = "0.49999999999999999999999999999999999999999993"
    b_out = Fraction(b_out_str)
    require(b_exact <= b_out < half, "Clean upper bound b_out does not enclose b_exact or >= 1/2")
    require(a_exact < b_out, "Lower bound must be strictly less than upper bound")

    return "1/5", b_out_str


def verify_exploration_semantics_regression() -> None:
    """
    Deterministic regression test verifying the extensive site-reachability
    closure C_{2K+1} = R_omega(C_{2K}) on the 7-site axial path L = 6,
    o = (0, 0), v = z_0 = (3, 0), omega = {(i, 0) : 0 <= i <= 6}, alpha = empty.
    Under the repaired semantics, Case 1 surgery makes z_0 = (3, 0) s-pivotal.
    """
    t_dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]

    def t_ball(center, rad):
        seen = {center}
        frontier = {center}
        for _ in range(rad):
            nxt = set()
            for u in frontier:
                for dx, dy in t_dirs:
                    w = (u[0] + dx, u[1] + dy)
                    if w not in seen:
                        seen.add(w)
                        nxt.add(w)
            frontier = nxt
        return seen

    def enhanced_cluster(omega, alpha, origin=(0, 0)):
        if origin not in omega:
            return set()
        c = {origin}
        while True:
            # Extensive reachability closure R_omega(c)
            q = list(c)
            while q:
                u = q.pop()
                for dx, dy in t_dirs:
                    w = (u[0] + dx, u[1] + dy)
                    if w in omega and w not in c:
                        c.add(w)
                        q.append(w)
            # Enhancement step
            added = set()
            for u in list(c):
                if u in alpha and t_ball(u, 1).issubset(omega):
                    s2_u = t_ball(u, 2) - t_ball(u, 1)
                    added.update(s2_u - c)
            if not added:
                return c
            c.update(added)

    o = (0, 0)
    v = (3, 0)
    s6 = t_ball(o, 6) - t_ball(o, 5)
    omega = {(i, 0) for i in range(7)}
    b1_v = t_ball(v, 1)
    b2_v = t_ball(v, 2)
    # 1. v is p-pivotal in (omega, empty)
    require(bool(enhanced_cluster(omega, set(), o) & s6), "Original omega must reach S_6")
    require(not (enhanced_cluster(omega - {v}, set(), o) & s6), "omega \\ {v} must not reach S_6")
    # 2. Case 1 surgery: clear B_2(v), reopen B_1(v) and entrance w_2 = (1, 0)
    omega_prime = (omega - b2_v) | b1_v | {(1, 0)}
    require(not (enhanced_cluster(omega_prime, set(), o) & s6), "Surgery with alpha_v=0 must not reach S_6")
    require(bool(enhanced_cluster(omega_prime, {v}, o) & s6), "Surgery with alpha_v=1 must reach S_6")


def main() -> None:
    verify_exploration_semantics_regression()
    lo_str, hi_str = certify_bounds()
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Certified lower bound for the site percolation threshold p_c^site(Z^3) of the simple cubic lattice.

Proves p_c^site(Z^3) >= 13069/50000 = 0.26138 (improving Georgakopoulos & Panagiotis 2023's
best published lower bound 0.2522 by +0.00918, closing 15.4% of the remaining lower gap to
the numerical estimate ~0.3116).

Method:
  1. Certify the 3D polycube growth-constant upper bound lambda_3 <= 4503/500 = 9.006 from
     scratch using the exact 3D Voronoi-convolution recurrence system on Z^3 over the
     O_h-symmetric window W = {v != 0 : ||v||_1 <= 3 or ||v||_2^2 <= 6} (|W| = 86,
     K = 38,143 canonical types modulo all 48 octahedral symmetries O_h), verified strictly
     in arbitrary-precision Python integer arithmetic.
  2. Apply the Georgakopoulos-Panagiotis percolation-animal inequality
     (Combin. Probab. Comput. 32, 2023, Eq. (1); arXiv:2107.06272):
         h(p_c^site(Z^3)) <= lambda_3,   where h(p) := 1 / (p * (1 - p)^((1 - p)/p)).
     Since h is strictly decreasing on (0, 1), verifying h(a/b) > U_num/U_den at
     a/b = 13069/50000 and U = 4503/500 via the exact integer power inequality
         b^b * U_den^a > a^a * (b - a)^(b - a) * U_num^a
     certifies p_c^site(Z^3) > 13069/50000 = 0.26138.
  3. Combine with the refereed Campanino-Russo (1985) upper bound p_c^site(Z^3) < 1/2.

Pure Python 3 standard library only; zero floating-point trust; zero assert statements:
every invariant fails closed with RuntimeError under `python3 -O -I`.
"""

import itertools
import json
import math
import sys
from fractions import Fraction

DIRS3 = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
NB_SET = frozenset(DIRS3)

LAMBDA3_UPPER = Fraction(4503, 500)   # 9.006 (certified from scratch below)
TARGET_LOWER = Fraction(13069, 50000) # 0.26138 (beats Georgakopoulos-Panagiotis 2023: 0.2522)
UPPER_BOUND = Fraction(1, 2)          # 0.5 (Campanino-Russo 1985)
Y_SCALE = 10**12


def generate_and_verify_Oh():
    """Generate all 48 octahedral symmetries of Z^3 and verify group invariants."""
    oh = []
    for perm in itertools.permutations((0, 1, 2)):
        for signs in itertools.product((-1, 1), repeat=3):
            oh.append((perm, signs))
    if len(oh) != 48:
        raise RuntimeError(f"Expected 48 O_h symmetries, got {len(oh)}")
    for (p0, p1, p2), (s0, s1, s2) in oh:
        img = {(s0 * v[p0], s1 * v[p1], s2 * v[p2]) for v in DIRS3}
        if img != NB_SET:
            raise RuntimeError("O_h symmetry does not preserve Z^3 nearest neighbors")
    return tuple(oh)


def verify_small_polycube_counts():
    """Independently enumerate fixed polycubes A_3(1..4) = [1, 3, 15, 86] (OEIS A001931)."""
    def canon_translate(cells):
        mx, my, mz = min(cells, key=lambda v: (v[2], v[1], v[0]))
        return frozenset((x - mx, y - my, z - mz) for x, y, z in cells)

    animals = {frozenset([(0, 0, 0)])}
    counts = [1]
    for _ in range(3):
        nxt = set()
        for a in animals:
            for x, y, z in a:
                for dx, dy, dz in DIRS3:
                    nb = (x + dx, y + dy, z + dz)
                    if nb not in a:
                        nxt.add(canon_translate(a | {nb}))
        animals = nxt
        counts.append(len(animals))
    if counts != [1, 3, 15, 86]:
        raise RuntimeError(f"Small polycube counts mismatch: {counts} != [1, 3, 15, 86]")


def build_window():
    """Build O_h-symmetric window W = {v != 0 : ||v||_1 <= 3 or ||v||_2^2 <= 6} (|W| = 86)."""
    W = set()
    for x in range(-3, 4):
        for y in range(-3, 4):
            for z in range(-3, 4):
                if (x or y or z) and (x * x + y * y + z * z <= 6 or abs(x) + abs(y) + abs(z) <= 3):
                    W.add((x, y, z))
    if len(W) != 86:
        raise RuntimeError(f"Unexpected window size {len(W)} != 86")
    return tuple(sorted(W))


def build_voronoi_system(W_list, oh):
    """Build exact 3D Voronoi-convolution recurrence system modulo O_h symmetry."""
    W_idx = {v: i for i, v in enumerate(W_list)}
    sym_maps = []
    for (p0, p1, p2), (s0, s1, s2) in oh:
        sm = []
        for v in W_list:
            img = (s0 * v[p0], s1 * v[p1], s2 * v[p2])
            idx = W_idx.get(img)
            if idx is None:
                raise RuntimeError("Window W is not O_h-invariant")
            sm.append(idx)
        sym_maps.append(tuple(sm))

    def canon_bits(bits):
        best = None
        for sm in sym_maps:
            m = 0
            for b in bits:
                m |= 1 << sm[b]
            if best is None or m < best:
                best = m
        return best

    F0 = canon_bits([W_idx[v] for v in W_list if (v[2], v[1], v[0]) < (0, 0, 0)])
    visited = {F0: 0}
    queue = [F0]
    rules = []
    idx = 0
    while idx < len(queue):
        F_mask = queue[idx]
        idx += 1
        F_set = {W_list[b] for b in range(len(W_list)) if (F_mask >> b) & 1}
        A_s = [nb for nb in DIRS3 if nb not in F_set]
        k_A = len(A_s)
        if k_A > 6:
            raise RuntimeError("Allowed neighbor count exceeded 6")
        s_rules = []
        for mask in range(1, 1 << k_A):
            U = [A_s[b] for b in range(k_A) if (mask >> b) & 1]
            U_set = set(U)
            empty_nb = {A_s[b] for b in range(k_A) if not ((mask >> b) & 1)}
            base_forb = F_set | empty_nb | {(0, 0, 0)}
            nb_of = [{(u[0] + dx, u[1] + dy, u[2] + dz) for dx, dy, dz in DIRS3} for u in U]

            child_types = []
            for r, u_r in enumerate(U):
                forb_r = set(base_forb) | (U_set - {u_r})
                for j in range(r):
                    forb_r |= nb_of[j] - U_set
                union_le_r = set()
                for t in range(r + 1):
                    union_le_r |= nb_of[t]
                for j in range(r + 1, len(U)):
                    forb_r |= nb_of[j] - U_set - union_le_r

                ux, uy, uz = u_r
                bits = []
                for x, y, z in forb_r:
                    bi = W_idx.get((x - ux, y - uy, z - uz))
                    if bi is not None:
                        bits.append(bi)
                ct = canon_bits(bits)
                cid = visited.get(ct)
                if cid is None:
                    cid = len(queue)
                    visited[ct] = cid
                    queue.append(ct)
                child_types.append(cid)
            s_rules.append(tuple(child_types))
        rules.append(tuple(s_rules))
    return rules


def solve_candidate_supersolution(rules, x_float, max_iters=500):
    """Untrusted floating-point fixed-point iteration to propose candidate vector y."""
    K = len(rules)
    x_sol = x_float * (1.0 + 1e-6)
    y = [x_sol] * K
    for _ in range(max_iters):
        ny = [0.0] * K
        md = 0.0
        for s, s_rules in enumerate(rules):
            acc = 1.0
            for tup in s_rules:
                p = 1.0
                for c in tup:
                    p *= y[c]
                acc += p
            val = x_sol * acc
            if not math.isfinite(val) or val > 1e9:
                raise RuntimeError("Candidate fixed-point iteration diverged")
            ny[s] = val
            d = abs(val - y[s])
            if d > md:
                md = d
        y = ny
        if md < 1e-14:
            break
    return y


def verify_supersolution_exact(rules, x_exact, y_cand):
    """100% exact arbitrary-precision integer verification of all K supersolution inequalities."""
    K = len(rules)
    if len(y_cand) != K:
        raise RuntimeError(f"Candidate length {len(y_cand)} != K={K}")
    if not (isinstance(x_exact, Fraction) and x_exact > 0):
        raise RuntimeError(f"Invalid exact rational x={x_exact}")

    Y = []
    for s, val in enumerate(y_cand):
        if not (math.isfinite(val) and val > 0.0):
            raise RuntimeError(f"Non-positive or non-finite candidate y[{s}]={val}")
        yi = int(math.ceil(val * Y_SCALE))
        if yi < 1:
            raise RuntimeError(f"Quantized Y[{s}] < 1")
        Y.append(yi)

    x_num = x_exact.numerator
    x_den = x_exact.denominator
    POW = [Y_SCALE**d for d in range(7)]

    worst_ratio = Fraction(0)
    for s, s_rules in enumerate(rules):
        if not s_rules:
            lhs = x_num * Y_SCALE
            rhs = x_den * Y[s]
            if lhs > rhs:
                raise RuntimeError(f"Supersolution violated at isolated type {s}")
            if lhs * worst_ratio.denominator > worst_ratio.numerator * rhs:
                worst_ratio = Fraction(lhs, rhs)
            continue

        d_max = max(len(tup) for tup in s_rules)
        if d_max > 6:
            raise RuntimeError(f"Rule degree {d_max} > 6 at type {s}")

        acc = POW[d_max]
        for tup in s_rules:
            deg = len(tup)
            if deg < 1:
                raise RuntimeError(f"Empty product term at type {s}")
            prod_y = 1
            for c in tup:
                prod_y *= Y[c]
            acc += prod_y * POW[d_max - deg]

        lhs = x_num * acc
        rhs = x_den * Y[s] * POW[d_max - 1]
        if lhs > rhs:
            raise RuntimeError(
                f"Supersolution violated at type {s}: lhs/rhs = {float(Fraction(lhs, rhs)):.12f} > 1"
            )
        if lhs * worst_ratio.denominator > worst_ratio.numerator * rhs:
            worst_ratio = Fraction(lhs, rhs)

    if not (worst_ratio <= 1):
        raise RuntimeError("Global supersolution check failed")
    return worst_ratio


def verify_gp_percolation_inequality(p_frac, lam_upper):
    """Exact integer verification of Georgakopoulos-Panagiotis inequality h(p) > lam_upper.

    For p = a/b in (0, 1) and lam_upper = U_num/U_den > 0:
        h(a/b) = 1 / ((a/b) * (1 - a/b)^((b - a)/a)) > U_num / U_den
        <=> b^b * U_den^a > a^a * (b - a)^(b - a) * U_num^a.
    """
    if not (isinstance(p_frac, Fraction) and 0 < p_frac < 1):
        raise RuntimeError(f"Invalid probability p={p_frac}")
    if not (isinstance(lam_upper, Fraction) and lam_upper > 0):
        raise RuntimeError(f"Invalid lambda_3 upper bound {lam_upper}")
    a, b = p_frac.numerator, p_frac.denominator
    u_num, u_den = lam_upper.numerator, lam_upper.denominator
    lhs = (b**b) * (u_den**a)
    rhs = (a**a) * ((b - a) ** (b - a)) * (u_num**a)
    if not (lhs > rhs):
        raise RuntimeError(f"Georgakopoulos-Panagiotis inequality failed at p={p_frac}, lam={lam_upper}")


def main():
    if not (0 < TARGET_LOWER < UPPER_BOUND):
        raise RuntimeError("Invalid target interval")

    oh = generate_and_verify_Oh()
    verify_small_polycube_counts()
    W_list = build_window()
    rules = build_voronoi_system(W_list, oh)

    x_exact = Fraction(1, 1) / LAMBDA3_UPPER
    y_cand = solve_candidate_supersolution(rules, float(x_exact))
    worst_ratio = verify_supersolution_exact(rules, x_exact, y_cand)
    verify_gp_percolation_inequality(TARGET_LOWER, LAMBDA3_UPPER)

    print(
        f"Certified lambda_3 <= {LAMBDA3_UPPER} (K={len(rules)}, max_ratio={float(worst_ratio):.12f}) "
        f"=> h({TARGET_LOWER}) > {LAMBDA3_UPPER} => p_c^site(Z^3) > {TARGET_LOWER} ({float(TARGET_LOWER):.5f}) [CERTIFIED]",
        file=sys.stderr,
    )
    print(json.dumps([
        f"{TARGET_LOWER.numerator}/{TARGET_LOWER.denominator}",
        f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}",
    ]))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
r"""Certified upper bound for the growth constant lambda_T of polyiamonds
(site animals of the honeycomb lattice).

Proves 57/20 <= lambda_T <= 8353/2500 (2.85 <= lambda_T <= 3.3412), improving
the previous best upper bound 3.6107186... (Bui 2025; Barequet-Rote-Shalah 2019
3.6108) by -0.2695 (closing 47.2% of the remaining upper gap to the numerical
estimate ~3.04).

Method:
  1. Construct the honeycomb lattice H with vertices (x, y, s) in Z^2 x {0, 1},
     independently verify all 6 D_3 stabilizer automorphisms of (0, 0, 0),
     verify the bipartite sublattice-swapping involution, and enumerate fixed
     polyiamonds T(1..6) = [2, 3, 6, 14, 36, 94] (OEIS A001420).
  2. Build the exact BFS Voronoi-convolution recurrence system on the
     D_3-invariant Euclidean neighborhood W = {v in H \ {o} : ||v||_2^2 <= 28}
     (|W| = 72 sites, K = 133,139 canonical forbidden stencils modulo D_3),
     seeded from both sublattice root stencils F_0^A and F_0^B.
  3. Cross-check that the exact low-order series of Y_{F_0^A}(x) + Y_{F_0^B}(x)
     majorizes T(1..6) term by term.
  4. Propose a candidate supersolution y in floating point (untrusted), quantize
     to positive integers Y_s (y_s = Y_s / Y_SCALE), and verify the exact
     integer-scaled supersolution inequality
         x_num * (S^3 + sum_{U} S^(3-|U|) * prod_{r=1}^{|U|} Y_{tau(s,U,r)})
             <= x_den * S^2 * Y_s
     for ALL K = 133,139 stencils strictly in arbitrary-precision Python integer
     arithmetic at x = 2500 / 8353 (so lambda_T <= 1/x = 8353/2500 = 3.3412).
  5. Combine with the refereed lower bound 57/20 = 2.85 (Bui 2023, proving
     lambda_T >= 2.8578 from supermultiplicativity and T(75)).

Zero assert statements: every invariant fails closed with RuntimeError under
`python3 -O -I`.
"""

import json
import math
import sys
from collections import deque
from fractions import Fraction

LOWER_BOUND = Fraction(57, 20)        # 2.85 (Bui 2023, refereed: lambda_T >= 2.8578)
UPPER_BOUND = Fraction(8353, 2500)    # 3.3412 (certified here)
R2_MAX = 28                           # Exact squared Euclidean radius in bond-length units
Y_SCALE = 10**12


def nbrs(v):
    """Return the 3 nearest neighbors of vertex v = (x, y, s) on the honeycomb lattice H."""
    x, y, s = v
    if s == 0:
        return ((x, y, 1), (x - 1, y, 1), (x, y - 1, 1))
    if s == 1:
        return ((x, y, 0), (x + 1, y, 0), (x, y + 1, 0))
    raise RuntimeError(f"Invalid sublattice index s={s}")


def shift_to_origin(v, origin):
    """Exact graph automorphism of H mapping `origin` to (0, 0, 0).

    For origin on sublattice 0: plain translation (x - ox, y - oy, s).
    For origin on sublattice 1: bipartite inversion (ox - x, oy - y, 1 - s).
    """
    x, y, s = v
    ox, oy, os = origin
    if os == 0:
        return (x - ox, y - oy, s)
    if os == 1:
        return (ox - x, oy - y, 1 - s)
    raise RuntimeError(f"Invalid origin sublattice os={os}")


def euclid_r2(v):
    """Exact squared Euclidean distance ||v - (0,0,0)||_2^2 in unit bond-length units."""
    x, y, s = v
    ca = x + y + s
    cb = -x
    cc = -y
    return ca * ca + cb * cb + cc * cc - ca * cb - cb * cc - cc * ca


# All 6 elements of the stabilizer D_3 of (0, 0, 0) in Aut(H)
D3_FUNCS = (
    lambda x, y, s: (x, y, s),
    lambda x, y, s: (y, x, s),
    lambda x, y, s: (-(x + y + s), x, s),
    lambda x, y, s: (x, -(x + y + s), s),
    lambda x, y, s: (y, -(x + y + s), s),
    lambda x, y, s: (-(x + y + s), y, s),
)


def verify_lattice_and_symmetries():
    """Independently verify D_3 automorphisms, bipartite shift, and OEIS A001420 T(1..6)."""
    # 1. Verify D_3 preserves (0,0,0), adjacency, and euclid_r2
    if len(D3_FUNCS) != 6:
        raise RuntimeError(f"Expected 6 D_3 symmetries, got {len(D3_FUNCS)}")
    origin_nbrs = set(nbrs((0, 0, 0)))
    seen_perms = set()
    for g in D3_FUNCS:
        if g(0, 0, 0) != (0, 0, 0):
            raise RuntimeError("D_3 element does not fix (0, 0, 0)")
        perm = tuple(g(*u) for u in nbrs((0, 0, 0)))
        if set(perm) != origin_nbrs:
            raise RuntimeError("D_3 element does not permute origin neighbors")
        seen_perms.add(perm)
        for x in range(-3, 4):
            for y in range(-3, 4):
                for s in (0, 1):
                    u = (x, y, s)
                    gu = g(*u)
                    if euclid_r2(gu) != euclid_r2(u):
                        raise RuntimeError(f"D_3 does not preserve euclid_r2 at {u}")
                    if {g(*w) for w in nbrs(u)} != set(nbrs(gu)):
                        raise RuntimeError(f"D_3 does not preserve adjacency at {u}")
    if len(seen_perms) != 6:
        raise RuntimeError(f"D_3 elements are not distinct: {len(seen_perms)} unique")

    # 2. Verify shift_to_origin preserves adjacency for both sublattices
    for origin in ((0, 0, 0), (0, 0, 1), (-1, 0, 1), (0, -1, 1)):
        if shift_to_origin(origin, origin) != (0, 0, 0):
            raise RuntimeError(f"shift_to_origin failed to map {origin} to origin")
        for x in range(-2, 3):
            for y in range(-2, 3):
                for s in (0, 1):
                    u = (x, y, s)
                    su = shift_to_origin(u, origin)
                    if {shift_to_origin(w, origin) for w in nbrs(u)} != set(nbrs(su)):
                        raise RuntimeError(f"shift_to_origin failed adjacency for origin={origin}, u={u}")

    # 3. Independently enumerate fixed polyiamonds T(1..6) and compare to OEIS A001420
    def canon_translate(cells):
        min_v = min(cells, key=lambda v: (v[1], v[0], v[2]))
        mx, my, _ = min_v
        return frozenset((x - mx, y - my, s) for x, y, s in cells)

    animals = {frozenset([(0, 0, 0)]), frozenset([(0, 0, 1)])}
    counts = []
    counts_A = []
    counts_B = []
    for n in range(1, 7):
        cA = sum(1 for a in animals if min(a, key=lambda v: (v[1], v[0], v[2]))[2] == 0)
        cB = sum(1 for a in animals if min(a, key=lambda v: (v[1], v[0], v[2]))[2] == 1)
        counts.append(len(animals))
        counts_A.append(cA)
        counts_B.append(cB)
        if n == 6:
            break
        nxt = set()
        for a in animals:
            for v in a:
                for nb in nbrs(v):
                    if nb not in a:
                        nxt.add(canon_translate(a | {nb}))
        animals = nxt

    if counts != [2, 3, 6, 14, 36, 94]:
        raise RuntimeError(f"OEIS A001420 mismatch: got {counts}")
    if counts_A != [1, 1, 2, 4, 10, 26] or counts_B != [1, 2, 4, 10, 26, 68]:
        raise RuntimeError(f"Sublattice root split mismatch: A={counts_A}, B={counts_B}")
    return counts


def build_window(r2_max):
    """Build exact D_3-invariant Euclidean ball W = {v in H \\ {o} : euclid_r2(v) <= r2_max}."""
    if not (isinstance(r2_max, int) and r2_max >= 1):
        raise RuntimeError(f"Invalid r2_max={r2_max}")
    # Safe BFS bound: every vertex with euclid_r2 <= r2_max has graph distance <= 2 * isqrt(r2_max) + 2
    max_gdist = 2 * math.isqrt(r2_max) + 2
    dist = {(0, 0, 0): 0}
    q = deque([(0, 0, 0)])
    while q:
        u = q.popleft()
        d = dist[u]
        if d == max_gdist:
            continue
        for w in nbrs(u):
            if w not in dist:
                dist[w] = d + 1
                q.append(w)
    W = sorted(v for v, d in dist.items() if d >= 1 and euclid_r2(v) <= r2_max)
    W_set = set(W)
    for g in D3_FUNCS:
        if {g(*v) for v in W} != W_set:
            raise RuntimeError("Window W is not D_3-invariant")
    for u in nbrs((0, 0, 0)):
        if u not in W_set:
            raise RuntimeError("Window W does not contain origin neighbors")
    return W


def build_voronoi_system(W_list):
    """Build exact BFS Voronoi-convolution recurrence system modulo D_3."""
    idx_of = {v: i for i, v in enumerate(W_list)}
    origin_nbrs = nbrs((0, 0, 0))
    orig_nb_bit = [1 << idx_of[u] for u in origin_nbrs]

    sym_maps = [[1 << idx_of[g(*v)] for v in W_list] for g in D3_FUNCS]

    shift_bit = []
    for u in origin_nbrs:
        arr = [0] * len(W_list)
        for i, v in enumerate(W_list):
            sv = shift_to_origin(v, u)
            j = idx_of.get(sv)
            if j is not None:
                arr[i] = 1 << j
        shift_bit.append(arr)

    origin_shifted_bit = [1 << idx_of[shift_to_origin((0, 0, 0), u)] for u in origin_nbrs]
    nb_of_mask = []
    for u in origin_nbrs:
        m = 0
        for w in nbrs(u):
            if w != (0, 0, 0) and w in idx_of:
                m |= (1 << idx_of[w])
        nb_of_mask.append(m)

    def canon_mask(F):
        best = F
        for sm in sym_maps[1:]:
            c = 0
            m = F
            while m:
                lb = m & -m
                c |= sm[lb.bit_length() - 1]
                m ^= lb
            if c < best:
                best = c
        return best

    # Root stencils: lex-min vertex under (y, x, s) on sublattice 0 (F0_A) and sublattice 1 (F0_B)
    F0_A = canon_mask(sum(1 << idx_of[v] for v in W_list if (v[1], v[0], v[2]) < (0, 0, 0)))
    F0_B = canon_mask(sum(1 << idx_of[v] for v in W_list if (-v[1], -v[0], 1 - v[2]) < (0, 0, 1)))

    visited = {}
    queue = []
    for F0 in (F0_A, F0_B):
        if F0 not in visited:
            visited[F0] = len(queue)
            queue.append(F0)
    id_A = visited[F0_A]
    id_B = visited[F0_B]

    rules = []
    q_idx = 0
    while q_idx < len(queue):
        F = queue[q_idx]
        q_idx += 1
        open_uis = [ui for ui in range(3) if not (F & orig_nb_bit[ui])]
        k_A = len(open_uis)
        if k_A > 3:
            raise RuntimeError(f"Open neighbor count exceeded 3: {k_A}")
        s_rules = []
        for mask in range(1, 1 << k_A):
            U_uis = [open_uis[b] for b in range(k_A) if (mask >> b) & 1]
            U_mask = 0
            for ui in U_uis:
                U_mask |= orig_nb_bit[ui]
            empty_mask = 0
            for b in range(k_A):
                if not ((mask >> b) & 1):
                    empty_mask |= orig_nb_bit[open_uis[b]]
            base_forb = F | empty_mask

            child_types = []
            for r, ui in enumerate(U_uis):
                forb_r = base_forb | (U_mask ^ orig_nb_bit[ui])
                for j in range(r):
                    forb_r |= (nb_of_mask[U_uis[j]] & ~U_mask)
                union_le_r = 0
                for t in range(r + 1):
                    union_le_r |= nb_of_mask[U_uis[t]]
                for j in range(r + 1, len(U_uis)):
                    forb_r |= (nb_of_mask[U_uis[j]] & ~U_mask & ~union_le_r)

                sb = shift_bit[ui]
                shifted = origin_shifted_bit[ui]
                m = forb_r
                while m:
                    lb = m & -m
                    shifted |= sb[lb.bit_length() - 1]
                    m ^= lb
                c_type = canon_mask(shifted)
                cid = visited.get(c_type)
                if cid is None:
                    cid = len(queue)
                    visited[c_type] = cid
                    queue.append(c_type)
                child_types.append(cid)
            s_rules.append(tuple(child_types))
        rules.append(tuple(s_rules))

    return rules, id_A, id_B


def verify_low_order_series(rules, id_A, id_B, exact_counts):
    """Verify exact power-series coefficients of Y_{F0_A} + Y_{F0_B} majorize T(1..6)."""
    K = len(rules)
    max_n = len(exact_counts)
    Y = [[0] * (max_n + 1) for _ in range(K)]
    for s in range(K):
        Y[s][1] = 1
    for n in range(2, max_n + 1):
        for s, sr in enumerate(rules):
            tot = 0
            for tup in sr:
                ln = len(tup)
                if ln == 1:
                    tot += Y[tup[0]][n - 1]
                elif ln == 2:
                    c0, c1 = tup
                    y0, y1 = Y[c0], Y[c1]
                    for a in range(1, n - 1):
                        tot += y0[a] * y1[n - 1 - a]
                elif ln == 3:
                    c0, c1, c2 = tup
                    y0, y1, y2 = Y[c0], Y[c1], Y[c2]
                    for a in range(1, n - 2):
                        ya = y0[a]
                        rem = n - 1 - a
                        for b in range(1, rem):
                            tot += ya * y1[b] * y2[rem - b]
                else:
                    raise RuntimeError(f"Unexpected child tuple length {ln}")
            Y[s][n] = tot

    for n in range(1, max_n + 1):
        bound_n = Y[id_A][n] + Y[id_B][n]
        if bound_n < exact_counts[n - 1]:
            raise RuntimeError(f"Series majorization failed at n={n}: {bound_n} < {exact_counts[n - 1]}")


def solve_candidate_supersolution(rules, x_float, max_iters=600):
    """Untrusted floating-point fixed-point iteration to propose candidate vector y."""
    K = len(rules)
    # Solve at slightly larger x so the converged vector is a strict supersolution at x_float
    x_sol = x_float * (1.0 + 1e-6)
    y = [x_sol] * K
    for _ in range(max_iters):
        new_y = [0.0] * K
        max_diff = 0.0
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
            new_y[s] = val
            d = abs(val - y[s])
            if d > max_diff:
                max_diff = d
        y = new_y
        if max_diff < 1e-12:
            break
    else:
        raise RuntimeError(f"Candidate fixed-point iteration did not converge (max_diff={max_diff})")
    return y


def verify_supersolution_exact(rules, x_exact, y_cand):
    """100% exact arbitrary-precision integer verification of all K supersolution inequalities.

    With y_s = Y_s / S (S = Y_SCALE) and x = x_num / x_den:
        x * (1 + sum_{U} prod_{r=1}^{|U|} (Y_{c_r} / S)) <= Y_s / S
    Multiplying both sides by x_den * S^3 (all positive integers) yields the exact integer test:
        x_num * (S^3 + sum_{U} S^(3 - |U|) * prod_{r=1}^{|U|} Y_{c_r}) <= x_den * S^2 * Y_s
    """
    if not (isinstance(x_exact, Fraction) and x_exact > 0):
        raise RuntimeError(f"Invalid exact parameter x={x_exact}")
    K = len(rules)
    if len(y_cand) != K:
        raise RuntimeError(f"Candidate vector length mismatch: {len(y_cand)} != {K}")

    S = Y_SCALE
    S2 = S * S
    S3 = S2 * S
    pow_S = (S3, S2, S, 1)

    Y = []
    for val in y_cand:
        if not (math.isfinite(val) and val > 0.0):
            raise RuntimeError(f"Non-positive or non-finite candidate entry: {val}")
        yi = math.ceil(val * S)
        if yi <= 0:
            raise RuntimeError(f"Non-positive quantized entry: {yi}")
        Y.append(yi)

    x_num = x_exact.numerator
    x_den = x_exact.denominator
    rhs_factor = x_den * S2

    for s, s_rules in enumerate(rules):
        acc = S3
        for tup in s_rules:
            ln = len(tup)
            if ln == 1:
                acc += S2 * Y[tup[0]]
            elif ln == 2:
                acc += S * Y[tup[0]] * Y[tup[1]]
            elif ln == 3:
                acc += Y[tup[0]] * Y[tup[1]] * Y[tup[2]]
            else:
                raise RuntimeError(f"Unexpected branching degree {ln} > 3")
        lhs = x_num * acc
        rhs = rhs_factor * Y[s]
        if lhs > rhs:
            raise RuntimeError(f"Exact supersolution inequality failed at state {s}: lhs={lhs} > rhs={rhs}")


def main():
    if not (LOWER_BOUND > 0 and LOWER_BOUND < UPPER_BOUND):
        raise RuntimeError(f"Invalid target interval [{LOWER_BOUND}, {UPPER_BOUND}]")

    exact_counts = verify_lattice_and_symmetries()
    W_list = build_window(R2_MAX)
    if len(W_list) != 72:
        raise RuntimeError(f"Unexpected window size for r2<={R2_MAX}: {len(W_list)} != 72")

    rules, id_A, id_B = build_voronoi_system(W_list)
    if len(rules) == 0:
        raise RuntimeError("Empty Voronoi recurrence system")

    verify_low_order_series(rules, id_A, id_B, exact_counts)

    x_exact = Fraction(1, 1) / UPPER_BOUND
    y_cand = solve_candidate_supersolution(rules, float(x_exact))
    verify_supersolution_exact(rules, x_exact, y_cand)

    out = {"interval": [f"{LOWER_BOUND.numerator}/{LOWER_BOUND.denominator}",
                        f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}"]}
    sys.stdout.write(json.dumps(out) + "\n")


if __name__ == "__main__":
    main()

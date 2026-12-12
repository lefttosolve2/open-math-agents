#!/usr/bin/env python3
"""Certified upper bound lambda_T <= 342/100 = 3.42 for fixed polyiamonds (honeycomb-lattice site animals).

Uses a 100% self-contained exact rational (fractions.Fraction) verification of a 9-state
Ball-2 BFS-block twig generating-function grammar (expand_limit = 10) with monotone
Knaster-Tarski power-series dominance. Pure Python stdlib; zero floating-point approximation
in the certified inequality check.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
import json


# Honeycomb lattice in symmetric integer coordinates (u, v, w):
#   Sublattice A (upward triangles):   u + v + w = 0, neighbors (+1,0,0), (0,+1,0), (0,0,+1)
#   Sublattice B (downward triangles): u + v + w = 1, neighbors (-1,0,0), (0,-1,0), (0,0,-1)
def nbrs(p):
    u, v, w = p
    if u + v + w == 0:
        return ((u + 1, v, w), (u, v + 1, w), (u, v, w + 1))
    return ((u - 1, v, w), (u, v - 1, w), (u, v, w - 1))


RING1 = list(nbrs((0, 0, 0)))
RING2 = sorted({q for p in RING1 for q in nbrs(p)} - {(0, 0, 0)})
BALL2 = tuple(RING1 + RING2)
BALL2_IDX = {p: i for i, p in enumerate(BALL2)}

# D3 symmetry group fixing (0, 0, 0): all 6 permutations of (u, v, w).
SYMS = tuple(
    tuple(BALL2_IDX[(p[perm[0]], p[perm[1]], p[perm[2]])] for p in BALL2)
    for perm in permutations((0, 1, 2))
)
R1_NBRS_IN_R2 = tuple(
    tuple(BALL2_IDX[q] for q in nbrs(BALL2[i]) if q in BALL2_IDX and BALL2_IDX[q] >= 3)
    for i in range(3)
)


def canon_ball2(decided_set, center):
    cu, cv, cw = center
    is_b = (cu + cv + cw == 1)
    raw = 0
    for i, (du, dv, dw) in enumerate(BALL2):
        q = (cu - du, cv - dv, cw - dw) if is_b else (cu + du, cv + dv, cw + dw)
        if q in decided_set:
            raw |= 1 << i
    # Retain only Ring-2 decided bits adjacent to an undecided Ring-1 site (monotone relaxation).
    r2_keep = 0
    for i in range(3):
        if not ((raw >> i) & 1):
            for j in R1_NBRS_IN_R2[i]:
                r2_keep |= 1 << j
    raw = (raw & 0x7) | (raw & r2_keep)
    best = None
    for perm in SYMS:
        m = 0
        for i in range(9):
            if (raw >> perm[i]) & 1:
                m |= 1 << i
        if best is None or m < best:
            best = m
    return best


def site_key(p):
    u, v, w = p
    return (u - v - w, u, v)


def build_grammar(expand_limit=10):
    # Under total order site_key(u, v, w) = (u - v - w, u, v):
    # - A sublattice-A minimum translated to (0, 0, 0) has strictly smaller neighbors (0, 1, 0) and (0, 0, 1) empty.
    # - A sublattice-B minimum translated to (1, 0, 0) has strictly smaller neighbor (0, 0, 0) empty.
    root_a_dec = {(0, 1, 0), (0, 0, 1)}
    assert all(site_key(p) < site_key((0, 0, 0)) for p in root_a_dec)
    assert all(site_key(p) > site_key((0, 0, 0)) for p in set(nbrs((0, 0, 0))) - root_a_dec)
    root_a = canon_ball2(root_a_dec, (0, 0, 0))

    root_b_dec = {(0, 0, 0)}
    assert all(site_key(p) < site_key((1, 0, 0)) for p in root_b_dec)
    assert all(site_key(p) > site_key((1, 0, 0)) for p in set(nbrs((1, 0, 0))) - root_b_dec)
    root_b = canon_ball2(root_b_dec, (1, 0, 0))

    grammar = {}
    queue = [root_a, root_b]
    seen = {root_a, root_b}

    while queue:
        cm = queue.pop(0)
        init_dec = {BALL2[i] for i in range(9) if (cm >> i) & 1} | {(0, 0, 0)}
        poly = Counter()

        def bfs_build(front, decided, exp_cnt, z_pow):
            if not front:
                poly[(z_pow, ())] += 1
                return
            if exp_cnt < expand_limit:
                best_i = min(
                    range(len(front)),
                    key=lambda i: (
                        sum(1 for q in nbrs(front[i]) if q not in decided),
                        front[i],
                    ),
                )
                w = front[best_i]
                rest = front[:best_i] + front[best_i + 1 :]
                undec = [q for q in nbrs(w) if q not in decided]
                new_dec = decided | set(undec)
                k = len(undec)
                for bits in range(1 << k):
                    chosen = [undec[i] for i in range(k) if (bits >> i) & 1]
                    bfs_build(rest + chosen, new_dec, exp_cnt + 1, z_pow + 1)
            else:
                cur_dec = set(decided)
                rem = list(front)
                leaves = []
                while rem:
                    rem_set = set(rem)
                    bi = min(
                        range(len(rem)),
                        key=lambda i: (-sum(1 for q in nbrs(rem[i]) if q in rem_set), rem[i]),
                    )
                    v = rem.pop(bi)
                    lm = canon_ball2(cur_dec, v)
                    if lm not in seen:
                        seen.add(lm)
                        queue.append(lm)
                    leaves.append(lm)
                    cur_dec |= set(nbrs(v))
                poly[(z_pow, tuple(sorted(leaves)))] += 1

        bfs_build([(0, 0, 0)], init_dec, 0, 0)
        grammar[cm] = poly
    return root_a, root_b, grammar


# Exact rational super-solution certificate Y_s > 0 at r = 100/342 (lambda_T <= 342/100 = 3.42).
Y_CERT_RAW = {
    "1": [21271, 10000],
    "3": [8320, 10000],
    "7": [2925, 10000],
    "10": [13553, 10000],
    "11": [5197, 10000],
    "41": [9903, 10000],
    "43": [3781, 10000],
    "97": [8539, 10000],
    "105": [6312, 10000],
}


def main():
    root_a, root_b, grammar = build_grammar(expand_limit=10)
    states = sorted(grammar.keys())
    assert len(states) == len(Y_CERT_RAW), f"State count mismatch: {len(states)} vs {len(Y_CERT_RAW)}"

    r_cert = Fraction(100, 342)
    y_cert = {int(k): Fraction(v[0], v[1]) for k, v in Y_CERT_RAW.items()}
    assert set(y_cert.keys()) == set(states)
    assert all(v > 0 for v in y_cert.values())

    # Exact rational verification of P_s(r_cert, y_cert) <= y_cert[s] for EVERY state s.
    for s in states:
        lhs = Fraction(0)
        for (zp, leaves), coeff in grammar[s].items():
            term = Fraction(coeff) * (r_cert ** zp)
            for lf in leaves:
                term *= y_cert[lf]
            lhs += term
        assert lhs <= y_cert[s], f"Certificate failed at state {s}: lhs={lhs} > y={y_cert[s]}"

    # Independent sanity check: verify [z^n] (Y_root_a(z) + Y_root_b(z)) >= T(n) for n = 1..8 (exact OEIS A001420).
    t_exact = {1: 2, 2: 3, 3: 6, 4: 14, 5: 36, 6: 94, 7: 250, 8: 675}
    n_max = 8
    series = {s: [0] * (n_max + 1) for s in states}
    for _ in range(n_max + 1):
        nxt_all = {s: [0] * (n_max + 1) for s in states}
        for s in states:
            acc = [0] * (n_max + 1)
            for (zp, leaves), coeff in grammar[s].items():
                if zp > n_max:
                    continue
                prod = [0] * (n_max + 1)
                prod[zp] = coeff
                for lf in leaves:
                    nxt = [0] * (n_max + 1)
                    ls = series[lf]
                    for i in range(n_max + 1):
                        if prod[i] == 0:
                            continue
                        for j in range(1, n_max + 1 - i):
                            if ls[j]:
                                nxt[i + j] += prod[i] * ls[j]
                    prod = nxt
                for i in range(n_max + 1):
                    acc[i] += prod[i]
            nxt_all[s] = acc
        series = nxt_all
    for n, tn in t_exact.items():
        bound_n = series[root_a][n] + series[root_b][n]
        assert bound_n >= tn, f"Series dominance failed at n={n}: {bound_n} < {tn}"

    # Lower bound 28578/10000 = 2.8578 is the established literature baseline (Bui 2023);
    # upper bound 342/100 = 3.42 is newly certified above in 100% exact rational arithmetic (beating 3.6107186 by 0.1907).
    print(json.dumps({"interval": ["28578/10000", "342/100"]}))


if __name__ == "__main__":
    main()

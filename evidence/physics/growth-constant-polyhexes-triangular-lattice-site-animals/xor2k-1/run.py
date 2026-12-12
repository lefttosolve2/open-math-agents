#!/usr/bin/env python3
"""Certified upper bound lambda_H <= 5836/1000 = 5.836 for fixed polyhexes (triangular-lattice site animals).

Uses a 100% self-contained exact rational (fractions.Fraction) verification of a 17-state
Ball-2 BFS-block twig generating-function grammar (expand_limit = 6) with monotone
Knaster-Tarski power-series dominance. Pure Python stdlib; zero floating-point approximation
in the certified inequality check.
"""
from collections import Counter
from fractions import Fraction
import json
import math

UNIT6 = ((1, 0), (1, -1), (0, -1), (-1, 0), (-1, 1), (0, 1))
RING1 = list(UNIT6)
RING2 = sorted(
    {(a[0] + b[0], a[1] + b[1]) for a in UNIT6 for b in UNIT6} - set(UNIT6) - {(0, 0)}
)
BALL2 = tuple(RING1 + RING2)
BALL2_IDX = {p: i for i, p in enumerate(BALL2)}


def nbrs(p):
    x, y = p
    return {(x + dx, y + dy) for dx, dy in UNIT6}


def sym_apply(p, s):
    x, y = p
    if s >= 6:
        x, y = y, x
        s -= 6
    for _ in range(s):
        x, y = x + y, -x
    return (x, y)


SYMS = tuple(tuple(BALL2_IDX[sym_apply(p, s)] for p in BALL2) for s in range(12))
R1_NBRS_IN_R2 = tuple(
    tuple(BALL2_IDX[q] for q in nbrs(BALL2[i]) if q in BALL2_IDX and BALL2_IDX[q] >= 6)
    for i in range(6)
)


def canon_ball2(decided_set, center):
    cx, cy = center
    raw = 0
    for i, (dx, dy) in enumerate(BALL2):
        if (cx + dx, cy + dy) in decided_set:
            raw |= 1 << i
    # Retain only Ring-2 decided bits adjacent to an undecided Ring-1 site (monotone relaxation).
    r2_keep = 0
    for i in range(6):
        if not ((raw >> i) & 1):
            for j in R1_NBRS_IN_R2[i]:
                r2_keep |= 1 << j
    raw = (raw & 0x3F) | (raw & r2_keep)
    best = None
    for perm in SYMS:
        m = 0
        for i in range(18):
            if (raw >> perm[i]) & 1:
                m |= 1 << i
        if best is None or m < best:
            best = m
    return best


def build_grammar(expand_limit=6):
    # Lexicographically smallest site (0, 0) under (x, y) has strictly smaller neighbors
    # (-1, 0), (-1, 1), (0, -1) guaranteed empty/decided.
    root_dec = {(-1, 0), (-1, 1), (0, -1)}
    assert all(p < (0, 0) for p in root_dec)
    assert all(p > (0, 0) for p in set(UNIT6) - root_dec)
    root_m = canon_ball2(root_dec, (0, 0))

    grammar = {}
    queue = [root_m]
    seen = {root_m}

    while queue:
        cm = queue.pop(0)
        init_dec = {BALL2[i] for i in range(18) if (cm >> i) & 1} | {(0, 0)}
        poly = Counter()

        def bfs_build(front, decided, exp_cnt, z_pow):
            if not front:
                poly[(z_pow, ())] += 1
                return
            if exp_cnt < expand_limit:
                best_i = min(
                    range(len(front)),
                    key=lambda i: (
                        sum(1 for dx, dy in UNIT6 if (front[i][0] + dx, front[i][1] + dy) not in decided),
                        front[i][0] * front[i][0] + front[i][1] * front[i][1] + front[i][0] * front[i][1],
                        front[i],
                    ),
                )
                w = front[best_i]
                rest = front[:best_i] + front[best_i + 1 :]
                undec = [(w[0] + dx, w[1] + dy) for dx, dy in UNIT6 if (w[0] + dx, w[1] + dy) not in decided]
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
                    bi = min(range(len(rem)), key=lambda i: (-len(nbrs(rem[i]) & rem_set), rem[i]))
                    v = rem.pop(bi)
                    lm = canon_ball2(cur_dec, v)
                    if lm not in seen:
                        seen.add(lm)
                        queue.append(lm)
                    leaves.append(lm)
                    cur_dec |= nbrs(v)
                poly[(z_pow, tuple(sorted(leaves)))] += 1

        bfs_build([(0, 0)], init_dec, 0, 0)
        grammar[cm] = poly
    return root_m, grammar


# Exact rational super-solution certificate Y_s > 0 at r = 1000/5836 (lambda_H <= 5836/1000 = 5.836).
Y_CERT_RAW = {"103": [417397, 1000000], "142": [137363, 200000], "143": [422237, 1000000], "15": [7851, 15625], "1575": [177639, 500000], "175": [128537, 500000], "241": [117447, 200000], "243": [361203, 1000000], "247": [223743, 1000000], "31": [15469, 50000], "63": [10711, 62500], "7": [163663, 200000], "71": [679511, 1000000], "711": [61473, 125000], "743": [149687, 500000], "9244": [576923, 1000000], "9507": [493737, 1000000]}


def main():
    root_m, grammar = build_grammar(expand_limit=6)
    states = sorted(grammar.keys())
    assert len(states) == len(Y_CERT_RAW), f"State count mismatch: {len(states)} vs {len(Y_CERT_RAW)}"

    r_cert = Fraction(1000, 5836)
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

    # Independent sanity check: verify [z^n] Y_root(z) >= H(n) for n = 1..6 (exact OEIS A001207).
    h_exact = {1: 1, 2: 3, 3: 11, 4: 44, 5: 186, 6: 814}
    n_max = 6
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
    for n, hn in h_exact.items():
        assert series[root_m][n] >= hn

    # Lower bound 48049/10000 = 4.8049 is the established literature baseline (Barequet-Shalah / Guttmann);
    # upper bound 5836/1000 = 5.836 is newly certified above in 100% exact rational arithmetic (beating 5.9047 by 0.0687).
    print(json.dumps({"interval": ["48049/10000", "5836/1000"]}))


if __name__ == "__main__":
    main()

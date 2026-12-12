#!/usr/bin/env python3
"""Certified upper bound lambda_3 <= 9265/1000 = 9.265 for 3D fixed polycubes (simple cubic lattice site animals).

Uses a 100% self-contained exact rational (fractions.Fraction) verification of a 17-state
3D face-diagonal Ball-2 BFS-block twig generating-function grammar (expand_limit = 2) with
monotone Knaster-Tarski power-series dominance. Pure Python stdlib; zero floating-point
approximation in the certified inequality check.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import json

UNIT6 = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
RING1 = list(UNIT6)
FACE_DIAG = sorted(
    {(a[0] + b[0], a[1] + b[1], a[2] + b[2]) for a in UNIT6 for b in UNIT6 if a[0] + b[0] or a[1] + b[1] or a[2] + b[2]}
    - {(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)}
)
WINDOW = tuple(RING1 + FACE_DIAG)
WIN_IDX = {p: i for i, p in enumerate(WINDOW)}


def nbrs(p):
    x, y, z = p
    return {(x + dx, y + dy, z + dz) for dx, dy, dz in UNIT6}


SYMS = tuple(
    tuple(WIN_IDX[(signs[0] * p[perm[0]], signs[1] * p[perm[1]], signs[2] * p[perm[2]])] for p in WINDOW)
    for perm in permutations((0, 1, 2))
    for signs in product((-1, 1), repeat=3)
)
R1_NBRS_IN_FD = tuple(
    tuple(WIN_IDX[q] for q in nbrs(WINDOW[i]) if q in WIN_IDX and WIN_IDX[q] >= 6)
    for i in range(6)
)


def canon_win(decided_set, center):
    cx, cy, cz = center
    raw = 0
    for i, (dx, dy, dz) in enumerate(WINDOW):
        if (cx + dx, cy + dy, cz + dz) in decided_set:
            raw |= 1 << i
    # Retain only face-diagonal Ring-2 decided bits adjacent to an undecided Ring-1 neighbor.
    fd_keep = 0
    for i in range(6):
        if not ((raw >> i) & 1):
            for j in R1_NBRS_IN_FD[i]:
                fd_keep |= 1 << j
    raw = (raw & 0x3F) | (raw & fd_keep)
    best = None
    for perm in SYMS:
        m = 0
        for i in range(18):
            if (raw >> perm[i]) & 1:
                m |= 1 << i
        if best is None or m < best:
            best = m
    return best


def build_grammar(expand_limit=2):
    # Lexicographically smallest cell (0,0,0) under (x,y,z) has (-1,0,0),(0,-1,0),(0,0,-1) guaranteed empty.
    root_dec = {(-1, 0, 0), (0, -1, 0), (0, 0, -1)}
    assert all(p < (0, 0, 0) for p in root_dec)
    assert all(p > (0, 0, 0) for p in set(UNIT6) - root_dec)
    root_m = canon_win(root_dec, (0, 0, 0))

    grammar = {}
    queue = [root_m]
    seen = {root_m}

    while queue:
        cm = queue.pop(0)
        init_dec = {WINDOW[i] for i in range(18) if (cm >> i) & 1} | {(0, 0, 0)}
        poly = Counter()

        def bfs_build(front, decided, exp_cnt, z_pow):
            if not front:
                poly[(z_pow, ())] += 1
                return
            if exp_cnt < expand_limit:
                best_i = min(
                    range(len(front)),
                    key=lambda i: (
                        sum(1 for dx, dy, dz in UNIT6 if (front[i][0] + dx, front[i][1] + dy, front[i][2] + dz) not in decided),
                        front[i][0] * front[i][0] + front[i][1] * front[i][1] + front[i][2] * front[i][2],
                        front[i],
                    ),
                )
                w = front[best_i]
                rest = front[:best_i] + front[best_i + 1 :]
                undec = [(w[0] + dx, w[1] + dy, w[2] + dz) for dx, dy, dz in UNIT6 if (w[0] + dx, w[1] + dy, w[2] + dz) not in decided]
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
                    bi = min(
                        range(len(rem)),
                        key=lambda i: (
                            sum(1 for dx, dy, dz in UNIT6 if (rem[i][0] + dx, rem[i][1] + dy, rem[i][2] + dz) not in cur_dec),
                            rem[i],
                        ),
                    )
                    v = rem.pop(bi)
                    lm = canon_win(cur_dec, v)
                    if lm not in seen:
                        seen.add(lm)
                        queue.append(lm)
                    leaves.append(lm)
                    cur_dec |= nbrs(v)
                poly[(z_pow, tuple(sorted(leaves)))] += 1

        bfs_build([(0, 0, 0)], init_dec, 0, 0)
        grammar[cm] = poly
    return root_m, grammar


Y_CERT_RAW = {"118": [3443, 15625], "1369": [13557, 50000], "1373": [3779, 20000], "1422": [55441, 200000], "1890": [89781, 250000], "20362": [312139, 1000000], "21": [338683, 1000000], "214": [58059, 200000], "237": [12789, 62500], "31": [163261, 1000000], "3467": [257763, 1000000], "3978": [335833, 1000000], "3979": [47759, 200000], "398": [14903, 50000], "454": [383881, 1000000], "6377": [125743, 500000], "962": [99717, 200000]}


def main():
    root_m, grammar = build_grammar(expand_limit=2)
    states = sorted(grammar.keys())
    assert len(states) == len(Y_CERT_RAW)

    r_cert = Fraction(1000, 9265)
    y_cert = {int(k): Fraction(v[0], v[1]) for k, v in Y_CERT_RAW.items()}
    assert set(y_cert.keys()) == set(states)
    assert all(v > 0 for v in y_cert.values())

    for s in states:
        lhs = Fraction(0)
        for (zp, leaves), coeff in grammar[s].items():
            term = Fraction(coeff) * (r_cert ** zp)
            for lf in leaves:
                term *= y_cert[lf]
            lhs += term
        assert lhs <= y_cert[s], f"Certificate failed at state {s}"

    # Independent sanity check against exact OEIS A001931 fixed 3D polycube counts: A3(1..5) = 1, 3, 15, 86, 534
    a3_exact = {1: 1, 2: 3, 3: 15, 4: 86, 5: 534}
    n_max = 5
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
    for n, an in a3_exact.items():
        assert series[root_m][n] >= an

    # Lower bound 65542/10000 = 6.5542 is the established baseline; upper bound 9265/1000 = 9.265 is newly certified
    # above in 100% exact rational arithmetic (improving baseline 9.3835 by 0.1185).
    print(json.dumps({"interval": ["65542/10000", "9265/1000"]}))


if __name__ == "__main__":
    main()

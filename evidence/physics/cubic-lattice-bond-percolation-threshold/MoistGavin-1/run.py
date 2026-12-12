"""Exact finite comparisons for an upper bound on cubic bond percolation.

The exploration and corner test build on nikcron's PR #262674.
This implementation, directed table, conditioning and lift rules are new.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
import json

P = Q(3423, 10000)
Q0 = 1 - P
M = 10**6
E, D, F = (Q(n, M) for n in (307461, 128359, 307462))
A = E + D
H = Q(615, 1000)
B = Q(4325, 10000)
LAW = {0: 307461, 5: 128359, 19: 128359, 22: 128359,
       23: 15652, 41: 128359, 44: 128359, 45: 35092}
ARCS = tuple(permutations(range(3), 2))


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def closure(seed, graph):
    # A simple route in a graph on three vertices uses at most two arcs.
    for _ in range(2):
        before = seed
        for i, (a, b) in enumerate(ARCS):
            if (graph >> i) & 1 and (before >> a) & 1:
                seed |= 1 << b
    return seed


def audit_cells():
    check(0 < E < F and D > 0 and E + 3*D + F == 1, "reference law")
    check(A >= Q0**2 >= B >= H*H and 0 < H <= Q0, "exit constants")
    check(all(0 <= g < 64 and w > 0 for g, w in LAW.items())
          and sum(LAW.values()) == M, "directed law")
    # Empty, full, and undirected pairs 01, 02, 12.
    partitions = {0: E, 63: F, 5: D, 18: D, 40: D}
    for seed in range(8):
        ref = Counter()
        directed = Counter()
        for g, w in partitions.items():
            ref[closure(seed, g)] += w
        for g, w in LAW.items():
            directed[closure(seed, g)] += Q(w, M)
        check(ref == directed, ("seed law", seed))

    # Only the two cross arcs are exposed. External reach of a neighbour
    # additionally rules out that neighbour's incoming arc to terminal 0.
    checks = 0
    for cross in (0, 8, 32, 40):
        for reached, useful in product(range(4), (1, 2, 3)):
            if reached & useful:
                continue
            # A cross arc leading into usefulness makes its tail useful.
            if (useful == 1 and cross & 32) or (useful == 2 and cross & 8):
                continue
            forbidden = 4*int(bool(reached & 1)) + 16*int(bool(reached & 2))
            mass = miss = 0
            for g, w in LAW.items():
                if (g & 40) != cross or g & forbidden:
                    continue
                mass += w
                if not g & useful:
                    miss += w
            if mass:
                check(miss >= (B if useful == 3 else H)*mass,
                      ("conditional exit", cross, reached, useful))
                checks += 1
    return checks


def lifted(m):
    # Output counts (extra A records, B records, C records).
    p, q = P, Q0
    out = Counter()
    if m == 1:
        tail = [q*p**j for j in range(8)] + [p**8]
        for r, s in product(range(9), repeat=2):
            w = tail[r]*tail[s]
            extra = int(max(r, s) >= 3)
            y = min(3, (r+2)//3 + (s+1)//3)
            z = min(3, (r+1)//3 + (s+2)//3)
            out[extra, y, z] += w
    else:
        # Record multiple direct hits only when both vertices were hit.
        hits = [comb(m, j)*p**j*q**(m-j) for j in range(m+1)]
        for y, z in product(range(m+1), repeat=2):
            w = hits[y]*hits[z]
            if y and z or not (y or z):
                out[0, y, z] += w
            else:
                out[0, int(bool(y)), int(bool(z))] += q*w
                out[0, 1, 1] += p*w
    check(sum(out.values()) == 1 and min(out.values()) > 0, "physical law")
    for (extra, y, z), w in out.items():
        if not y or not z:
            check(extra == 0 and y+z <= 1, "bonus without both terminals")
    check(out[0, 0, 0] == q**(2*m), "neither")
    check(out[0, 1, 0] == out[0, 0, 1] == (1-q**m)*q**(m+1), "one")
    return out


def geometry():
    a, b, c = (0, 0), (1, 0), (1, 1)
    def outside(x):
        return {(x[0]+i, x[1]+j)
                for i, j in [(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]} - {a,b,c}
    la, lb, lc = map(outside, (a,b,c))
    check(len(la) == len(lb) == len(lc) == 4 and len(lb | lc) == 7, "geometry")
    # Ignore useful heads exclusive to A. Count all other useful patterns.
    heads = sorted(lb | lc)
    return Counter((len(s & lb), len(s & lc), len(s & la))
                   for mask in range(1 << len(heads))
                   for s in [{x for i, x in enumerate(heads) if mask >> i & 1}])


def cross_check():
    # Directly replay every extra directed wiring on the three pins.
    partitions = {0: E, 5: D, 18: D, 40: D, 63: F}
    for seed, extra in product(range(8), range(64)):
        ref, test = Counter(), Counter()
        for g, w in LAW.items():
            test[closure(seed, g | extra)] += Q(w, M)
        for g, w in partitions.items():
            ref[closure(seed, g | extra)] += w
        check(test == ref, ("external wiring", seed, extra))
    # Count visits on a line explicitly, and replay individual hit bits.
    trial = Counter()
    for r, s in product(range(9), repeat=2):
        counts = Counter(k % 3 for k in range(-s, r+1) if k)
        key = min(counts[0], 1), min(counts[1], 3), min(counts[2], 3)
        trial[key] += P**(r+s)*Q0**((r < 8) + (s < 8))
    check(trial == lifted(1), "line audit")
    for m in (2, 3):
        trial = Counter()
        for bits in product(range(2), repeat=2*m+1):
            y, z = sum(bits[:m]), sum(bits[m:2*m])
            if bool(y) != bool(z):
                y, z = int(bool(y) or bits[-1]), int(bool(z) or bits[-1])
            n = sum(bits)
            trial[0, y, z] += P**n*Q0**(len(bits)-n)
        check(trial == lifted(m), ("multiple lift audit", m))


def certify():
    cross_check()
    n_exit = audit_cells()
    lo = (Q(1), H, H*H, B*H, B*B)
    cases = geometry()
    check(sum(cases.values()) == 128, "useful patterns")
    margins = []
    count = 0
    for m in (1, 2, 3):
        prob = lifted(m)
        f = Q0**(m-1)
        dn = A*f*f - prob[0, 0, 0]
        dd = (D + E*(1-f))*f - prob[0, 1, 0]
        check(dd <= 0 <= dn, "coefficient signs")
        check(A*f >= Q0*prob[0,0,0] + prob[0,1,0], "one exterior seed")
        for (t, u, v), copies in cases.items():
            gain = sum(w*(1-Q0**(extra*v+(y-1)*t+(z-1)*u))
                       for (extra, y, z), w in prob.items() if y and z)
            check(gain >= 0, "gain")
            for x, zeta in product((Q(1), 1/lo[t]), (Q(1), 1/lo[u])):
                margin = dn*(x*zeta-1) + dd*(x+zeta-2) + gain
                check(margin >= 0, ("corner", m, t, u, v, x, zeta))
                if t+u:
                    margins.append(margin)
                count += copies
    check(count == 1536 and min(margins) > Q(86, M), "strict margins")
    print("nonempty exit tests", n_exit, "distinct count triples", len(cases))
    print("corner tests with multiplicity", count,
          "minimum nontrivial margin in millionths rounded down", min(margins)*M//1)
    # Ponitz--Tittmann: mu_3 <= 4.7387, a lower endpoint allowed by the brief.
    lower = Q(211, 1000)
    check(lower*Q(47387, 10000) < 1 and P < Q(6869, 20000), "endpoints")
    return [str(lower), str(P)]


if __name__ == "__main__":
    print(json.dumps({"interval": certify()}))

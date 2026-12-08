"""w28_faces.py -- audit of the printed faces of TOWER-32LAW (Q13/Q15/Q17/L5-values)."""
import sys, os, json
from collections import Counter
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w28_law import (dump_recs, D10, D9, G_of, T_of, dk_of, d3_direct, z3_sums,
                     my_dp, my_ups, my_ideals, my_pair_dp, strip_mine, insert_below,
                     kappas_of, sumG, sumT, rank_frac, rows_C1)

print("== A. the L5 closed-form line  'G(1,2,g) = 2(g+1)' ==")
bad = [g for g in range(0, 13) if G_of(1, 2, g) != 2 * (g + 1)]
print("   g : G(1,2,g) : 2(g+1)")
for g in range(0, 9):
    print("   %2d : %8d : %5d %s" % (g, G_of(1, 2, g), 2 * (g + 1),
                                     "" if G_of(1, 2, g) == 2 * (g + 1) else "<-- MISMATCH"))
print("   gamma in 0..12 where the printed form fails:", bad)
print("   G(1,3,1)=%d  G(2,3,2)=%d  G(1,3,2)=%d" % (G_of(1, 3, 1), G_of(2, 3, 2), G_of(1, 3, 2)))

print()
print("== B. G-carrier roster over the 1,403 (memo Q13 / L8) ==")
recs = dump_recs(D10)
cnt = Counter()
tt = Counter()
Tvals = set()
Gvals = set()
for r in recs:
    for t in map(tuple, r["fp"]):
        tt[t] += 1
        g = G_of(*t)
        if g != 0:
            cnt[(t, g)] += 1
            Gvals.add(abs(g))
        Tvals.add(abs(T_of(*t)))
print("   distinct triple types in the family:", len(tt))
print("   |T| values occurring:", sorted(Tvals))
print("   |G| values occurring:", sorted(Gvals))
for (t, g), c in sorted(cnt.items(), key=lambda kv: (-kv[1])):
    print("   carrier %s G=%+3d  x%d" % (t, g, c))
print("   carrier types:", len(cnt), " (memo: 10 = 5 swap-pairs)")

print()
print("== C. the C=1004 window (memo: 4 magnitudes {11,12,14,22}, 48 carriers) ==")
for r in recs:
    if r["C"] == 1004 and tuple(r["rows"]) == (0, 0, 257, 258, 0, 272, 19, 83, 0, 339):
        fp = [tuple(t) for t in r["fp"]]
        print("   tri=%s rows=%s n=%d cc=%d" % (r["tri"], r["rows"], r["n"], r["cc"]))
        print("   T multiset:", dict(sorted(Counter(T_of(*t) for t in fp).items())))
        nz = [(t, G_of(*t)) for t in fp if G_of(*t) != 0]
        print("   G carriers:", dict(sorted(Counter(nz).items(), key=lambda kv: -kv[1])))
        print("   sumT=%d sumG=%d sumdk=%d" % (sumT(fp), sumG(fp),
                                               sum(dk_of(*t) for t in fp)))
        print("   |T| magnitudes:", sorted(set(abs(T_of(*t)) for t in fp)))

print()
print("== D. lambda_Q(a,b) = 1/2 on the 1,403 (memo Q17) ==")
bad = 0
for r in recs:
    n = r["n"]
    rows = tuple(r["rows"])
    C, D = r["C"], r["D"]
    full = (1 << n) - 1
    xs = [i for i in range(n) if D >> i & 1]
    a, b = xs[0], xs[1]
    Q = insert_below(rows, C)
    eQ, fQ = my_dp(Q)
    NQ = my_pair_dp(eQ, Q, my_ideals(Q), my_ups(Q), n + 1)
    mu = eQ[fQ]
    if 2 * NQ[a][b] != mu:
        bad += 1
print("   records with 2*N_Q(a<b) != mu :", bad, "of", len(recs))

print()
print("== E. exact least-squares residual of T modulo span(C1) on box 0..12 ==")
K = 12
trips = [(a, b, g) for a in range(K + 1) for b in range(K + 1) for g in range(K + 1)]
R = [rows_C1(t) for t in trips]
C1 = [[Fraction(R[i][j]) for i in range(len(trips))] for j in range(6)]
Trow = [Fraction(T_of(*t)) for t in trips]
# independent sub-family: rows C1a, C1b, C1c (rank 3 by Q3)
B = C1[:3]
Gm = [[sum(x * y for x, y in zip(u, v)) for v in B] for u in B]
rhs = [sum(x * y for x, y in zip(u, Trow)) for u in B]


def solve(M, rv):
    M = [row[:] + [b] for row, b in zip(M, rv)]
    m = len(M)
    for c in range(m):
        p = next(i for i in range(c, m) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for i in range(m):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [M[i][-1] for i in range(m)]


coef = solve(Gm, rhs)
proj = [sum(c * B[j][i] for j, c in enumerate(coef)) for i in range(len(trips))]
res = [Trow[i] - proj[i] for i in range(len(trips))]
nz = sum(1 for x in res if x != 0)
print("   least-squares coefficients on (C1a,C1b,C1c):", [str(c) for c in coef])
print("   residual non-zero on %d of %d triples (memo Q7 says 2,028 of 2,197)" % (nz, len(trips)))
idx = {t: i for i, t in enumerate(trips)}
print("   residual antisymmetric in (a,b):",
      all(res[idx[(a, b, g)]] == -res[idx[(b, a, g)]]
          for a in range(K + 1) for b in range(K + 1) for g in range(K + 1)))
print("   sample residuals: T(1,2,1)-proj=%s  T(2,1,1)-proj=%s  T(0,1,1)-proj=%s"
      % (res[idx[(1, 2, 1)]], res[idx[(2, 1, 1)]], res[idx[(0, 1, 1)]]))

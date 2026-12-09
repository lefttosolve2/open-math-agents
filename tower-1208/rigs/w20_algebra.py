"""Desk EXCHANGE (20261207) -- arithmetic probes for the exchangeability problem.

H  the thin (chain-C) case: integer solutions of the POINTWISE C1 system
     F(al,be,ga) = 2(al+be+ga+3) + 12   and   dk = 0
     (dk = (ga+3)(be-al) + min(be,ga) - min(al,ga))
   with an explicit growth bound (F >= (al+1)(be+1)(ga+1) and the RHS <= 6M+18)
   so a finite box is a complete search.
I  uniform-multiset obstruction: multisets of triples with e = 24c, A_x = 6c,
   E_xy = 2c (the "uniform" arithmetic of 104/106 C1 windows), sorted by
   whether the balance D_ab = 0 holds.
J  the same for C1 (not uniform): reproduce desk I's 2 + 4 obstructions.
Usage: python w20_algebra.py [FACE]
"""
import sys
from itertools import product, combinations_with_replacement
import w18_rgamma as R

F3 = R.f3count
D3 = R.d3count


def dk(alpha, beta, gamma):
    return (gamma + 3) * (beta - alpha) + min(beta, gamma) - min(alpha, gamma)


def Aa(alpha, beta, gamma):
    return (beta + 1) * (gamma + 1) + min(beta, gamma) + 1


def Ab(alpha, beta, gamma):
    return (alpha + 1) * (gamma + 1) + min(alpha, gamma) + 1


def Ac(alpha, beta, gamma):
    return (alpha + 1) * (beta + 1) + min(alpha, beta) + 1


def per_triple(t):
    al, be, ga = t
    return dict(F=F3(al, be, ga), Aa=Aa(al, be, ga), Ab=Ab(al, be, ga),
                Ac=Ac(al, be, ga), Eab=ga + 1, Eac=be + 1, Ebc=al + 1,
                d3=D3(al, be, ga), dk=dk(al, be, ga))


def face_H(M=8):
    print("H  thin case (C a chain): pointwise C1 integer solutions, box 0..%d" % M)
    # Rigorous bound.  F(al,be,ga) >= (al+1)(be+1)(ga+1) (every gap triple pays >=1)
    # and the RHS is 2(al+be+ga+3)+12 <= 6*max+18.
    #   min >= 1 : LHS >= 8(M+1)  => 8M+8 <= 6M+18 => M <= 5
    #   min == 0 (say ga=0): LHS >= (al+1)(be+1) >= (M+1), RHS <= 6M+18 is then
    #     satisfied for M <= 6 and fails for M >= 7 ((M+1)^2 > 6M+18 at M=7)
    print("   bound: min>=1 -> max<=5 ;  min=0 -> max<=6 ;  box 0..%d is complete" % M)
    sols = []
    for al, be, ga in product(range(M + 1), repeat=3):
        if F3(al, be, ga) != 2 * (al + be + ga + 3) + 12:
            continue
        if dk(al, be, ga) != 0:
            continue
        sols.append((al, be, ga))
    print("   solutions: %d" % len(sols))
    for s in sols:
        print("      (al,be,ga)=%s  alpha==beta: %s  d3=%d d2=%d"
              % (s, s[0] == s[1], D3(*s), (min(s[0], s[1]) + 1) * (s[1] - s[0])))
    # completeness witness: no solution has max >= 7
    print("   max coordinate over solutions: %d" % max((max(s) for s in sols), default=-1))
    return sols


def face_I(K=6, SIZE=3):
    print("I  uniform multisets: e=24c, A=6c, E=2c  (c = |ms|), balance?")
    types = [(al, be, ga) for al in range(K + 1) for be in range(K + 1)
             for ga in range(K + 1)]
    pre = {t: per_triple(t) for t in types}
    for SZ in (2, 3):
        okc = bal = 0
        fails = []
        for ms in combinations_with_replacement(types, SZ):
            c = SZ
            F = sum(pre[t]["F"] for t in ms)
            A = [sum(pre[t]["Aa"] for t in ms), sum(pre[t]["Ab"] for t in ms),
                 sum(pre[t]["Ac"] for t in ms)]
            E = [sum(pre[t]["Eab"] for t in ms), sum(pre[t]["Eac"] for t in ms),
                 sum(pre[t]["Ebc"] for t in ms)]
            if F != 24 * c or A != [6 * c] * 3 or E != [2 * c] * 3:
                continue
            okc += 1
            D = sum(pre[t]["d3"] for t in ms)
            if D == 0:
                bal += 1
            else:
                fails.append((D, ms, F, A, E))
        print("   size %d: uniform multisets %d   balance holds %d   FAILS %d"
              % (SZ, okc, bal, len(fails)))
        for r in fails[:8]:
            print("      D_ab=%d ms=%s F=%d" % (r[0], r[1], r[2]))
    return


def face_J(K=10):
    print("J  C1 multisets (desk I F6 reproduction, small sizes)")
    types = [(al, be, ga) for al in range(K + 1) for be in range(K + 1)
             for ga in range(K + 1)]
    pre = {t: per_triple(t) for t in types}
    for SZ in (1, 2, 3):
        okc = bal = 0
        fails = []
        for ms in combinations_with_replacement(types, SZ):
            c = SZ
            F = sum(pre[t]["F"] for t in ms)
            A = [sum(pre[t]["Aa"] for t in ms), sum(pre[t]["Ab"] for t in ms),
                 sum(pre[t]["Ac"] for t in ms)]
            E = [sum(pre[t]["Eab"] for t in ms), sum(pre[t]["Eac"] for t in ms),
                 sum(pre[t]["Ebc"] for t in ms)]
            if F != 2 * sum(E) + 12 * c:
                continue
            ka = A[0] - 2 * E[2]
            kb = A[1] - 2 * E[1]
            kc = A[2] - 2 * E[0]
            if not (ka == kb == kc):
                continue
            okc += 1
            D = sum(pre[t]["d3"] for t in ms)
            if D == 0:
                bal += 1
            else:
                fails.append((D, ms, F, A, E, ka))
        print("   size %d: C1 multisets %d  balance holds %d  FAILS %d"
              % (SZ, okc, bal, len(fails)))
        for r in fails[:6]:
            print("      D_ab=%d ms=%s F=%d A=%s E=%s kappa=%d" % r)
    return


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    if what in ("all", "H"):
        face_H(8)
    if what in ("all", "I"):
        face_I()
    if what in ("all", "J"):
        face_J(6)

def face_M1(NMAX=8):
    """the UNIFIED hypothesis: corner (k=2) <=> S_a=S_b=mu/3, S_x = A_x + 2c."""
    print("M1  corner (k=2) <=> each element of D carries exactly mu/3 of the ideal mass")
    import w18_rgamma as R
    from fractions import Fraction
    from itertools import combinations
    tot = cor = m3 = bad = 0
    for n in range(3, NMAX + 1):
        for rows in R.read_bin(n):
            e, idl, up = R.dp_all(rows)
            full = (1 << n) - 1
            Mn = [i for i in range(n) if rows[i] == 0]
            if len(Mn) < 2:
                continue
            for a, b in combinations(Mn, 2):
                D = (1 << a) | (1 << b)
                C = full ^ D
                if C == 0:
                    continue
                eP = e[full]
                A = e[full ^ (1 << a)]
                B = e[full ^ (1 << b)]
                cc = e[C]
                mu = eP + A + B + 2 * cc
                tot += 1
                corner = (A == B and eP == A + 4 * cc)
                third = (Fraction(A + 2 * cc) == Fraction(mu, 3)
                         and Fraction(B + 2 * cc) == Fraction(mu, 3))
                if corner:
                    cor += 1
                if third:
                    m3 += 1
                if corner != third:
                    bad += 1
                    if bad < 4:
                        print("   MISMATCH rows=%s a,b=%d,%d" % (rows, a, b))
    print("   2-antichain windows %d   corner %d   star-mass mu/3 %d   mismatches %d"
          % (tot, cor, m3, bad))
    return tot, cor, bad

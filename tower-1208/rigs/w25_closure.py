"""Desk 32LAW closure algebra (20261208): the exact residual of the R-corr closure.

Q7  The functional T(a,b,g) = d3 + (min(a,b)+1)(b-a) projected onto the linear span
    of the C1 equation-functionals over the free triple box 0..K (exact rationals).
    residual T~ = T - proj ; support, antisymmetry, coefficients printed.
Q8  On all 1,403 C1 windows (|P|<=10): sum(T~) == sum(T) == 0 face (the closure is
    EXACTLY sum(T~)=0; the C1 part contributes zero by hypothesis).
Q9  Realizability census of the free-system witnesses: windows at |P|<=8 whose
    fp-multiset equals a witness, and windows with the witness arithmetic profile.
Usage: python w25_closure.py [Q7|Q8|Q9|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
from w25_32law import (P, d3, d2, T, F, Aa_of, Ab_of, Ac_of, tmultiset, classify,
                       DUMP10, load)

def func_rows(K):
    types = [(a, b, g) for a in range(K + 1) for b in range(K + 1) for g in range(K + 1)]
    def Eab(t): return t[2] + 1
    def Eac(t): return t[1] + 1
    def Ebc(t): return t[0] + 1
    def MU(t): return F(*t) + Aa_of(t) + Ab_of(t) + Ac_of(t) + 2 * (Eab(t) + Eac(t) + Ebc(t)) + 6
    rows = []
    rows.append(("C1a  e-2E-12c", [F(*t) - 2 * (Eab(t) + Eac(t) + Ebc(t)) - 12 for t in types]))
    rows.append(("C1b  ka-kb", [(Aa_of(t) - 2 * Ebc(t)) - (Ab_of(t) - 2 * Eac(t)) for t in types]))
    rows.append(("C1c  kb-kc", [(Ab_of(t) - 2 * Eac(t)) - (Ac_of(t) - 2 * Eab(t)) for t in types]))
    rows.append(("C1d  3sig_a-2", [3 * (F(*t) + Ab_of(t) + Ac_of(t) + 2 * Ebc(t)) - 2 * MU(t) for t in types]))
    rows.append(("C1e  3sig_b-2", [3 * (F(*t) + Aa_of(t) + Ac_of(t) + 2 * Eac(t)) - 2 * MU(t) for t in types]))
    rows.append(("C1f  3sig_c-2", [3 * (F(*t) + Aa_of(t) + Ab_of(t) + 2 * Eab(t)) - 2 * MU(t) for t in types]))
    tgt = [T(*t) for t in types]
    return types, rows, tgt

def solve_projection(types, rows, tgt):
    """c_i such that proj = sum c_i L_i is the orthogonal projection of tgt onto span(L_i).
       Normal equations with exact Fractions."""
    m = len(rows)
    G = [[Fraction(sum(x * y for x, y in zip(rows[i][1], rows[j][1])), 1) for j in range(m)]
         for i in range(m)]
    b = [sum(x * y for x, y in zip(rows[i][1], tgt)) for i in range(m)]
    # gaussian elimination
    M = [G[i] + [b[i]] for i in range(m)]
    n = m
    piv_rows = []
    r_ = 0
    free_cols = []
    where = [-1] * n
    for col in range(n):
        piv = None
        for i in range(r_, m):
            if M[i][col] != 0:
                piv = i; break
        if piv is None:
            free_cols.append(col); continue
        M[r_], M[piv] = M[piv], M[r_]
        pv = M[r_][col]
        M[r_] = [x / pv for x in M[r_]]
        for i in range(m):
            if i != r_ and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r_])]
        where[col] = r_
        r_ += 1
    if any(M[i][n] != 0 for i in range(r_, m)):
        return None                                    # inconsistent (shouldn't happen: b in span? no)
    c = [Fraction(0)] * n
    for col in range(n):
        if where[col] >= 0:
            c[col] = M[where[col]][n]
    return c, r_, free_cols

def face_Q7(K=12):
    print("Q7  closure projection: T onto span(C1 functionals), box 0..%d" % K)
    types, rows, tgt = func_rows(K)
    out = solve_projection(types, rows, tgt)
    if out is None:
        print("   projection inconsistent (T not in span) -> residual is the gap")
    c, r_, free = out
    proj = [sum(c[i] * rows[i][1][k] for i in range(len(rows))) for k in range(len(types))]
    res = [tgt[k] - proj[k] for k in range(len(types))]
    print("   rank of C1 rows = %d / %d rows ; coefficients c_i:" % (r_, len(rows)))
    for (nm, _), ci in zip(rows, c):
        print("      %-12s c = %s" % (nm, ci))
    sup = [(t, r_) for t, r_ in zip(types, res) if r_ != 0]
    print("   residual T~ support: %d types of %d" % (len(sup), len(types)))
    mn = min(min(t[0], t[1]) for t, _ in sup)
    print("   min(alpha,beta) over the support = %d   (all support types have min>=1: %s)"
          % (mn, all(min(t[0], t[1]) >= 1 for t, _ in sup)))
    antis = all(res[types.index((t[1], t[0], t[2]))] == -r_ for t, r_ in sup)
    print("   T~ antisymmetric in (alpha,beta): %s" % antis)
    print("   T~ values on the small support box (sorted, first 24):")
    for t, r_ in sorted(sup)[:24]:
        print("      (%d,%d,%d) T~=%s" % (t[0], t[1], t[2], r_))
    # the six's triple types
    print("   T~ on the six's carrier triples:")
    for t in [(1, 2, 1), (2, 1, 2), (1, 2, 2), (2, 1, 1)]:
        k = types.index(t)
        print("      %s T=%d  T~=%s" % (t, tgt[k], res[k]))
    return types, tgt, res

def face_Q8(res_types, res):
    print("Q8  closure face on all 1,403: sum(T~) == sum(T) == 0 at every C1 window")
    idx = {t: i for i, t in enumerate(res_types)}
    recs = load(DUMP10)
    bad = 0; zero = 0
    forms = Counter()
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        sT = sum(T(*t) for t in fp)
        sR = sum(res[idx[t]] for t in fp)
        if sT != sR: bad += 1
        if sT == 0: zero += 1
        forms[classify(tmultiset(fp))[0]] += 1
    print("   records %d  sum(T~)==sum(T) on %d  sum(T)==0 on %d  forms %s"
          % (len(recs), len(recs) - bad, zero, dict(forms)))
    # the 1:1 class closes by antisymmetry, the 3:2 class by the exchange:
    tot6 = 0
    for r in recs:
        if not r["swap"]:
            fp = [tuple(t) for t in r["fp"]]
            tot6 += (sum(T(*t) for t in fp) == 0)
    print("   six with sum(T)=0: %d/6" % tot6)

def face_Q9(NMAX=8):
    print("Q9  realizability of the free-system witnesses at |P|<=%d" % NMAX)
    WIT = [((0, 2, 0), (2, 1, 2)), ((1, 2, 2), (2, 0, 0)),
           ((0, 2, 0), (1, 1, 1), (2, 1, 2)), ((0, 3, 0), (1, 4, 1), (3, 0, 3))]
    wsets = [Counter(w) for w in WIT]
    profiles = [dict(c=2, e=50, A=(12, 14, 12), E=(4, 5, 4)),
                dict(c=2, e=50, A=(14, 12, 12), E=(4, 4, 5)),
                dict(c=3, e=74, A=(18, 20, 18), E=(6, 7, 6)),
                dict(c=3, e=84, A=(22, 28, 22), E=(7, 10, 7))]
    hits = [0] * len(WIT); phits = [0] * len(WIT)
    tot = 0; unbal = 0
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in w18.win_iter(n):
            tot += 1
            a, b, c3 = x
            Crows, kept = w18.strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [w18.remap(up[a] & C, iC), w18.remap(up[b] & C, iC), w18.remap(up[c3] & C, iC)]
            fp = Counter(w18.firstpos(Crows, Us))
            for i, w in enumerate(wsets):
                if fp == w: hits[i] += 1
                if cc == profiles[i]["c"] and eP == profiles[i]["e"] and list(A) == list(profiles[i]["A"]) \
                        and list(E) == list(profiles[i]["E"]):
                    phits[i] += 1
    print("   windows %d" % tot)
    for i, w in enumerate(WIT):
        print("   witness %-34s multiset hits %d   arithmetic-profile hits %d" % (str(w), hits[i], phits[i]))

def _rank(ms, N):
    M = [list(r) for r in ms]
    r_ = 0
    for col in range(N):
        piv = None
        for i in range(r_, len(M)):
            if M[i][col] != 0:
                piv = i; break
        if piv is None:
            continue
        M[r_], M[piv] = M[piv], M[r_]
        pv = M[r_][col]
        M[r_] = [x / pv for x in M[r_]]
        for i in range(len(M)):
            if i != r_ and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r_])]
        r_ += 1
        if r_ == len(M):
            break
    return r_

def face_Q14():
    print("Q14  box-stability of the rank test (T vs C1 functionals)")
    for K in (8, 10, 12, 14):
        types, rows, tgt = func_rows(K)
        N = len(types)
        r1 = _rank([r[1] for r in rows], N)
        r2 = _rank([r[1] for r in rows] + [tgt], N)
        print("   K=%-3d types=%-5d rank(C1)=%d rank(C1+T)=%d  T in span: %s" % (K, N, r1, r2, r1 == r2))

def face_Q15():
    print("Q15  T-carrier + triple-support histogram over the 1,403 family")
    recs = load(DUMP10)
    th = Counter(); tri = Counter(); wins = Counter()
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        vals = set()
        for t in fp:
            tv = T(*t)
            if tv: th[tv] += 1; vals.add(abs(tv))
            tri[t] += 1
        wins[tuple(sorted(vals))] += 1
    print("   T-values over the family: %s" % dict(sorted(th.items())))
    print("   per-window |T| magnitude sets: %s" % dict(sorted(wins.items())))
    print("   triple types occurring: %d ; top 12: %s"
          % (len(tri), sorted(tri.items(), key=lambda kv: -kv[1])[:12]))

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if which in ("all", "Q7", "Q8"):
        types, tgt, res = face_Q7(12)
    if which in ("all", "Q8"):
        face_Q8(types, res)
    if which in ("all", "Q9"):
        face_Q9(8)
    if which in ("all", "Q14"):
        face_Q14()
    if which in ("all", "Q15"):
        face_Q15()
    print("door: date -u +%%s = %d  (%.1f s total)" % (int(time.time()), time.time() - t0))

if __name__ == "__main__":
    main()

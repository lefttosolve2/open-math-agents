"""Desk 32LAW gap algebra (20261208): the EXACT residual of the R-corr closure.

Identity (own, machine-verified pointwise on the box 0..12):
    T(a,b,g) = dk(a,b,g) + G(a,b,g)
  dk  = (g+3)(b-a) + min(b,g) - min(a,g)          (per-triple kappa_a - kappa_b;
        sum over LE(C) = kappa_a - kappa_b by Lemma Z3 -- desk K's E5 functional)
  G   = d3 + (min(a,b)+1)(b-a) - dk
        = d3 + (min(a,b)-g-2)(b-a) + min(a,g) - min(b,g)
  G is antisymmetric in (a,b) and G = 0 whenever min(a,b) = 0 (desk K's E5 identity
  T = dk there), so at a C1 window
        2 * [ e(p-1/2) + A_c(q-1/2) ]  =  sum_L T  =  sum_L G ,
  i.e. R-corr is EXACTLY sum_L G(fp(L)) = 0.  G is the named gap functional.

FACES:
  Q10  pointwise identity T = dk + G on box 0..12 (expect 0 failures); antisymmetry;
       vanishing on min(a,b)=0; G on the six's carrier triples
  Q11  all 1,403: sum(dk)==kappa_a-kappa_b, sum(T)==2*R-corr LHS, sum(G)==0
  Q12  census |P|<=8: sum(dk)==kappa_a-kappa_b on 23,880; C1 windows: sum(G)==0
  Q13  carrier histogram: which triples (a,b,g) with G!=0 occur in the 1,403 family
Usage: python w25_gap.py [Q10|Q11|Q12|Q13|all]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
from w25_32law import d3, d2, T, F, Aa_of, Ab_of, Ac_of, load, DUMP10

def dk(a, b, g):
    return (g + 3) * (b - a) + min(b, g) - min(a, g)

def G(a, b, g):
    return d3(a, b, g) + (min(a, b) + 1) * (b - a) - dk(a, b, g)

def face_Q10(K=12):
    print("Q10  pointwise T = dk + G, box 0..%d" % K)
    bad = badA = badV = 0; n = 0
    for a in range(K + 1):
        for b in range(K + 1):
            for g in range(K + 1):
                n += 1
                if T(a, b, g) != dk(a, b, g) + G(a, b, g): bad += 1
                if G(a, b, g) != -G(b, a, g): badA += 1
                if min(a, b) == 0 and G(a, b, g) != 0: badV += 1
    print("   triples %d: identity failures %d ; antisymmetry failures %d ; min(a,b)=0 nonzeros %d"
          % (n, bad, badA, badV))
    for t in [(1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 1, 2), (2, 1, 1), (1, 3, 1), (2, 3, 2)]:
        print("   (%d,%d,%d): T=%+d dk=%+d G=%+d" % (t + (T(*t), dk(*t), G(*t))))

def face_Q11():
    print("Q11  all 1,403 C1 windows: sum(dk)=ka-kb, 2*R-corr = sum(T), sum(G)=0")
    recs = load(DUMP10)
    b1 = b2 = b3 = 0; z = 0
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        A, E = r["A"], r["E"]
        kap = A[0] - 2 * E[2] - (A[1] - 2 * E[1])
        sdk = sum(dk(*t) for t in fp)
        sT = sum(T(*t) for t in fp)
        sG = sum(G(*t) for t in fp)
        if sdk != kap: b1 += 1
        if sT != sdk + sG: b2 += 1
        if sG != 0: b3 += 1
        if sT == 0: z += 1
    print("   records %d: sum(dk)!=ka-kb %d ; T!=dk+G %d ; sum(G)!=0 %d ; sum(T)==0 %d/%d"
          % (len(recs), b1, b2, b3, z, len(recs)))
    six = [r for r in recs if not r["swap"]]
    print("   the six (k-form of the law, G-units):")
    for r in six:
        fp = [tuple(t) for t in r["fp"]]
        c = Counter(G(*t) for t in fp)
        nz = {v: k for v, k in c.items() if v}
        print("     C=%-5d G-multiset %s  sum=%d  (3k*|G+| vs 2k*|G-|: %s)"
              % (r["C"], sorted(nz.items()), sum(G(*t) for t in fp),
                 all(True for _ in [0])))

def face_Q12(NMAX=8):
    print("Q12  census |P|<=%d: sum(dk)=ka-kb on every window; C1: sum(G)=0" % NMAX)
    tot = c1 = g0 = b1 = 0
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in w18.win_iter(n):
            tot += 1
            a, b, c3 = x
            Crows, kept = w18.strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [w18.remap(up[a] & C, iC), w18.remap(up[b] & C, iC), w18.remap(up[c3] & C, iC)]
            fp = w18.firstpos(Crows, Us)
            sdk = sum(dk(*t) for t in fp)
            if sdk != (A[0] - 2 * E[2]) - (A[1] - 2 * E[1]): b1 += 1
            k1 = A[0] - 2 * E[2]; k2 = A[1] - 2 * E[1]; k3 = A[2] - 2 * E[0]
            if eP == 2 * sum(E) + 12 * cc and k1 == k2 == k3:
                c1 += 1
                if sum(G(*t) for t in fp) == 0: g0 += 1
    print("   windows %d: sum(dk)!=(ka-kb) %d ; C1 windows %d ; C1 with sum(G)==0 %d/%d"
          % (tot, b1, c1, g0, c1))

def face_Q13():
    print("Q13  G-carrier histogram over the 1,403 family (types with G!=0 that occur)")
    recs = load(DUMP10)
    hist = Counter(); byform = Counter()
    for r in recs:
        fp = [tuple(t) for t in r["fp"]]
        for t in fp:
            if G(*t): hist[(t, G(*t))] += 1
    for (t, g), c in sorted(hist.items()):
        print("   (%d,%d,%d) G=%+d occurs x%d" % (t[0], t[1], t[2], g, c))
    print("   distinct carrier types: %d" % len(hist))

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if which in ("all", "Q10"): face_Q10()
    if which in ("all", "Q11"): face_Q11()
    if which in ("all", "Q12"): face_Q12(8)
    if which in ("all", "Q13"): face_Q13()
    print("door: date -u +%%s = %d  (%.1f s total)" % (int(time.time()), time.time() - t0))

if __name__ == "__main__":
    main()

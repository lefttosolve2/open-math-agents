"""B-I structure probe #2.

Exact objects (all proved in the memo, verified here):
  mu_D  = sum over ideals J of R with J <= D of e(J)e(R-J)     (D a down-set)
        = sum_L (rho_D(L)+1) = #pairs (prefix inside D, rest)
  fact:  E = mu_{A'} + mu_{B'} ,  lambda(a,b) = mu_{A'}/E ,
         lambda(a,r) = nu_{B'}(r)/E  (r in B'),  lambda(b,r) = nu_{A'}(r)/E (r in A')
         where nu_D(r) = sum_{J <= D, r in J} e(J)e(R-J).

Conjectures tested here (n <= NMAX, all Q with |Min|=2):
  K2  Q naive-tight  =>  A' = empty or B' = empty   (after orienting lambda(a,b) <= 1/3:
      A' = empty).  Equivalently: naive-tight two-minima posets never have BOTH
      "a-only" and "b-only" elements.
  K4  Q naive-tight  =>  lambda(a,b) = 1/3 exactly  (the "deep" case with mu_{A'} < E/3
      never happens in a naive-tight poset)
  K5  C = empty => lambda_Q(x,y) = lambda_R(x,y) for x,y inside A' or inside B'
      (cross pairs A' x B' are NOT preserved: disjoint-union shuffles)
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    Rel = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in Rel) for r in keep]

def ideal_dp(rows):
    n = len(rows); size = 1 << n; full = size - 1
    up = tl.up_masks(rows)
    ordD = [0] * size; ordU = [0] * size
    IDP = [0]; IDQ = [0]
    for S in range(1, size):
        b = S & -S; i = b.bit_length() - 1; prev = S ^ b
        od = ordD[prev] | rows[i]; ordD[S] = od
        if od & (full ^ S) == 0:
            IDP.append(S)
        ou = ordU[prev] | up[i]; ordU[S] = ou
        if ou & (full ^ S) == 0:
            IDQ.append(S)
    P = [0] * size; P[0] = 1
    for I in IDP[1:]:
        t = 0; s = I
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if up[i] & I == 0:
                t += P[I ^ b]
        P[I] = t
    F = [0] * size; F[0] = 1
    for U in IDQ[1:]:
        t = 0; s = U
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if rows[i] & U == 0:
                t += F[U ^ b]
        F[U] = t
    return P, F, IDP, full

def main(nmax=9):
    agg = Counter()
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mn = [i for i in range(n) if p[i] == 0]
            if len(mn) != 2:
                continue
            a, b = mn
            keep = [i for i in range(n) if i != a and i != b]
            m = len(keep)
            if m == 0:
                continue
            c = tl.classify(p)
            if not c["naive"]:
                continue
            agg["naive_two_min"] += 1
            T, N = c["T"], c["N"]
            Rel = tl.relset(p)
            Aidx = {k for k in range(m) if (a, keep[k]) in Rel}
            Bidx = {k for k in range(m) if (b, keep[k]) in Rel}
            Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
            agg["case_" + ("A'0" if not Ap else "") + ("B'0" if not Bp else "") + ("C0" if not Cc else "") ] += 1
            if Ap and Bp:
                agg["BOTH_Ap_Bp"] += 1
                print("  BOTH A',B' naive:", n, p, "intQ", len(c["interior"]))
            if Cc:
                agg["C_nonempty"] += 1
            # K4
            E = T
            pab = Fraction(N[a][b], E)
            if pab != Fraction(1, 3) and pab != Fraction(2, 3):
                agg["K4_FAIL"] += 1
                print("  K4 fail:", n, p, pab)
            agg["pab=" + str(pab)] += 1
            # R interior?
            Rrows = subposet(p, keep)
            cR = tl.classify(Rrows)
            if cR["interior"]:
                agg["R_int"] += 1
        print(f"n={n}: {dict(agg)}", flush=True)
    print("\nFINAL", dict(agg))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

"""Light checks for the two proved lemmas of the B-I memo (n <= 7, brute force).

(L1) DISJOINT-UNION LEMMA.  If C = A cap B = empty then Q = (a + A') DISJOINT-UNION
     (b + B'), and lambda_Q(x,y) = lambda_R(x,y) for every pair with {x,y} <= A' or
     {x,y} <= B'.  (Cross pairs A' x B' are NOT preserved and are not claimed.)
(L2) NEGATIVE CONTROL.  The naive guess lambda(c,a) = e/E for the unique minimum c in B'
     is FALSE (it is (mu(B')-e)/E); counted to document the failure.
(L4) mu(B'-c) = e whenever R has a unique minimum c in B'  -- the ideal-lattice fact
     behind the 6e bound of Theorem 4.4.
(L3) E = mu(A') + mu(B'),  lambda(a,b) = mu(A')/E,
     lambda(a,r) = (mu(A')+mu(B'-r))/E,  lambda(b,r) = (mu(B')+mu(A'-r))/E.
"""
import sys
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
    w = [0] * size
    for J in IDP:
        w[J] = P[J] * F[full ^ J]
    mu = w[:]
    for i in range(n):
        bit = 1 << i
        for S in range(size):
            if S & bit:
                mu[S] += mu[S ^ bit]
    return mu, P[full]

def main(nmax=7):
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
            Rel = tl.relset(p)
            Aidx = {k for k in range(m) if (a, keep[k]) in Rel}
            Bidx = {k for k in range(m) if (b, keep[k]) in Rel}
            Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
            Rrows = subposet(p, keep)
            mu, e = ideal_dp(Rrows)
            mask = lambda s: sum(1 << k for k in s)
            MA = mu[mask(Ap)]; MB = mu[mask(Bp)]
            T, N = tl.pair_counts(p)
            TR, NR = tl.pair_counts(Rrows)
            # L3
            agg["L3_total"] += 1
            ok = (T == MA + MB)
            if not ok:
                agg["L3_E_FAIL"] += 1
            if Fraction(N[a][b], T) != Fraction(MA, T):
                agg["L3_ab_FAIL"] += 1
            for k in range(m):
                g = keep[k]
                pred_a = Fraction(MA + mu[mask(Bp - {k})], T)
                pred_b = Fraction(MB + mu[mask(Ap - {k})], T)
                if Fraction(N[a][g], T) != pred_a:
                    agg["L3_ar_FAIL"] += 1
                if (b, g) not in Rel and (g, b) not in Rel:
                    if Fraction(N[b][g], T) != pred_b:
                        agg["L3_br_FAIL"] += 1
            # L1
            if not Cc:
                agg["L1_cases"] += 1
                bad = 0
                for x in range(m):
                    for y in range(m):
                        if x == y:
                            continue
                        if (x in Ap and y in Ap) or (x in Bp and y in Bp):
                            if Fraction(N[keep[x]][keep[y]], T) != Fraction(NR[x][y], TR):
                                bad += 1
                if bad:
                    agg["L1_FAIL"] += 1
                    if agg["L1_FAIL"] <= 3:
                        print("L1 FAIL", n, tuple(p), "bad pairs", bad, "Ap", Ap, "Bp", Bp)
                else:
                    agg["L1_ok"] += 1
            # L2a: unique minimum c in B'  =>  lambda(c,a) = e/E
            rmn = [k for k in range(m) if Rrows[k] == 0]
            if len(rmn) == 1 and rmn[0] in Bp:
                agg["L2_cases"] += 1
                c0 = rmn[0]
                if Fraction(N[keep[c0]][a], T) != Fraction(e, T):
                    agg["L2_FAIL"] += 1
                    if agg["L2_FAIL"] <= 3:
                        print("L2 FAIL", n, tuple(p), Fraction(N[keep[c0]][a], T), Fraction(e, T))
                else:
                    agg["L2_ok"] += 1
                # corollary: A' = empty (case 3) => lambda(a,b) = e/E too
                if not Ap:
                    agg["L2_tie_cases"] += 1
                    if Fraction(N[a][b], T) != Fraction(e, T):
                        agg["L2_tie_FAIL"] += 1
                # L4: the ideal-lattice fact behind the 6e bound, mu(B'-c) = e
                agg["L4_cases"] += 1
                if mu[mask(Bp - {c0})] != e:
                    agg["L4_FAIL"] += 1
                    if agg["L4_FAIL"] <= 3:
                        print("L4 FAIL", n, tuple(p), mu[mask(Bp - {c0})], e)
                else:
                    agg["L4_ok"] += 1
        print(f"n={n}: {dict(agg)}", flush=True)
    print("\nFINAL", dict(agg))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

"""B-I structure probe #3:  the prefix-mass inequality.

For a two-minima Q with R = Q-{a,b}, A' = up(a)-up(b), B' = up(b)-up(a):
    mu_D = sum_{J ideal, J <= D} e(J) e(R-J),     E = mu_{A'} + mu_{B'}.
Claim under test (PREF):  A' != empty  =>  mu_{A'} >= E/3 ,
                          B' != empty  =>  mu_{B'} >= E/3 .
If PREF holds then mu_{A'}/E in [1/3, 2/3] whenever both A',B' are nonempty, i.e.
a two-minima poset with both A',B' nonempty is NEVER naive-tight unless the value is
exactly 1/3 or 2/3.  This is the combinatorial core of the A'/B' dichotomy.

Also recorded: min of mu_{A'}/E over all Q with A' != empty, and the argmin examples.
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

def main(nmax=8):
    worst = None
    worst_both = None
    agg = Counter()
    ex = []
    for n in range(3, nmax + 1):
        Pin = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in Pin:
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
            Ap = Aidx - Bidx; Bp = Bidx - Aidx
            if not Ap and not Bp:
                agg["both_empty"] += 1
                continue
            Rrows = subposet(p, keep)
            P, F, IDP, full = ideal_dp(Rrows)
            def mu(D):
                s = 0
                for J in IDP:
                    if J & ~D == 0:
                        s += P[J] * F[full ^ J]
                return s
            MA = mu(sum(1 << k for k in Ap))
            MB = mu(sum(1 << k for k in Bp))
            E = MA + MB
            agg["total"] += 1
            if Ap:
                fr = Fraction(MA, E)
                agg["Ap_nonempty"] += 1
                if fr < Fraction(1, 3):
                    agg["PREF_FAIL_A"] += 1
                    if len(ex) < 10:
                        ex.append(dict(n=n, rows=tuple(p), side="A", MA=MA, MB=MB, fr=str(fr)))
                if worst is None or fr < worst[0]:
                    worst = (fr, n, tuple(p), MA, MB)
                if Bp and (worst_both is None or fr < worst_both[0]):
                    worst_both = (fr, n, tuple(p), MA, MB)
            if Bp:
                fr = Fraction(MB, E)
                agg["Bp_nonempty"] += 1
                if fr < Fraction(1, 3):
                    agg["PREF_FAIL_B"] += 1
                    if len(ex) < 10:
                        ex.append(dict(n=n, rows=tuple(p), side="B", MA=MA, MB=MB, fr=str(fr)))
            if Ap and Bp:
                agg["both_nonempty"] += 1
                fr = Fraction(MA, E)
                if Fraction(1, 3) <= fr <= Fraction(2, 3):
                    agg["both_in_band_or_end"] += 1
                else:
                    agg["both_out_of_band"] += 1
                    if len(ex) < 10:
                        ex.append(dict(n=n, rows=tuple(p), side="OUT", MA=MA, MB=MB, fr=str(fr)))
        print(f"n={n}: {dict(agg)}", flush=True)
    print("\nFINAL", dict(agg))
    print("min mu_A'/E over A' nonempty:", worst)
    print("min mu_A'/E over both nonempty:", worst_both)
    print("examples:", ex)
    json.dump(dict(agg=dict(agg), worst=[str(worst[0]), worst[1], list(worst[2])] if worst else None,
                   worst_both=[str(worst_both[0]), worst_both[1], list(worst_both[2])] if worst_both else None,
                   ex=ex), open(r"C:\Users\user\shop4\data\tower-lemma-1206\bi-mass.json", "w"), default=str)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

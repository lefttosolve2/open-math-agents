"""Desk R2A -- corner-window census (Lemma C face).

A corner window: D = {a perp b}, C != 0, A = e(P\\a) = B = e(P\\b), e(P) = A + 4c,
c = e(C).  (These are exactly the anti2 windows Theorem A leaves standing.)  For each,
print lam_Q(a,b) and whether a,b are literal twins in P.

Lemma C (memo §3.3): at a corner lam_P(a,b) = 1/2, hence lam_Q(a,b) = 1/2 (interior).
Usage: python w15r2_corner.py [PMAX]
"""
import sys
from fractions import Fraction
import w15r2_quant2 as W


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    cnt = twin = half = other = 0
    hist = {}
    for n in range(3, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                eP = e[full]
                A = W.pair_counts_scatter(W.strip(rows, {a}))[0]
                B = W.pair_counts_scatter(W.strip(rows, {b}))[0]
                c = F[C]
                if A != B or eP != A + 4 * c:
                    continue
                cnt += 1
                tw = (rows[a] == rows[b] and up[a] == up[b])
                twin += 1 if tw else 0
                Q = W.insert_below(rows, C)
                E, N = W.pair_counts_scatter(Q)
                v = Fraction(N[a][b], E)
                hist[str(v)] = hist.get(str(v), 0) + 1
                if v == Fraction(1, 2):
                    half += 1
                else:
                    other += 1
                    if other <= 6:
                        print("   NON-HALF corner", n, rows, C, a, b, str(v))
    print("CORNER CENSUS |P| <= %d : corners %d ; lam_Q(a,b)=1/2 %d ; other %d ;"
          " literal twins %d ; hist %s" % (PMAX, cnt, half, other, twin, hist))


if __name__ == "__main__":
    main()
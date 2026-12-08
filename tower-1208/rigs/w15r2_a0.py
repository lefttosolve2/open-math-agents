"""Desk R2A -- anti2 census faces for Proposition A0 and Theorem A.

A2-0 : over all two-antichain windows D={a perp b} (C != 0) at |P| <= PMAX:
       how many have sigma(a) <= 1/3 or sigma(b) <= 1/3  (Prop A0: must be 0)
A2-C : how many satisfy the corner identities A = B, e = A + 4c  (the only shape
       Theorem A leaves standing)
A2-G : how many are grid-tight (all incomparable pair values on the grid; Theorem A
       + Lemma C predict 0)
Usage: python w15r2_a0.py [PMAX]
"""
import sys
from fractions import Fraction
import w15r2_quant2 as W


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    n_anti = bad0 = corner = grid = 0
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
                n_anti += 1
                sig, mu = W.sigma_vector(rows, C, idl, e)
                if sig[a] <= Fraction(1, 3) or sig[b] <= Fraction(1, 3):
                    bad0 += 1
                A = W.pair_counts_scatter(W.strip(rows, {a}))[0]
                B = W.pair_counts_scatter(W.strip(rows, {b}))[0]
                c = F[C]
                if A == B and e[full] == A + 4 * c:
                    corner += 1
                Q = W.insert_below(rows, C)
                E, N = W.pair_counts_scatter(Q)
                relQ = W.rel_pairs(Q)
                ok = True
                for u in range(n + 1):
                    for v in range(u + 1, n + 1):
                        if (u, v) in relQ or (v, u) in relQ:
                            continue
                        if Fraction(N[u][v], E) not in W.GRID:
                            ok = False
                            break
                    if not ok:
                        break
                grid += 1 if ok else 0
    print("ANTI2 CENSUS |P| <= %d : anti2 windows %d ; sigma<=1/3 %d (A0: 0) ;"
          " corner-shaped %d ; grid-tight %d" % (PMAX, n_anti, bad0, corner, grid))


if __name__ == "__main__":
    main()
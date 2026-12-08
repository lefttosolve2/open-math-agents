"""Desk ALPHA-1 (20261207) -- Lemma C structural probe.

C1  every corner window |P| <= PMAX:  is U_a = U_b ?  is the multiset
    {(alpha(L),beta(L)) : L in LE(C)} invariant under (u,v) -> (v,u) ?  (A symmetric
    multiset forces N(a<b) = N(b<a) = e/2, i.e. Lemma C, by the counting identity.)
C2  every 2-antichain window |P| <= QMAX: the full grid test of Q  (the theorem's face:
    no grid-tight Q with a 2-antichain window).
Usage: python w16_alpha1c.py [PMAX] [QMAX]      (default 9 7)
"""
import sys, time, json
from fractions import Fraction
from collections import Counter

import w15r2_quant2 as W
from w16_alpha1 import le_list, upper_in_C, alpha_beta, lemmaZ, below_C


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    QMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    t0 = time.time()

    # ---------------------------------------------------------------- C1
    st = dict(corner=0, Ueq=0, sym=0, nonsym=0, minC_one=0, minC_many=0)
    nonsym_ex = []
    for n in range(3, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E = e[full]
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                A = F[full ^ (1 << a)]
                B = F[full ^ (1 << b)]
                c = F[C]
                if not (A == B and E == A + 4 * c):
                    continue
                st['corner'] += 1
                if A == 2 * c:
                    st['A2c'] = st.get('A2c', 0) + 1
                if E == 6 * c:
                    st['E6c'] = st.get('E6c', 0) + 1
                Ua = upper_in_C(rows, C, a)
                Ub = upper_in_C(rows, C, b)
                if Ua == Ub:
                    st['Ueq'] += 1
                z = lemmaZ(rows, a, b, C)
                ms = Counter(zip(z['al'], z['be']))
                msw = Counter((v, u) for (u, v) in ms.elements())
                if ms == msw:
                    st['sym'] += 1
                else:
                    st['nonsym'] += 1
                    if len(nonsym_ex) < 5:
                        nonsym_ex.append(dict(n=n, P=list(rows), C=C, a=a, b=b,
                                              ms=dict(ms)))
                elC = [i for i in range(n) if C >> i & 1]
                mn = [x for x in elC if all(not (rows[x] >> y & 1) for y in elC if y != x)]
                st['minC_one' if len(mn) == 1 else 'minC_many'] += 1
    print("C1 corners |P|<=%d : %d ; A==2c %d ; e==6c %d ; U_a==U_b %d ;"
          " (alpha,beta)-multiset swap-symmetric %d ;"
          " NOT symmetric %d ; |Min(C)|=1 %d ; |Min(C)|>=2 %d"
          % (PMAX, st['corner'], st.get('A2c', 0), st.get('E6c', 0), st['Ueq'], st['sym'],
             st['nonsym'], st['minC_one'], st['minC_many']))
    for x in nonsym_ex:
        print("   C1 NON-SYMMETRIC CORNER", x)

    # ---------------------------------------------------------------- C2
    st2 = dict(win=0, grid=0, bandclean=0, band=0)
    for n in range(3, QMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                st2['win'] += 1
                Q = W.insert_below(rows, C)
                cl = W.classify(Q, want_pairs=True)
                if cl['grid']:
                    st2['grid'] += 1
                    print("   !! C2 GRID-TIGHT 2-ANTICHAIN", n, rows, C, a, b)
                if cl['band']:
                    st2['bandclean'] += 1
                else:
                    st2['band'] += 1
    print("C2 2-antichain windows |P|<=%d : %d ; Q grid-tight %d ; Q band-clean %d ;"
          " Q with a band pair %d   t=%.1f"
          % (QMAX, st2['win'], st2['grid'], st2['bandclean'], st2['band'],
             time.time() - t0))

    # ---------------------------------------------------------------- C3 mixture face
    st3 = dict(win=0, mu_ok=0, sig_a=0, sig_b=0, ab=0, ba=0, sum1=0)
    for n in range(3, QMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E = e[full]
            Edp, Nmat = W.pair_counts_scatter(rows, idl, e, up)
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                st3['win'] += 1
                A = F[full ^ (1 << a)]
                B = F[full ^ (1 << b)]
                c = F[C]
                mu = E + A + B + 2 * c
                Q = W.insert_below(rows, C)
                EQ, NQ = W.pair_counts_scatter(Q)
                st3['mu_ok'] += 1 if EQ == mu else 0
                st3['sig_a'] += 1 if NQ[n][a] == E + B else 0     # mu*sigma(a)
                st3['sig_b'] += 1 if NQ[n][b] == E + A else 0
                st3['ab'] += 1 if NQ[a][b] == Nmat[a][b] + A + c else 0
                st3['ba'] += 1 if NQ[b][a] == Nmat[b][a] + B + c else 0
                st3['sum1'] += 1 if NQ[a][b] + NQ[b][a] == EQ else 0
    print("C3 mixture face |P|<=%d : 2-antichain windows %d ; mu==e(Q) %d ; mu*sigma(a)==e+B %d ;"
          " mu*sigma(b)==e+A %d ; N_Q(a<b)==N_P(a<b)+A+c %d ; N_Q(b<a)==N_P(b<a)+B+c %d ;"
          " sum==e(Q) %d"
          % (QMAX, st3['win'], st3['mu_ok'], st3['sig_a'], st3['sig_b'], st3['ab'],
             st3['ba'], st3['sum1']))


if __name__ == "__main__":
    main()
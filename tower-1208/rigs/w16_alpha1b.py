"""Desk ALPHA-1 (20261207) -- step instrumentation for the corner-exit theorem.

Faces:
  W1  on every minimal-pair window n<=PMIN: the four proof steps
        (1) lambda_Q(a,b) = 1/3  <=>  N = c            [identity, checked]
        (2) N = c  ==>  b < C                          [equality class]
        (3) b < C  ==>  A = c  and  e = B + c          [evaluations]
        (4) A = c, e = B+c, corner e = A+4c  =>  2c = 5c
      with counts of instances that reach each step.
  W2  2x2 load-bearing table: {A==B} x {e==A+4c} vs the number of windows with
      lambda_Q(a,b) = 1/3 and = 2/3.
  W3  corner structural profile |P|<=PMAX: the multiset of (alpha,beta) over
      L in LE(C) for every corner, Min(C) size, and the 'all (1,1)' count.
Usage: python w16_alpha1b.py [PMIN] [PMAX]     (default 7 8)
"""
import sys, time, json
from fractions import Fraction
from itertools import permutations

import w15r2_quant2 as W
from w16_alpha1 import le_list, upper_in_C, alpha_beta, lemmaZ, below_C


def main():
    PMIN = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    t0 = time.time()

    # ------------------------------------------------ W1 + W2 over minimal pairs
    step = dict(pairwin=0, lam13=0, lam23=0, eqN=0, eqA_c=0, eqE_Bc=0, eqA_c_ab=0,
                cellAB_e=0, cellAB_noe=0, cellNoAB_e=0, cellNoAB_noe=0,
                cellAB_e_dn=0, cellAB_noe_dn=0, cellNoAB_e_dn=0, cellNoAB_noe_dn=0,
                cellAB_e_up=0, cellAB_noe_up=0, cellNoAB_e_up=0, cellNoAB_noe_up=0)
    for n in range(3, PMIN + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E = e[full]
            Ed, Nmat = W.pair_counts_scatter(rows, idl, e, up)
            mins = [i for i in range(n) if rows[i] == 0]
            for a, b in permutations(mins, 2):
                if a > b:
                    continue
                C = full ^ (1 << a) ^ (1 << b)
                if C == 0:
                    continue
                z = lemmaZ(rows, a, b, C)
                A = F[full ^ (1 << a)]
                B = F[full ^ (1 << b)]
                c = F[C]
                mu = E + A + B + 2 * c
                lam = Fraction(Nmat[a][b] + A + c, mu)
                lam_ba = Fraction(Nmat[b][a] + B + c, mu)
                step['pairwin'] += 1
                # (1) the counting identity vs the DP, and the mixture identity
                if z['Nab'] != Nmat[a][b] or z['Nba'] != Nmat[b][a]:
                    print("   W1 COUNT FAIL", n, rows, a, b)
                if lam + lam_ba != 1:
                    print("   W1 MIX FAIL", n, rows, a, b, lam, lam_ba)
                AB = (A == B)
                EQE = (E == A + 4 * c)
                if AB and EQE and ((lam == Fraction(1, 3)) != (Nmat[a][b] == c)):
                    print("   W1 CORNER-EQ FAIL", n, rows, a, b, lam, Nmat[a][b], c)
                if lam == Fraction(1, 3):
                    step['lam13'] += 1
                if lam == Fraction(2, 3):
                    step['lam23'] += 1
                # (2)+(3)
                if Nmat[a][b] == c:
                    step['eqN'] += 1
                    bC = below_C(rows, C, b)
                    if bC:
                        step['eqA_c'] += 1 if A == c else 0
                        step['eqE_Bc'] += 1 if E == B + c else 0
                        step['eqA_c_ab'] += 1
                    else:
                        print("   W1 EQ-vs-BELOW FAIL", n, rows, a, b)
                # W2 cells
                AB = (A == B)
                EQE = (E == A + 4 * c)
                key = ("AB" if AB else "noAB") + ("_e" if EQE else "_noe")
                step["cell" + key] = step.get("cell" + key, 0) + 1
                if lam == Fraction(1, 3):
                    step["cell" + key + "_dn"] = step.get("cell" + key + "_dn", 0) + 1
                if lam == Fraction(2, 3):
                    step["cell" + key + "_up"] = step.get("cell" + key + "_up", 0) + 1
    print("W1 minimal-pair windows |P|<=%d : %d ; lam_ab=1/3 %d ; =2/3 %d"
          % (PMIN, step['pairwin'], step['lam13'], step['lam23']))
    print("W1 step(2) N==c instances %d ; of these b<C %d ; step(3) A==c %d ; e==B+c %d"
          % (step['eqN'], step['eqA_c_ab'], step['eqA_c'], step['eqE_Bc']))
    print("W2 load-bearing cells   {A==B,e==A+4c}:%d  lambda=1/3:%d   (2/3:%d)"
          % (step.get('cellAB_e', 0), step.get('cellAB_e_dn', 0), step.get('cellAB_e_up', 0)))
    print("W2                      {A==B,e!=A+4c}:%d  lambda=1/3:%d   (2/3:%d)"
          % (step.get('cellAB_noe', 0), step.get('cellAB_noe_dn', 0), step.get('cellAB_noe_up', 0)))
    print("W2                      {A!=B,e==A+4c}:%d  lambda=1/3:%d   (2/3:%d)"
          % (step.get('cellnoAB_e', 0), step.get('cellnoAB_e_dn', 0), step.get('cellnoAB_e_up', 0)))
    print("W2                      {A!=B,e!=A+4c}:%d  lambda=1/3:%d   (2/3:%d)"
          % (step.get('cellnoAB_noe', 0), step.get('cellnoAB_noe_dn', 0), step.get('cellnoAB_noe_up', 0)))

    # ------------------------------------------------ W3 corner structural profile
    prof = dict(corner=0, all_11=0, minC_one=0, minC_multi=0, other=0)
    hist = {}
    ex = []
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
                prof['corner'] += 1
                z = lemmaZ(rows, a, b, C)
                pairs = sorted(zip(z['al'], z['be']))
                key = str(sorted(set(pairs)))
                hist[key] = hist.get(key, 0) + 1
                if all(u == 1 and v == 1 for u, v in zip(z['al'], z['be'])):
                    prof['all_11'] += 1
                elif len(ex) < 6:
                    ex.append((n, list(rows), C, a, b, pairs))
                elC = [i for i in range(n) if C >> i & 1]
                mn = [x for x in elC if all(not (rows[x] >> y & 1) for y in elC if y != x)]
                if len(mn) == 1:
                    prof['minC_one'] += 1
                else:
                    prof['minC_multi'] += 1
    print("W3 corner structural profile |P|<=%d : corners %d ; all-(alpha,beta)=(1,1) %d ;"
          " |Min(C)|=1 %d ; |Min(C)|>=2 %d" % (PMAX, prof['corner'], prof['all_11'],
                                              prof['minC_one'], prof['minC_multi']))
    print("W3 (alpha,beta)-multiset histogram: %s" % json.dumps(hist, sort_keys=True))
    for x in ex:
        print("   W3 non-(1,1) corner", x)
    print("t=%.1f" % (time.time() - t0))


if __name__ == "__main__":
    main()
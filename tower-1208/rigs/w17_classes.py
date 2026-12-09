r"""Desk BETA -- sharpened machine face: classify point windows by (|S_x|, |Min(C)|),
not by the shape label, so the theorem's actual hypothesis is exercised.

  A  |S_x| <= 1 and Min(C) = {y} with y perp x        (T1-form candidate)
  B  |S_x| <= 1 and |Min(C)| >= 2                     (the mixed / multi-minimum residue)
  C  |S_x| >= 2                                       (Lemma S territory)

Claims exercised here:
  (i)   grid-tight windows are never in B  (the residue: 0)
  (ii)  grid-tight windows are never in C  (Lemma S)
  (iii) every B window has e = eC + e(C\y) and e < 2eC   (the e-budget contradiction)
  (iv)  every A window has s == 2 and e = 2eC
Usage: python w17_classes.py PMAX
"""
import sys, time
from fractions import Fraction
from collections import Counter
import w17_beta4 as B


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    tot = Counter()
    lv9 = {}
    grid_witness = []
    for n in range(2, PMAX + 1):
        lv = Counter()
        for rows in B.read_bin(n):
            ext = B.ext_table(rows)
            full = (1 << n) - 1
            eP = ext[full]
            for x in range(n):
                if rows[x] & full:
                    continue
                Cm = full ^ (1 << x)
                if Cm == 0:
                    continue
                ok = True
                for i in range(n):
                    if not (Cm >> i & 1):
                        continue
                    for j in range(n):
                        if (rows[j] >> i & 1) and not (Cm >> j & 1):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                lv['windows'] += 1
                eC = ext[Cm]
                Cel = [i for i in range(n) if Cm >> i & 1]
                mins = [i for i in Cel if rows[i] & Cm == 0]
                perp = [i for i in Cel if not (rows[i] >> x & 1)]
                U = 0
                for i in Cel:
                    if rows[i] >> x & 1:
                        U |= 1 << i
                prime = (eP == 2 * eC)
                if len(perp) <= 1:
                    if len(mins) == 1:
                        cls = 'A' if perp else 'A0'
                    else:
                        cls = 'B' if perp else 'B0'
                else:
                    cls = 'C'
                lv[cls] += 1
                if cls == 'B':
                    y = perp[0] if perp else None
                    if y is None:
                        lv['B_no_perp'] += 1
                        bl = None
                    else:
                        bl = ext[Cm ^ (1 << y)]
                        if eP == eC + bl:
                            lv['B_e_identity_ok'] += 1
                        else:
                            lv['B_e_identity_fail'] += 1
                        if eP < 2 * eC:
                            lv['B_e_lt_2eC_ok'] += 1
                        else:
                            lv['B_e_lt_2eC_fail'] += 1
                        if U == (Cm ^ (1 << y)):
                            lv['B_U_ok'] += 1
                        else:
                            lv['B_U_fail'] += 1
                if cls == 'A':
                    y = perp[0]
                    if U == (Cm ^ (1 << y)):
                        lv['A_s2'] += 1
                if prime or n <= 7:
                    bad, N, mu = B.grid_bad(B.q_of(rows, x))
                    if not bad:
                        lv['grid'] += 1
                        lv['grid_' + cls] += 1
                        if cls != 'A':
                            grid_witness.append((n, list(rows), x, cls))
        lv9[n] = dict(lv)
        for k, v in lv.items():
            tot[k] += v
        print(f"  n={n:2d} " + " ".join(f"{k}={lv[k]}" for k in
              ('windows', 'A', 'B', 'B0', 'C', 'grid', 'grid_A', 'grid_B', 'grid_C', 'A_s2', 'B_e_identity_ok', 'B_e_lt_2eC_ok', 'B_U_ok')
              if k in lv) + f"  [{time.time()-t0:.1f}s]")
        sys.stdout.flush()
    print("  TOTALS:", dict(tot))
    print("  non-A grid witnesses (must be empty):", grid_witness)


if __name__ == '__main__':
    main()
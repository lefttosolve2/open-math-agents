"""B-I faces table (every number computed here, none hand-copied).

For n = 3..NMAX, over the exhaustive level bin lvl{n}.bin:
    #posets, #|Min|=2, #naive-tight |Min|=2, #tight |Min|=2,
    among naive-tight |Min|=2:  #R naive, #|Min(R)|=1, #|Min(R)|>=2,
                                #C=empty, #C!=empty, #A'!=empty and #B'!=empty,
                                #p = lambda(a,b) value histogram
    and the B-I counterexample count (R interior while Q naive).
Also prints the same for the core witness layers when given --core.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter
from fractions import Fraction

BASE = r"C:\Users\user\shop4\data\tower-lemma-1206"

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    Rel = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in Rel) for r in keep]

def faces(nmax=9):
    out = {}
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        c = Counter()
        c["posets"] = len(P)
        for p in P:
            mn = [i for i in range(n) if p[i] == 0]
            if len(mn) != 2:
                continue
            c["two_min"] += 1
            a, b = mn
            keep = [i for i in range(n) if i != a and i != b]
            m = len(keep)
            cl = tl.classify(p)
            if not cl["naive"]:
                continue
            c["naive"] += 1
            c["tight"] += cl["tight"]
            Rrows = subposet(p, keep)
            cR = tl.classify(Rrows) if m else dict(naive=True, interior=[], T=1)
            c["R_naive"] += cR["naive"]
            if cR["interior"]:
                c["B_I_VIOLATION"] += 1
            rmn, _ = tl.minmax(Rrows) if m else ([], [])
            c["Rmin_" + str(min(len(rmn), 3))] += 1
            Rel = tl.relset(p)
            Aidx = {k for k in range(m) if (a, keep[k]) in Rel}
            Bidx = {k for k in range(m) if (b, keep[k]) in Rel}
            Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
            c["C_empty"] += (len(Cc) == 0)
            c["C_nonempty"] += (len(Cc) > 0)
            c["both_Ap_Bp"] += (len(Ap) > 0 and len(Bp) > 0)
            c["Ap_empty"] += (len(Ap) == 0)
            c["Bp_empty"] += (len(Bp) == 0)
            pv = Fraction(min(cl["N"][a][b], cl["N"][b][a]), cl["T"])
            c["p_" + str(pv)] += 1
        out[n] = dict(c)
        print(f"n={n}: {dict(c)}", flush=True)
    return out

def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    out = faces(nmax)
    json.dump(out, open(BASE + r"\bi-faces.json", "w"), default=str, indent=1)
    print("\n| n | #posets | |Min|=2 | naive |Min|=2 | tight |Min|=2 | R naive | |Min(R)|>=2 | C=empty |")
    for n in sorted(out, key=int):
        c = out[n]
        print(f"| {n} | {c['posets']} | {c['two_min']} | {c['naive']} | {c['tight']} |"
              f" {c['R_naive']} | {c.get('Rmin_2',0)+c.get('Rmin_3',0)} | {c['C_empty']} |")

if __name__ == "__main__":
    main()

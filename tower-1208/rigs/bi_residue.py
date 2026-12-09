"""B-I residue map: which instances the proved theorems close, and which remain.

Theorems from the memo:
  T3  (disjoint-union)  C = A cap B = empty  =>  Q = (a + A') DISJOINT-UNION (b + B')
      and lambda_Q = lambda_R on pairs inside A' and inside B'.  So the instance is
      closed whenever R has an interior pair inside A' or inside B'.
  T5  (trichotomy) |Min(R)| = 1: case 1 (c in A cap B) gives lambda(a,b) = 1/2, so Q
      has an interior pair outright; cases 2/3 are the Case-beta/gamma residue.
  T4  (6e bound)   |Min(R)| = 1, case 3 (B = R, c not in A): naive-tight Q forces
      e/E <= 1/6 because lambda(a,c) = 2e/E.

Counted here, over every Q with |Min|=2 and R interior at orders 4..NMAX:
   closed_T3            : C empty and an R-interior pair lies inside A' or inside B'
   closed_case1         : |Min(R)| = 1 and the unique min is in A cap B (lambda(a,b)=1/2)
   residue_CaseBeta     : |Min(R)| = 1 and (A' = empty or B' = empty)  (Case beta/gamma)
   residue_minR_ge2     : |Min(R)| >= 2
   residue_cross_only   : C empty, every R-interior pair is a cross pair A' x B'
(these categories overlap; the printout is a count of each, plus a disjoint decision
tree in the order listed.)
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    Rel = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in Rel) for r in keep]

def interior(rows):
    T, N = tl.pair_counts(rows)
    Rel = tl.relset(rows)
    n = len(rows)
    out = set()
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in Rel or (y, x) in Rel:
                continue
            if T < 3 * N[x][y] < 2 * T:
                out.add((x, y))
    return out

def main(nmax=8):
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
            if m < 1:
                continue
            Rrows = subposet(p, keep)
            intR = interior(Rrows)
            if not intR:
                continue
            agg["R_interior"] += 1
            Rel = tl.relset(p)
            Aidx = {k for k in range(m) if (a, keep[k]) in Rel}
            Bidx = {k for k in range(m) if (b, keep[k]) in Rel}
            Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
            rmn, _ = tl.minmax(Rrows)
            # decision tree
            if not Cc and any((x in Ap and y in Ap) or (x in Bp and y in Bp) for (x, y) in intR):
                agg["closed_T3"] += 1
            elif len(rmn) == 1 and rmn[0] in Cc:
                agg["closed_case1"] += 1
            elif len(rmn) == 1 and (not Ap or not Bp):
                agg["residue_CaseBeta"] += 1
            elif len(rmn) >= 2:
                agg["residue_minR_ge2"] += 1
            elif not Cc:
                agg["residue_cross_only"] += 1
            else:
                agg["residue_other"] += 1
            # cross-only flag
            if not Cc and intR and all(not ((x in Ap and y in Ap) or (x in Bp and y in Bp)) for (x, y) in intR):
                agg["cross_only"] += 1
        print(f"n={n}: {dict(agg)}", flush=True)
    tot = agg["R_interior"]
    print("\nRESIDUE MAP (n <= %d), total instances with R interior: %d" % (nmax, tot))
    for k in ("closed_T3", "closed_case1", "residue_CaseBeta", "residue_minR_ge2",
              "residue_cross_only", "residue_other", "cross_only"):
        v = agg[k]
        print(f"  {k:22s} {v:6d}   {100.0*v/max(tot,1):5.1f}%")
    closed = agg["closed_T3"] + agg["closed_case1"]
    print(f"  closed by proved theorems: {closed}  ({100.0*closed/max(tot,1):.1f}%)")
    json.dump(dict(agg=dict(agg)), open(r"C:\Users\user\shop4\data\tower-lemma-1206\bi-residue.json", "w"), default=str)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

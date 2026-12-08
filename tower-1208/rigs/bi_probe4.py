"""B-I structure probe #4: survival of R-interior pairs.

For every Q with |Min(Q)|=2 (n <= NMAX at level bins), R = Q-{a,b}:
  S2  C = empty  =>  every R-interior pair is Q-interior        (test)
  S3  general    =>  every R-interior pair survives?            (test; known false in general)
For each Q that has at least one R-interior pair that does NOT survive, record where the
surviving interior pair of Q sits (star pair / pair inside R / other).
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

def interior_pairs(rows, Rel=None):
    T, N = tl.pair_counts(rows)
    if Rel is None:
        Rel = tl.relset(rows)
    n = len(rows)
    out = set()
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in Rel or (y, x) in Rel:
                continue
            c3 = 3 * N[x][y]
            if T < c3 < 2 * T:
                out.add((x, y))
    return out, T, N

def main(nmax=8):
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
            Ap = Aidx - Bidx; Bp = Bidx - Aidx; Cc = Aidx & Bidx
            Rrows = subposet(p, keep)
            intR, TR, NR = interior_pairs(Rrows)
            if not intR:
                continue
            agg["R_int"] += 1
            intQ, TQ, NQ = interior_pairs(p, Rel)
            # map R pairs to Q pairs
            dead = []
            for (x, y) in intR:
                gx, gy = keep[x], keep[y]
                key = (min(gx, gy), max(gx, gy))
                if key not in intQ:
                    dead.append((x, y))
            if not Cc:
                agg["C_empty"] += 1
                if dead:
                    agg["C_empty_DEAD"] += 1
                    if len(ex) < 10:
                        ex.append(dict(n=n, rows=tuple(p), dead=len(dead), intR=len(intR),
                                       nAp=len(Ap), nBp=len(Bp), intQ=len(intQ)))
                else:
                    agg["C_empty_all_survive"] += 1
            else:
                agg["C_nonempty"] += 1
                if dead:
                    agg["C_nonempty_DEAD"] += 1
                else:
                    agg["C_nonempty_all_survive"] += 1
            # where does Q's interior pair live, when some died?
            if dead:
                agg["dead_total_pairs"] += len(dead)
                star_hit = False
                for (gx, gy) in intQ:
                    if gx in (a, b) or gy in (a, b):
                        star_hit = True
                agg["dead_starhit" if star_hit else "dead_nostarhit"] += 1
        print(f"n={n}: {dict(agg)}", flush=True)
    print("\nFINAL", dict(agg))
    print("examples where C=empty and an R-interior pair dies:", ex)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

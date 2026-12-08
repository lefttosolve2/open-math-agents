"""Gap-A probe: 3-minima posets whose three minimum-pairs are all extreme.

Reports (i) which labeled tournaments occur (Proposition 4 predicts: only transitive,
never cyclic), (ii) whether every such poset has an interior pair OUTSIDE the triple,
(iii) the counts. This is the precise form of the transitive obstruction.
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter
from fractions import Fraction

def run(nmax=9):
    tot = Counter(); interior_min = {}; interior_max = {}; cyclic_examples = []
    for n in range(4, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        cnt = 0
        for p in P:
            mn, _ = tl.minmax(p)
            if len(mn) != 3:
                continue
            T, N = tl.pair_counts(p)
            a, b, c = mn
            lab = {a: 0, b: 1, c: 2}
            short = []; ok = True
            for (x, y) in [(a, b), (b, c), (a, c)]:
                if Fraction(N[x][y], T) <= Fraction(1, 3):
                    short.append((lab[x], lab[y]))
                elif Fraction(N[y][x], T) <= Fraction(1, 3):
                    short.append((lab[y], lab[x]))
                else:
                    ok = False; break
            if not ok:
                continue
            dirs = tuple(sorted(short))
            tot[dirs] += 1
            cnt += 1
            c2 = tl.classify(p)
            k = len(c2["interior"])
            interior_min[dirs] = min(interior_min.get(dirs, 10**9), k)
            interior_max[dirs] = max(interior_max.get(dirs, 0), k)
            # cyclicity check: a tournament on 3 vertices is cyclic iff no vertex has out-degree 2
            outdeg = Counter(x for (x, y) in dirs)
            if sorted(outdeg.values()) == [1, 1, 1]:
                cyclic_examples.append((n, p))
        print(f"n={n}: {cnt} posets with exactly 3 minima and all three minimum-pairs extreme", flush=True)
    print("\nlabeled tournament patterns found (proposition 4 forbids cyclic):")
    for k in sorted(tot):
        outdeg = Counter(x for (x, y) in k)
        kind = "CYCLIC" if len(outdeg) == 3 and sorted(outdeg.values()) == [1, 1, 1] else "transitive"
        print(f"  {k}  {kind}  count={tot[k]}  interior pairs range [{interior_min[k]},{interior_max[k]}]")
    print("\ncyclic instances (must be 0):", len(cyclic_examples))
    print("total such posets n<=%d: %d" % (nmax, sum(tot.values())))

run(9)

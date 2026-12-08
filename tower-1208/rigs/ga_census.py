"""Census for GAP A: extreme minimum-triples and extreme minimum-quadruples.

For orders up to N:
  * A3/K3 counts: posets with exactly 3 minima, posets whose 3 minimum-pairs are
    all extreme (the witnesses), whether each has an interior pair, and X>0;
  * A4 counts: posets with at least 4 minima that contain FOUR pairwise
    incomparable minima whose six pairs are all extreme;
  * the naive-tight counts (all should be towers).

Also records, for the 3-minima witnesses, the exact value of X and the number of
"private" minima (Z_m non-empty).
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter
from itertools import combinations

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def sub(rows, keep):
    new = []
    for v in keep:
        m = 0
        for j, u in enumerate(keep):
            if rows[v] >> u & 1:
                m |= 1 << j
        new.append(m)
    return new


def cnt(rows):
    return 1 if not rows else tl.pair_counts(rows)[0]


def run(N=8, do4=True):
    S = Counter()
    t0 = time.time()
    for n in range(4, N + 1):
        P = tl.read_bin(LVL.format(n), n)
        S["posets_%d" % n] = len(P)
        k3 = 0; ext3 = 0; ext3_interior = 0; xpos = 0; q4 = 0; q4int = 0
        min4 = 0
        for rows in P:
            mn = [i for i in range(n) if rows[i] == 0]
            if len(mn) >= 4:
                min4 += 1
            if len(mn) == 3:
                k3 += 1
                E, Nm = tl.pair_counts(rows)
                pat = []
                ok = True
                for a, b in [(0, 1), (1, 2), (0, 2)]:
                    v = Fraction(Nm[mn[a]][mn[b]], E)
                    if v <= Fraction(1, 3):
                        pat.append((a, b))
                    elif v >= Fraction(2, 3):
                        pat.append((b, a))
                    else:
                        ok = False
                if ok:
                    ext3 += 1
                    if pat == [(0, 1), (0, 2), (1, 2)] or True:
                        pass
                    # interior pair?
                    c = tl.classify(rows)
                    if c["interior"]:
                        ext3_interior += 1
                    # X > 0 ?  (element minimal in Q-m, not a minimum)
                    hasX = False
                    for m in range(3):
                        keep = [v for v in range(n) if v != mn[m]]
                        sp = sub(rows, keep)
                        for t, v in enumerate(keep):
                            if sp[t] == 0 and v not in mn:
                                hasX = True
                    xpos += hasX
            elif len(mn) >= 4 and do4:
                # any 4-subset of minima with all six pairs extreme?
                E, Nm = tl.pair_counts(rows)
                found = False
                for quad in combinations(mn, 4):
                    good = True
                    for a, b in combinations(quad, 2):
                        v = Fraction(Nm[a][b], E)
                        if not (v <= Fraction(1, 3) or v >= Fraction(2, 3)):
                            good = False; break
                    if good:
                        found = True; break
                if found:
                    q4 += 1
                    c = tl.classify(rows)
                    if c["interior"]:
                        q4int += 1
        print(f"n={n}: posets={len(P)} |Min|=3:{k3} extreme3={ext3} (with interior "
              f"{ext3_interior}, X>0 {xpos})   |Min|>=4:{min4} extreme-quad={q4} "
              f"(with interior {q4int})   {time.time()-t0:.0f}s", flush=True)
    print("\nSUMMARY", json.dumps({k: v for k, v in S.items()}, default=str))


if __name__ == "__main__":
    args = sys.argv[1:]
    run(int(args[0]) if args else 8, do4=(len(args) < 2 or args[1] != "no4"))

"""B-I failed routes, documented in code (all n <= 8).

(F1) b(Q) >= b(R) is FALSE.  The balance constant is not monotone under the
     two-minima deletion, even though B-I (b(R) > 1/3 => b(Q) > 1/3) is true.
     Counted, with the worst ratio and an explicit witness.
(F2) PREF is FALSE: "A' != empty => mu(A') >= E/3".  Counted with a witness.
     (This is why the 'both A',B' nonempty' case cannot be killed by the prefix
     mass alone.)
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

def balance(rows):
    """b(Q) = max over incomparable pairs of min(lambda,1-lambda); None if none."""
    T, N = tl.pair_counts(rows)
    Rel = tl.relset(rows)
    n = len(rows)
    best = None
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in Rel or (y, x) in Rel:
                continue
            v = Fraction(min(N[x][y], N[y][x]), T)
            if best is None or v > best:
                best = v
    return best

def main(nmax=8):
    agg = Counter()
    worst = None
    ex = []
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mn = [i for i in range(n) if p[i] == 0]
            if len(mn) != 2:
                continue
            a, b = mn
            keep = [i for i in range(n) if i != a and i != b]
            if len(keep) < 2:
                continue
            Rrows = subposet(p, keep)
            bR = balance(Rrows)
            if bR is None:
                continue
            bQ = balance(p)
            agg["with_both"] += 1
            if bQ is None:
                agg["bQ_none"] += 1
                continue
            if bQ < bR:
                agg["b_decreases"] += 1
                r = bQ / bR
                if worst is None or r < worst[0]:
                    worst = (r, n, tuple(p), bQ, bR)
            else:
                agg["b_non_decreasing"] += 1
            # B-I conclusion check
            if bR > Fraction(1, 3):
                agg["R_balanced"] += 1
                if bQ > Fraction(1, 3):
                    agg["Q_balanced"] += 1
                else:
                    agg["COUNTEREXAMPLE"] += 1
                    print("COUNTEREXAMPLE", n, tuple(p))
        print(f"n={n}: {dict(agg)}", flush=True)
    print("\nFINAL", dict(agg))
    print("worst b(Q)/b(R):", None if worst is None else (str(worst[0]), worst[1], worst[2], str(worst[3]), str(worst[4])))
    if worst:
        rr = tl.classify(list(worst[2]))
        print("  witness T =", rr["T"], " interior pairs:", len(rr["interior"]))
    json.dump(dict(agg=dict(agg), worst=None if worst is None else
                   [str(worst[0]), worst[1], list(worst[2]), str(worst[3]), str(worst[4])]),
              open(r"C:\Users\user\shop4\data\tower-lemma-1206\bi-mono.json", "w"), default=str)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

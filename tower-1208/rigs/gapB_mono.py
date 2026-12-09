"""Monotonicity of the balance constant under deleting a minimal element?

b(P) = max over incomparable pairs of min(lambda, 1-lambda); b = 0 if P is a chain.
Test: for every poset Q at n<=8 and every minimal x of Q, is b(Q-x) <= b(Q)?
If yes, Lemma I (interior-pair inheritance) follows immediately:
    b(R) <= b(Q-a) <= b(Q) <= 1/3   whenever Q is naive-tight.
Also tests deletion of a maximal element (duality) and of an arbitrary element
(should fail).
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

def bval(rows):
    if not rows:
        return Fraction(0)
    c = tl.classify(rows)
    R = tl.relset(rows)
    n = len(rows)
    best = Fraction(0)
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in R or (y, x) in R:
                continue
            v = min(Fraction(c["N"][x][y], c["T"]), Fraction(c["N"][y][x], c["T"]))
            if v > best:
                best = v
    return best

def del_el(rows, x):
    n = len(rows)
    keep = [i for i in range(n) if i != x]
    idx = {r: k for k, r in enumerate(keep)}
    R = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in R) for r in keep]

def main(nmax=8):
    tot = 0; viol_min = []; viol_max = []; viol_any = 0
    for n in range(2, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            bq = bval(p)
            mn, mx = tl.minmax(p)
            for x in mn:
                bqx = bval(del_el(p, x))
                tot += 1
                if bqx > bq:
                    if len(viol_min) < 10:
                        viol_min.append(dict(n=n, rows=list(p), x=x, b=str(bq), bx=str(bqx)))
            for x in mx:
                bqx = bval(del_el(p, x))
                if bqx > bq:
                    if len(viol_max) < 10:
                        viol_max.append(dict(n=n, rows=list(p), x=x, b=str(bq), bx=str(bqx)))
        print(f"n={n}: cumulative minimal-deletions {tot}; violations(min) {len(viol_min)}, (max) {len(viol_max)}",
              flush=True)
    print("\nMINIMAL-deletion violations:")
    for v in viol_min: print("  ", v)
    print("MAXIMAL-deletion violations:")
    for v in viol_max: print("  ", v)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

"""Sharper inheritance tests.

(T1) same-pair inheritance: for |Min(Q)|=2, every pair (x,y) in R with
     lambda_R strictly inside (1/3,2/3) -- is lambda_Q(x,y) also inside?
(T2) minimal-anchored inheritance: same, restricted to x in Min(R).
(T3) balance constant of every poset is attained at a pair (x,y) with x minimal
     (test over ALL posets n<=8).
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    R = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in R) for r in keep]

def interior_pairs(rows):
    c = tl.classify(rows)
    n = len(rows)
    out = {}
    R = tl.relset(rows)
    for x in range(n):
        for y in range(n):
            if x == y or (x, y) in R or (y, x) in R:
                continue
            out[(x, y)] = Fraction(c["N"][x][y], c["T"])
    return out

def main(nmax=8):
    t1 = t1bad = t2 = t2bad = 0
    ex1 = []; ex2 = []
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mn, _ = tl.minmax(p)
            if len(mn) != 2:
                continue
            keep = [i for i in range(n) if i not in mn]
            sub = subposet(p, keep)
            if not sub:
                continue
            lpR = interior_pairs(sub)
            lpQ = interior_pairs(p)
            mnR, _ = tl.minmax(sub)
            for (x, y), v in lpR.items():
                if not (Fraction(1, 3) < v < Fraction(2, 3)):
                    continue
                # map back
                X, Y = keep[x], keep[y]
                key = (X, Y) if (X, Y) in lpQ else (Y, X)
                vq = lpQ.get(key)
                inband = vq is not None and Fraction(1, 3) < vq < Fraction(2, 3)
                t1 += 1
                if not inband:
                    t1bad += 1
                    if len(ex1) < 8:
                        ex1.append(dict(n=n, rows=list(p), pair=(X, Y), vR=str(v), vQ=str(vq)))
                if x in mnR:
                    t2 += 1
                    if not inband:
                        t2bad += 1
                        if len(ex2) < 8:
                            ex2.append(dict(n=n, rows=list(p), pair=(X, Y), vR=str(v), vQ=str(vq)))
        print(f"n={n}: T1 {t1} bad {t1bad}; T2 {t2} bad {t2bad}", flush=True)
    print("\nT1 counterexamples:")
    for e in ex1: print("  ", e)
    print("T2 counterexamples:")
    for e in ex2: print("  ", e)

    # T3 over all posets n<=7 (cheap): balance constant attained at minimal-anchored pair
    print("\nT3: balance attained at a pair with a minimal element (all posets n<=7)")
    bad = 0; tot = 0
    for n in range(2, 8):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            c = tl.classify(p)
            if not c["fair"] and not c["interior"]:
                continue   # chain or no incomparable pair
            R = tl.relset(p)
            mn, _ = tl.minmax(p)
            best = Fraction(0)
            bestmin = Fraction(0)
            for x in range(n):
                for y in range(n):
                    if x == y or (x, y) in R or (y, x) in R:
                        continue
                    v = min(Fraction(c["N"][x][y], c["T"]), Fraction(c["N"][y][x], c["T"]))
                    best = max(best, v)
                    if x in mn or y in mn:
                        bestmin = max(bestmin, v)
            tot += 1
            if best != bestmin:
                bad += 1
                if bad < 5:
                    print("   T3 counterexample n=%d rows=%s best=%s bestmin=%s" % (n, list(p), best, bestmin))
    print(f"T3: posets with incomparable pairs {tot}, counterexamples {bad}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

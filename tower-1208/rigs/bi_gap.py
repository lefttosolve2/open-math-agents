"""B-I quantitative version (route 3 of the brief).

For every Q with |Min(Q)| = 2 at order n <= NMAX:
    delta_R = max over incomparable pairs of R of ( min(lambda,1-lambda) - 1/3 )
    delta_Q = max over incomparable pairs of Q of ( min(lambda,1-lambda) - 1/3 )
(delta >= 0 exactly means "has a pair strictly inside (1/3,2/3)").
Tabulate, for every Q with delta_R > 0 and delta_Q > 0:
    * the minimum of delta_Q  (the observed quantitative gap at order n)
    * the minimum of delta_Q / delta_R  (worst-case defect propagation ratio)
    * the minimum of delta_Q * 3E / something?  no: report delta_Q as a fraction and
      also 1/delta_Q (so small gaps are visible) and the (delta_R, delta_Q) argmin data.
All values are exact Fractions.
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

def deltas(rows):
    T, N = tl.pair_counts(rows)
    Rel = tl.relset(rows)
    n = len(rows)
    best = None
    where = None
    pairs = []
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in Rel or (y, x) in Rel:
                continue
            v = Fraction(min(N[x][y], N[y][x]), T)
            d = v - Fraction(1, 3)
            pairs.append((x, y, v, d))
            if best is None or d > best:
                best = d; where = (x, y, v)
    return (best if best is not None else None), where, pairs

def main(nmax=9):
    agg = Counter()
    recs = []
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
            dR, wR, _ = deltas(Rrows)
            if dR is None or dR <= 0:
                continue
            dQ, wQ, _ = deltas(p)
            agg["R_int"] += 1
            if dQ is None or dQ <= 0:
                agg["COUNTEREXAMPLE"] += 1
                print("COUNTEREXAMPLE", n, tuple(p))
                continue
            recs.append((n, dR, dQ, tuple(p), wR, wQ))
            agg["ok"] += 1
        print(f"n={n}: {dict(agg)}", flush=True)
    if not recs:
        print("no records"); return
    minQ = min(recs, key=lambda r: r[2])
    minratio = min(recs, key=lambda r: r[2] / r[1])
    print(f"\nrecords (R interior, Q interior): {len(recs)}")
    print(f"min delta_Q = {minQ[2]} = {float(minQ[2]):.6f} at n={minQ[0]}")
    print(f"   rows {minQ[3]}  delta_R={minQ[1]} ({float(minQ[1]):.4f})  pairQ={minQ[5]} pairR={minQ[4]}")
    print(f"min delta_Q/delta_R = {minratio[2]/minratio[1]} = {float(minratio[2]/minratio[1]):.4f} at n={minratio[0]}")
    print(f"   rows {minratio[3]} delta_R={minratio[1]} delta_Q={minratio[2]}")
    # by n
    print("\nby n:  min delta_Q      min ratio       count")
    for n in range(3, nmax + 1):
        rs = [r for r in recs if r[0] == n]
        if not rs:
            continue
        mq = min(r[2] for r in rs)
        mr = min(r[2] / r[1] for r in rs)
        print(f"  {n}:  {str(mq):>12} ({float(mq):.5f})  {str(mr):>12} ({float(mr):.4f})   {len(rs)}")
    # bucket by delta_R
    print("\nbucket of delta_R -> min delta_Q")
    buckets = {}
    for n, dR, dQ, rows, wR, wQ in recs:
        k = int(dR * 12)     # 1/12-wide buckets above 1/3
        if k not in buckets or dQ < buckets[k][0]:
            buckets[k] = (dQ, n, dR, rows)
    for k in sorted(buckets):
        dQ, n, dR, rows = buckets[k]
        print(f"  delta_R in [{Fraction(k,12)},{Fraction(k+1,12)}): min delta_Q {str(dQ):>10} = {float(dQ):.5f}  (n={n})")
    json.dump(dict(records=[[r[0], str(r[1]), str(r[2]), list(r[3])] for r in recs[:4000]],
                   agg=dict(agg)),
              open(r"C:\Users\user\shop4\data\tower-lemma-1206\bi-gap.json", "w"), default=str)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

"""One-step wash-out classification.

For every poset P with |P| <= 7 and every up-set A of P, build Q = P plus one new
minimal element x below exactly A.  Record every case where
    P has an interior pair   but   Q is naive-tight  ("wash-out").
Print the classification of such (P,A): |P|, structure of P (tower? antichain?),
|A|, and whether P is a disjoint union / ordinal sum.
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter

def upsets_of(rows):
    n = len(rows); R = tl.relset(rows)
    out = []
    for mask in range(1 << n):
        A = {i for i in range(n) if mask >> i & 1}
        if all(all((b in A) for b in range(n) if (a, b) in R) for a in A):
            out.append(mask)
    return out

def build(rows, msk):
    n = len(rows)
    Q = [0] * (n + 1)
    for i in range(n):
        Q[1 + i] = (rows[i] << 1) | (1 if (msk >> i) & 1 else 0)
    return tuple(Q)

def main(nmax=7):
    tot = 0; wash = []
    for n in range(2, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            cp = tl.classify(p)
            if cp["naive"]:
                continue
            for msk in upsets_of(p):
                Q = build(p, msk)
                cq = tl.classify(Q)
                tot += 1
                if cq["naive"]:
                    mn, _ = tl.minmax(Q)
                    tow, ty = tl.is_tower(Q)
                    wash.append(dict(n=n, rows=list(p), A=bin(msk), T=cp["T"], TQ=cq["T"],
                                     Q_tower=tow, Q_T=cq["T"], minQ=len(mn),
                                     antichain=(len(tl.relset(p)) == 0)))
        print(f"n={n}: cumulative {tot} (P,A) pairs, wash-outs {len(wash)}", flush=True)
    print("\nwash-outs:")
    for w in wash:
        print("  ", w)
    print("\nby n:", Counter(w["n"] for w in wash))
    print("all antichain P?", all(w["antichain"] for w in wash))
    print("all Q towers?", all(w["Q_tower"] for w in wash))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

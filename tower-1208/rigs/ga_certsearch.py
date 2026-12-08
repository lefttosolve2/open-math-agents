"""Gap A certificate search.

For every 3-minima poset at n<=8 whose three minimum-pairs are all extreme
(the 289 "witnesses"), compute for every incomparable pair (u,v) a syntactic
descriptor and test which descriptors are ALWAYS interior.

Descriptor of an element w:
   mask(w)  = set of minima below w (bitmask over the three minima)
   priv(w)  = 1 if w is minimal in Q-m for some m (i.e. w is a "private" element
              above exactly one minimum and minimal in S)
   minS(w)  = 1 if w is minimal in S = Q-Min(Q)
   lvl(w)   = number of elements below w  (a crude level)
Descriptor of a pair: (mask(u),mask(v),priv(u),priv(v),minS(u),minS(v),order of lvl)
Then: intersect the interior-pair descriptor sets over all 289 instances and see
what survives; also report frequencies.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter, defaultdict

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


def run(nmax=8):
    all_desc = Counter()      # descriptor -> (#instances where some interior pair has it)
    ninst = 0
    per_n = Counter()
    viol = []
    for n in range(5, nmax + 1):
        P = tl.read_bin(LVL.format(n), n)
        for rows in P:
            mn = [i for i in range(n) if rows[i] == 0]
            if len(mn) != 3:
                continue
            T, N = tl.pair_counts(rows)
            pat = []
            ok = True
            for i in range(3):
                for j in range(i + 1, 3):
                    v = Fraction(N[mn[i]][mn[j]], T)
                    if v <= Fraction(1, 3):
                        pat.append((i, j))
                    elif v >= Fraction(2, 3):
                        pat.append((j, i))
                    else:
                        ok = False
            if not ok:
                continue
            ninst += 1
            per_n[n] += 1
            # masks
            mask = []
            for i in range(n):
                m = 0
                for k, a in enumerate(mn):
                    if rows[i] >> a & 1:
                        m |= 1 << k
                mask.append(m)
            # S = non-minima; minimal in S
            S = [i for i in range(n) if i not in mn]
            minS = set()
            for i in S:
                if all(not (rows[i] >> u & 1) for u in S if u != i):
                    minS.add(i)
            priv = {}
            for m in range(3):
                keep = [v for v in range(n) if v != mn[m]]
                sb = sub(rows, keep)
                for t, v in enumerate(keep):
                    if sb[t] == 0 and v not in mn:
                        priv[v] = m
            lvl = [bin(rows[i]).count("1") for i in range(n)]
            descs = Counter()
            for (u, v, nuv, TT) in tl.classify(rows)["interior"]:
                a, b = (u, v) if u < v else (v, u)
                d = (mask[a], mask[b], 1 if a in priv else 0, 1 if b in priv else 0,
                     1 if a in minS else 0, 1 if b in minS else 0,
                     (lvl[a] > lvl[b]) - (lvl[a] < lvl[b]))
                descs[d] += 1
            for d in descs:
                all_desc[d] += 1
    print(f"instances: {ninst}   by n: {dict(per_n)}")
    print("\ndescriptors with instance-count == ninst (always an interior pair of that type):")
    for d, c in sorted(all_desc.items(), key=lambda x: -x[1]):
        if c == ninst:
            print("   ALWAYS", d)
    print("\ntop descriptors by frequency (count = #instances having >=1 such interior pair):")
    for d, c in sorted(all_desc.items(), key=lambda x: -x[1])[:25]:
        print(f"   {c:5d}/{ninst}  {d}")


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

r"""Desk 6b -- pre-tower family census (the constructive forward law).

Conjecture (forward law):   Q = P + z naive-tight  <=>  P is a PRE-TOWER and
the up-set C is the canonical cone:
   (T0) P = tower R,            C = R          -> Q = bullet (+) R
   (T1) P = (2-antichain) (+) R, C = {w} (+) R (w any of the 2 points,
        w the min-side of the V3 block)         -> Q = V3 (+) R  (z isolated pt)
        [both choices of the antichain point that becomes the chain-bottom]
   (T2) P = (2-chain x<y) (+) C (C tower),     C = C            -> Q = {z,x} (+) chain (+) C
   (T3) P = {x} (+) R with x isolated min of the V3-form R={a<w}(+)R'  -> z chain bottom
Enumerate all insertions below towers up to order nmax, classify Q exactly,
and check:  naive(Q) == predicted family members; every naive Q is a tower;
counts match  A(n), 2(A(n+1)-A(n)), A(n-2) per branch, total 3A(n+1)-2A(n).

Usage: python w6b_pretower.py [maxn]
"""
import sys, json, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
import w5_lib as W
import w5_fast as F
from w6_tower import compositions, tower_rows, upsets

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"

A = [1, 1, 1]
while len(A) <= 17:
    A.append(A[-1] + A[-3])


def main(maxn=13):
    fam = {}       # branch counts by |P|
    naive_all = {}
    bad = []
    for m in range(1, maxn + 1):        # |P| = m
        c0 = c1 = c2 = c3 = 0
        nv = 0
        # T0: P tower, C = P  (z unique min):  one per tower
        for comp in compositions(m):
            rows = tower_rows(comp)
            Q = W.insert_below(rows, (1 << m) - 1)
            ok, _ip, _T, _N = F.fast_has_interior(Q, want_pairs=False)
            tw, _ = tl.is_tower(Q)
            if not ok:
                bad.append(("T0", m, comp))
            c0 += int(ok)
            if ok and not tw:
                bad.append(("T0-nontower", m, comp))
        # T1: P = (2-antichain {a,b}) (+) R (R on indices 0..r-1, a,b = r,r+1 above R? NO:
        #     rows[i] bits = elements ABOVE i, so a,b must be BELOW R:
        #     for i in R: rows[i] |= (1<<a)|(1<<b); rows[a]=rows[b]=0.
        for comp in compositions(m - 2):
            R = tower_rows(comp)
            r = m - 2
            rows = list(R)
            rows.append(0)          # a = r
            rows.append(0)          # b = r+1
            for i in range(r):
                rows[i] |= (1 << r) | (1 << (r + 1))
            for widx in (r, r + 1):
                other = r + r + 1 - widx
                C = ((1 << m) - 1) ^ (1 << other)   # cone = {w} + R
                Q = W.insert_below(rows, C)
                ok, _ip, _T, _N = F.fast_has_interior(Q, want_pairs=False)
                tw, _ = tl.is_tower(Q)
                c1 += int(ok)
                if ok and not tw:
                    bad.append(("T1-nontower", m, comp, widx))
                if ok:
                    nv += 1
        # T2: P = {x<y} (+) C, C tower of order m-2 ; cone C = C
        for comp in compositions(m - 2):
            C = tower_rows(comp)
            rows = [0, 1 << 0] + [0] * (m - 2)
            base = 2
            for i, sz in enumerate(comp):
                pass
            # rebuild: P rows: 0 isolated? chain x<y: x=0,y=1 with 0<1; C above y
            rows = [0] * m
            rows[1] = 1 << 0
            starts = []
            o = 2
            for sz in comp:
                starts.append(o)
                o += sz
            for i in range(m):
                if i >= 2:
                    rows[i] |= 1 << 0
                    rows[i] |= 1 << 1
            # C internal relations
            for bi in range(len(comp)):
                for bj in range(bi + 1, len(comp)):
                    for i in range(starts[bi], starts[bi] + comp[bi]):
                        for j in range(starts[bj], starts[bj] + comp[bj]):
                            rows[j] |= 1 << i
                if comp[bi] == 3:
                    s = starts[bi]
                    rows[s + 2] |= 1 << (s + 1)
            Cmask = ((1 << m) - 1) ^ 0b11
            Q = W.insert_below(rows, Cmask)
            ok, _ip, _T, _N = F.fast_has_interior(Q, want_pairs=False)
            tw, _ = tl.is_tower(Q)
            c2 += int(ok)
            if ok and not tw:
                bad.append(("T2-nontower", m, comp))
        fam[m] = (c0, c1, c2)
        print("m=%2d towers=%3d  T0=%3d T1=%3d T2=%3d  total=%3d  pred=%3d"
              % (m, A[m], c0, c1, c2, c0 + c1 + c2, 3 * A[m + 1] - 2 * A[m]), flush=True)
    print("family bad:", bad[:10])
    json.dump(dict(fam=fam, bad=bad[:40], A=A[:maxn + 2]),
              open(os.path.join(OUT, "w6b-pretower.json"), "w"))
    ok = all(fam[m][0] == A[m] and fam[m][1] == 2 * (A[m + 1] - A[m])
             and fam[m][2] == A[m - 2] for m in range(3, maxn))
    print("branch identities A(m), 2(A(m+1)-A(m)), A(m-2) exact for m=3..%d: %s" % (maxn - 1, ok))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 13)

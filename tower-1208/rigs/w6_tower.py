"""Desk 6 -- tower-base verification of the forward classification, |P| <= 14.

For every TOWER P of order <= 14 (ordinal sums of blocks 1 and V3) and every
up-set C of P, build Q = P + z below C and classify exactly.  Checks:

  (T1) Q naive-tight  =>  Q is a tower;
  (T2) Q naive-tight  =>  D = P\\C is either empty or a 2-chain {y<w} with
        P = chain(y<w) (+) R and Q = V3 (+) R (z the isolated point);
  (T3) the (W) hypothesis (P has an interior pair) never occurs on a tower
        base -- P is a tower, so this is Theorem A, but it is re-checked
        instance by instance here;
  (T4) the faces: #naive Q over tower bases of order n equals A(n-2) for n>=2
        plus A(n) (the D=empty branch).

Usage: python w6_tower.py [maxn]
"""
import sys, itertools
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
import w5_lib as W
import w5_fast as F
from fractions import Fraction


def compositions(m):
    """all compositions of m into parts 1 and 3."""
    if m == 0:
        yield ()
        return
    if m < 0:
        return
    if m >= 1:
        for c in compositions(m - 1):
            yield c + (1,)
    if m >= 3:
        for c in compositions(m - 3):
            yield c + (3,)


def tower_rows(comp):
    """rows of the ordinal sum of blocks with the given composition."""
    rows = []
    base = 0
    for sz in comp:
        if sz == 1:
            rows.append(0)
        else:
            # V3: isolated x, chain y<w
            rows.append(0)
            rows.append(0)
            rows.append(1 << (base + 1))
        base += sz
    # every earlier block below every later block
    base = 0
    for sz in comp:
        for i in range(base, base + sz):
            pass
        base += sz
    # add cross-block relations: element i in block < j in later block => i<j
    # encoded as bit i in rows[j]
    starts = []
    o = 0
    for sz in comp:
        starts.append(o)
        o += sz
    for bi in range(len(comp)):
        for bj in range(bi + 1, len(comp)):
            for i in range(starts[bi], starts[bi] + comp[bi]):
                for j in range(starts[bj], starts[bj] + comp[bj]):
                    rows[j] |= 1 << i
    return rows


def upsets(rows):
    n = len(rows)
    up = F.closure_up(rows)
    out = []
    for mask in range(1 << n):
        ok = True
        for i in range(n):
            if mask >> i & 1:
                if (up[i] | (1 << i)) & ~mask:
                    ok = False
                    break
        if ok:
            out.append(mask)
    return out


def main(maxn=14):
    tot = dict(towers=0, pairs=0, naive=0, naive_tower=0, T2bad=0, hyp=0)
    faces = {}
    for m in range(1, maxn + 1):
        n_naive = 0
        n_towers = 0
        for comp in compositions(m):
            n_towers += 1
            rows = tower_rows(comp)
            assert len(rows) == m
            assert tl.is_tower(tuple(rows))[0], (comp, rows)
            ups = upsets(rows)
            for C in ups:
                tot["pairs"] += 1
                Q = W.insert_below(rows, C)
                c = tl.classify(Q)
                if not c["naive"]:
                    continue
                tot["naive"] += 1
                n_naive += 1
                tw, types = tl.is_tower(Q)
                if not tw:
                    print("T1 FAIL", m, comp, bin(C))
                    continue
                tot["naive_tower"] += 1
                D = ((1 << m) - 1) ^ C
                k = bin(D).count("1")
                # D must be empty or a 2-chain with P = chain2 (+) rest
                if k == 0:
                    pass
                elif k == 2:
                    el = [i for i in range(m) if D >> i & 1]
                    x, y = el
                    if not (rows[y] >> x & 1):
                        print("T2 FAIL (not chain)", m, comp, bin(C))
                        tot["T2bad"] += 1
                    elif not all(rows[z] >> x & 1 and rows[z] >> y & 1
                                 for z in range(m) if z not in el):
                        print("T2 FAIL (not below rest)", m, comp, bin(C))
                        tot["T2bad"] += 1
                else:
                    print("T2 FAIL (|D|=%d)" % k, m, comp, bin(C))
                    tot["T2bad"] += 1
                # T3: P interior?
                if c["interior"]:
                    pass
                if not c["naive"]:
                    pass
                # P = Q-z interior check
                # (Q has a minimum z = index m; P = Q without it)
                P = tuple(r & ((1 << m) - 1) for r in Q[:m])
                pn, pint, pT, pN = F.fast_has_interior(P, want_pairs=True)
                if pint:
                    tot["hyp"] += 1
                    print("T3 FAIL: tower base with interior pair", m, comp, bin(C))
        tot["towers"] += n_towers
        faces[m] = (n_towers, n_naive)
        print("m=%2d towers=%3d naive Q=%3d" % (m, n_towers, n_naive), flush=True)
    print("TOTALS", tot)
    print("faces (m, #towers, #naive Q over tower bases):")
    import json
    print(json.dumps(faces))
    # A000930 check
    A = [1, 1, 1]
    while len(A) <= maxn + 1:
        A.append(A[-1] + A[-3])
    print("A000930:", A[:maxn + 1])
    print("expected: #towers(m)=A(m);  #naive over tower bases = A(m-2) [chain2 branch] + A(m) [D=empty]")
    ok = all(faces[m][0] == A[m] and faces[m][1] == A[m - 2] + A[m] for m in range(3, maxn + 1))
    print("identity holds for m=3..%d:" % maxn, ok)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 14)

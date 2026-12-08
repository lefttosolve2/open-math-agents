"""The K6 residue family (K6-alpha):

    Q = {a,b} u V3 (+) R''  with  b < everything,  a < A,  A an up-set of R''
    (A n Min(R) = empty automatically),  |Min(R)| = 2.

This is exactly the left-over of the K6 case analysis after the wash-out lemma
has forced Q-a and Q-b to be towers.  We enumerate it over all towers R'' with
|R''| <= NR and all up-sets A of R'', and record which pairs are interior.

If every member has an interior pair, the residue is a *finite-family* statement
about towers and can be attacked by the prefix/position machinery.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter


def compositions(m):
    if m == 0:
        yield ()
        return
    for c in compositions(m - 1):
        yield (1,) + c
    if m >= 3:
        for c in compositions(m - 3):
            yield (3,) + c


def build_tower(comps):
    n = sum(comps)
    rows = [0] * n
    blocks = []
    off = 0
    for b in comps:
        blocks.append((off, b))
        off += b
    for (o, b) in blocks:
        if b == 3:
            rows[o + 2] = 1 << (o + 1)
    mask = 0
    for (o, b) in blocks:
        for j in range(o, o + b):
            rows[j] |= mask
        for j in range(o, o + b):
            mask |= 1 << j
    return rows


def upsets(rows):
    n = len(rows)
    size = 1 << n; full = size - 1
    up = tl.up_masks(rows)
    ordU = [0] * size
    out = []
    for S in range(size):
        if S:
            b = S & -S; i = b.bit_length() - 1
            ordU[S] = ordU[S ^ b] | up[i]
        if ordU[S] & (full ^ S) == 0:
            out.append(S)
    return out


def build_Q(Rp, A, nR):
    """Q: indices 0=a, 1=b, then Rp shifted by 2.
    b < all of Rp (b = 1), a < A (A a mask over Rp indices)."""
    n = nR + 2
    q = [0] * n
    # a = 0: below nothing; b = 1: below nothing
    for k in range(nR):
        r = Rp[k] << 2
        r |= 1 << 1                              # b < r
        if A >> k & 1:
            r |= 1 << 0                          # a < r
        q[2 + k] = r
    return q


def run(NR=8):
    st = Counter(); ex = []
    for m in range(1, NR + 1):
        for comps in compositions(m):
            Rp = build_tower(comps)
            nR = len(Rp)
            mnR = [i for i in range(nR) if Rp[i] == 0]
            if len(mnR) < 2:
                continue                          # need a tower R'' only for A; V3 block added
            for A in upsets(Rp):
                Q = build_Q(Rp, A, nR)
                c = tl.classify(Q)
                st["pairs"] += 1
                st["naive"] += c["naive"]
                if not c["interior"]:
                    st["NO_INTERIOR"] += 1
                    if len(ex) < 6:
                        ex.append((comps, A, tuple(Q)))
                else:
                    kind = Counter()
                    for (u, v, x, T) in c["interior"]:
                        kind[(u, v)] += 1
                    st["has_a_pair"] += 1
    print(dict(st))
    print("no-interior examples:", ex)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

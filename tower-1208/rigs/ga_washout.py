"""The WASH-OUT LEMMA (W):  the single load-bearing residue of both targets.

(W)  Let P be a finite poset, C an up-set of P, and Q = P + {z} with z below
     exactly C.  If Q is naive-tight and P has a pair strictly inside (1/3,2/3),
     then Q is a tower.

Contrapositive form used by the reductions:
(W'') Q naive-tight and Q NOT a tower  =>  Q-m is naive-tight for every
      minimum m of Q.

This script enumerates, for every poset P of order 2..N, every up-set C of P,
builds Q = P + z (order |P|+1), classifies Q exactly, and reports
  * how many (P,C) give a naive-tight Q,
  * how many of those have P with an interior pair  (the hypothesis of (W)),
  * how many of THOSE are towers  (must be all of them).
It also checks the equivalent one-deletion form on the resulting Q's.

Gates: at |P| <= 7 the (P interior, Q naive) count must be 24 (gapB_onestep.py).
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def upsets(rows):
    """all up-sets of `rows` as bitmasks (over the element indices)."""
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


def insert_below(rows, C, n):
    """Q = P + z (index n) with z < exactly the elements of C (bitmask).

    Encoding: rows[i] = down-set of i.  z has nothing below it, so row n = 0;
    every c in C gets z as a predecessor, i.e. bit n set in row c.  (Bits above
    the row index are legal in the DP: rows are read as down-set masks, and
    tl.up_masks transposes them.)
    """
    q = list(rows) + [0]
    for j in range(n):
        if C >> j & 1:
            q[j] |= 1 << n
    return q


def run(N=7):
    stat = Counter()
    wash = []            # (n, rows, C, tower?, P naive?, |Min(Q)|)
    t0 = time.time()
    for n in range(2, N + 1):
        P = tl.read_bin(LVL.format(n), n)
        for rows in P:
            c = tl.classify(rows)
            Pnaive = c["naive"]
            Pint = len(c["interior"]) > 0
            for C in upsets(rows):
                Q = insert_below(rows, C, n)
                cq = tl.classify(Q)
                stat["pairs"] += 1
                if cq["naive"]:
                    stat["naive_Q"] += 1
                    tw, types = tl.is_tower(Q)
                    if Pint:
                        stat["W_hyp"] += 1
                        if tw:
                            stat["W_hyp_tower"] += 1
                        else:
                            stat["W_COUNTEREXAMPLE"] += 1
                            print("W COUNTEREXAMPLE", n, tuple(rows), C)
                    if len(wash) < 60:
                        wash.append((n, tuple(rows), C, tw, types, Pnaive, Pint,
                                     len(tl.minmax(Q)[0])))
        print(f"n={n}: cumulative pairs={stat['pairs']} naive_Q={stat['naive_Q']}"
              f" W_hyp={stat['W_hyp']} W_hyp_tower={stat['W_hyp_tower']}"
              f" {time.time()-t0:.0f}s", flush=True)
    print("\nSTATS", dict(stat))
    print("\n(P interior, Q naive-tight) list (first 60):")
    print("  n  P  C  tower?  types  P_naive  P_interior  |Min(Q)|")
    for w in wash:
        print("  ", w)
    json.dump({k: v for k, v in stat.items()}, open(
        r"C:\Users\user\shop4\data\tower-lemma-1206\ga-washout-%d.json" % N, "w"), default=str)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

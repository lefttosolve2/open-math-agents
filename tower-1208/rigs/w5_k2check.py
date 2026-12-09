"""Desk 5 -- machine check of the two structural facts used in the corrected
|Min(Q)| = 2 branch of Theorem 3.1 / Corollary 3.2.

For every poset Q of order 3..N with exactly two minima a,b, with R = Q\{a,b},
A = up(a) cap R, B = up(b) cap R, A' = A\B, B' = B\A:

  (K1) Min(Q-a) = {b} union Min(A')      as sets
  (K2) Min(Q-b) = {a} union Min(B')
  (K3) Min(A') = empty  =>  b < every element of R   (so Q-a = point (+) R)
  (K4) Min(A') = Min(B') = {one element}  =>  K2's hypothesis is met
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F

bad = {k: 0 for k in ("K1", "K2", "K3", "K4")}
cnt = dict(posets=0, two_min=0, A_empty=0, B_empty=0, both_single=0)
for n in range(3, 10):
    for rows in W.read_bin(W.LVL.format(n), n):
        cnt["posets"] += 1
        mn = [i for i in range(n) if rows[i] == 0]
        if len(mn) != 2:
            continue
        cnt["two_min"] += 1
        a, b = mn
        R = [x for x in range(n) if x not in (a, b)]
        up = F.closure_up(rows)
        def upin(x, S):
            return [y for y in S if up[x] >> y & 1]
        A = upin(a, R); B = upin(b, R)
        Ap = [x for x in A if x not in B]; Bp = [x for x in B if x not in A]
        def mins(S):
            Sset = set(S)
            return sorted(x for x in S
                          if all(y not in Sset for y in range(n) if up[y] >> x & 1))
        minAp = mins(Ap); minBp = mins(Bp)
        # (K1): minimal elements of Q-a  =  {b} union Min(A')
        predsQa = {}
        for x in R:
            ps = [y for y in range(n) if up[y] >> x & 1 and y != a]
            predsQa[x] = ps
        minQa = sorted([b] + [x for x in R if not predsQa[x]])
        if minQa != sorted([b] + minAp):
            bad["K1"] += 1
        predsQb = {}
        for x in R:
            ps = [y for y in range(n) if up[y] >> x & 1 and y != b]
            predsQb[x] = ps
        minQb = sorted([a] + [x for x in R if not predsQb[x]])
        if minQb != sorted([a] + minBp):
            bad["K2"] += 1
        if not minAp:
            cnt["A_empty"] += 1
            if any(not (up[b] >> x & 1) for x in R):
                bad["K3"] += 1
        if not minBp:
            cnt["B_empty"] += 1
        if len(minAp) == 1 and len(minBp) == 1:
            cnt["both_single"] += 1
    print("n=%d done %s bad=%s" % (n, cnt, bad), flush=True)
print("STATS", cnt)
print("FAILURES", bad)

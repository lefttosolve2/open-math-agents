"""Desk 12 -- W12 ct: extended CT-drift family census on the tower-C class.

Family (desk-11 profile, extended): C = ordinal-sum tower of blocks • (1),
K2 (2), V3 (3) with |C| <= maxC; D = chain x_1<...<x_k, k <= maxK; every
monotone attachment t.  n = |P| = k + |C| (cap NCAP).

Counters (all must be 0):
  Y1  inc/Gap identity (desk-5 Thm 2.2)
  Y2  WA lemma:  N_Q = sum_r N_r  AND  mu = sum_r inc_r  AND m1 = sum_r(3N_r-inc_r)
  Y3  CT-drift law (all families):  N_Q < mu/3  =>  exists r>=1: 3N_r < inc_r
       (Lemma 12.9, no IH);  and  (BP)+(3N_P-e>0) => m1>0 ; (BP)+(2e-3N_P>0) => m2>0
  Y4  overshoot census: pairs with sub-1/3 peel terms where
       sum_{r>=1}(inc_r - 3N_r) > 3N_P - e  (the Lemma 12.10 scope violation)
  Y5  same on the mirror side (sub-2/3 terms vs 2e - 3N_P)
Usage: python w12_ct.py [maxC] [maxK] [ncap]
"""
import sys, json, time, os
from functools import lru_cache
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w9_anti2 import sub
from w10_chain2 import le_all
from w11_ct import tower_rows, compositions, labelings, build_P, block_of, rel_set
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
_cache = {}


def pc(rows):
    v = _cache.get(rows)
    if v is None:
        v = F.pair_counts_fast(rows)
        _cache[rows] = v
    return v


def main(maxC=8, maxK=5, NCAP=10):
    tw = time.time()
    R = dict(posets=0, pairs=0, band_pairs=0, interior=0, bp_pairs=0,
             Y1_fail=0, Y2_fail=0, Y3_fail=0, Y4_fail=0, Y5_fail=0,
             y3_faces=[], y4_faces=[], y5_faces=[],
             lamP_endpoint=0, lamP_interior=0, washed_out=0, minmargin=10**9,
             g1_families=0)
    for m in range(1, maxC + 1):
        for comp in compositions(m):
            rowsC, blocks = tower_rows(comp)
            for k in range(1, maxK + 1):
                if m + k > NCAP:
                    continue
                for t in labelings(blocks, k):
                    R["posets"] += 1
                    rows = build_P(k, rowsC, t)
                    n = k + m
                    full = (1 << n) - 1
                    C = full ^ ((1 << k) - 1)
                    LEv, up = le_all(rows)
                    inc = [LEv[full ^ ((1 << r) - 1)] for r in range(k + 1)]
                    eP = inc[0]
                    M = sum(inc)
                    Q = W.insert_below(rows, C)
                    Qt, QN, _, _ = pc(Q)
                    _, PN, _, _ = pc(rows)
                    if Qt != M:
                        R["Y1_fail"] += 1
                    # per-level sub-poset pair counts
                    subN = []
                    for r in range(1, k + 1):
                        mask = full ^ ((1 << r) - 1)
                        sr = sub(rows, mask)
                        keep = [i for i in range(n) if mask >> i & 1]
                        pos = {e2: q for q, e2 in enumerate(keep)}
                        eS, NS, _, _ = pc(sr)
                        if eS != inc[r]:
                            R["Y1_fail"] += 1
                        subN.append((NS, pos))
                    relP = rel_set(rows)
                    for a in range(k, n):
                        for b in range(a + 1, n):
                            if (a, b) in relP or (b, a) in relP:
                                continue
                            R["pairs"] += 1
                            Nq, Np = QN[a][b], PN[a][b]
                            Ns = [Np] + [NS[pos_a := None] and 0 for _ in []]
                            Ns = [Np]
                            for NS, pos in subN:
                                Ns.append(NS[pos[a]][pos[b]])
                            m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                            terms = [3 * Ns[r] - inc[r] for r in range(k + 1)]
                            if Nq != sum(Ns) or sum(terms) != m1:
                                R["Y2_fail"] += 1
                            band = m1 > 0 and m2 > 0
                            if band:
                                R["band_pairs"] += 1
                                R["minmargin"] = min(R["minmargin"],
                                                     min(m1, m2))
                            interior = 3 * Np > eP and 3 * Np < 2 * eP
                            if interior:
                                R["lamP_interior"] += 1
                            else:
                                R["lamP_endpoint"] += 1
                            bp = all(3 * Ns[r] >= inc[r] and 3 * Ns[r] <= 2 * inc[r]
                                     for r in range(1, k + 1))
                            if bp:
                                R["bp_pairs"] += 1
                            # Y3: CT-drift law (no IH) -- r=0 term included
                            if 3 * Nq < M and not any(3 * Ns[r] < inc[r]
                                                      for r in range(0, k + 1)):
                                R["Y3_fail"] += 1
                                if len(R["y3_faces"]) < 10:
                                    R["y3_faces"].append(
                                        (n, comp, k, list(t), a, b, Np, Nq,
                                         M, eP, inc, Ns, list(rows)))
                            if 3 * Nq > 2 * M and not any(3 * Ns[r] > 2 * inc[r]
                                                         for r in range(0, k + 1)):
                                R["Y3_fail"] += 1
                                if len(R["y3_faces"]) < 10:
                                    R["y3_faces"].append(
                                        (n, comp, k, list(t), a, b, Np, Nq,
                                         M, eP, inc, Ns, list(rows)))
                            # Y4/Y5: overshoot scope (interior lamP)
                            NE1 = sum(inc[r] - 3 * Ns[r]
                                      for r in range(1, k + 1)
                                      if 3 * Ns[r] < inc[r])
                            NE2 = sum(3 * Ns[r] - 2 * inc[r]
                                      for r in range(1, k + 1)
                                      if 3 * Ns[r] > 2 * inc[r])
                            if interior:
                                R["interior"] += 1
                                if NE1 > 3 * Np - eP:
                                    R["Y4_fail"] += 1
                                    if len(R["y4_faces"]) < 10:
                                        R["y4_faces"].append(
                                            (n, comp, k, list(t), a, b, Np,
                                             Nq, M, eP, inc, Ns, NE1, list(rows)))
                                if NE2 > 2 * eP - 3 * Np:
                                    R["Y5_fail"] += 1
                                    if len(R["y5_faces"]) < 10:
                                        R["y5_faces"].append(
                                            (n, comp, k, list(t), a, b, Np,
                                             Nq, M, eP, inc, Ns, NE2, list(rows)))
                            if band and (m1 <= 0 or m2 <= 0):
                                R["washed_out"] += 1
    print(json.dumps(R, indent=1, default=str))
    print("elapsed %.2f s  door %d" % (time.time() - tw, int(time.time())))
    json.dump(R, open(os.path.join(OUT, "w12-ct-%d%d.json" % (maxC, maxK)), "w"),
              default=str)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8,
         int(sys.argv[2]) if len(sys.argv) > 2 else 5,
         int(sys.argv[3]) if len(sys.argv) > 3 else 10)

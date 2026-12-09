"""Desk 12 -- W12 probe2: naive-tight family windows: distribution by k and
e/mu pattern (regime-law accounting)."""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w10_chain2 import le_all
from w11_ct import tower_rows, compositions, labelings, build_P
from fractions import Fraction as FR

hist = {}
khist = {}
ex = []
for m in range(1, 8):
    for comp in compositions(m):
        rowsC, blocks = tower_rows(comp)
        for k in range(1, 5):
            if m + k > 10:
                continue
            for t in labelings(blocks, k):
                rows = build_P(k, rowsC, t)
                n = k + m
                full = (1 << n) - 1
                C = full ^ ((1 << k) - 1)
                LEv, up = le_all(rows)
                inc = [LEv[full ^ ((1 << r) - 1)] for r in range(k + 1)]
                eP, M = inc[0], sum(inc)
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, ip, ipr, _ = F.fast_has_interior(Q)
                if not naive:
                    continue
                khist[k] = khist.get(k, 0) + 1
                pat = str(FR(eP, M))
                hist[(k, pat)] = hist.get((k, pat), 0) + 1
                if k >= 2 and pat not in ("1/3", "2/3", "1"):
                    if len(ex) < 6:
                        ex.append((n, comp, k, list(t), eP, inc, M,
                                   list(rows)))
print("naive by k:", json.dumps(khist))
print("naive by (k, e/mu):", json.dumps({"%d %s" % (a, b): c
                                          for (a, b), c in sorted(
                                              hist.items(),
                                              key=lambda x: (x[0][0],
                                                            str(x[0][1])))},
                                         indent=0))
for e in ex:
    print("EX", json.dumps(e))
print("door", int(time.time()))

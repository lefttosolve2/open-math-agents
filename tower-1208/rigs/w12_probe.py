"""Desk 12 -- W12 probe: naive-tight family windows with k=1 and e/mu != 2/3.
Print the first few with full data (regime-law check)."""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w10_chain2 import le_all
from w11_ct import tower_rows, compositions, labelings, build_P
from fractions import Fraction as FR

out = []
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
                if 3 * eP != 2 * M and 3 * eP != M:
                    out.append((n, comp, k, list(t), eP, inc, M,
                                str(FR(eP, M)), list(rows)))
                    if len(out) >= 12:
                        break
            if len(out) >= 12:
                break
        if len(out) >= 12:
            break
    if len(out) >= 12:
        break
print("count (first 12):", len(out))
for o in out[:8]:
    print(json.dumps(o))
print("door", int(time.time()))

"""Desk 12 -- W12 probe3: the equal-thirds chain2 windows.
Family: every naive-tight tower-C window with k=2 must satisfy
  e = inc1 = inc2 = mu/3  AND  lambda_r = lambda_P = lambda_C for every
  incomparable C-pair (zero drift)  AND  m1 = 3(3 N_P - e), m2 = 3(2e - 3 N_P).
Prints violations + the verified-window/pair counts.
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w10_chain2 import le_all
from w9_anti2 import sub
from w11_ct import tower_rows, compositions, labelings, build_P, rel_set
from fractions import Fraction as FR

viol = []
nw = 0
npair = 0
for m in range(1, 9):
    for comp in compositions(m):
        rowsC, blocks = tower_rows(comp)
        eC, NC, _, _ = F.pair_counts_fast(rowsC)
        for k in range(1, 6):
            if m + k > 11:
                continue
            for t in labelings(blocks, k):
                if k != 2:
                    continue
                rows = build_P(k, rowsC, t)
                n = k + m
                full = (1 << n) - 1
                C = full ^ ((1 << k) - 1)
                LEv, up = le_all(rows)
                inc = [LEv[full ^ ((1 << r) - 1)] for r in range(k + 1)]
                eP, M = inc[0], sum(inc)
                if not (3 * eP == M and 3 * inc[1] == M and 3 * inc[2] == M):
                    continue
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, ip, ipr, _ = F.fast_has_interior(Q)
                if not naive:
                    continue
                nw += 1
                _, PN, _, _ = F.pair_counts_fast(rows)
                relP = rel_set(rows)
                posC = {e2: q for q, e2 in
                        enumerate([i for i in range(n) if C >> i & 1])}
                for a in range(k, n):
                    for b in range(a + 1, n):
                        if (a, b) in relP or (b, a) in relP:
                            continue
                        npair += 1
                        Np, Nq = PN[a][b], QN[a][b]
                        Nc = NC[posC[a]][posC[b]]
                        m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                        ok = (Np == Nc and m1 == 3 * (3 * Np - eP)
                              and m2 == 3 * (2 * eP - 3 * Np))
                        if not ok:
                            if len(viol) < 10:
                                viol.append((n, comp, k, list(t), a, b, Np,
                                             Nc, Nq, eP, M, m1, m2,
                                             list(rows)))
print("naive equal-thirds windows:", nw, " pairs:", npair,
      " violations:", len(viol))
for v in viol:
    print("VIOL", json.dumps(v))
print("door", int(time.time()))

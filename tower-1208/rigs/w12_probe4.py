"""Desk 12 -- W12 probe4: real equal-thirds chain2 windows (Thm 12.12 ii).
For every star-sieved chain window |P| <= 8 with k = 2 and Q naive-tight:
  verify  e = inc1 = inc2 = mu/3,  lambda_P = lambda_C for every incomparable
  C-pair,  m1 = 3(3N_P - e), m2 = 3(2e - 3N_P),  and no interior pair exists.
"""
import sys, json, time, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w9_chain2 import chain_mseq
from w7_shape import is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
viol = []
wins = 0
pairs = 0
interior = 0
for n in range(3, 9):
    path = W.LVL.format(n)
    import os
    if not os.path.exists(path):
        continue
    data = open(path, "rb").read()
    rec = 2 * n
    for off in range(0, (len(data) // rec) * rec, rec):
        rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
        s = prep(rows)
        full, idl, mu, upc, eP = (s["full"], s["idl"], s["mu"], s["upc"],
                                  s["eP"])
        up = F.closure_up(rows)
        LEv = None
        for D in idl:
            if pop(D) != 2 or not is_chain(D, rows, up):
                continue
            M = mu[D]
            sv = True
            for r in [i for i in range(n) if D >> i & 1]:
                if in_band(mu[D & ~upc[r]], M):
                    sv = False
                    break
            if not sv:
                continue
            C = full ^ D
            if not C:
                continue
            chain, mm = chain_mseq(rows, D, mu)
            if len(chain) != 2:
                continue
            if LEv is None:
                LEv, _ = le_all(rows)
            inc = [LEv[full], LEv[full ^ (1 << chain[0])],
                   LEv[full & ~(1 << chain[0]) & ~(1 << chain[1])]]
            if not (3 * inc[0] == sum(inc) == 3 * inc[1] == 3 * inc[2]):
                continue
            Q = W.insert_below(rows, C)
            Qt, QN, _, _ = F.pair_counts_fast(Q)
            _, PN, _, _ = F.pair_counts_fast(rows)
            rowsC = sub(rows, C)
            eC, NC, _, _ = F.pair_counts_fast(rowsC)
            posC = {e2: q for q, e2 in
                    enumerate([i for i in range(n) if C >> i & 1])}
            naive, ip, ipr, _ = F.fast_has_interior(Q)
            if not naive:
                continue
            wins += 1
            rel = set()
            for i in range(n):
                r = rows[i]
                while r:
                    b = r & -r
                    rel.add((b.bit_length() - 1, i))
                    r ^= b
            for x in range(n):
                if not (C >> x & 1):
                    continue
                for y in range(x + 1, n):
                    if not (C >> y & 1):
                        continue
                    if (x, y) in rel or (y, x) in rel:
                        continue
                    pairs += 1
                    Np, Nq, Nc = PN[x][y], QN[x][y], NC[posC[x]][posC[y]]
                    m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                    if 3 * Np > eP and 3 * Np < 2 * eP:
                        interior += 1
                    ok = (Np == Nc and Nq == 3 * Np
                          and m1 == 3 * (3 * Np - eP)
                          and m2 == 3 * (2 * eP - 3 * Np))
                    if not ok and len(viol) < 8:
                        viol.append((n, list(rows), bin(D), eP, inc, M,
                                     (x, y), Np, Nc, Nq, m1, m2))
print("equal-thirds naive chain2 windows:", wins, " C-pairs:", pairs,
      " interior pairs:", interior, " violations:", len(viol))
for v in viol:
    print("VIOL", json.dumps(v, default=str))
print("door", int(time.time()))

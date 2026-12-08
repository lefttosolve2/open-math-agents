"""Desk 12 -- W12 reg2: star-sieve REGIME/QUANTIZATION law on REAL posets.

Enumerates all star-sieved chain windows |P| <= N (desk-10 enumeration) and
checks the desk-12 theorems on real faces:
  regime   : naive-tight Q  =>  e/mu not in (1/3,2/3)   (Thm 12.11a)
  k3naive  : naive-tight Q  =>  k <= 2                  (Thm 12.11b)
  k2shape  : naive-tight Q, k=2  =>  e = inc1 = inc2 = mu/3   (Thm 12.11c)
  ct2      : every C-pair with 1/3<lamP<2/3 in ANY window:
             NOT (3N_Q == mu or 3N_Q == 2mu)  [washed-out census = 0]
             and for naive-tight Q: m1>0 and m2>0 (CT-drift census)
Usage: python w12_reg2.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w9_chain2 import chain_mseq
from w7_shape import is_chain, in_band
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=9):
    tw = time.time()
    R = dict(windows=0, naiveQ=0, pairs=0, interior=0, killers=0,
             regime_fail=[], k3_naive=[], k2_shape_fail=[],
             washed_all=[], washed_nqt=0, washed_count=0, minmargin=10**9,
             starpass=0, inc_fail=0, equal_thirds=0,
             interior_naive=0, killers_naive=0, k1_naive=0, k2_naive=0)
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        nrec = len(data) // rec
        for off in range(0, nrec * rec, rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = (s["full"], s["idl"], s["mu"], s["upc"],
                                      s["eP"])
            up = F.closure_up(rows)
            LEv = None
            for D in idl:
                if pop(D) < 1 or not is_chain(D, rows, up):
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
                R["starpass"] += 1
                chain, mm = chain_mseq(rows, D, mu)
                k = len(chain)
                if LEv is None:
                    LEv, _ = le_all(rows)
                inc = []
                J = 0
                for t in range(k + 1):
                    if t:
                        J |= 1 << chain[t - 1]
                    inc.append(LEv[full ^ J])
                if inc[0] != eP or sum(inc[1:]) != M - eP:
                    R["inc_fail"] += 1
                    continue
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                _, PN, _, _ = F.pair_counts_fast(rows)
                naive, interior_q, _, _ = F.fast_has_interior(Q)
                R["windows"] += 1
                if naive:
                    R["naiveQ"] += 1
                    rowsC = sub(rows, C)
                    eC, NC, _, _ = F.pair_counts_fast(rowsC)
                    posC = {e2: q for q, e2 in
                            enumerate([i for i in range(n) if C >> i & 1])}
                    if in_band(eP, M):
                        if len(R["regime_fail"]) < 10:
                            R["regime_fail"].append(
                                (n, list(rows), bin(D), eP, M, k))
                    if k >= 3:
                        if len(R["k3_naive"]) < 10:
                            R["k3_naive"].append(
                                (n, list(rows), bin(D), eP, inc, M))
                    if k == 2:
                        if not (3 * eP == M and 3 * inc[1] == M
                                and 3 * inc[2] == M):
                            if len(R["k2_shape_fail"]) < 10:
                                R["k2_shape_fail"].append(
                                    (n, list(rows), bin(D), eP, inc, M))
                        else:
                            R["equal_thirds"] += 1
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
                        R["pairs"] += 1
                        Np, Nq = PN[x][y], QN[x][y]
                        if not (3 * Np > eP and 3 * Np < 2 * eP):
                            continue
                        R["interior"] += 1
                        m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                        if m1 > 0 and m2 > 0:
                            R["killers"] += 1
                            R["minmargin"] = min(R["minmargin"],
                                                 min(m1, m2))
                        elif naive:
                            R["washed_nqt"] += 1
                        if 3 * Nq == M or 3 * Nq == 2 * M:
                            if len(R["washed_all"]) < 20:
                                R["washed_all"].append(
                                    (n, list(rows), bin(D), (x, y), Np, Nq,
                                     eP, M, k, naive))
    print(json.dumps({k2: (len(v) if isinstance(v, list) else v)
                      for k2, v in R.items()}, indent=1))
    for key in ("regime_fail", "k3_naive", "k2_shape_fail", "washed_all"):
        print(key, json.dumps(R[key][:8], default=str))
    json.dump(R, open(os.path.join(OUT, "w12-reg2-%d.json" % N), "w"),
              default=str)
    print("elapsed %.1f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

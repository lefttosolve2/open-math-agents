"""Desk 12 -- W12 pt: point-window + chain2-window laws on REAL posets.

All star-sieved chain windows |P| <= N with Q naive-tight:
  k=1 : e == 2mu/3 and inc1 == e/2 (law); interior C-pairs washed out
        (3Nq in {mu, 2mu}) -> face count (expect 0)
  k=2 : e == inc1 == inc2 == mu/3 (law); lambda_P == lambda_C for every
        incomparable C-pair (zero drift, expect 0 fails); interior pairs
        (expect 0: the pair is a band pair in Q -> not naive)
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

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=8):
    tw = time.time()
    R = dict(k1_windows=0, k1_law_fail=[], k1_pairs=0, k1_washed=[],
             k2_windows=0, k2_law_fail=[], k2_pairs=0, k2_drift_fail=[],
             k2_interior=[], k3_naive=0, k4_naive=0)
    for n in range(3, N + 1):
        path = W.LVL.format(n)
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
            rel = None
            for D in idl:
                if pop(D) < 1 or not is_chain(D, rows, up):
                    continue
                M = mu[D]
                ok = True
                for r in [i for i in range(n) if D >> i & 1]:
                    if in_band(mu[D & ~upc[r]], M):
                        ok = False
                        break
                if not ok:
                    continue
                C = full ^ D
                if not C:
                    continue
                chain, mm = chain_mseq(rows, D, mu)
                k = len(chain)
                if k > 2:
                    continue
                if LEv is None:
                    LEv, _ = le_all(rows)
                inc = []
                J = 0
                for t in range(k + 1):
                    if t:
                        J |= 1 << chain[t - 1]
                    inc.append(LEv[full ^ J])
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, ip, ipr, _ = F.fast_has_interior(Q)
                if not naive:
                    continue
                if rel is None:
                    rel = set()
                    for i in range(n):
                        r = rows[i]
                        while r:
                            b = r & -r
                            rel.add((b.bit_length() - 1, i))
                            r ^= b
                _, PN, _, _ = F.pair_counts_fast(rows)
                rowsC = sub(rows, C)
                eC, NC, _, _ = F.pair_counts_fast(rowsC)
                posC = {e2: q for q, e2 in
                        enumerate([i for i in range(n) if C >> i & 1])}
                if k == 1:
                    R["k1_windows"] += 1
                    if not (3 * eP == 2 * M and 2 * inc[1] == eP):
                        if len(R["k1_law_fail"]) < 8:
                            R["k1_law_fail"].append(
                                (n, list(rows), bin(D), eP, inc, M))
                    for x in range(n):
                        if not (C >> x & 1):
                            continue
                        for y in range(x + 1, n):
                            if not (C >> y & 1):
                                continue
                            if (x, y) in rel or (y, x) in rel:
                                continue
                            R["k1_pairs"] += 1
                            Np, Nq = PN[x][y], QN[x][y]
                            if 3 * Np > eP and 3 * Np < 2 * eP and \
                                    (3 * Nq == M or 3 * Nq == 2 * M):
                                if len(R["k1_washed"]) < 8:
                                    R["k1_washed"].append(
                                        (n, list(rows), bin(D), (x, y), Np,
                                         Nq, eP, M, inc[1]))
                else:
                    R["k2_windows"] += 1
                    if not (3 * eP == M and 3 * inc[1] == M and
                            3 * inc[2] == M):
                        if len(R["k2_law_fail"]) < 8:
                            R["k2_law_fail"].append(
                                (n, list(rows), bin(D), eP, inc, M))
                    for x in range(n):
                        if not (C >> x & 1):
                            continue
                        for y in range(x + 1, n):
                            if not (C >> y & 1):
                                continue
                            if (x, y) in rel or (y, x) in rel:
                                continue
                            R["k2_pairs"] += 1
                            Np = PN[x][y]
                            Nc = NC[posC[x]][posC[y]]
                            Nq = QN[x][y]
                            if Np != Nc:
                                if len(R["k2_drift_fail"]) < 8:
                                    R["k2_drift_fail"].append(
                                        (n, list(rows), bin(D), (x, y), Np,
                                         Nc, eP, eC, M))
                            if 3 * Np > eP and 3 * Np < 2 * eP:
                                if len(R["k2_interior"]) < 8:
                                    R["k2_interior"].append(
                                        (n, list(rows), bin(D), (x, y), Np,
                                         Nq, eP, M))
    print(json.dumps({k2: (len(v) if isinstance(v, list) else v)
                      for k2, v in R.items()}, indent=1))
    for key in ("k1_law_fail", "k1_washed", "k2_law_fail", "k2_drift_fail",
                "k2_interior"):
        print(key, json.dumps(R[key][:6], default=str))
    json.dump(R, open(os.path.join(OUT, "w12-pt-%d.json" % N), "w"),
              default=str)
    print("elapsed %.1f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

"""Desk 12 -- W12 ct2: star-sieve regime law + full CT-drift on the tower family.

Tower-C family (desk-11 generator). For every window:
  regime  : Q naive-tight  =>  s_r/mt in {1/3, 2/3, 1} for every r in 0..k-1
            (s_r = inc_0+..+inc_r = mt * lambda_Q(z, x_{r+1}), star formula)
            counters: regime_fail (open-band prefix), k3_naive (naive & k>=3),
            k2_shape (naive & k=2 & not equal-thirds)
  ct2     : EVERY C-pair with 1/3 < lamP < 2/3 (naive windows AND all windows):
            m1 > 0 and m2 > 0.  Counters: ct2_fail_nqt (naive-tight windows,
            the axiom's scope), ct2_fail_all (all windows -- expect 0 = the
            family form of the axiom), washed (interior -> endpoint) census.
Usage: python w12_ct2.py [maxC] [maxK] [ncap]
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w9_anti2 import sub
from w10_chain2 import le_all
from w11_ct import tower_rows, compositions, labelings, build_P, rel_set
from w11_faces import tower_decomp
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
    R = dict(windows=0, naiveQ=0, pairs=0, interior=0,
             regime_fail=0, regime_not_endpoint=0, k3_naive=[], k2_shape_fail=[],
             ct2_fail_nqt=[], ct2_fail_all=[], washed=0, killers=0,
             minmargin=10**9, equal_thirds=0, k1_e23=0, k1_e13=0)
    for m in range(1, maxC + 1):
        for comp in compositions(m):
            rowsC, blocks = tower_rows(comp)
            for k in range(1, maxK + 1):
                if m + k > NCAP:
                    continue
                for t in labelings(blocks, k):
                    rows = build_P(k, rowsC, t)
                    n = k + m
                    full = (1 << n) - 1
                    D = (1 << k) - 1
                    C = full ^ D
                    LEv, up = le_all(rows)
                    inc = [LEv[full ^ ((1 << r) - 1)] for r in range(k + 1)]
                    eP = inc[0]
                    M = sum(inc)
                    Q = W.insert_below(rows, C)
                    Qt, QN, _, _ = F.pair_counts_fast(Q)
                    naiveQ, ip, ipr, _ = F.fast_has_interior(Q)
                    R["windows"] += 1
                    if naiveQ:
                        R["naiveQ"] += 1
                        R["naive_k"] = R.get("naive_k", {})
                        R["naive_k"][k] = R["naive_k"].get(k, 0) + 1
                        # regime law on prefixes
                        s = 0
                        for r in range(k):
                            s += inc[r]
                            if 3 * s > M and 3 * s < 2 * M:
                                R["regime_fail"] += 1
                            elif 3 * s != M and 3 * s != 2 * M:
                                R["regime_not_endpoint"] += 1
                        if k >= 3:
                            if len(R["k3_naive"]) < 10:
                                R["k3_naive"].append(
                                    (n, comp, k, list(t), eP, M, list(rows)))
                        if k == 2 and not (eP * 3 == M and inc[1] * 3 == M):
                            if len(R["k2_shape_fail"]) < 10:
                                R["k2_shape_fail"].append(
                                    (n, comp, k, list(t), eP, inc, M,
                                     list(rows)))
                        if k == 2 and eP * 3 == M and inc[1] * 3 == M:
                            R["equal_thirds"] += 1
                        if k == 1:
                            if eP * 3 == 2 * M:
                                R["k1_e23"] += 1
                            elif eP * 3 == M:
                                R["k1_e13"] += 1
                    _, PN, _, _ = F.pair_counts_fast(rows)
                    relP = rel_set(rows)
                    for a in range(k, n):
                        for b in range(a + 1, n):
                            if (a, b) in relP or (b, a) in relP:
                                continue
                            R["pairs"] += 1
                            Np, Nq = PN[a][b], QN[a][b]
                            if not (3 * Np > eP and 3 * Np < 2 * eP):
                                continue
                            R["interior"] += 1
                            m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                            if m1 > 0 and m2 > 0:
                                R["killers"] += 1
                                R["minmargin"] = min(R["minmargin"],
                                                     min(m1, m2))
                            else:
                                R["washed"] += 1
                                rec = (n, comp, k, list(t), a, b, Np, Nq, m1,
                                       m2, eP, M, list(rows), bin(D))
                                if len(R["ct2_fail_all"]) < 20:
                                    R["ct2_fail_all"].append(rec)
                                if naiveQ and len(R["ct2_fail_nqt"]) < 20:
                                    R["ct2_fail_nqt"].append(rec)
    print(json.dumps({k2: (len(v) if isinstance(v, list) else v)
                      for k2, v in R.items()
                      if not isinstance(v, dict) or k2 == "naive_k"},
                     indent=1, default=str))
    print("k3_naive:", json.dumps(R["k3_naive"][:5], default=str))
    print("k2_shape_fail:", json.dumps(R["k2_shape_fail"][:5], default=str))
    print("ct2_fail_all:", json.dumps(R["ct2_fail_all"][:5], default=str))
    json.dump(R, open(os.path.join(OUT, "w12-ct2-%d%d.json" % (maxC, maxK)), "w"),
              default=str)
    print("elapsed %.1f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8,
         int(sys.argv[2]) if len(sys.argv) > 2 else 5,
         int(sys.argv[3]) if len(sys.argv) > 3 else 10)

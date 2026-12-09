"""Desk 10 -- W7: lemma census for the memo's new all-n lemmas.

  L10.1 isolated-point legidity:   d isolated in P, d perp c  =>
         N_P(c<d) >= LEs(P\d) >= LEs(P\{d,c})
  L10.2 prefix-peel legidity:      y perp x  =>
         N_P(y<x) >= LEs(down(y)) * LEs(P \ down(y) \ {x})
  L10.3 chain-prefix injection:    r <= j-1  =>
         N_{P\I_r}(x_j<c) >= LEs(P\I_j\c)
  L10.5 twin-pair kill:            rows[x]=rows[y], up[x]=up[y], x perp y
         =>  N_Q(x,y) = LEs(Q)/2  (exact)  and  3N is strictly between LEs(Q)
             and 2 LEs(Q).
Censuses: all exit pairs of all star-sieved anti2 windows |P|<=7 (2,934 windows);
all candidate pairs of all star-sieved chain windows |P|<=9 (36,152 pairs);
all twin pairs in all star-sieved windows |P|<=9.
Usage: python w10_lem.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w9_chain2 import chain_mseq
from w10_chain2 import le_all

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=9):
    t0 = time.time()
    R = dict(anti2_pairs=0, l101_fail=[], l102_fail=[],
             chain_pairs=0, chain_pair_levels=0, l103_fail=[],
             twins=0, twin_band=0, twin_half=0, twin_fail=[],
             anti2_windows=0, chain_windows=0)
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        for off in range(0, len(data), rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            LEv = None
            PN = None
            sncache = {}
            for D in idl:
                kk = pop(D)
                if kk < 2:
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
                anti2 = kk == 2 and not ((up[[i for i in range(n)
                                            if D >> i & 1][0]]
                                          >> [i for i in range(n)
                                              if D >> i & 1][1] & 1)
                                         or (up[[i for i in range(n)
                                                if D >> i & 1][1]]
                                            >> [i for i in range(n)
                                                if D >> i & 1][0] & 1))
                isch = kk >= 3 and is_chain(D, rows, up)
                if not (anti2 or isch):
                    continue
                R["anti2_windows" if anti2 else "chain_windows"] += 1
                if LEv is None:
                    LEv, _ = le_all(rows)
                if PN is None:
                    _, PN, _, _ = F.pair_counts_fast(rows)
                if anti2 and n <= 7:
                    el = [i for i in range(n) if D >> i & 1]
                    for d in el:
                        for cc in range(n):
                            if not (C >> cc & 1):
                                continue
                            if (up[d] >> cc & 1) or (up[cc] >> d & 1):
                                continue
                            R["anti2_pairs"] += 1
                            L = LEv[full & ~((1 << d) | (1 << cc))]
                            Ncd = PN[cc][d]
                            if rows[d] == 0 and up[d] == 0:
                                if not (Ncd >= LEv[full & ~(1 << d)] >= L):
                                    if len(R["l101_fail"]) < 12:
                                        R["l101_fail"].append(
                                            (n, list(rows), bin(D), d, cc,
                                             Ncd, LEv[full & ~(1 << d)], L))
                            dn = rows[cc]
                            peel = LEv[dn] * LEv[full & ~dn & ~(1 << cc)]
                            if Ncd < peel:
                                if len(R["l102_fail"]) < 12:
                                    R["l102_fail"].append(
                                        (n, list(rows), bin(D), d, cc, Ncd, peel))
                if isch:
                    chain, mm = chain_mseq(rows, D, mu)
                    k = len(chain)
                    for j, d in enumerate(chain):
                        for c in range(n):
                            if not (C >> c & 1):
                                continue
                            if (up[d] >> c & 1) or (up[c] >> d & 1):
                                continue
                            R["chain_pairs"] += 1
                            target = LEv[(full
                                           & ~sum(1 << y for y in chain[:j + 1]))]
                            for r in range(j):
                                mask = full ^ sum(1 << y for y in chain[:r])
                                if mask not in sncache:
                                    sr = sub(rows, mask)
                                    keep = [i for i in range(n)
                                            if mask >> i & 1]
                                    pos = {e: t for t, e in enumerate(keep)}
                                    _, SN, _, _ = F.pair_counts_fast(sr)
                                    sncache[mask] = (SN, pos)
                                SN, pos = sncache[mask]
                                v = SN[pos[d]][pos[c]]
                                R["chain_pair_levels"] += 1
                                if v < target:
                                    if len(R["l103_fail"]) < 12:
                                        R["l103_fail"].append(
                                            (n, list(rows), bin(D), r, j, c,
                                             v, target))
                # twin census on C
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                for x in range(n):
                    if not (C >> x & 1):
                        continue
                    for y in range(x + 1, n):
                        if not (C >> y & 1):
                            continue
                        if (up[x] >> y & 1) or (up[y] >> x & 1):
                            continue
                        if rows[x] == rows[y] and up[x] == up[y]:
                            R["twins"] += 1
                            if QN[x][y] * 2 == Qt:
                                R["twin_half"] += 1
                            if 3 * QN[x][y] > Qt and 3 * QN[x][y] < 2 * Qt:
                                R["twin_band"] += 1
                            else:
                                if len(R["twin_fail"]) < 12:
                                    R["twin_fail"].append(
                                        (n, list(rows), bin(D), x, y,
                                         QN[x][y], Qt))
        print("level %d done: %s s" % (n, round(time.time() - t0, 1)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    for key in ("l101_fail", "l102_fail", "l103_fail", "twin_fail"):
        print(key + ":", json.dumps(R[key][:8], default=str))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w10-lem-%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

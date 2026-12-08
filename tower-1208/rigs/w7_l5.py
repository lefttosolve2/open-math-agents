"""Desk 7 -- W6: L5 audit (anti2 windows, case B): for every star-sieved
D = {a perp b}, C != 0, |P| <= 7, and every c in C with c perp a (and perp b):
  (1) N_P(c<a) >= A   [a inserted at end-gap in every extension of P\a]
  (2) N_{P\\b}(a<c) >= e(C)
  (3) lambda_Q(a,c) <= 1 - sigma(a) + (e - A + B - ec)/mu   [mixture upper bound]
  (4) lambda_Q(a,c) >= 1 - sigma(a)                          [mixture lower bound]
count violations (expect 0).
Usage: python w7_l5.py [N]
"""
import sys, json, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from fractions import Fraction as FR
from w5_sweep3 import prep
from w7_shape import d_shape, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=7):
    res = dict(pairs=0, v1=0, v2=0, v3=0, v4=0, band_ab=0, sieved=0)
    for n in range(2, N + 1):
        data = open(W.LVL.format(n), "rb").read()
        rec = 2 * n
        for off in range(0, len(data), rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            for D in idl:
                if bin(D).count("1") != 2:
                    continue
                if d_shape(rows, D, up) != "antichain2":
                    continue
                C = full ^ D
                if not C:
                    continue
                M = mu[D]
                el = [i for i in range(n) if D >> i & 1]
                a, b = el
                sv = True
                for r in el:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                if not sv:
                    continue
                # case B: both stars > 2/3
                sa, sb = mu[D & ~upc[a]], mu[D & ~upc[b]]
                if 3 * sa <= 2 * M or 3 * sb <= 2 * M:
                    continue
                Q = W.insert_below(rows, C)
                Tq, qN, _, _ = F.pair_counts_fast(Q)
                Tp, Np = W.pair_counts(rows)
                Pma = tuple(rows[i] & ~(1 << a) if i != a else 0 for i in range(n))
                # induced subposets: reindex P\a and P\b
                def induced(mask):
                    keep = [i for i in range(n) if mask >> i & 1]
                    idx = {x: k for k, x in enumerate(keep)}
                    rws = tuple(sum((rows[x] >> z & 1) << idx[z] for z in keep)
                                for x in keep)
                    return rws, keep, idx
                rma, kma, ima = induced(full ^ (1 << a))
                rmb, kmb, imb = induced(full ^ (1 << b))
                Tma, Nma = W.pair_counts(rma)
                Tmb, Nmb = W.pair_counts(rmb)
                Pmab, kmab, imab = induced(full ^ (1 << a) ^ (1 << b))
                eC = F.e_of_filters(rows, [full ^ J for J in idl])[C]
                Tmab, Nmab = W.pair_counts(Pmab)
                A = mu[1 << a] - mu[0]
                B = mu[1 << b] - mu[0]
                e = eP
                for c in [i for i in range(n) if C >> i & 1]:
                    for (x, y) in ((a, c), (b, c)):
                        if (up[x] >> y & 1) or (up[y] >> x & 1):
                            continue  # comparable
                        res["pairs"] += 1
                        # (1) N_P(c<a) >= A
                        if Np[c][x] < A:
                            res["v1"] += 1
                        # (2) N_{P\{a,b}}(x<c) >= eC
                        if x in imab and c in imab:
                            if Nmab[imab[x]][imab[c]] < eC:
                                res["v2"] += 1
                        # (3)(4) lambda_Q(x,c) bounds
                        lam = FR(qN[x][c], Tq)
                        sg = FR(mu[D & ~upc[x]], M)
                        lo = 1 - sg
                        hi = 1 - sg + FR(e - A + (B if x == a else A) - eC, M)
                        if lam < lo:
                            res["v4"] += 1
                        if lam > hi:
                            res["v3"] += 1
                        if in_band(qN[x][c], Tq):
                            res["band_ab"] += 1
                        else:
                            res["sieved"] += 1
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(OUT, "w7-l5.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

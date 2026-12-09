"""Desk 7 -- W4: covariance audit on CC-class kills (chain/anti2 windows whose
first band pair of Q lies in C^2). For each such (P,D) at |P| <= 7:
  * enumerate LE(P), compute gamma_D(L)
  * exact Cov(gamma, 1[c1<c2]) over Unif LE(P)
  * verify desk-5 Thm 2.6 identity: lam_Q(c1,c2) - lam_P(c1,c2) = Cov*e/(e+Gamma)
  * check lam_P is a boundary value (1/3 or 2/3) and the tilt is INWARD (strict)
  * record Cov == 0 cases (residue R1 candidates) with full data
Usage: python w7_cov.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from fractions import Fraction as FR
from w5_sweep3 import prep
from w7_shape import d_shape, is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=7):
    res = dict(cc_cases=0, cov_pos=0, cov_neg=0, cov_zero=0, ident_fail=0,
               inward=0, not_inward=[], zero_examples=[], boundary_fail=0)
    for n in range(2, N + 1):
        data = open(W.LVL.format(n), "rb").read()
        rec = 2 * n
        for off in range(0, len(data), rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            for D in idl:
                k = bin(D).count("1")
                if k < 2:
                    continue
                sh = d_shape(rows, D, up)
                if sh == "chain2":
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
                Q = W.insert_below(rows, C)
                Tq, qN, _, _ = F.pair_counts_fast(Q)
                Tp, Np = W.pair_counts(rows)
                rel = set()
                for i in range(n + 1):
                    r = Q[i]
                    while r:
                        b = r & -r
                        rel.add((b.bit_length() - 1, i))
                        r ^= b
                first = None
                for x in range(n + 1):
                    for y in range(x + 1, n + 1):
                        if (x, y) in rel or (y, x) in rel:
                            continue
                        if in_band(qN[x][y], Tq):
                            xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                            yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                            if xd == "C" and yd == "C":
                                first = (x, y)
                            break
                    if first:
                        break
                if not first:
                    continue
                c1, c2 = first
                res["cc_cases"] += 1
                LE = W.lin_exts(rows)
                gam = []
                ind1 = []
                for L in LE:
                    g = 0
                    for x in L:
                        if D >> x & 1:
                            g += 1
                        else:
                            break
                    gam.append(g)
                    pos = {x: i for i, x in enumerate(L)}
                    ind1.append(1 if pos[c1] < pos[c2] else 0)
                E = len(LE)
                cov = sum(g * i for g, i in zip(gam, ind1)) / E - (sum(gam) / E) * (sum(ind1) / E)
                cov = FR(cov).limit_denominator(10**9)
                Gam = M - eP
                lamQ = FR(qN[c1][c2], Tq)
                lamP = FR(Np[c1][c2], Tp)
                rhs = FR(cov.numerator, cov.denominator) * FR(eP, eP + Gam) if cov else FR(0)
                if lamQ - lamP != rhs:
                    res["ident_fail"] += 1
                if cov > 0:
                    res["cov_pos"] += 1
                elif cov < 0:
                    res["cov_neg"] += 1
                else:
                    res["cov_zero"] += 1
                    if len(res["zero_examples"]) < 10:
                        res["zero_examples"].append((n, rows, bin(D), c1, c2,
                                                     str(lamP), str(lamQ)))
                if lamP in (FR(1, 3), FR(2, 3)):
                    if min(lamQ, 1 - lamQ) > 0 and lamQ > lamP - 1e-9:
                        pass
                    lo, hi = (FR(1, 3), FR(2, 3))
                    if lamP == FR(1, 3) and lamQ > lamP and lamQ < hi:
                        res["inward"] += 1
                    elif lamP == FR(2, 3) and lamQ < lamP and lamQ > lo:
                        res["inward"] += 1
                    else:
                        if len(res["not_inward"]) < 10:
                            res["not_inward"].append((n, rows, bin(D), c1, c2,
                                                      str(lamP), str(lamQ)))
                else:
                    res["boundary_fail"] += 1
    print(json.dumps(res, indent=1, default=str))
    json.dump(res, open(os.path.join(OUT, "w7-cov.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

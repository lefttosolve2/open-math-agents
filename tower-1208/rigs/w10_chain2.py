"""Desk 10 -- W3: R2.chain-cc / R2.chain-delta full-LE-vector rig.

le_all(rows): LEs(S) for EVERY induced subposet S (mask) by the maximal-element
DP, 2^n * n operations -- the LE-count-vector certifier (hand-off §8.3) in full.

For the star-sieved chain window D = x_1<...<x_k, C != 0, I_r prefix ideal,
inc_r = LE(P\I_r), m = inc_0, mu = sum inc_r:

  (band)   census: pair (x_j,c) with mu/3 < N_Q(x_j,c) < 2mu/3        [kill]
  (minC)   band pair with c minimal in C                              [desk-9 route]
  (UHC)    desk-8 §1(3) equivalence:  N_Q(w,c) < 2m  <=>  U(c) := sum_{r<k}
           LE(P\I_r\c) > m.  Measured per band pair; margin U(c) - m.
  (LOinj)  chain-prefix injection (Lemma C1, all n):
           N_{P\I_r}(x_j<c) >= LE(P\I_r\{x_j,c}) for all r <= j-1
           =>  N_Q(x_j,c) >= sum_{r<j} LE(P\I_r\{x_j,c}) + sum_{r>=j} inc_r
  (CLONE)  P' = clone-of-top(w):  star?, band?, Min(C') band?,
           transport P'->P (reverse heredity) tested by
              N_{P'}(w',c) band in Q'  vs  N_P(w,c) band in Q
Census: windows, band, minC, delta(=band & !minC), UHC-covered, LO-covered,
        clone-covered, survivors.
Usage: python w10_chain2.py [N] [cap10]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w8_clone import clone_w
from w9_chain2 import chain_mseq

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def le_all(rows):
    """LEs of every induced subposet: list indexed by mask."""
    n = len(rows)
    size = 1 << n
    LEv = [0] * size
    LEv[0] = 1
    # maximal in S: up[x] & S == 0  (x in S)
    up = F.closure_up(rows)
    for S in range(1, size):
        t = 0
        m = S
        while m:
            b = m & -m
            x = b.bit_length() - 1
            m ^= b
            if up[x] & S == 0:
                t += LEv[S ^ b]
        LEv[S] = t
    return LEv, up


def main(N=9, cap10=0, clonecap=400):
    t0 = time.time()
    R = dict(chain3=0, starpass=0, lower=0, upper=0, naive=0,
             bandwin=0, bandwin_minC=0, delta=0,
             delta_UHC=0, delta_LO=0, delta_clone=0, delta_clone_tried=0,
             bandpairs=0, minUHC=10 ** 9, minLO=10 ** 9, maxLOfail=0,
             minE1=10 ** 9, minE2=10 ** 9,
             per_level={}, uhc_fail=[], lo_fail=[], delta_faces=[],
             clone_tried=0, clone_band=0, clone_minC_band=0,
             clone_transport_ok=0, clone_transport_fail=[],
             seed_faces=[])
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        nrec = len(data) // rec
        if n >= 10 and cap10:
            nrec = min(nrec, cap10)
        lvl = dict(chain3=0, sp=0, band=0, minC=0, delta=0, dUHC=0, dLO=0,
                   dclone=0)
        for off in range(0, nrec * rec, rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            LEv = None
            for D in idl:
                kk = pop(D)
                if kk < 3 or not is_chain(D, rows, up):
                    continue
                R["chain3"] += 1
                lvl["chain3"] += 1
                M = mu[D]
                sv = True
                for r in [i for i in range(n) if D >> i & 1]:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                R["starpass"] += 1
                lvl["sp"] += 1
                C = full ^ D
                if not C:
                    continue
                chain, mm = chain_mseq(rows, D, mu)
                k = len(chain)
                m = mm[0]
                lower = m * 3 <= M
                R["lower" if lower else "upper"] += 1
                if LEv is None:
                    LEv, upx = le_all(rows)
                inc = []
                J = 0
                for t in range(k + 1):
                    if t:
                        J |= 1 << chain[t - 1]
                    inc.append(LEv[full ^ J])
                w = chain[-1]
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
                if naive:
                    R["naive"] += 1
                    print("CHAIN-NAIVE", n, rows, bin(D), mm, flush=True)
                band = []
                for j, d in enumerate(chain):
                    for c in range(n):
                        if not (C >> c & 1):
                            continue
                        if (up[d] >> c & 1) or (up[c] >> d & 1):
                            continue
                        Ns = QN[d][c]
                        if not (3 * Ns > M and 3 * Ns < 2 * M):
                            continue
                        # UHC: U(c) = sum_{r<k} LE(P\I_r\c)
                        U = 0
                        JJ = 0
                        for r in range(k):
                            if r:
                                JJ |= 1 << chain[r - 1]
                            U += LEv[full ^ JJ ^ (1 << c)]
                        # LO injection lower bound
                        LO = 0
                        JJ = 0
                        for r in range(j):
                            if r:
                                JJ |= 1 << chain[r - 1]
                            LO += LEv[(full ^ JJ) & ~((1 << d) | (1 << c))]
                        LO += sum(inc[r] for r in range(j, k + 1))
                        band.append(dict(j=j, c=c, N=Ns,
                                         minC=(rows[c] & C == 0),
                                         U=U, LO=LO,
                                         e1=3 * Ns - M, e2=2 * M - 3 * Ns))
                if not band:
                    continue
                R["bandpairs"] += len(band)
                R["bandwin"] += 1
                lvl["band"] += 1
                for x in band:
                    if x["LO"] > x["N"]:
                        R["maxLOfail"] += 1
                    R["minE1"] = min(R["minE1"], x["e1"])
                    R["minE2"] = min(R["minE2"], x["e2"])
                    R["minUHC"] = min(R["minUHC"], x["U"] - m)
                    R["minLO"] = min(R["minLO"], 3 * x["LO"] - M)
                minC = any(x["minC"] for x in band)
                if minC:
                    R["bandwin_minC"] += 1
                    lvl["minC"] += 1
                delta = not minC
                if delta:
                    R["delta"] += 1
                    lvl["delta"] += 1
                    uhc = any(x["U"] > m for x in band)
                    lo = any(3 * x["LO"] > M for x in band)
                    if uhc:
                        R["delta_UHC"] += 1
                        lvl["dUHC"] += 1
                    if lo:
                        R["delta_LO"] += 1
                        lvl["dLO"] += 1
                    # clone route (small windows only, light)
                    if n <= 8 and R["delta_clone_tried"] < clonecap:
                        R["delta_clone_tried"] += 1
                        R["clone_tried"] += 1
                        P2, ci = clone_w(rows, w)
                        s2 = prep(P2)
                        up2 = F.closure_up(P2)
                        full2 = s2["full"]
                        LE2, _ = le_all(P2)
                        M2 = s2["mu"][D]
                        sv2 = all(not in_band(s2["mu"][D & ~s2["upc"][r]], M2)
                                  for r in [i for i in range(n + 1)
                                            if D >> i & 1])
                        if sv2:
                            R["clone_band"] += 1
                            ch2, mm2 = chain_mseq(P2, D, s2["mu"])
                            m2 = mm2[0]
                            Q2 = W.insert_below(P2, full2 ^ D)
                            nv2, int2, T2, qn2 = F.fast_has_interior(
                                Q2, want_pairs=True)
                            ok = False
                            minc2 = False
                            for j2, d2 in enumerate(ch2):
                                for c2 in range(n + 1):
                                    if not ((full2 ^ D) >> c2 & 1):
                                        continue
                                    if (up2[d2] >> c2 & 1) or (up2[c2] >> d2 & 1):
                                        continue
                                    Ns2 = qn2[d2][c2]
                                    if 3 * Ns2 > T2 and 3 * Ns2 < 2 * T2:
                                        ok = True
                                        if P2[c2] & (full2 ^ D) == 0:
                                            minc2 = True
                            if ok:
                                R["clone_minC_band"] += 1 if minc2 else 0
                                if minc2:
                                    R["delta_clone"] += 1
                                    lvl["dclone"] += 1
                                    if len(R["delta_faces"]) < 20:
                                        R["delta_faces"].append(
                                            (n, list(rows), bin(D), mm,
                                             [(x["j"], x["c"], x["N"], x["U"])
                                              for x in band[:3]],
                                             mm2, minc2))
        R["per_level"][str(n)] = lvl
        print("level %d done: %s s %s" % (n, round(time.time() - t0, 1),
                                          json.dumps(lvl)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    print("delta_faces (clone-covered):")
    for x in R["delta_faces"][:8]:
        print("  ", json.dumps(x, default=str))
    print("per_level:", json.dumps(R["per_level"]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w10-chain2-%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
         int(sys.argv[2]) if len(sys.argv) > 2 else 0)

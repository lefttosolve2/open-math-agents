"""Desk 10 -- W2: R2.chain certification rig (chain-prefix + legidity injections).

For a star-sieved chain window D = x_1<...<x_k (k>=3), C != 0, prefix ideals I_r,
inc_r = LEs(P\I_r), m = inc_0 = inc_1 (lower branch; upper branch uses the same
band test on N_Q), the gap-enumeration identity (desk 9 Thm 4.1, all n) is

    N_Q(x_j,c) = sum_{r<j} N_{P\I_r}(x_j<c)  +  sum_{r>=j} inc_r .

PROVED injections (all n, this desk, Lemma C1/C2 below) give certified bounds

  LO:  N_{P\I_r}(x_j<c) >= LE_r := LEs((P\I_r)\{x_j,c})      for every r <= j-1
       (chain-prefix injection: prepend x_{r+1},...,x_{j-1}, insert x_j right
        after them, then the extension of (P\I_r)\{x_j,c})
  UP:  N_{P\I_r}(c<x_j)  >= LE_r   provided  c minimal in P\I_r   (c-first)
                                     OR      x_j maximal in P\I_r (x_j-last)

so with B_r = LE_r if justified at level r else 0,

  CERT(j,c):  sum_{r<j} LE_r + sum_{r>=j} inc_r        >  m      (lower)
              sum_{r} inc_r - sum_{r<j} B_r            <  2m     (upper)
  is a certified band-kill of the pair (x_j,c).

Census over all star-sieved chain windows |P|<=N (and order-N+1 slice with cap):
  windows, band-landed (census), CERT-landed (proved-injection certified),
  covered by Min(C) pairs (desk-9 route), by the 564-delta class, survivors.
  CLONE route: P' = clone-of-top(w) (w'=clone, in C'); for windows whose CERT
  fails, test CERT on the clone and the transport  N_{P'}(w',x_j) <-> N_P(w,x_j).
Usage: python w10_chain.py [N] [cap10]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w10_cert import les, rel_set
from w8_clone import clone_w
from w9_chain2 import chain_mseq

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def incs(rows, chain, mu):
    """inc_r = LEs(P \ I_r) for all r."""
    n = len(rows)
    full = (1 << n) - 1
    out = []
    J = 0
    for t in range(len(chain) + 1):
        if t:
            J |= 1 << chain[t - 1]
        out.append(les(rows, full ^ J))
    return out


def certify_chain(rows, D, chain, inc, m, M, up):
    """Return (band_landers, cert_landers, minC_cert) lists of pair records."""
    n = len(rows)
    full = (1 << n) - 1
    k = len(chain)
    C = full ^ D
    Q = W.insert_below(rows, C)
    Qt, QN, _, _ = F.pair_counts_fast(Q)
    band, cert = [], []
    for j, d in enumerate(chain):
        for c in range(n):
            if not (C >> c & 1):
                continue
            if (up[d] >> c & 1) or (up[c] >> d & 1):
                continue
            Ns = QN[d][c]
            isband = 3 * Ns > M and 3 * Ns < 2 * M
            LEv, Bv, flags = [], [], []
            for r in range(j):
                mask = full ^ (sum(1 << y for y in chain[:r]))
                LEr = les(rows, mask & ~((1 << d) | (1 << c)))
                # c minimal in P\I_r ?
                cmin = (rows[c] & mask) == 0
                # d = x_j maximal in P\I_r ?
                dmax = (up[d] & mask & ~(1 << d)) == 0
                Jr = les(rows, mask)
                justified = cmin or dmax
                LEv.append((LEr, Jr))
                Bv.append(LEr if justified else 0)
                flags.append((cmin, dmax))
            LO = sum(x[0] for x in LEv) + sum(inc[r] for r in range(j, k + 1))
            UP = sum(inc[r] for r in range(j)) - sum(Bv) \
                + sum(inc[r] for r in range(j, k + 1)) + \
                sum(inc[r] for r in range(j)) * 0
            # total upper: N_Q = sum_{r<j}N(x_j<c) + sum_{r>=j}inc_r
            #            <= sum_{r<j}(inc_r - B_r) + sum_{r>=j} inc_r
            UP = sum(inc[r] - Bv[r] for r in range(j)) + \
                sum(inc[r] for r in range(j, k + 1))
            rec = dict(j=j, c=c, N=Ns, m=m, M=M, LO=LO, UP=UP,
                       cminC=(rows[c] & C == 0), flags=flags,
                       cert=(3 * LO > M and 3 * UP < 2 * M), band=isband)
            if isband:
                band.append(rec)
            if rec["cert"]:
                cert.append(rec)
    return band, cert


def main(N=9, cap10=0):
    t0 = time.time()
    R = dict(chain3=0, starpass=0, lower=0, upper=0, naive=0,
             bandwin=0, certwin=0, certwin_minC=0, delta=0, delta_cert=0,
             delta_clone_cert=0, delta_clone_tried=0,
             noband=[], nocert=[], pairs=0, bandpairs=0, certpairs=0,
             per_level={}, minLO=10 ** 9, minUP=10 ** 9)
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        nrec = len(data) // rec
        if n >= 10 and cap10:
            nrec = min(nrec, cap10)
        lvl = dict(chain3=0, sp=0, band=0, cert=0, delta=0, delta_cert=0)
        for off in range(0, nrec * rec, rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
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
                m = mm[0]
                lower = m * 3 <= M
                R["lower" if lower else "upper"] += 1
                inc = incs(rows, chain, mu)
                Q = W.insert_below(rows, C)
                naive, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
                if naive:
                    R["naive"] += 1
                    print("CHAIN-NAIVE", n, rows, bin(D), mm, flush=True)
                band, cert = certify_chain(rows, D, chain, inc, m, M, up)
                R["pairs"] += len(band)
                R["bandpairs"] += len(band)
                R["certpairs"] += len(cert)
                hasband = len(band) > 0
                hascert = len(cert) > 0
                if hasband:
                    R["bandwin"] += 1
                    lvl["band"] += 1
                if hascert:
                    R["certwin"] += 1
                    lvl["cert"] += 1
                    if any(x["cminC"] for x in cert):
                        R["certwin_minC"] += 1
                delta = hasband and not hascert
                if delta:
                    R["delta"] += 1
                    lvl["delta"] += 1
                    if len(R["nocert"]) < 24:
                        R["nocert"].append((n, list(rows), bin(D), mm, M,
                                            [(x["j"], x["c"], x["N"], x["LO"],
                                              x["UP"], x["flags"])
                                             for x in band[:4]]))
                for x in band:
                    R["minLO"] = min(R["minLO"], 3 * x["LO"] - M)
                    R["minUP"] = min(R["minUP"], 2 * M - 3 * x["UP"])
        R["per_level"][str(n)] = lvl
        print("level %d done: %s s %s" % (n, round(time.time() - t0, 1),
                                          json.dumps(lvl)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    print("nocert samples:")
    for x in R["nocert"][:8]:
        print("  ", json.dumps(x, default=str))
    print("per_level:", json.dumps(R["per_level"]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w10-chain%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
         int(sys.argv[2]) if len(sys.argv) > 2 else 0)

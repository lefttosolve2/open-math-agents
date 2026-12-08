"""Desk 12 -- W12 overshoot anatomy: per-pair term decomposition of the
CT-drift margins on the real faces, focused on the (BP)-violating pairs.

For each CC pair: terms t_r = 3N_r - inc_r (r=0..k, inc_0=e, N_0=N_P).
  m1 = sum t_r ;  t_0 = 3N_P - e  (interior positive term)
  NE = sum of negative terms (the washout push), POS = sum of positive
  slack = m1 / |NE|  (overshoot ratio; CT-drift <=> slack > 1 i.e. m1>0)
Also: indices of sub-1/3 peels, their total weight / mu, prefix-gap index R
  (max r with s_r <= mu/3), and whether the sub-1/3 weight sits in the low prefix.
Usage: python w12_an.py [file ...]
"""
import sys, json, time, os
from math import gcd
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w9_anti2 import sub, pop
from w10_chain2 import le_all
from w9_chain2 import chain_mseq
from fractions import Fraction as FR

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(files):
    rows_out = []
    tw = time.time()
    for fn in files:
        d = json.load(open(os.path.join(OUT, fn)))
        faces = d.get("cc_nontwin_faces", [])
        for fi, face in enumerate(faces):
            n, rows, Dbin, mm, M, bandlist, ccl = face
            rows = tuple(rows)
            D = int(Dbin, 2)
            full = (1 << n) - 1
            C = full ^ D
            s = prep(rows)
            eP = s["eP"]
            Gam = M - eP
            LEv, up = le_all(rows)
            chain, mseq = chain_mseq(rows, D, s["mu"])
            k = len(chain)
            inc = [LEv[full ^ sum(1 << y for y in chain[:r])]
                   for r in range(k + 1)]
            _, PN, _, _ = F.pair_counts_fast(rows)
            Q = W.insert_below(rows, C)
            Qt, QN, _, _ = F.pair_counts_fast(Q)
            subN = []
            for r in range(1, k + 1):
                mask = full ^ sum(1 << y for y in chain[:r])
                sr = sub(rows, mask)
                keep = [i for i in range(n) if mask >> i & 1]
                pos = {e: q for q, e in enumerate(keep)}
                _, NS, _, _ = F.pair_counts_fast(sr)
                subN.append((NS, pos))
            # prefix-gap index
            ss = 0
            Rgap = -1
            for r in range(k + 1):
                ss += inc[r]
                if 3 * ss <= M:
                    Rgap = r
            for (x, y, Nq_face, Mc, rows_eq, up_eq) in ccl:
                Nq, Np = QN[x][y], PN[x][y]
                Ns = [Np] + [NS[pos[x]][pos[y]] for NS, pos in subN]
                terms = [3 * Ns[r] - inc[r] for r in range(k + 1)]
                m1 = 3 * Nq - M
                m2 = 2 * M - 3 * Nq
                NE = sum(t for t in terms if t < 0)
                POS = sum(t for t in terms if t > 0)
                low_idx = [r for r in range(k + 1) if 3 * Ns[r] < inc[r]]
                low_w = sum(inc[r] for r in low_idx)
                lam_r = [FR(Ns[r], inc[r]) for r in range(k + 1)]
                rows_out.append(dict(
                    fn=fn, fi=fi, n=n, rows=list(rows), Dbin=Dbin, M=M,
                    e=eP, Gam=Gam, k=k, pair=[x, y], Np=Np, Nq=Nq,
                    inc=inc, Ns=Ns, terms=terms, m1=m1, m2=m2,
                    t0=terms[0], NE=NE, POS=POS,
                    slack=(m1 / (-NE)) if NE < 0 else None,
                    low_idx=low_idx, low_w=low_w, low_w_frac=str(FR(low_w, M)),
                    Rgap=Rgap, low_in_prefix=all(i <= Rgap for i in low_idx),
                    lam_r=[str(v) for v in lam_r],
                    lamP=str(FR(Np, eP)), minlam=str(min(lam_r)),
                    mseq=list(mseq) if mseq else None,
                    bpl=all(v >= FR(1, 3) for v in lam_r),
                    bph=all(v <= FR(2, 3) for v in lam_r)))
    bpf = [r for r in rows_out if not (r["bpl"] and r["bph"])]
    print("pairs:", len(rows_out), "bp-violating:", len(bpf))
    for r in bpf:
        print(json.dumps({k2: v for k2, v in r.items()
                          if k2 not in ("rows", "inc", "Ns", "terms",
                                        "lam_r", "mseq")}))
        print("   inc", r["inc"], "Ns", r["Ns"], "terms", r["terms"],
              "lam_r", r["lam_r"])
    sl = [r["slack"] for r in rows_out if r["slack"] is not None]
    print("slack (m1/|NE|) over pairs with negative terms: n=%d min=%.4f" %
          (len(sl), min(sl)))
    lw = [FR(int(r["low_w_frac"].split("/")[0]),
             int(r["low_w_frac"].split("/")[1]))
          for r in rows_out if r["low_w"] > 0]
    print("sub-1/3 peel weight fraction: max over pairs =", max(lw),
          "  pairs with low_w/mu > 1/3:",
          sum(1 for v in lw if v > FR(1, 3)))
    print("low_in_prefix (all sub-1/3 peels in low prefix):",
          sum(1 for r in rows_out if r["low_w"] > 0 and r["low_in_prefix"]),
          "/", sum(1 for r in rows_out if r["low_w"] > 0))
    json.dump(rows_out, open(os.path.join(OUT, "w12-an-OUTPUT.json"), "w"),
              default=str)
    print("elapsed %.2f s  door %d" % (time.time() - tw, int(time.time())))


if __name__ == "__main__":
    main(sys.argv[1:] or ["w10-chain3-9.json", "w10-chain3-10.json"])

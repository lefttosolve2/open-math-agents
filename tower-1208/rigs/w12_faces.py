"""Desk 12 -- W12 faces: full CT-drift audit on the REAL R2.chain faces.

For every face (P, D chain window, M=mu) and every CC killer pair (x,y) of Q:
  * peel data  inc_r = LEs(P\\I_r) (inc_0 = e),  N_r = N_{P\\I_r}(c<c')
  * WA lemma   N_Q = sum_r N_r ,  mu = sum_r inc_r  ==>
        lambda_Q = weighted mean of (lambda_0..lambda_k) with weights inc_r > 0
        m1 = sum_r inc_r (3 lambda_r - 1) = sum_r (3 N_r - inc_r)   (integer, exact)
        m2 = sum_r inc_r (2 - 3 lambda_r)
  * coverage classes (desk 11 C2 twin, C6 cert) and CT-drift status m1>0 & m2>0
  * (BP) census: BP_low = all lambda_r >= 1/3 ; BP_high = all lambda_r <= 2/3
  * star-sieve prefix gap: s_r = inc_0+..+inc_r ; R = max{r : s_r <= mu/3}
  * divisibility: g = gcd(m1, m2) = gcd(3 N_Q, mu); gW = gcd(e, inc_1..inc_k);
    per-level terms t_r = 3 N_r - inc_r ; gcd of terms
Usage: python w12_faces.py [file ...]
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
    t0 = time.time()
    R = dict(faces=0, cc_pairs=0, band_pairs=0, covered=0,
             ct_fail=[], wa_fail=0, msum_fail=0,
             bp_low=0, bp_high=0, bp_both=0, bp_low_fail=0, bp_high_fail=0,
             interior=0, interior_ct_ok=0, twin=0, cert=0,
             uncovered=[], gcd_hist={}, gW_hist={}, minmargin=10**9,
             star_gap_fail=0, term_gcd_hist={}, slope=[])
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
            chain, _ = chain_mseq(rows, D, s["mu"])
            k = len(chain)
            inc = [LEv[full ^ sum(1 << y for y in chain[:r])]
                   for r in range(k + 1)]
            if inc[0] != eP or sum(inc[1:]) != Gam:
                R["wa_fail"] += 1
                continue
            _, PN, _, _ = F.pair_counts_fast(rows)
            Q = W.insert_below(rows, C)
            Qt, QN, _, _ = F.pair_counts_fast(Q)
            rowsC = sub(rows, C)
            posC = {e: q for q, e in enumerate([i for i in range(n)
                                                if C >> i & 1])}
            eC, NC, _, _ = F.pair_counts_fast(rowsC)
            subN = []
            for r in range(1, k + 1):
                mask = full ^ sum(1 << y for y in chain[:r])
                sr = sub(rows, mask)
                keep = [i for i in range(n) if mask >> i & 1]
                pos = {e: q for q, e in enumerate(keep)}
                _, NS, _, _ = F.pair_counts_fast(sr)
                subN.append((NS, pos))
            R["faces"] += 1
            for (x, y, Nq_face, Mc, rows_eq, up_eq) in ccl:
                R["cc_pairs"] += 1
                Nq, Np = QN[x][y], PN[x][y]
                Ns = [Np] + [NS[pos[x]][pos[y]] for NS, pos in subN]
                m1, m2 = 3 * Nq - M, 2 * M - 3 * Nq
                if Nq != sum(Ns):
                    R["wa_fail"] += 1          # desk-9 Thm 4.1 identity
                terms = [3 * Ns[r] - inc[r] for r in range(k + 1)]
                if sum(terms) != m1:
                    R["msum_fail"] += 1        # WA integer form
                band = m1 > 0 and m2 > 0
                if band:
                    R["band_pairs"] += 1
                lamP = FR(Np, eP)
                interior = FR(1, 3) < lamP < FR(2, 3)
                if interior:
                    R["interior"] += 1
                lam_r = [FR(Ns[r], inc[r]) for r in range(k + 1)]
                bpl = all(L >= FR(1, 3) for L in lam_r)
                bph = all(L <= FR(2, 3) for L in lam_r)
                if bpl:
                    R["bp_low"] += 1
                else:
                    R["bp_low_fail"] += 1
                if bph:
                    R["bp_high"] += 1
                else:
                    R["bp_high_fail"] += 1
                if bpl and bph:
                    R["bp_both"] += 1
                # star-sieve prefix gap on the face
                sv = sorted(M * 1 for _ in [0])  # placeholder
                ssum = 0
                Ridx = -1
                for r in range(k + 1):
                    ssum += inc[r]
                    if 3 * ssum <= M:
                        Ridx = r
                # star sieve: no prefix s_r in open (M/3, 2M/3) for r<k
                ssum = 0
                for r in range(k):
                    ssum += inc[r]
                    if 3 * ssum > M and 3 * ssum < 2 * M:
                        R["star_gap_fail"] += 1
                # coverage classes
                covered = False
                cls = []
                if lamP == FR(1, 2):
                    R["twin"] += 1
                    covered = True
                    cls.append("twin")
                B1 = B2 = 0
                for r in range(1, k + 1):
                    mask = full ^ sum(1 << y for y in chain[:r])
                    dn1 = rows[x] & mask
                    b1 = LEv[dn1] * LEv[mask & ~dn1 & ~(1 << x) & ~(1 << y)]
                    dn2 = rows[y] & mask
                    b2 = LEv[dn2] * LEv[mask & ~dn2 & ~(1 << x) & ~(1 << y)]
                    for j in range(r + 1, k + 1):
                        mj = full ^ sum(1 << y for y in chain[:j])
                        b1 = max(b1, LEv[mj & ~(1 << y)])
                        b2 = max(b2, LEv[mj & ~(1 << x)])
                    B1 += b1
                    B2 += b2
                cert1 = (3 * Np - eP) + 3 * B1 - Gam
                cert2 = (2 * eP - 3 * Np) + 3 * B2 - Gam
                if cert1 > 0 and cert2 > 0:
                    R["cert"] += 1
                    covered = True
                    cls.append("cert")
                if covered:
                    R["covered"] += 1
                # CT-drift status
                if band != (m1 > 0 and m2 > 0):
                    R["ct_fail"].append((fn, fi, x, y, m1, m2))
                if interior and band:
                    R["interior_ct_ok"] += 1
                g = gcd(abs(m1), abs(m2))
                gW = inc[0]
                for w in inc[1:]:
                    gW = gcd(gW, w)
                gt = 0
                for t in terms:
                    gt = gcd(gt, abs(t))
                R["gcd_hist"][g] = R["gcd_hist"].get(g, 0) + 1
                R["gW_hist"][gW] = R["gW_hist"].get(gW, 0) + 1
                R["term_gcd_hist"][gt] = R["term_gcd_hist"].get(gt, 0) + 1
                R["minmargin"] = min(R["minmargin"], min(m1, m2))
                if not covered:
                    R["uncovered"].append(
                        dict(fn=fn, fi=fi, n=n, rows=list(rows), Dbin=Dbin,
                             M=M, e=eP, Gam=Gam, pair=[x, y], Np=Np, Nq=Nq,
                             lamP=str(lamP), lamC=str(FR(NC[posC[x]][posC[y]],
                                                         eC)),
                             inc=inc, Ns=Ns, lam_r=[str(v) for v in lam_r],
                             bpl=bpl, bph=bph, m1=m1, m2=m2, g=g, gW=gW,
                             gt=gt, terms=terms, Rgap=Ridx,
                             minlam=str(min(lam_r)), maxlam=str(max(lam_r)),
                             rows_eq=rows_eq, up_eq=up_eq, cls=cls))
    print(json.dumps({k2: v for k2, v in R.items()
                      if not isinstance(v, (list, dict))}, indent=1))
    print("bp_low_fail", R["bp_low_fail"], "bp_high_fail", R["bp_high_fail"],
          "bp_both", R["bp_both"], "star_gap_fail", R["star_gap_fail"],
          "wa_fail", R["wa_fail"], "msum_fail", R["msum_fail"],
          "minmargin", R["minmargin"])
    print("gcd(m1,m2) hist:", json.dumps(R["gcd_hist"], sort_keys=True))
    print("gW=gcd(inc) hist:", json.dumps(R["gW_hist"], sort_keys=True))
    print("term-gcd hist:", json.dumps(R["term_gcd_hist"], sort_keys=True))
    print("uncovered count:", len(R["uncovered"]))
    json.dump(R, open(os.path.join(OUT, "w12-faces-OUTPUT.json"), "w"),
              default=str)
    print("elapsed %.2f s" % (time.time() - t0))
    print("door", int(time.time()))


if __name__ == "__main__":
    main(sys.argv[1:] or ["w10-chain3-9.json", "w10-chain3-10.json"])

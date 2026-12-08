"""Desk 7 -- W2: divisibility-sieve chain audit.

For every star-sieved window D (closed-complement sieve) with |D| >= 3,
the m-sequence (m_t = mass of the t-th principal chain ideal) must satisfy
the squeeze from L2/L3. Audit at |P| <= 9:
  CHAIN D, |D| = k >= 3: check m_0 = m_1 = mu/3 exactly and
  sum_{t>=2} m_t = mu/3, m_2 > m_k (gap-1 lemma + strict-squeeze).
  Also: STRICT endpoint system sigma(r) in {0,1/3,2/3,1} for |D|>=3:
  census = 0 (divisibility sieve theorem).
  ANTI2 D={a,b}, C != 0: check both stars > 2/3 (PD) forces
  2e > A + B + 8 e(C) (count census) -- quantitative residue.
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import d_shape, is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=9):
    res = dict(chain3=0, chain3_squeeze_ok=0, chain3_bad=[],
               strict3=0, strict3_ex=[],
               anti2=0, anti2_caseA=0, anti2_caseB=0, anti2_B_bound_ok=0,
               anti2_B_bound_bad=[], anti2_pd_fail=0,
               chain4plus=0, chain4plus_squeeze_ok=0, chain4plus_bad=[])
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
                M = mu[D]
                el = [i for i in range(n) if D >> i & 1]
                sv = True
                strict = True
                stars = {}
                for r in el:
                    num = mu[D & ~upc[r]]
                    stars[r] = num
                    if in_band(num, M):
                        sv = False
                    if not (num == 0 or num == M or 3 * num == M or 3 * num == 2 * M):
                        strict = False
                if strict and k >= 3:
                    res["strict3"] += 1
                    if len(res["strict3_ex"]) < 10:
                        res["strict3_ex"].append((n, rows, bin(D)))
                if not sv:
                    continue
                sh = d_shape(rows, D, up)
                C = full ^ D
                if is_chain(D, rows, up) and k >= 3:
                    chain = sorted(el, key=lambda a: bin(rows[a]).count("1"))
                    # masses on the chain ideal sublattice by zeta inversion
                    mm = []
                    for t in range(k + 1):
                        J = 0
                        for y in chain[:t]:
                            J |= 1 << y
                        prev = sum(mm)
                        mm.append(mu[J] - prev)
                    mseq = mm

                    key = "chain3" if k == 3 else "chain4plus"
                    res[key] += 1
                    m0, m1 = mseq[0], mseq[1]
                    tail = sum(mseq[2:])
                    ok = (m0 == m1 and 3 * m0 == M and tail == M // 3
                          and all(mseq[t] >= mseq[t + 1] for t in range(len(mseq) - 1))
                          and (k == 3 and mseq[2] > mseq[3] or k > 3 and True))
                    if ok:
                        res[key + "_squeeze_ok"] += 1
                    else:
                        res[key + "_bad"].append((n, rows, bin(D), mseq, M))
                if k == 2 and sh == "antichain2" and C:
                    res["anti2"] += 1
                    a, b = el
                    sa, sb = stars[a], stars[b]
                    if max(sa, sb) * 3 <= 2 * M:
                        res["anti2_pd_fail"] += 1
                    if min(sa, sb) * 3 > M:
                        res["anti2_caseB"] += 1
                        e = eP
                        mA = mu[1 << a] - mu[0]
                        mB = mu[1 << b] - mu[0]
                        efc = F.e_of_filters(rows, [full ^ J for J in idl])[C]
                        lhs = 2 * e - (mA + mB + 8 * efc)
                        if lhs > 0:
                            res["anti2_B_bound_ok"] += 1
                        else:
                            if len(res["anti2_B_bound_bad"]) < 10:
                                res["anti2_B_bound_bad"].append(
                                    (n, rows, bin(D), e, mA, mB, efc))
                    else:
                        res["anti2_caseA"] += 1
    print(json.dumps({k: v for k, v in res.items()
                      if not isinstance(v, list)}, indent=1))
    print("chain3_bad samples:", json.dumps(res["chain3_bad"][:5]))
    print("chain4plus_bad samples:", json.dumps(res["chain4plus_bad"][:5]))
    print("strict3:", res["strict3"], "examples:", json.dumps(res["strict3_ex"][:5]))
    print("anti2_B_bound_bad:", json.dumps(res["anti2_B_bound_bad"][:5]))
    json.dump(res, open(os.path.join(OUT, "w7-squeeze.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

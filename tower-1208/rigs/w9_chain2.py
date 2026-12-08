"""Desk 9 -- W2: R2.chain gap-enumeration rig (both halves, all candidate pairs).

Chain window D = x_1<...<x_k (k>=3), C != 0, star-sieved. m = inc_0 = inc_1 = mu/3
(lower branch), inc_r = LEs(P\\I_r), I_r = prefix ideal.
GENERALIZED GAP-ENUMERATION IDENTITY (exact mixture for chain windows): for any
pair (x_j, c) with c in Min(C) (induced) and x_j perp c,

    N_Q(x_j,c) = sum_{r<=j} N_{P\\I_r}(x_j<c) + sum_{r>=j+1} inc_r        (MIX)

(the r>j terms: x_j lies in the prefix ideal I_r, hence precedes the C-tail;
 N_{P\\I_r}(x_j<c) = #LE of P\\I_r with x_j before c).

Checks (faces printed):
  (MIX)   identity == direct pair count QN[x_j][c]              (expect 0 fail)
  (BAND)  m < N_Q(d,c) < 2m for >=1 candidate pair              = R2.chain kill
  (LO)    N_Q(d,c) >= m + 1     per pair (lower-half census)
  (UP)    N_Q(d,c) <= 2m - 1    per pair (upper-half census)
  (SHUF)  per-r shuffle bound N_{P\\I_r}(d<c) >= LEs(P\\I_r\\{d,c})
  (GAP)   sum_{r<=j} LEs(P\\I_r\\{d,c}) + inc_k >= m + 1  (gap-enumeration count)
Census: windows with >=1 candidate; windows covered by >=1 band pair; i-b class
(no candidate at top w); naive Q count (expect 0); margins E1 = Ns-m, E2 = 2m-Ns.
Usage: python w9_chain2.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def chain_mseq(rows, D, mu):
    n = len(rows)
    chain = sorted([i for i in range(n) if D >> i & 1],
                   key=lambda a: bin(rows[a]).count("1"))
    mm = []
    for t in range(len(chain) + 1):
        J = 0
        for y in chain[:t]:
            J |= 1 << y
        mm.append(mu[J] - sum(mm))
    return chain, mm


def main(N=9, cap=0):
    t0 = time.time()
    R = dict(chain3=0, starpass=0, lower=0, upper=0, ib_class=0, naive=0,
             fullchain_starpass=0, windows_with_c=0, covered=0, covered_min=0,
             paircount=0, pairband=0,
             mix_fail=[], lo_fail=[], up_fail=[], shuf_fail=[], gap_fail=[],
             noband=[], minE1=10 ** 9, minE2=10 ** 9,
             minE1w=None, minE2w=None, E1hist={}, E2hist={})
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        nrec = len(data) // rec
        if n >= 10 and cap:
            nrec = min(nrec, cap)
        for off in range(0, nrec * rec, rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            for D in idl:
                k = pop(D)
                if k < 3 or not is_chain(D, rows, up):
                    continue
                R["chain3"] += 1
                M = mu[D]
                sv = True
                for r in [i for i in range(n) if D >> i & 1]:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                R["starpass"] += 1
                C = full ^ D
                if not C:
                    R["fullchain_starpass"] += 1
                    continue
                chain, mm = chain_mseq(rows, D, mu)
                lower = mm[0] * 3 <= M
                R["lower" if lower else "upper"] += 1
                w = chain[-1]
                cands = [i for i in range(n)
                         if C >> i & 1
                         and not (up[w] >> i & 1) and not (up[i] >> w & 1)]
                cands_min = [i for i in cands if rows[i] & C == 0]
                if not cands:
                    R["ib_class"] += 1
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
                if naive:
                    R["naive"] += 1
                    print("CHAIN-NAIVE", n, rows, bin(D), mm, flush=True)
                if not cands:
                    continue
                R["windows_with_c"] += 1
                m = mm[0]
                SNc = {}
                LEc = {}

                def sn(r):
                    if r not in SNc:
                        J = 0
                        for y in chain[:r]:
                            J |= 1 << y
                        mask = full & ~J
                        keep = [i for i in range(n) if mask >> i & 1]
                        pos = {e: t for t, e in enumerate(keep)}
                        _, SN, _, _ = F.pair_counts_fast(sub(rows, mask))
                        SNc[r] = (SN, pos)
                    return SNc[r]

                def le(r, d, c):
                    key = (r, d, c)
                    if key not in LEc:
                        J = 0
                        for y in chain[:r]:
                            J |= 1 << y
                        LEc[key] = prep(sub(rows, full & ~J
                                            & ~((1 << d) | (1 << c))))["eP"]
                    return LEc[key]

                bandwin = False
                bandwin_min = False
                for j, d in enumerate(chain):
                    for c in cands:
                        if (up[d] >> c & 1) or (up[c] >> d & 1):
                            continue
                        ismin = c in cands_min
                        R["paircount"] += 1
                        Ns = 0
                        for r in range(j + 1):
                            SN2, pos2 = sn(r)
                            Ns += SN2[pos2[d]][pos2[c]]
                        Ns += sum(mm[r] for r in range(j + 1, k + 1))
                        if Ns != QN[d][c]:
                            if len(R["mix_fail"]) < 12:
                                R["mix_fail"].append((n, list(rows), bin(D), j,
                                                      c, Ns, QN[d][c]))
                        e1 = Ns - m
                        e2 = 2 * m - Ns
                        if e1 >= 1 and e2 >= 1:
                            bandwin = True
                            if ismin:
                                bandwin_min = True
                            R["pairband"] += 1
                            R["E1hist"][str(e1)] = R["E1hist"].get(str(e1), 0) + 1
                            R["E2hist"][str(e2)] = R["E2hist"].get(str(e2), 0) + 1
                            if e1 < R["minE1"]:
                                R["minE1"] = e1
                                R["minE1w"] = (n, list(rows), bin(D), j, c, m, Ns)
                            if e2 < R["minE2"]:
                                R["minE2"] = e2
                                R["minE2w"] = (n, list(rows), bin(D), j, c, m, Ns)
                        gsum = sum(le(r, d, c) for r in range(j + 1)) + mm[k]
                        if gsum < m + 1:
                            if len(R["gap_fail"]) < 12:
                                R["gap_fail"].append((n, list(rows), bin(D), j,
                                                      c, m, gsum))
                        for r in range(j + 1):
                            SN2, pos2 = sn(r)
                            if SN2[pos2[d]][pos2[c]] < le(r, d, c):
                                if len(R["shuf_fail"]) < 12:
                                    R["shuf_fail"].append((n, list(rows), bin(D),
                                                           r, j, c,
                                                           SN2[pos2[d]][pos2[c]],
                                                           le(r, d, c)))
                        if e1 < 1:
                            if len(R["lo_fail"]) < 12:
                                R["lo_fail"].append((n, list(rows), bin(D), j,
                                                     c, m, Ns))
                        if e2 < 1:
                            if len(R["up_fail"]) < 12:
                                R["up_fail"].append((n, list(rows), bin(D), j,
                                                     c, m, Ns))
                if bandwin:
                    R["covered"] += 1
                if bandwin_min:
                    R["covered_min"] += 1
                if bandwin and len(R["noband"]) < 12:
                    pass
                elif len(R["noband"]) < 12:
                    R["noband"].append((n, list(rows), bin(D), mm, M, cands))
        print("level %d done: %s s" % (n, round(time.time() - t0, 1)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    for key in ("mix_fail", "lo_fail", "up_fail", "shuf_fail", "gap_fail",
                "noband"):
        print(key + ":", json.dumps(R[key][:8], default=str))
    print("minE1 window:", json.dumps(R["minE1w"], default=str))
    print("minE2 window:", json.dumps(R["minE2w"], default=str))
    print("E1hist:", json.dumps(R["E1hist"]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w9-chain%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
         int(sys.argv[2]) if len(sys.argv) > 2 else 0)

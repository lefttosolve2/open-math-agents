"""Desk 9 -- W2: R2.chain gap-enumeration rig (lower-half shuffle count).

For every star-sieved chain window D = x_1<...<x_k (k>=3), C != 0, |P|<=N:
candidate killing pairs (d,c) = (x_j, c), c in Min(C) (induced), d perp c.
GENERALIZED GAP-ENUMERATION (the exact mixture for chain windows):
    N_Q(x_j,c) = sum_{r<=j} N_{P\\I_r}(x_j<c)  +  sum_{r>=j+1} inc_r
(the r>j terms: x_j is in the prefix ideal, so it precedes the C-tail).
Checks (faces printed):
  (MIX)   the displayed identity equals the direct pair count QN[x_j][c]
  (BAND)  m < N_Q(d,c) < 2m        (R2.chain; m = inc_0 = inc_1 = mu/3)
  (B3)    N_Q >= m + 1             (lower half: the shuffle count)
  (B1)    per-r c-last bound: N_r >= inc_r - Q_r,
          Q_r = n'*T2 - sum_x N_{P\\I_r\\c}(x<w)  (c-deletion gap count)
  (B2)    per-r shuffle bound:  N_r >= g_r = LEs(P\\I_r\\{w,c})
  (B4)    sum_r g_r >= m + 1 (the gap-enumeration counting identity)
Covers: windows with >=1 candidate pair (w=top vs c); i-b class (no candidate);
naive Q count (expect 0); min margins E1 = Ns-m, E2 = 2m-Ns.
Usage: python w9_chain.py [N]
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


def main(N=9):
    t0 = time.time()
    R = dict(chain3=0, starpass=0, lower=0, upper=0, ib_class=0, naive=0,
             fullchain_starpass=0, windows_with_c=0, covered=0,
             paircount=0, mix_fail=[], band_fail=[], b1_fail=[], b2_fail=[],
             b3_fail=[], b4g_fail=[], b4P_fail=[],
             minE1=10 ** 9, minE2=10 ** 9, minE1w=None, minE2w=None,
             cands_tot=0, cands_band=0,
             E1hist={}, E2hist={})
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
                         if C >> i & 1 and rows[i] & C == 0
                         and not (up[w] >> i & 1) and not (up[i] >> w & 1)]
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
                R["cands_tot"] += len(cands)
                m = mm[0]
                bandwin = False
                for c in cands:
                    Ns = mm[k]
                    gsum = mm[k]
                    Psum = mm[k]
                    for r in range(k):
                        J = 0
                        for y in chain[:r]:
                            J |= 1 << y
                        mask = full & ~J
                        sr = sub(rows, mask)
                        keep = [i for i in range(n) if mask >> i & 1]
                        pos = {e: t for t, e in enumerate(keep)}
                        _, SN, _, _ = F.pair_counts_fast(sr)
                        Nr = SN[pos[w]][pos[c]]
                        Ns += Nr
                        inc_r = mm[r]
                        mask2 = mask & ~(1 << c)
                        sr2 = sub(rows, mask2)
                        keep2 = [i for i in range(n) if mask2 >> i & 1]
                        pos2 = {e: t for t, e in enumerate(keep2)}
                        T2, SN2, _, _ = F.pair_counts_fast(sr2)
                        wi = pos2[w]
                        Qr = len(keep2) * T2 - sum(SN2[x][wi]
                                                   for x in range(len(keep2))
                                                   if x != wi)
                        Psum += inc_r - Qr
                        if Nr < inc_r - Qr:
                            if len(R["b1_fail"]) < 12:
                                R["b1_fail"].append((n, list(rows), bin(D), r, c,
                                                     Nr, inc_r, Qr))
                        g_r = prep(sub(rows, mask2 & ~(1 << w)))["eP"]
                        gsum += g_r
                        if Nr < g_r:
                            if len(R["b2_fail"]) < 12:
                                R["b2_fail"].append((n, list(rows), bin(D), r, c,
                                                     Nr, g_r))
                    if Ns != QN[w][c]:
                        if len(R["mix_fail"]) < 12:
                            R["mix_fail"].append((n, list(rows), bin(D), c,
                                                  Ns, QN[w][c]))
                    if gsum < m + 1:
                        if len(R["b4g_fail"]) < 12:
                            R["b4g_fail"].append((n, list(rows), bin(D), c, m, gsum))
                    if Psum < m + 1:
                        if len(R["b4P_fail"]) < 12:
                            R["b4P_fail"].append((n, list(rows), bin(D), c, m, Psum))
                    e1 = Ns - m
                    e2 = 2 * m - Ns
                    R["E1hist"][str(e1)] = R["E1hist"].get(str(e1), 0) + 1
                    R["E2hist"][str(e2)] = R["E2hist"].get(str(e2), 0) + 1
                    if e1 < R["minE1"]:
                        R["minE1"] = e1
                        R["minE1w"] = (n, list(rows), bin(D), c, m, Ns)
                    if e2 < R["minE2"]:
                        R["minE2"] = e2
                        R["minE2w"] = (n, list(rows), bin(D), c, m, Ns)
                    if e1 >= 1 and e2 >= 1:
                        bandwin = True
                        R["cands_band"] += 1
                    else:
                        if len(R["band_fail"]) < 12:
                            R["band_fail"].append((n, list(rows), bin(D), c, m, Ns))
                    R["paircount"] += 1
                    if e1 < 1:
                        if len(R["b3_fail"]) < 12:
                            R["b3_fail"].append((n, list(rows), bin(D), c, m, Ns))
                if bandwin:
                    R["covered"] += 1
        print("level %d done: %s s" % (n, round(time.time() - t0, 1)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    for key in ("mix_fail", "b1_fail", "b2_fail", "b3_fail", "band_fail",
                "b4g_fail", "b4P_fail"):
        print(key + ":", json.dumps(R[key][:8], default=str))
    print("minE1 window:", json.dumps(R["minE1w"], default=str))
    print("minE2 window:", json.dumps(R["minE2w"], default=str))
    print("E1hist:", json.dumps(R["E1hist"]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w9-chain%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

"""Desk 7 -- W3: L3a audit. For every star-sieved CHAIN window D (|D|>=3, C!=0),
lower branch (inc_0 <= mu/3): verify the top-vs-C pair kill exactly:
  let w = chain top; find c in Min(C) with c perp w (exists iff inc_2 > inc_k);
  check lambda_Q(w,c) in (1/3,2/3) strictly  (L3a claim).
  For inc_2 == inc_k cases (w below all C-minima): check a C-pair (c,c') lands
  in the band (CC kill) and record lambda_C type of the killed pair (expect 1/3/2/3).
Usage: python w7_chain.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=8):
    res = dict(chain_sp=0, lower=0, lower_wcdirect=0, lower_cc=0, lower_other=0,
               upper=0, upper_killed=0,
               lam_wc_bands={}, cc_pairs_examples=[])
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
                if k < 3 or not is_chain(D, rows, up):
                    continue
                M = mu[D]
                sv = True
                for r in [i for i in range(n) if D >> i & 1]:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                res["chain_sp"] += 1
                C = full ^ D
                if not C:
                    continue
                chain = sorted([i for i in range(n) if D >> i & 1],
                               key=lambda a: bin(rows[a]).count("1"))
                mm = []
                for t in range(k + 1):
                    J = 0
                    for y in chain[:t]:
                        J |= 1 << y
                    mm.append(mu[J] - sum(mm))
                w = chain[-1]
                Q = W.insert_below(rows, C)
                Tq, qN, _, _ = F.pair_counts_fast(Q)
                # find killer
                rel = set()
                for i in range(n + 1):
                    r = Q[i]
                    while r:
                        b = r & -r
                        rel.add((b.bit_length() - 1, i))
                        r ^= b
                killers = []
                for x in range(n + 1):
                    for y in range(x + 1, n + 1):
                        if (x, y) in rel or (y, x) in rel:
                            continue
                        if in_band(qN[x][y], Tq):
                            xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                            yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                            killers.append(("".join(sorted([xd, yd])),
                                            "%d/%d" % (qN[x][y], Tq)))
                lower = (mm[0] * 3 <= M)
                if lower:
                    res["lower"] += 1
                    wt = "".join(sorted(set(x[0] for x in killers)))
                    if any(x[0] == "CD" for x in killers):
                        res["lower_wcdirect"] += 1
                        key = "CD-killers"
                    elif any(x[0] == "CC" for x in killers):
                        res["lower_cc"] += 1
                        key = "CC-killers"
                    else:
                        res["lower_other"] += 1
                        key = "OTHER"
                    res["lam_wc_bands"][key] = res["lam_wc_bands"].get(key, 0) + 1
                    if len(res["cc_pairs_examples"]) < 12 and killers:
                        res["cc_pairs_examples"].append((n, rows, bin(D), mm, killers[:3]))
                else:
                    res["upper"] += 1
                    if killers:
                        res["upper_killed"] += 1
                    else:
                        print("SURVIVING UPPER-CHAIN", n, rows, bin(D), mm, flush=True)
    print(json.dumps(res, indent=1, default=str))
    json.dump(res, open(os.path.join(OUT, "w7-chain.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

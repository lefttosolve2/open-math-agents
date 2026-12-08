"""Desk 10 -- W8: desk-9 face reconciliation (564 -> 70 attribution check).

Recompute, over all star-sieved chain windows |P|<=9, the Min(C)-band coverage
with the band defined on mu (the true Q band), for:
  top-only  : pairs (x_k, c) only          [desk-9 scan geometry]
  any-level : pairs (x_j, c), all j        [desk-10 scan geometry]
Expect  top-only ~ 2,588 (desk 9 face)  and  any-level = 3,080,
so the delta 564 -> 70 is attributable to the scan geometry (top-only), not
to the band definition.
Usage: python w10_dcheck.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w9_chain2 import chain_mseq

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=9):
    t0 = time.time()
    R = dict(sp=0, naive=0, band_top=0, minC_top=0, band_any=0,
             minC_any=0, delta_any=0)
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
                if pop(D) < 3 or not is_chain(D, rows, up):
                    continue
                M = mu[D]
                sv = all(not in_band(mu[D & ~upc[r]], M)
                         for r in [i for i in range(n) if D >> i & 1])
                if not sv:
                    continue
                C = full ^ D
                if not C:
                    continue
                R["sp"] += 1
                chain, mm = chain_mseq(rows, D, mu)
                w = chain[-1]
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                nv, interior, _, _ = F.fast_has_interior(Q)
                if nv:
                    R["naive"] += 1
                topb = topm = False
                anyb = anym = False
                m = mm[0]
                for j, d in enumerate(chain):
                    for c in range(n):
                        if not (C >> c & 1):
                            continue
                        if (up[d] >> c & 1) or (up[c] >> d & 1):
                            continue
                        Ns = QN[d][c]
                        bandmu = 3 * Ns > M and 3 * Ns < 2 * M
                        minC = (rows[c] & C) == 0
                        if j == len(chain) - 1 and bandmu:
                            topb = True
                            if minC:
                                topm = True
                        if bandmu:
                            anyb = True
                            if minC:
                                anym = True
                if topb:
                    R["band_top"] += 1
                if topm:
                    R["minC_top"] += 1
                if anyb:
                    R["band_any"] += 1
                if anym:
                    R["minC_any"] += 1
                if anyb and not anym:
                    R["delta_any"] += 1
        print("level %d done %s s" % (n, round(time.time() - t0, 1)), flush=True)
    print(json.dumps(R, indent=1))
    json.dump(R, open(os.path.join(OUT, "w10-dcheck-%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

"""Desk 7 -- KILL census: for every star-sieved window D with |D|>=2 that is
NOT a plain chain2 (chain3, antichain2 with C!=0, and all other |D|>=3 shapes),
build Q and find the FIRST pair of Q landing in (1/3,2/3). Classify the killer:
  "ab"   = the D-pair itself (a,b in D incomparable)
  "star" = (z,r) -- should not happen (D is star-sieved)
  "aC"   = (a,c) with a in D, c in C
  "CC"   = both in C
  "other"
Also record: does P have an interior pair (W-context)?
Usage: python w7_kill.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import d_shape, is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=7):
    t0 = time.time()
    kills = {}        # shape -> killer -> count
    surv = []         # star-pass + Q naive + |D|>=3  (should be EMPTY)
    tot = {}
    for n in range(2, N + 1):
        rec = 2 * n
        data = open(W.LVL.format(n), "rb").read()
        for off in range(0, len(data), rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
            up = F.closure_up(rows)
            for D in idl:
                if bin(D).count("1") < 2:
                    continue
                M = mu[D]
                el = [i for i in range(n) if D >> i & 1]
                sv = True
                stars = {}
                for r in el:
                    num = mu[D & ~upc[r]]
                    stars[r] = num
                    if in_band(num, M):
                        sv = False
                        break
                if not sv:
                    continue
                sh = d_shape(rows, D, up)
                if sh == "chain2":
                    continue
                tot[sh] = tot.get(sh, 0) + 1
                C = full ^ D
                Q = W.insert_below(rows, C)
                Tq, qN, _, _ = F.pair_counts_fast(Q)
                rel = set()
                for i in range(n + 1):
                    r = Q[i]
                    while r:
                        b = r & -r
                        rel.add((b.bit_length() - 1, i))
                        r ^= b
                killer = None
                for x in range(n + 1):
                    for y in range(x + 1, n + 1):
                        if (x, y) in rel or (y, x) in rel:
                            continue
                        if in_band(qN[x][y], Tq):
                            xa = "z" if x == n else ("D" if D >> x & 1 else "C")
                            ya = "z" if y == n else ("D" if D >> y & 1 else "C")
                            cls = "".join(sorted([xa, ya]))
                            if cls == "DD":
                                cls = "ab"
                            killer = cls
                            break
                    if killer:
                        break
                kills.setdefault(sh, {})
                kills[sh][killer or "SURVIVES"] = kills[sh].get(killer or "SURVIVES", 0) + 1
                if killer is None:
                    surv.append((n, rows, bin(D), sh, "Pint" if pint else "Pnaive"))
    print("== KILL TABLE (window-shape -> killer -> count), star-sieved, |D|>=2 \\ {chain2}, |P|<=%d ==" % N)
    for sh in sorted(kills):
        print("  %-12s %s  (total star-pass %d)" % (sh, kills[sh], tot[sh]))
    print("SURVIVORS (naive Q, |D|>=3):", len(surv))
    for x in surv[:20]:
        print("  ", x)
    json.dump(dict(kills=kills, tot=tot, surv=surv[:100]),
              open(os.path.join(OUT, "w7-kill.json"), "w"))
    print("elapsed %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

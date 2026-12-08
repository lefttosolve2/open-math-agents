"""Desk 8 -- W1: seed-3 rig. STRICT-sieve windows |D|>=3 (all stars in {0,1/3,2/3,1})
at |P| <= 8: the 294 antichain3 survivors of desk 7. Verify each one has an
INTERIOR pair in Q (ab/CD/CC killer) and is not naive. Dump full anatomy:
shape, mu, stars, mass decomposition, killer class + value.
Usage: python w8_seed3.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import d_shape, is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def killers_of(Q, n):
    """all interior (band) pairs of poset Q with class label"""
    Tq, qN, _, _ = F.pair_counts_fast(Q)
    rel = set()
    for i in range(len(Q)):
        r = Q[i]
        while r:
            b = r & -r
            rel.add((b.bit_length() - 1, i))
            r ^= b
    out = []
    for x in range(len(Q)):
        for y in range(x + 1, len(Q)):
            if (x, y) in rel or (y, x) in rel:
                continue
            if in_band(qN[x][y], Tq):
                xd = "D" if x < n and (Q is not None) else "?"
                out.append((x, y, qN[x][y], Tq))
    return Tq, out


def main(N=8):
    t0 = time.time()
    res = dict(strict=0, naive=0, killed=0, survive=[], by_shape={},
               by_starvec={}, killer_class={})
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
                if k < 3:
                    continue
                M = mu[D]
                el = [i for i in range(n) if D >> i & 1]
                strict = True
                svals = []
                for r in el:
                    num = mu[D & ~upc[r]]
                    if not (num == 0 or num == M or 3 * num == M or 3 * num == 2 * M):
                        strict = False
                        break
                    svals.append(num * 3 // M)  # 0,1,2 = 0,1/3,2/3
                if not strict:
                    continue
                res["strict"] += 1
                sh = d_shape(rows, D, up)
                C = full ^ D
                Q = W.insert_below(rows, C)
                naive, interior, Tq, qN = F.fast_has_interior(Q, want_pairs=True)
                res["by_shape"][sh] = res["by_shape"].get(sh, 0) + 1
                if naive:
                    res["naive"] += 1
                    res["survive"].append((n, rows, bin(D), sh, M))
                    print("STRICT-NAIVE", n, rows, bin(D), sh, flush=True)
                else:
                    res["killed"] += 1
                # killer class of first band pair
                cls = "?"
                for (x, y, num, den) in interior[:1]:
                    xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                    yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                    cls = "".join(sorted([xd, yd]))
                res["killer_class"][cls] = res["killer_class"].get(cls, 0) + 1
                key = tuple(sorted(svals))
                res["by_starvec"][str(key)] = res["by_starvec"].get(str(key), 0) + 1
    print(json.dumps({k: v for k, v in res.items()
                      if not isinstance(v, (list, dict))}, indent=1))
    print("by_shape:", json.dumps(res["by_shape"]))
    print("killer_class:", json.dumps(res["killer_class"]))
    print("star-vectors:", json.dumps(res["by_starvec"], indent=1))
    print("survivors:", json.dumps(res["survive"][:10]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(res, open(os.path.join(OUT, "w8-seed3.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

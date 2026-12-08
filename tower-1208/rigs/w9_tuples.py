"""Desk 9 -- W3b: realizable anti2 tuple dump (census of (c,A,B,e) over all
star-sieved anti2 windows |P|<=N, with naive flag + (u,v) + killer class).
Feeds w9_ip.py realizability cross-check.
Usage: python w9_tuples.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import in_band
from w9_anti2 import pop

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def main(N=8):
    t0 = time.time()
    TUP = set()
    rows63 = []
    naive = 0
    cnt = 0
    for n in range(2, N + 1):
        data = open(W.LVL.format(n), "rb").read()
        rec = 2 * n
        for off in range(0, len(data), rec):
            rw = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rw)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rw)
            for D in idl:
                if pop(D) != 2:
                    continue
                el = [i for i in range(n) if D >> i & 1]
                a, b = el
                if (up[a] >> b & 1) or (up[b] >> a & 1):
                    continue
                C = full ^ D
                if not C:
                    continue
                M = mu[D]
                sv = True
                for r in el:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                e = eP
                A = mu[1 << a] - e
                B = mu[1 << b] - e
                nC = pop(C)
                c = (M - e - A - B) // 2
                u = nC + 2 - pop(up[a])
                v = nC + 2 - pop(up[b])
                key = (min(u, v), max(u, v))
                cnt += 1
                TUP.add((c, A, B, e))
                if key == (3, 6):
                    Q = W.insert_below(rw, C)
                    nv, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
                    cls = "?"
                    if interior:
                        x, y = interior[0][0], interior[0][1]
                        xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                        yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                        cls = "".join(sorted([xd, yd]))
                    if nv:
                        naive += 1
                    rows63.append((n, list(rw), bin(D), [u, v], c, e, A, B, cls,
                                    nv))
        print("level %d: %s s" % (n, round(time.time() - t0, 1)), flush=True)
    print("starpass windows:", cnt, "tuples:", len(TUP),
          "(6,3) windows:", len(rows63), "naive(6,3):", naive)
    from collections import Counter
    print("(6,3) killer classes:", json.dumps(Counter(r[8] for r in rows63)))
    json.dump([sorted(TUP), rows63], open(os.path.join(OUT, "w9-tuples.json"), "w"))
    json.dump(sorted(TUP), open(os.path.join(OUT, "w9-ip-tuples.json"), "w"))
    json.dump(rows63, open(os.path.join(OUT, "w9-six3.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

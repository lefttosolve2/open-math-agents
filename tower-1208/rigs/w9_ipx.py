"""Desk 9 -- W3c: realizable-window overlay on the integer-feasible tuples."""
import json, struct, collections, sys, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import in_band
from w9_anti2 import pop
import w9_ip as IP

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"

sols = []
for c in range(1, 9):
    for A in range(c, 41):
        for B in range(c, 41):
            for e in range(max(A + B + 4 * c + 1, (A + B + 8 * c) // 2 + 1), 301):
                if IP.feasible(c, A, B, e):
                    sols.append((c, A, B, e))
                    break
S = set(sols)
print("feasible classes:", len(S))
rows = []
for n in range(2, 9):
    data = open(W.LVL.format(n), "rb").read()
    for off in range(0, len(data), 2 * n):
        rw = tuple(struct.unpack("<%dH" % n, data[off:off + 2 * n]))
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
            if not all(not in_band(mu[D & ~upc[r]], M) for r in el):
                continue
            e = eP
            A = mu[1 << a] - e
            B = mu[1 << b] - e
            c = (M - e - A - B) // 2
            if (c, A, B, e) not in S:
                continue
            Q = W.insert_below(rw, C)
            nv, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
            cls = []
            for (x, y, _, _) in interior:
                xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                k = "".join(sorted([xd, yd]))
                if k == "CD":
                    ci = y if xd == "D" else x
                    k = "CDmin" if rw[ci] == 0 else "CDnon"
                cls.append(k)
            rows.append((n, list(rw), bin(D), (c, A, B, e), "NAIVE" if nv else "",
                         sorted(set(cls))))
print("windows realizing feasible tuples:", len(rows))
print("naive among them:", sum(1 for r in rows if r[4] == "NAIVE"))
cnt = collections.Counter(tuple(r[5]) for r in rows)
for k, v in cnt.most_common():
    print(k, v)
print("samples:")
for r in rows[:10]:
    print(" ", r)
json.dump([sorted(S), rows], open(os.path.join(OUT, "w9-ip-realizable.json"), "w"))

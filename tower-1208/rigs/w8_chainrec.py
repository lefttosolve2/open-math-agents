"""Desk 8 -- W2: chain-window recursion census (seed 1).

Dump EVERY star-sieved chain window |D|>=3 with C != 0 at |P| <= N:
  (n, rows, D, chain, mseq, mu, eC, e=inc0, lower/upper, C-minima,
   killer class + value of first band pair of Q, h-invariant).
Sorted by mu.  Also dump the strict endpoint system (stars in {0,1/3,2/3,1}).
Usage: python w8_chainrec.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import d_shape, is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def band_pairs(Q, n, D):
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
                xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                out.append(["".join(sorted([xd, yd])), qN[x][y], Tq])
    return Tq, out


def main(N=9):
    t0 = time.time()
    rows_out = []
    for n in range(2, N + 1):
        data = open(W.LVL.format(n), "rb").read()
        rec = 2 * n
        for off in range(0, len(data), rec):
            rw = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rw)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rw)
            for D in idl:
                k = bin(D).count("1")
                if k < 3 or not is_chain(D, rw, up):
                    continue
                M = mu[D]
                sv = True
                strict = True
                for r in [i for i in range(n) if D >> i & 1]:
                    num = mu[D & ~upc[r]]
                    if in_band(num, M):
                        sv = False
                        break
                    if not (num == 0 or num == M or 3 * num == M or 3 * num == 2 * M):
                        strict = False
                if not sv:
                    continue
                C = full ^ D
                chain = sorted([i for i in range(n) if D >> i & 1],
                               key=lambda a: bin(rw[a]).count("1"))
                mm = []
                for t in range(k + 1):
                    J = 0
                    for y in chain[:t]:
                        J |= 1 << y
                    mm.append(mu[J] - sum(mm))
                w = chain[-1]
                Q = W.insert_below(rw, C)
                Tq, killers = band_pairs(Q, n, D)
                naive = len(killers) == 0
                cmins = [i for i in range(n) if C >> i & 1 and rw[i] & C == 0]
                # h-invariant: total C-side predecessors of w (strictly below w, in C)
                h = bin(rw[w] & C).count("1")
                rows_out.append(dict(n=n, rows=list(rw), D=bin(D), chain=chain,
                                     mseq=mm, mu=M, eC=mm[-1], lower=(mm[0] * 3 <= M),
                                     strict=strict, k=k, nC=bin(C).count("1"),
                                     nCmin=len(cmins), hC=h,
                                     killers=killers[:4], naive=naive))
    rows_out.sort(key=lambda r: (r["mu"], r["n"]))
    print("chain star-pass windows dumped:", len(rows_out))
    print("naive (survivors!):", sum(1 for r in rows_out if r["naive"]))
    lo = [r for r in rows_out if r["lower"]]
    up = [r for r in rows_out if not r["lower"]]
    print("lower:", len(lo), " upper:", len(up))
    print("strict endpoint:", sum(1 for r in rows_out if r["strict"]))
    print("== LOWER mseq by mu ==")
    seen = {}
    for r in lo:
        seen.setdefault(tuple(r["mseq"]), []).append((r["n"], r["mu"]))
    for key in sorted(seen, key=lambda s: sum(s)):
        print("  ", key, "mu=%d" % sum(key), "n:", sorted(set(x[0] for x in seen[key])))
    print("== UPPER mseq by mu (first 40) ==")
    seenu = {}
    for r in up:
        seenu.setdefault(tuple(r["mseq"]), []).append((r["n"], r["mu"]))
    for i, key in enumerate(sorted(seenu, key=lambda s: sum(s))):
        if i < 40:
            print("  ", key, "mu=%d" % sum(key), "n:", sorted(set(x[0] for x in seenu[key])))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(rows_out, open(os.path.join(OUT, "w8-chainrec.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

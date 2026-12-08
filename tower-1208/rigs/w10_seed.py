"""Desk 10 -- W5: R2.chain-cc scaled-seed family rig.

Family:  S(s) = (3,3,2,1)*s  (mu = 9s, lower branch, m = 3s)  and its clone-image
R(S(s)) = (11,11,8,3)*s.  Order-10 faces from desk 9: s=1680 and s=5040, killed
ONLY at CC pairs.  This rig:
  (A) census every star-sieved chain window |P|<=N whose m-sequence is
      proportional to (3,3,2,1) or (11,11,8,3): record s, n, mu, the band pairs
      by class ((x_j,c) vs CC), the CC band margins.
  (B) SCALED-SEED INDUCTION STEP: for each census window with mseq (3,3,2,1)*s
      apply the clone-of-top  P' = clone(w): check
         - star-sieve survives,
         - mseq' = R(mseq) = (11s,11s,8s,3s),
         - the CC-pair kill transports: band margins (3N-mu, 2mu-3N) scale by s,
      and record the margin table (the induction face).
  (C) explicit ladder  s=1 (n=4) -> clone -> ... up to order N.
Usage: python w10_seed.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w9_chain2 import chain_mseq
from w8_clone import clone_w
from w10_chain2 import le_all

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
SEEDS = [(3, 3, 2, 1), (11, 11, 8, 3)]


def bandpairs(rows, D, mu, up):
    n = len(rows)
    full = (1 << n) - 1
    C = full ^ D
    Q = W.insert_below(rows, C)
    Qt, QN, _, _ = F.pair_counts_fast(Q)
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
            if 3 * QN[x][y] > Qt and 3 * QN[x][y] < 2 * Qt:
                tag = lambda t: ("D" if t < n and D >> t & 1 else
                                 ("z" if t == n else "C"))
                out.append((tag(x) + tag(y), x, y, QN[x][y], Qt,
                            min(3 * QN[x][y] - Qt, 2 * Qt - 3 * QN[x][y])))
    return out


def analyse(rows, D, tag, res, N):
    n = len(rows)
    s = prep(rows)
    full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
    up = F.closure_up(rows)
    M = mu[D]
    chain, mm = chain_mseq(rows, D, mu)
    for seed in SEEDS:
        if len(seed) != len(mm) or not mm[0]:
            continue
        sc, rem = divmod(mm[0], seed[0])
        if rem == 0 and all(mm[t] == seed[t] * sc for t in range(len(mm))):
            bp = bandpairs(rows, D, M, up)
            cls = sorted(set(b[0] for b in bp))
            cc = [b for b in bp if b[0] == "CC"]
            rec = dict(seed=str(seed), s=sc, n=n, mu=M, mseq=mm,
                       classes=str(cls), nband=len(bp),
                       ccmargin=min([b[5] for b in cc]) if cc else None,
                       dcmargin=min([b[5] for b in bp if b[0] != "CC"])
                       if any(b[0] != "CC" for b in bp) else None,
                       rows=list(rows), D=bin(D),
                       cc_pairs=[(b[1], b[2], b[3], b[4]) for b in cc][:4])
            res["family"].append(rec)
            # clone step
            if n + 1 <= N and seed == (3, 3, 2, 1):
                w = chain[-1]
                P2, ci = clone_w(rows, w)
                s2 = prep(P2)
                up2 = F.closure_up(P2)
                M2 = s2["mu"][D]
                sv2 = all(not in_band(s2["mu"][D & ~s2["upc"][r]], M2)
                          for r in [i for i in range(n + 1) if D >> i & 1])
                ch2, mm2 = chain_mseq(P2, D, s2["mu"])
                pred = [11 * sc, 11 * sc, 8 * sc, 3 * sc]
                bp2 = bandpairs(P2, D, M2, up2)
                cls2 = sorted(set(b[0] for b in bp2))
                cc2 = [b for b in bp2 if b[0] == "CC"]
                res["clone_steps"].append(
                    dict(s=sc, n=n, mu=M, mseq=mm, star2=sv2, mseq2=mm2,
                         pred2=pred, match=(mm2 == pred), mu2=M2,
                         classes2=str(cls2),
                         ccmargin2=min([b[5] for b in cc2]) if cc2 else None,
                         naive2=F.fast_has_interior(
                             W.insert_below(P2, s2["full"] ^ D))[0]))
            break


def main(N=9):
    t0 = time.time()
    res = dict(family=[], clone_steps=[], posets=0, starpass=0)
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
                sv = True
                for r in [i for i in range(n) if D >> i & 1]:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                C = full ^ D
                if not C:
                    continue
                res["starpass"] += 1
                analyse(rows, D, "census", res, N)
        print("level %d done: %s s family=%d" % (n, round(time.time() - t0, 1),
                                                 len(res["family"])), flush=True)
    res["posets"] = res["starpass"]
    print(json.dumps({k: v for k, v in res.items()
                      if not isinstance(v, list)}, indent=1))
    print("== family (scaled-seed) faces ==")
    for r in sorted(res["family"], key=lambda x: (x["seed"], x["s"], x["n"])):
        print("  ", r["seed"], "s=%d" % r["s"], "n=%d" % r["n"],
              "mu=%d" % r["mu"], "mseq", r["mseq"], "classes", r["classes"],
              "nband", r["nband"], "ccmargin", r["ccmargin"],
              "dccmargin", r["dcmargin"], "P", r["rows"], "D", r["D"],
              "CCpairs", r["cc_pairs"])
    print("== clone steps (S(s) -> R(S(s))) ==")
    for r in res["clone_steps"]:
        print("  ", json.dumps(r, default=str))
    json.dump(res, open(os.path.join(OUT, "w10-seed-%d.json" % N), "w"))
    print("elapsed %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)

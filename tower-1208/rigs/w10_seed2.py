"""Desk 10 -- W6: R2.chain-cc named-window deep analysis (order 10 faces + ladder).

Direct exact analysis (LE-vector DP + full pair counts) of the named CC-only
windows and of the scaled-seed / clone ladder:

  CC10-A  P=[720,720,640,128,640,128,656,0,128,128] D=0b1010010000
          mseq (5040,5040,3360,1680) = (3,3,2,1)*1680   mu=15120
  CC10-B  P=[592,592,512,512,512,512,528,592,528,0]  D=0b1001010000
          mseq (15120,15120,10080,5040) = (3,3,2,1)*5040  mu=45360
  CC9-A   P=[0,0,209,34,65,2,0,65]  D=0b101010  mseq (224,84,24,4)  mu=336
  CC9-B   P=[0,0,337,34,65,2,0,383,65] D=0b101010 mseq (224,84,24,4) mu=336
  LADDER  clone-of-top ladder from the s=1 seed (3,3,2,1).

For each: every (x_j,c) candidate pair -> N_Q, band flag, certified LO/UP
(desk-10 Lemma C1'/C2/C3 + gap-enumeration); every CC pair -> N_Q, band flag.
Verdict: band pair by class; certificate status; margins.
Usage: python w10_seed2.py
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w9_chain2 import chain_mseq
from w8_clone import clone_w
from w10_chain2 import le_all
from w10_chain3 import certify

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"

FACES = [
    ("CC10-A", [720, 720, 640, 128, 640, 128, 656, 0, 128, 128], 0b1010010000),
    ("CC10-B", [592, 592, 512, 512, 512, 512, 528, 592, 528, 0], 0b1001010000),
    ("CC9-A", [0, 0, 209, 34, 65, 2, 0, 65], 0b101010),
    ("CC9-B", [0, 0, 337, 34, 65, 2, 0, 383, 65], 0b101010),
    ("SEED1", [0, 5, 1, 1], 0b111),
]


def analyse(name, rows, D, deep=True):
    rows = tuple(rows)
    n = len(rows)
    s = prep(rows)
    full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
    up = F.closure_up(rows)
    M = mu[D]
    chain, mm = chain_mseq(rows, D, mu)
    k = len(chain)
    LEv, _ = le_all(rows)
    inc = []
    J = 0
    for t in range(k + 1):
        if t:
            J |= 1 << chain[t - 1]
        inc.append(LEv[full ^ J])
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
    naive, interior, T2, _ = F.fast_has_interior(Q, want_pairs=True)
    out = dict(name=name, n=n, rows=list(rows), D=bin(D), mseq=mm, mu=M,
               inc=inc, star=all(not in_band(mu[D & ~upc[r]], M)
                                 for r in [i for i in range(n) if D >> i & 1]),
               naive=naive, ninterior=len(interior), DC=[], CC=[])
    for j, d in enumerate(chain):
        for c in range(n):
            if not (C >> c & 1):
                continue
            if (up[d] >> c & 1) or (up[c] >> d & 1):
                continue
            Ns = QN[d][c]
            band = 3 * Ns > M and 3 * Ns < 2 * M
            out["DC"].append(dict(j=j, d=d, c=c, N=Ns, band=band,
                                  minC=(rows[c] & C == 0),
                                  margin=min(3 * Ns - M, 2 * M - 3 * Ns)
                                  if band else None))
    for x in range(n):
        if not (C >> x & 1):
            continue
        for y in range(x + 1, n):
            if not (C >> y & 1):
                continue
            if (x, y) in rel or (y, x) in rel:
                continue
            Ns = QN[x][y]
            band = 3 * Ns > M and 3 * Ns < 2 * M
            out["CC"].append(dict(x=x, y=y, N=Ns, band=band,
                                  margin=min(3 * Ns - M, 2 * M - 3 * Ns)
                                  if band else None))
    if deep:
        cands = lambda j, d: [r["c"] for r in out["DC"] if r["j"] == j
                              and r["band"]]
        certs = certify(rows, D, chain, inc, M, LEv, up, cands)
        out["certs"] = [(t["j"], t["c"], t["LO"], t["UP"],
                         3 * t["LO"] > M, 3 * t["UP"] < 2 * M)
                        for t in certs]
    out["bandDC"] = sum(1 for r in out["DC"] if r["band"])
    out["bandCC"] = sum(1 for r in out["CC"] if r["band"])
    return out


def main():
    t0 = time.time()
    res = []
    for (name, rows, D) in FACES:
        o = analyse(name, rows, D)
        print("== %s  n=%d mu=%d mseq=%s star=%s naive=%s bandDC=%d bandCC=%d"
              % (o["name"], o["n"], o["mu"], o["mseq"], o["star"], o["naive"],
                 o["bandDC"], o["bandCC"]), flush=True)
        print("   DC band pairs:", json.dumps(
            [r for r in o["DC"] if r["band"]][:6], default=str))
        print("   CC band pairs:", json.dumps(
            [r for r in o["CC"] if r["band"]][:6], default=str))
        print("   certs (j,c,LO,UP,LO>mu/3,UP<2mu/3):",
              json.dumps(o.get("certs", []), default=str))
        res.append(o)
    # clone ladder of the seed: (3,3,2,1) -> R -> ...
    print("== clone ladder from SEED1 ==")
    rows = tuple(FACES[4][1])
    D = FACES[4][2]
    for step in range(6):
        s = prep(rows)
        up = F.closure_up(rows)
        M = s["mu"][D]
        chain, mm = chain_mseq(rows, D, s["mu"])
        w = chain[-1]
        C = s["full"] ^ D
        Q = W.insert_below(rows, C)
        naive, interior, T2, qn = F.fast_has_interior(Q, want_pairs=True)
        bandDC = 0
        bandCC = 0
        for j, d in enumerate(chain):
            for c in range(len(rows)):
                if not (C >> c & 1):
                    continue
                if (up[d] >> c & 1) or (up[c] >> d & 1):
                    continue
                if 3 * qn[d][c] > T2 and 3 * qn[d][c] < 2 * T2:
                    bandDC += 1
        for x in range(len(rows)):
            if not (C >> x & 1):
                continue
            for y in range(x + 1, len(rows)):
                if not (C >> y & 1):
                    continue
                if 3 * qn[x][y] > T2 and 3 * qn[x][y] < 2 * T2:
                    bandCC += 1
        print("  step %d n=%d mseq=%s mu=%d star=%s naive=%s bandDC=%d bandCC=%d"
              % (step, len(rows), mm, M,
                 all(not in_band(s["mu"][D & ~s["upc"][r]], M)
                     for r in [i for i in range(len(rows)) if D >> i & 1]),
                 naive, bandDC, bandCC), flush=True)
        rows2, ci = clone_w(rows, w)
        rows = rows2
    json.dump(res, open(os.path.join(OUT, "w10-seed2.json"), "w"))
    print("elapsed %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()

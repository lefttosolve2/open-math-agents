"""Desk 8 -- W3: CLONE RECURSION verifier (seed 1 core).

Claim (to verify): for a LOWER-branch star-sieved chain window
(m, m, inc_2, ..., inc_k) with mu = 3m, take P' = P + clone of chain top w
  (new element w' with down-set = down-set of w in P'), window D' = D (same
  chain elements; the clone lands in C).  Then P' has order n+1 and its
  chain-window m-sequence is
     (2m + inc_2,  2m + inc_2,  3*inc_2,  2*inc_3, ..., 2*inc_k)
  with mu' = 3*(2m+inc_2), tail sum = m' (check: 3a + 2(b_3+..+b_k) =? 2m+a),
  star-sieve preserved, and Q' = P' + z is non-naive whenever Q is non-naive
  (clone heredity of the kill).

Applied to (3,3,2,1) mu=9  ->  (8,8,6,2) mu=24   [desk-7 realization ladder]
Applied again:              ->  (22,22,18,4) mu=66
Check the predicted mseq' against the ACTUAL mseq' computed by prep(P').
Usage: python w8_clone.py [N]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def chain_mseq(rows, D, mu, up):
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


def star_sieved(rows, D, mu, upc):
    for r in [i for i in range(len(rows)) if D >> i & 1]:
        if in_band(mu[D & ~upc[r]], mu[D]):
            return False
    return True


def clone_w(rows, w):
    """P' = P + w' with down-set(rows[w]); returns (rows', index of clone)"""
    n = len(rows)
    q = list(rows) + [rows[w]]
    # everything above w gets the clone as a predecessor too:
    #   w' has the same down-set as w, so w' is a copy of w; elements above w
    #   must also be above w': add clone bit to their rows.
    up = F.closure_up(rows)
    for j in range(n):
        if up[w] >> j & 1:
            q[j] |= 1 << n
    return tuple(q), n


def main(N=8):
    res = dict(tested=0, mseq_match=0, mseq_fail=[], star_preserved=0,
               star_fail=[], clone_naive=[], kill_preserved=0,
               ladder=[])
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
                if not star_sieved(rw, D, mu, upc):
                    continue
                C = full ^ D
                if not C:
                    continue
                chain, mm = chain_mseq(rw, D, mu, up)
                if mm[0] * 3 > M:      # upper branch: clone not expected to work
                    continue
                w = chain[-1]
                P2, ci = clone_w(rw, w)
                s2 = prep(P2)
                s2["up"] = F.closure_up(P2)
                D2 = D                       # clone is NOT in D
                M2 = s2["mu"][D2]
                ch2, mm2 = chain_mseq(P2, D2, s2["mu"], s2["up"])
                pred = [2 * mm[0] + mm[2]] * 2 + [3 * mm[2]] + [2 * x for x in mm[3:]]
                res["tested"] += 1
                if mm2 == pred:
                    res["mseq_match"] += 1
                else:
                    if len(res["mseq_fail"]) < 15:
                        res["mseq_fail"].append((n, list(rw), bin(D), mm, mm2, pred))
                if star_sieved(P2, D2, s2["mu"], s2["upc"]):
                    res["star_preserved"] += 1
                elif len(res["star_fail"]) < 15:
                    res["star_fail"].append((n, list(rw), bin(D), mm, mm2))
                Q2 = W.insert_below(P2, (s2["full"]) ^ D2)
                nv2, int2, T2, _ = F.fast_has_interior(Q2, want_pairs=True)
                if nv2:
                    if len(res["clone_naive"]) < 10:
                        res["clone_naive"].append((n, list(rw), bin(D), mm, mm2))
                else:
                    res["kill_preserved"] += 1
    print(json.dumps({k: v for k, v in res.items() if not isinstance(v, list)},
                     indent=1))
    print("mseq_fail:", json.dumps(res["mseq_fail"][:6], default=str))
    print("star_fail:", json.dumps(res["star_fail"][:6], default=str))
    print("clone_naive:", json.dumps(res["clone_naive"][:6], default=str))
    json.dump(res, open(os.path.join(OUT, "w8-clone.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8)

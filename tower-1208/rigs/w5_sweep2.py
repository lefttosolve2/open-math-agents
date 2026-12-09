"""Desk 5 -- production sweep of the WASH-OUT LEMMA (W), chunked + resumable.

(W)  P finite poset, C an up-set, Q = P + {z} with z below exactly C.
     Q naive-tight and P has a pair strictly inside (1/3,2/3)  =>  Q is a tower.

Exact identities used (proved + machine-verified in w5_identities.py):
    e(Q)            = mu(D) = sum_{J ideal <= D} e(J) e(P\\J),     D = P\\C
    lambda_Q(z,r)   = 1 - nu(D,r)/mu(D)      for r in D,
    nu(D,r)         = mu(D) - mu(D \\ up(r))  = sum_{J ideal <= D, r in J} e(J)e(P\\J)
so  (z,r) interior  <=>  mu(D)/3 < nu(D,r) < 2 mu(D)/3 .
Only (P,C) pairs passing that filter are classified exactly (w5_fast).

Usage:  python w5_sweep2.py <n> [chunk] [startpos]
        resumable: progress is dumped to w5-sweep<n>-partial.json after every chunk.
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def prep(rows):
    n = len(rows)
    full = (1 << n) - 1
    up = F.closure_up(rows)
    idl = F.ideals(rows)
    ei = F.e_of_ideals(rows, idl, up)
    ef = F.e_of_filters(rows, [full ^ D for D in idl])
    f = {J: ei[J] * ef[full ^ J] for J in idl}
    # mu by increasing popcount + inclusion-exclusion over the maximal elements
    mu = {0: f[0]}
    for D in idl:
        if not D:
            continue
        mx = []
        t = D
        while t:
            b = t & -t
            x = b.bit_length() - 1
            t ^= b
            if up[x] & D == 0:
                mx.append(b)
        m = f[D]
        k = len(mx)
        for s in range(1, 1 << k):
            S = 0
            sg = 1
            for j in range(k):
                if s >> j & 1:
                    S |= mx[j]
                    sg = -sg
            m += sg * mu[D ^ S]
        mu[D] = m
    upc = [up[x] | (1 << x) for x in range(n)]
    return dict(n=n, full=full, idl=idl, mu=mu, upc=upc, eP=ei[full])


def sweep_level(n, chunk=4000, startpos=0, outfile=None):
    P = W.read_bin(W.LVL.format(n), n)
    stat = dict(pairs=0, star_pass=0, naive=0, hyp=0, hyp_tower=0, counter=0,
                naive_nontower=0)
    inst = []
    t0 = time.time()
    fout = outfile or os.path.join(OUT, "w5-sweep%d-partial.json" % n)
    if startpos > 0 and os.path.exists(fout):
        d = json.load(open(fout))
        stat = d["stat"]
        inst = d["inst"]
        print("resume at %d with %s" % (startpos, stat), flush=True)
    Pint_cache = {}
    for pi in range(startpos, len(P)):
        rows = P[pi]
        s = prep(rows)
        n_, full, idl, mu, upc = s["n"], s["full"], s["idl"], s["mu"], s["upc"]
        for D in idl:
            stat["pairs"] += 1
            M = mu[D]
            ok = True
            t = D
            while t:
                b = t & -t
                r = b.bit_length() - 1
                t ^= b
                nu = M - mu[D & ~upc[r]]
                if 3 * nu > M and 3 * nu < 2 * M:
                    ok = False
                    break
            if not ok:
                continue
            stat["star_pass"] += 1
            C = full ^ D
            Q = W.insert_below(rows, C)
            naive, interior, T, Nm = F.fast_has_interior(Q, want_pairs=False)
            if not naive:
                continue
            stat["naive"] += 1
            tw, types = tl.is_tower(Q)
            if not tw:
                stat["naive_nontower"] += 1
                print("NAIVE NON-TOWER Q", n, tuple(rows), C, flush=True)
            if pi not in Pint_cache:
                pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
                Pint_cache[pi] = (pn, pint, pT)
            pn, pint, pT = Pint_cache[pi]
            if pint:
                stat["hyp"] += 1
                if tw:
                    stat["hyp_tower"] += 1
                else:
                    stat["counter"] += 1
                    print("W COUNTEREXAMPLE", n, tuple(rows), C, flush=True)
                # structural record: Q's blocks, P's interior pairs, Q's values
                vals = []
                for (u, v, num, den) in pint:
                    vals.append(dict(pair=[u, v], lamP="%d/%d" % (num, den),
                                     lamQ="%d/%d" % (Nm[u][v], T)))
                inst.append(dict(n=n, rows=list(rows), C=C, types=types,
                                 minQ=len(tl.minmax(Q)[0]), T_Q=T, T_P=pT,
                                 Pint=vals, eQ=T))
        if (pi + 1) % chunk == 0 or pi == len(P) - 1:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n),
                      open(fout, "w"))
            print("n=%d posets %d/%d  pairs=%d star=%d naive=%d hyp=%d tower=%d  %.0fs"
                  % (n, pi + 1, len(P), stat["pairs"], stat["star_pass"],
                     stat["naive"], stat["hyp"], stat["hyp_tower"],
                     time.time() - t0), flush=True)
    print("LEVEL %d STATS %s" % (n, stat))
    return stat, inst


if __name__ == "__main__":
    n = int(sys.argv[1])
    chunk = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    startpos = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    sweep_level(n, chunk, startpos)

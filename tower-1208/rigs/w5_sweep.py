"""Desk 5 -- exhaustive sweep of the WASH-OUT LEMMA (W).

(W)  Let P be a finite poset, C an up-set of P, Q = P + {z} with z below exactly C.
     If Q is naive-tight and P has a pair strictly inside (1/3,2/3), then Q is a tower.

For every poset P of order 2..N and every up-set C of P:
    D = P \\ C (an ideal),  Q = P + z below C.
    e(Q) = mu(D) = sum_{J ideal <= D} e(J) e(P\\J)          [Lemma: gap insertion]
    lambda_Q(z,r) = 1 - nu(D,r)/mu(D),  nu(D,r) = mu(D) - mu(D \\ up(r))     [r in D]
So the star pairs are tested in O(n) per (P,C) and only survivors are classified
exactly.  Counters: pairs, star-pass, naive_Q, W_hyp (P interior), W_hyp_tower,
counterexamples.  Every (P,C) with naive Q is dumped for the faces table.
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import tl

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
LVL = W.LVL


def closure_masks(rows):
    """up-closure (strict, excluding self) as bitmasks, from arbitrary (possibly
    redundant / cover-only) predecessor rows."""
    n = len(rows)
    up = [0] * n
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            up[b.bit_length() - 1] |= 1 << i
            r ^= b
    # transitive closure of up by repeated squaring
    changed = True
    while changed:
        changed = False
        for x in range(n):
            m = up[x]
            t = m
            while t:
                b = t & -t
                y = b.bit_length() - 1
                t ^= b
                add = up[y] & ~m
                if add:
                    m |= add
                    changed = True
            up[x] = m
    return up


def mu_table(rows, idl, full):
    """mu(D) for every ideal D, by inclusion-exclusion over the maximal elements of D."""
    ei = W.e_ideals(rows, idl)
    ef = W.e_filters(rows)
    f = {J: ei[J] * ef[full ^ J] for J in idl}
    up = closure_masks(rows)
    mu = {0: f[0]}
    for D in idl:
        if D == 0:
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
            # sign (-1)^(|S|+1): |S| odd -> +, even -> -
            m += sg * mu[D ^ S]
        mu[D] = m
    return mu, f


def run(N, nlo=2, start=0, chunk_out=None):
    stat = dict(pairs=0, star_pass=0, naive_Q=0, W_hyp=0, W_hyp_tower=0,
                COUNTEREXAMPLE=0, naive_Q_tower=0, naive_Q_nontower=0)
    inst = []
    t0 = time.time()
    for n in range(nlo, N + 1):
        P = W.read_bin(LVL.format(n), n)
        full = (1 << n) - 1
        for pi, rows in enumerate(P):
            if pi < start:
                continue
            idl = W.ideals(rows)
            mu, f = mu_table(rows, idl, full)
            up = closure_masks(rows)
            upc = [up[x] | (1 << x) for x in range(n)]
            Pint = None
            for D in idl:
                stat["pairs"] += 1
                M = mu[D]
                ok = True
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    if 3 * (M - mu[D & ~upc[r]]) > M:
                        ok = False
                        break
                if not ok:
                    continue
                stat["star_pass"] += 1
                C = full ^ D
                Q = W.insert_below(rows, C)
                cq = tl.classify(Q)
                if not cq["naive"]:
                    continue
                stat["naive_Q"] += 1
                tw, types = tl.is_tower(Q)
                if tw:
                    stat["naive_Q_tower"] += 1
                else:
                    stat["naive_Q_nontower"] += 1
                    print("NAIVE NON-TOWER Q", n, tuple(rows), C, flush=True)
                if Pint is None:
                    Pint = len(tl.classify(rows)["interior"]) > 0
                if Pint:
                    stat["W_hyp"] += 1
                    if tw:
                        stat["W_hyp_tower"] += 1
                    else:
                        stat["COUNTEREXAMPLE"] += 1
                        print("W COUNTEREXAMPLE", n, tuple(rows), C, flush=True)
                # structural dump
                mn = tl.minmax(Q)[0]
                pin = tl.classify(rows)["interior"]
                inst.append(dict(n=n, rows=list(rows), C=C, tower=tw, types=types,
                                 P_interior=[list(p) for p in pin],
                                 PT=cq["T"], minQ=mn,
                                 Qmin=cq["N"], Qnaive=cq["naive"]))
        print("n=%d done  pairs=%d star_pass=%d naive_Q=%d W_hyp=%d towers=%d  %.0fs"
              % (n, stat["pairs"], stat["star_pass"], stat["naive_Q"],
                 stat["W_hyp"], stat["W_hyp_tower"], time.time() - t0), flush=True)
        json.dump(dict(stat=stat, inst=inst), open(os.path.join(
            OUT, "w5-sweep-%d.json" % N), "w"))
    print("STATS", stat)
    return stat, inst


if __name__ == "__main__":
    N = int(sys.argv[1])
    nlo = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    start = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    run(N, nlo, start)

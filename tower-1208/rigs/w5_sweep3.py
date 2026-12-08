"""Desk 5 -- production sweep (v3), chunked + resumable + fast.

Filters, in order (each sound: a pruned (P,C) can never be a (W) counterexample):
  S  star pairs:   lambda_Q(z,r) = 1 - nu(D,r)/mu(D),  nu(D,r) = mu(D) - mu(D\\up(r));
                   prune unless every r in D has it outside (1/3,2/3).
  G  Gamma bound:  |lambda_Q(u,v) - lambda_P(u,v)| <= Gamma/(e_P+Gamma), Gamma = mu(D)-e_P;
                   if some interior pair of P satisfies delta > Gamma/(e_P+Gamma)
                   (delta = dist of lambda_P from the band boundary) the pair survives,
                   so Q is not naive -> prune.
  C  exact classification of Q (w5_fast) for survivors.

mu(D) for all ideals D is computed by one Boolean zeta transform of
f(J) = e(J)e(P\\J)  (f = 0 off the ideal lattice), O(n 2^n) per poset.

Usage: python w5_sweep3.py <n> [chunk] [startpos]
"""
import sys, json, time, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def prep(rows):
    n = len(rows)
    size = 1 << n
    full = size - 1
    up = F.closure_up(rows)
    idl = F.ideals(rows)
    ei = F.e_of_ideals(rows, idl, up)
    ef = F.e_of_filters(rows, [full ^ D for D in idl])
    fo = [0] * size
    for J in idl:
        fo[J] = ei[J] * ef[full ^ J]
    # Boolean zeta transform: mu[D] = sum_{J subset D} fo[J]
    mu = fo
    for i in range(n):
        bit = 1 << i
        step = bit << 1
        for base in range(0, size, step):
            for S in range(base + bit, base + step):
                mu[S] += mu[S ^ bit]
    upc = [up[x] | (1 << x) for x in range(n)]
    return dict(n=n, full=full, idl=idl, mu=mu, upc=upc, eP=ei[full])


def sweep_level(n, chunk=2000, startpos=0, outfile=None, gamma_filter=True):
    P = W.read_bin(W.LVL.format(n), n)
    stat = dict(pairs=0, star_pass=0, gamma_pass=0, naive=0, hyp=0, hyp_tower=0,
                counter=0, naive_nontower=0)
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
        n_, full, idl, mu, upc, eP = s["n"], s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
        # P's interior pairs (cached per poset); exact delta arithmetic
        pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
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
            if gamma_filter and pint:
                # exact: Gamma/(eP+Gamma) < delta(u,v)  <=>  the pair survives in Q
                Gam = M - eP
                survives = False
                for (u, v, num, den) in pint:
                    l = 3 * den * Gam
                    if l < (3 * num - den) * M or l < (2 * den - 3 * num) * M:
                        survives = True
                        break
                if survives:
                    continue
            stat["gamma_pass"] += 1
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
            if pint:
                stat["hyp"] += 1
                if tw:
                    stat["hyp_tower"] += 1
                else:
                    stat["counter"] += 1
                    print("W COUNTEREXAMPLE", n, tuple(rows), C, flush=True)
                vals = []
                for (u, v, num, den) in pint:
                    vals.append(dict(pair=[u, v], lamP="%d/%d" % (num, den),
                                     lamQ="%d/%d" % (Nm[u][v], T)))
                inst.append(dict(n=n, rows=list(rows), C=C, types=types,
                                 minQ=len(tl.minmax(Q)[0]), T_Q=T, T_P=pT,
                                 Pint=vals))
        if (pi + 1) % chunk == 0 or pi == len(P) - 1:
            json.dump(dict(stat=stat, inst=inst, cursor=pi + 1, level=n),
                      open(fout, "w"))
            dt = time.time() - t0
            done = pi + 1 - startpos
            print("n=%d posets %d/%d  pairs=%d star=%d gamma=%d naive=%d hyp=%d tow=%d  %.0fs  (%.1f ms/poset)"
                  % (n, pi + 1, len(P), stat["pairs"], stat["star_pass"],
                     stat["gamma_pass"], stat["naive"], stat["hyp"],
                     stat["hyp_tower"], dt, 1000.0 * dt / max(done, 1)), flush=True)
    print("LEVEL %d STATS %s" % (n, stat))
    return stat, inst


if __name__ == "__main__":
    n = int(sys.argv[1])
    chunk = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    startpos = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    sweep_level(n, chunk, startpos)

"""Desk 5 -- soundness of the two (P,C) prefilters, by direct classification of
EVERY (P,C) pair at |P| <= N (no pruning at all).

Checks, for each (P,C):
  * if the star prefilter prunes, Q is really not naive-tight  (else UNSOUND);
  * if the Gamma prefilter prunes, Q is really not naive-tight  (else UNSOUND);
  * the counters pairs / star / gamma / naive reproduce the sweep.

Run: python w5_validate2.py 7
"""
import sys, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import w5_sweep3 as S
import tl

LVL = W.LVL


def run(N=7):
    stat = dict(pairs=0, star_prune=0, gamma_prune=0, naive=0,
                star_unsound=0, gamma_unsound=0, hyp=0, hyp_tower=0)
    t0 = time.time()
    for n in range(2, N + 1):
        for rows in W.read_bin(LVL.format(n), n):
            s = S.prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            pn, pint, pT, pN = F.fast_has_interior(rows, want_pairs=True)
            for D in idl:
                stat["pairs"] += 1
                M = mu[D]
                star = True
                t = D
                while t:
                    b = t & -t
                    r = b.bit_length() - 1
                    t ^= b
                    nu = M - mu[D & ~upc[r]]
                    if 3 * nu > M and 3 * nu < 2 * M:
                        star = False
                        break
                gam = True
                if star and pint:
                    Gam = M - eP
                    for (u, v, num, den) in pint:
                        l = 3 * den * Gam
                        if l < (3 * num - den) * M or l < (2 * den - 3 * num) * M:
                            gam = False
                            break
                Q = W.insert_below(rows, full ^ D)
                naive, interior, T, Nm = F.fast_has_interior(Q, want_pairs=False)
                if not star:
                    stat["star_prune"] += 1
                    if naive:
                        stat["star_unsound"] += 1
                        print("STAR UNSOUND", n, rows, D, flush=True)
                if star and not gam:
                    stat["gamma_prune"] += 1
                    if naive:
                        stat["gamma_unsound"] += 1
                        print("GAMMA UNSOUND", n, rows, D, flush=True)
                if naive:
                    stat["naive"] += 1
                    if pint:
                        stat["hyp"] += 1
                        tw, _ = tl.is_tower(Q)
                        if tw:
                            stat["hyp_tower"] += 1
                        else:
                            print("W COUNTEREXAMPLE", n, rows, D, flush=True)
        print("n=%d cumulative %s  %.0fs" % (n, stat, time.time() - t0), flush=True)
    return stat


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)

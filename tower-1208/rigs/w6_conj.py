"""Desk 6 -- test the structural conjectures on D that would give the classification.

C1  naive-tight Q  =>  D in {empty, singleton, 2-chain}.
C2  D a chain of length >= 3  =>  Q never naive-tight.
C3  D not a chain (has an incomparable pair) and |D| >= 2  =>  Q never naive-tight.
C4  |D| = 1 and Q naive  =>  Q is a tower  (and P's interior pair is unique at 1/2).
C5  naive Q with |D|=1: Gamma/e = 1/2, mu/e = 3/2, star = 2/3.

The star sieve is tested first (cheap, and a *proof* of the star part would prove
C2/C3 without enumerating Q).  Anything that survives the star sieve is
classified exactly.

Usage: python w6_conj.py <n>
"""
import sys, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep
from fractions import Fraction


def chain_len(rows, D):
    """if D is a chain return its length, else -1."""
    n = len(rows)
    el = [i for i in range(n) if D >> i & 1]
    if not el:
        return 0
    rel = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            rel.add((b.bit_length() - 1, i))
            r ^= b
    # comparable?
    def comp(a, b):
        return (a, b) in rel or (b, a) in rel
    for ii, a in enumerate(el):
        for b in el[ii + 1:]:
            if not comp(a, b):
                return -1
    return len(el)


def run(n):
    P = W.read_bin(W.LVL.format(n), n)
    tot = dict(pairs=0, star_pass=0, chain3plus=0, chain3_star=0, nonchain=0,
               nonchain_star=0, naive=0, c2_bad=0, c3_bad=0, chain2_star=0, chain2_naive=0)
    bad = []
    t0 = time.time()
    for pi, rows in enumerate(P):
        s = prep(rows)
        full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
        for D in idl:
            tot["pairs"] += 1
            M = mu[D]
            ok = True
            t = D
            while t:
                b = t & -t
                r = b.bit_length() - 1
                t ^= b
                num = mu[D & ~upc[r]]
                if 3 * num > M and 3 * num < 2 * M:
                    ok = False
                    break
            if not ok:
                continue
            tot["star_pass"] += 1
            k = chain_len(rows, D)
            if k >= 3:
                tot["chain3_star"] += 1
            elif k == 2:
                tot["chain2_star"] += 1
            elif k < 0:
                tot["nonchain_star"] += 1
            C = full ^ D
            Q = W.insert_below(rows, C)
            naive, interior, T, Nm = F.fast_has_interior(Q, want_pairs=False)
            if not naive:
                continue
            tot["naive"] += 1
            if k >= 3:
                tot["c2_bad"] += 1
                bad.append(("chain3 naive", tuple(rows), bin(D)))
            elif k < 0:
                tot["c3_bad"] += 1
                bad.append(("nonchain naive", tuple(rows), bin(D)))
            elif k == 2:
                tot["chain2_naive"] += 1
            if k == 1:
                tw, types = tl.is_tower(Q)
                Gam = M - eP
                if not tw or Fraction(Gam, eP) != Fraction(1, 2) or Fraction(M, eP) != Fraction(3, 2):
                    bad.append(("singleton bad", tuple(rows), bin(D), Gam, eP))
        if (pi + 1) % 40000 == 0:
            print("  %d/%d %.0fs" % (pi + 1, len(P), time.time() - t0), flush=True)
    print("n=%d %s  %.1fs" % (n, tot, time.time() - t0))
    for b in bad[:20]:
        print("  BAD", b)
    return tot


if __name__ == "__main__":
    run(int(sys.argv[1]))

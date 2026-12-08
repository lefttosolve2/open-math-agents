"""Desk RGAMMA (20261207) -- F4c: the mechanism of the (a,b)-swap symmetry.

At every C1 window find an automorphism of P swapping a,b (c fixed, C permuted)
and check whether the induced action on LE(C) REALIZES the swap of the triple
multiset POINTWISE:  fp(pi L) = (beta, alpha, gamma) for every L.
Prints: C1 windows, twins, non-twin, induced pointwise, failures.
Usage: python w18_mech.py [NMAX]
"""
import sys
from itertools import permutations
import w18_rgamma as R
from w18_auto import relabel, is_auto


def run(NMAX=8):
    print("F4c  mechanism: is the (a,b)-swap of the triple multiset induced by an automorphism?")
    tot = twins = ind = 0
    fails = []
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(n):
            sg = R.sigmas(eP, A, E, mu)
            if not all(s == R.TWO3 for s in sg):
                continue
            tot += 1
            a, b, c3 = x
            Cr, kept = R.strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [R.remap(up[a] & C, iC), R.remap(up[b] & C, iC),
                  R.remap(up[c3] & C, iC)]
            if Us[0] == Us[1]:
                twins += 1
                continue
            pi_found = None
            for q in permutations(kept):
                pi = list(range(n))
                pi[a] = b
                pi[b] = a
                for t, v in enumerate(q):
                    pi[kept[t]] = v
                if is_auto(rows, pi):
                    pi_found = pi
                    break
            if pi_found is None:
                fails.append((n, rows, C, "no automorphism"))
                continue

            def fp(L):
                out = []
                for U in Us:
                    k = len(Cr)
                    for i, v in enumerate(L):
                        if U >> v & 1:
                            k = i
                            break
                    out.append(k)
                return tuple(out)

            ok = True
            for L in R.le_list(Cr):
                t = fp(L)
                u = fp(tuple(iC[pi_found[kept[j]]] for j in L))
                if u != (t[1], t[0], t[2]):
                    ok = False
                    break
            if ok:
                ind += 1
            else:
                fails.append((n, rows, C, "not pointwise induced"))
    print("   C1 windows %d   twins %d   non-twin %d   pointwise induced %d"
          % (tot, twins, tot - twins, ind))
    print("   failures %d" % len(fails))
    for f in fails[:5]:
        print("      n=%d rows=%s C=%d : %s" % f)
    return tot, ind, fails


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
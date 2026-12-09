"""Desk RGAMMA (20261207) -- F4b: does poset symmetry explain the (a,b)-swap
symmetry of the firstpos triple multiset at C1 windows?

For every C1 window (|D| = 3 antichain, sigma = (2/3)^3, |P| <= NMAX):
  - literal twins (U_a = U_b)
  - automorphisms of P that swap a,b (c fixed)          [brute force over C]
  - the multiset of triples and its (a,b)-swap symmetry
Usage: python w18_auto.py [NMAX]
"""
import sys
from itertools import permutations
import w18_rgamma as R


def relabel(rows, pi):
    n = len(rows)
    out = [0] * n
    for i in range(n):
        m = 0
        r = rows[i]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            r ^= b
            m |= 1 << pi[j]
        out[pi[i]] = m
    return tuple(out)


def is_auto(rows, pi):
    return relabel(rows, pi) == tuple(rows)


def run(NMAX=8):
    print("F4b  C1 windows: twins, and automorphisms of P swapping a,b")
    c1 = tw = tw3 = 0
    auto = 0
    nonauto = []
    for n in range(1, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(n):
            sg = R.sigmas(eP, A, E, mu)
            if not all(s == R.TWO3 for s in sg):
                continue
            c1 += 1
            a, b, c3 = x
            Crows, kept = R.strip(rows, D)
            iC = {v: k for k, v in enumerate(kept)}
            Us = [R.remap(up[a] & C, iC), R.remap(up[b] & C, iC),
                  R.remap(up[c3] & C, iC)]
            if Us[0] == Us[1]:
                tw += 1
            if Us[0] == Us[1] == Us[2]:
                tw3 += 1
            # automorphisms of P swapping a,b, c fixed, permuting C
            found = False
            for q in permutations(kept):
                pi = list(range(n))
                pi[a] = b
                pi[b] = a
                for t, v in enumerate(q):
                    pi[kept[t]] = v
                if is_auto(rows, pi):
                    found = True
                    break
            if found:
                auto += 1
            else:
                nonauto.append((n, rows, C, tuple(Us), found))
    print("   C1 windows %d   twins(a,b) %d   triple-twins %d" % (c1, tw, tw3))
    print("   automorphism of P swapping a,b : %d / %d" % (auto, c1))
    print("   non-automorphic C1 windows: %d" % len(nonauto))
    for r in nonauto[:8]:
        print("      n=%d rows=%s C=%d U=%s" % (r[0], r[1], r[2], r[3]))


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
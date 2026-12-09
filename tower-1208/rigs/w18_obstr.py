"""Desk RGAMMA (20261207) -- F6: the abstract multiset obstruction for R-gamma.

A multiset of triples (alpha,beta,gamma) in {0..K}^3 (one triple per L in LE(C))
satisfies the FULL counting system of Lemma Z3:

  c    = number of triples
  E_ab = sum(gamma+1),  E_ac = sum(beta+1),  E_bc = sum(alpha+1)
  A_a  = sum((beta+1)(gamma+1) + min(beta,gamma) + 1)   [and cyclic]
  e    = sum F(alpha,beta,gamma)      (F = shuffles, f3count)
  D_ab = sum d3count(alpha,beta,gamma) (= N_P(a<b) - N_P(b<a))

and the C1 predicate:  e = 2E+12c  and  kappa_a = kappa_b = kappa_c.
Question: is the balance D_ab = 0 a consequence?  If a multiset passes C1 with
D_ab != 0, the counting system alone does NOT force R-gamma.
Usage: python w18_obstr.py [KMAX] [SIZE]
"""
import sys
from itertools import combinations_with_replacement
from w18_rgamma import f3count, d3count


def bag(t):
    al, be, ga = t
    return (f3count(al, be, ga),
            (be + 1) * (ga + 1) + min(be, ga) + 1,
            (al + 1) * (ga + 1) + min(al, ga) + 1,
            (al + 1) * (be + 1) + min(al, be) + 1,
            ga + 1, be + 1, al + 1,
            d3count(al, be, ga))


def run(K=6, SIZE=3):
    types = [(al, be, ga) for al in range(K + 1)
             for be in range(K + 1) for ga in range(K + 1)]
    pre = {t: bag(t) for t in types}
    c1 = 0
    bal = 0
    fails = []
    seen = 0
    for ms in combinations_with_replacement(types, SIZE):
        seen += 1
        F = Aa = Ab = Ac = Eab = Eac = Ebc = Dab = 0
        for t in ms:
            p = pre[t]
            F += p[0]; Aa += p[1]; Ab += p[2]; Ac += p[3]
            Eab += p[4]; Eac += p[5]; Ebc += p[6]; Dab += p[7]
        E = Eab + Eac + Ebc
        c = SIZE
        if F != 2 * E + 12 * c:
            continue
        ka = Aa - 2 * Ebc
        kb = Ab - 2 * Eac
        kc = Ac - 2 * Eab
        if not (ka == kb == kc):
            continue
        c1 += 1
        if Dab == 0:
            bal += 1
        else:
            fails.append((Dab, ms, F, (Aa, Ab, Ac), (Eab, Eac, Ebc), ka))
    print("K=%d SIZE=%d: multisets searched %d" % (K, SIZE, seen))
    print("  passing C1 %d   balance holds %d   balance FAILS %d" % (c1, bal, len(fails)))
    for r in fails[:10]:
        print("   D_ab=%d  ms=%s  e=%d  A=%s E=%s kappa=%s" % r)
    return c1, bal, fails


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    SIZE = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    run(K, SIZE)
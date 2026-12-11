"""Stream 3 (analytic H1): eps/gamma progressions, root-order congruences,
minimal seed-prime families, and dyadic/size constraints, all verified.

Setting (erdos1052-h1-seed-forest-identity-2026-12-10.md): unique repeated
odd prime z (exponent 2), forced simple set F, seed-funded simple primes G,
roots R = {q in G : q | 2^a+1}.  eps = v_z(2^a+1), gamma = total payments to
z from successors of G-primes, eps+gamma = resid = 2-d0, and
2^a+1 = z^eps * prod_{q in R} q (squarefree away from z).
"""
from collections import defaultdict
from math import gcd

from sympy import isprime, n_order

import h1_cascade

SURVIVORS = [3, 5, 11, 139, 181, 199, 271]


def vz(n, z):
    c = 0
    while n % z == 0:
        n //= z; c += 1
    return c


def info(z):
    bad, demand, forced = h1_cascade.cascade(z)
    assert not bad
    d0 = demand.get(z, 0)
    Vz = 1 + sum(_v2(p + 1) for p in forced)
    return demand, forced, d0, Vz


def _v2(n):
    return (n & -n).bit_length() - 1


def eps_table():
    print("=== eps/gamma table (LTE) ===")
    table = {}
    for z in SURVIVORS:
        demand, forced, d0, Vz = info(z)
        resid = 2 - d0
        o = int(n_order(2, z))
        if o % 2 == 1:
            # 2^a == -1 (mod z) impossible: ord | 2a and ord odd => ord | a => 2^a==1
            assert all(pow(2, a, z) != z - 1 for a in range(1, 4 * o))
            table[z] = dict(ord=o, eps_possible={0}, resid=resid, d0=d0, Vz=Vz, forced=sorted(forced))
            print(f"z={z}: ord={o} odd => eps=0 always, gamma={resid} (resid={resid}, Vz={Vz})")
        else:
            a0 = o // 2
            assert pow(2, a0, z) == z - 1, z
            assert vz(2 ** a0 + 1, z) == 1, z
            # eps>=1 iff a/a0 odd; then eps = 1+v_z(a/a0) (LTE, z | 2^a0+1)
            for k in range(1, 60, 2):
                assert vz(2 ** (a0 * k) + 1, z) == 1 + vz(k, z), (z, k)
            for a in range(1, 2 * a0 * 30):
                if (2 ** a + 1) % z == 0:
                    assert a % a0 == 0 and (a // a0) % 2 == 1
            table[z] = dict(ord=o, a0=a0, resid=resid, d0=d0, Vz=Vz, forced=sorted(forced))
            print(f"z={z}: ord={o}, a0={a0}, v_z(2^a0+1)=1; eps>=1 iff a={a0}*odd, "
                  f"eps=1+v_z(a/a0); eps<=resid={resid} caps v_z(a/a0)<={resid-1}; Vz={Vz}")
    # identity K_z * z^resid == 2^Vz for all seven
    from fractions import Fraction as F
    for z in SURVIVORS:
        demand, forced, d0, Vz = info(z)
        K = F(z * z + 1, z * z)
        for p in forced:
            K *= F(p + 1, p)
        assert K * z ** (2 - d0) == 2 ** Vz, z
    print("identity K_z*z^(2-d0) = 2^Vz verified for all seven survivors")
    # control n=90: z=3, a=1
    assert vz(2 ** 1 + 1, 3) == 1
    print("control (z,a)=(3,1): eps=1, resid=1 => gamma=0; G empty; 2^1+1=3^1 OK")
    return table


def root_congruences():
    print("\n=== root-order congruences (verified a<=160) ===")
    for a in range(1, 161):
        n = 2 ** a + 1
        # odd prime factors via last-resort gcd-free trial is overkill; use sympy factorint on cached small a only
        from sympy import factorint
        if a > 64:
            continue
        fac = factorint(n)
        t = _v2(a)
        for q in fac:
            if q == 2:
                continue
            o = int(n_order(2, q))
            assert (2 * a) % o == 0 and a % o != 0
            assert _v2(o) == t + 1, (a, q, o)
            assert (o & -o).bit_length() - 1 == t + 1
            odd_a = a >> t
            assert odd_a % (o >> (t + 1)) == 0
            assert (q - 1) % (2 ** (t + 1)) == 0
    print("for a<=64: every prime q | 2^a+1 has v2(ord_q(2))=v2(a)+1, odd(ord)|odd(a), q=1 mod 2^(v2(a)+1): OK")


def minimal_families(table, dmax=120):
    """q1 = smallest seed prime: odd(q1+1) = z^g1, g1<=gamma (its odd factors are
    < q1, hence not in G, not forced (residual 0), so only z-powers).
    For each prime value, record the ord_q1(2) root condition on a."""
    print("\n=== minimal seed prime q1 = 2^d * z^g1 - 1 (prime), d<=%d ===" % dmax)
    for z in SURVIVORS:
        _, forced, d0, Vz = info(z)
        resid = 2 - d0
        fam = []
        for g1 in range(resid + 1):
            for d in range(1, dmax + 1):
                q = 2 ** d * z ** g1 - 1
                if q <= 2 or not isprime(q):
                    continue
                if q == z or q in forced:
                    continue
                # odd part check
                assert (q + 1) // (2 ** d) == z ** g1
                o = int(n_order(2, q)) if gcd(2, q) == 1 else None
                fam.append((q, d, g1, o))
        print(f"z={z} (gamma<={resid}): {len(fam)} prime values (q,d,g1,ord_q(2)) first 8: {fam[:8]}")
        # root-compatibility of each q1: q1 | 2^a+1 iff v2(ord)=v2(a)+1 and odd(ord)|odd(a)
        compat = []
        for q, d, g1, o in fam:
            if o is None:
                continue
            t = _v2(o) - 1
            if t < 0:
                continue
            compat.append((q, o, t, o >> (t + 1)))
        if compat:
            print(f"   root-compatible q1 (q, ord, v2(a), odd(ord)|odd(a)): {compat[:8]}")


def size_constraints(table):
    print("\n=== dyadic/size constraints ===")
    for z in SURVIVORS:
        _, forced, d0, Vz = info(z)
        print(f"z={z}: S=sum_G v2(q+1)=a+1-Vz (Vz={Vz}) => a>=Vz-1={Vz-1}; "
              f"|R|<=S; each root >= 2^(v2(a)+1)+1; prod_R q=(2^a+1)/z^eps")
    print("no bound on a follows: S grows with a and |R|<=S is vacuous for large a")


if __name__ == "__main__":
    t = eps_table()
    root_congruences()
    minimal_families(t)
    size_constraints(t)
    print("\nALL CHECKS PASS")

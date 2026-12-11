"""Root-congruence classification of feasible parents of leaf 7 at z=199.

A feasible parent p of 7 (prime, 7 | p+1 exactly once, p+1 free of fixed
primes != 199) can be the root of 7's tree only if ord_p(2) is even and
a == ord_p(2)/2 (mod ord_p(2)); in particular ord_p(2)/2 | a.  Write
ord/2 = 2^t * u (u odd): then v2(a)=t and u | oddpart(a).  If u is
divisible by a prime excluded at (199, t) by the divisor-progressions
ledger, p cannot be a root for any surviving a.  Enumerate all feasible
parents p <= bound and classify.
"""
import json
import sys
from collections import defaultdict

sys.path.insert(0, "experiments")
from sympy import n_order

from h1_forest_ceiling import fixed_closure

Z = 199
BOUND = 10_000_000


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(3, n + 1, 2) if sieve[i] and i % 7 == 6]


def main():
    fixed = set(fixed_closure(Z))
    prog = defaultdict(set)
    for r in json.load(open("experiments/reports/h1_divisor_progressions.json")):
        if r["z"] == Z:
            prog[r["phase"]].add(r["odd_divisor"])
    print(f"fixed={sorted(fixed)}")
    print("excluded at (199,t):", {t: sorted(prog[t])[:8] for t in sorted(prog)})

    parents = []
    for p in primes_upto(BOUND):
        if p in fixed or p == Z:
            continue
        if ((p + 1) // 7) % 7 == 0:
            continue
        if any((p + 1) % r == 0 for r in fixed if r != Z):
            continue
        parents.append(p)
    print(f"feasible parents of 7 up to {BOUND}: {len(parents)}")

    odd_ord = []
    incompatible = []
    compatible = []
    for p in parents:
        o = n_order(2, p)
        if o % 2:
            odd_ord.append(p)
            continue
        h = o // 2
        t = (h & -h).bit_length() - 1
        u = h >> t
        excl = prog.get(t, set())
        bad = [d for d in excl if d > 1 and u % d == 0]
        if bad:
            incompatible.append((p, o, t, u, bad[:3]))
        else:
            compatible.append((p, o, t, u))
    print(f"odd order (never root): {len(odd_ord)}")
    print(f"even order, root congruence progression-incompatible: {len(incompatible)}")
    print(f"even order, root congruence COMPATIBLE: {len(compatible)}")
    for p, o, t, u in compatible[:30]:
        print(f"  p={p} ord={o} t={t} u={u}")


if __name__ == "__main__":
    main()

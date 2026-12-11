"""Forest abundance ceiling for H1 survivors: can it exclude any z outright?

Adaptation of h2_3e19_forced_terminal.py.  For survivor z (exponent 2), let
F be the forced simple closure of the z^2 row, Vz its dyadic cost, d0 the
demand F sends to z.  The seed-funded forest G satisfies sum_G v_z(q+1) =
gamma <= 2 - d0 (the z-capacity left after F and the binary seed), and
prod_G (1+1/q) = 2/(K_z (1+2^-a)) is required, where K_z * z^(2-d0) = 2^Vz.

Every q in G lies on an upward path from a leaf 2^k z^b - 1 (b = its
z-charge, total leaf charge <= gamma since internal z-supply only adds).
Path abundance telescopes: from x, a parent y >= 2x-1 gives factor at most
(x+1)/(x-1).  Small leaves are enumerated exactly with first-possible-parent
tightening; large charged leaves cost at most (C+1)/(C-1) per charge unit
(knapsack over budget 2-d0); large pure (Mersenne) leaves contribute a
geometric tail.  If ceiling < required abundance at the minimum possible
a (= Vz-1), z is excluded for every a.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction
from math import isqrt, prod

from h2_fixed_repeated_scan import factors


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def fixed_closure(z):
    """Exact forced closure of the z^2 row. Returns successors dict
    p -> (dyadic cost, odd prime factors of (row+1)) incl. z row."""
    rows = {}

    def add_row(p):
        value = z * z + 1 if p == z else p + 1
        fac = factors(value, 120)
        rows[p] = fac

    add_row(z)
    queue = [z]
    seen = {z}
    while queue:
        p = queue.pop()
        for q in rows[p]:
            if q != 2 and q not in seen:
                seen.add(q)
                add_row(q)
                queue.append(q)
    return rows


def first_possible_parent(q, fixed_simple, z):
    for k in range(1, 100000):
        p = 2 * k * q - 1
        if p in fixed_simple or p == z or k % q == 0:
            continue
        if any((p + 1) % r == 0 for r in fixed_simple if r != z):
            continue
        if prime(p):
            return p
    raise AssertionError(f"no parent bound found for {q}")


def feasible_parents(q, fixed_simple, z, pmax, extra_forbidden=()):
    from sympy import isprime
    k = 1
    while True:
        p = 2 * k * q - 1
        if p > pmax:
            return
        k += 1
        if p in fixed_simple or p == z or (k - 1) % q == 0:
            continue
        if any((p + 1) % r == 0 for r in fixed_simple if r != z):
            continue
        if any((p + 1) % s == 0 for s in extra_forbidden):
            continue
        if isprime(p):
            yield p


def leaf_bound_l2(q, fixed_simple, z, pmax=400000, gpmax=400000):
    """Two-level path bound: max over feasible parents p of
    (q+1)/q * (p+1)/p * (gp+1)/(gp-1), plus generic tail for p > pmax."""
    best = Fraction(q + 1, q) * Fraction(pmax + 1, pmax - 1)
    for p in feasible_parents(q, fixed_simple, z, pmax):
        gp = next(feasible_parents(p, fixed_simple, z, gpmax, (q,)), None)
        gp_bound = Fraction(gpmax + 1, gpmax - 1) if gp is None else Fraction(gp + 1, gp - 1)
        cand = Fraction(q + 1, q) * Fraction(p + 1, p) * gp_bound
        if cand > best:
            best = cand
    return best


def leaf_bound_deep(q, fixed_simple, z, depth=3, branch=48, pmax=4_000_000):
    """Recursive F(x, d): bound on prod_{nodes from x upward} (node+1)/node.
    F(x, 0) = (x+1)/(x-1); F(x, d) = (x+1)/x * max( max_feasible_parent F(p, d-1),
    generic tail (p_last+1)/(p_last-1) ).  Ancestors must not supply any
    earlier node on the path (capacity 1) nor fixed primes != z."""
    from functools import lru_cache

    def feasible(qq, forbidden):
        out = []
        for p in feasible_parents(qq, fixed_simple, z, pmax, forbidden):
            out.append(p)
            if len(out) >= branch:
                break
        return out

    @lru_cache(maxsize=None)
    def F(node, d, forbidden):
        if d == 0:
            return Fraction(node + 1, node - 1)
        parents = feasible(node, forbidden)
        if not parents:
            return Fraction(node + 1, node - 1)
        best = Fraction(parents[-1] + 1, parents[-1] - 1)
        for p in parents:
            cand = F(p, d - 1, forbidden | {node})
            if cand > best:
                best = cand
        return Fraction(node + 1, node) * best

    return F(q, depth, frozenset())


def ceiling_for(z, cutoff=8192, level2=False, deep=0):
    rows = fixed_closure(z)
    fixed_simple = set(rows)  # includes z
    # demand per prime from F rows; residual must be 0 off z, d0 at z.
    demand = Counter()
    for p, fac in rows.items():
        for q, e in fac.items():
            if q != 2:
                demand[q] += e
    cost = 0
    for p in rows:
        v = (z * z + 1) if p == z else p + 1
        cost += (v & -v).bit_length() - 1
    d0 = demand[z]
    for q in fixed_simple:
        if q != z:
            assert demand[q] == 1, (z, q, demand[q])
    capacity = 2 - d0
    assert capacity >= 0
    # K_z from identity K_z * z^capacity = 2^Vz
    Kz = Fraction(2**cost, z**capacity)

    large_charged = Fraction(cutoff + 1, cutoff - 1)
    best = [large_charged**budget for budget in range(capacity + 1)]
    small_pure = Fraction(1)
    for charge in range(capacity + 1):
        for k in range(1, cutoff.bit_length() + 1):
            q = (1 << k) * z**charge - 1
            if q < 3 or q >= cutoff or q in fixed_simple or not prime(q):
                continue
            if deep:
                bound = leaf_bound_deep(q, fixed_simple, z, depth=deep)
            elif level2:
                bound = leaf_bound_l2(q, fixed_simple, z)
            else:
                p = first_possible_parent(q, fixed_simple, z)
                bound = Fraction(q + 1, q) * Fraction(p + 1, p - 1)
            if charge == 0:
                small_pure *= bound
                continue
            best = [
                max(prev, best[budget - charge] * bound) if budget >= charge else prev
                for budget, prev in enumerate(best)
            ]
    pure_tail_sum = Fraction(2, cutoff - 1)  # k >= log2(cutoff)+1 terms
    ceil = best[capacity] * small_pure / (1 - pure_tail_sum)

    a_min = cost - 1  # a+1 >= dyadic cost of F rows
    required_min = Fraction(2, 1) / Kz * Fraction(2**a_min, 2**a_min + 1)
    required_lim = Fraction(2, 1) / Kz
    return {
        "z": z, "Vz": cost, "d0": d0, "capacity": capacity,
        "fixed_simple": sorted(fixed_simple),
        "Kz": str(Kz), "ceiling": str(ceil), "ceiling_float": float(ceil),
        "required_at_a_min": float(required_min),
        "required_limit": float(required_lim),
        "excludes_all_a": bool(ceil < required_min),
        "bounds_a_below": None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=8192)
    parser.add_argument("--zs", default="3,5,11,139,181,199,271")
    parser.add_argument("--level2", action="store_true")
    parser.add_argument("--deep", type=int, default=0)
    args = parser.parse_args()
    out = []
    for z in [int(s) for s in args.zs.split(",")]:
        r = ceiling_for(z, args.cutoff, level2=args.level2, deep=args.deep)
        out.append(r)
        print(f"z={z}: Vz={r['Vz']} d0={r['d0']} cap={r['capacity']} "
              f"Kz={float(__import__('fractions').Fraction(r['Kz'])):.6f} "
              f"ceiling={r['ceiling_float']:.6f} "
              f"required>={r['required_at_a_min']:.6f} (limit {r['required_limit']:.6f}) "
              f"excludes_all={r['excludes_all_a']}", flush=True)
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()

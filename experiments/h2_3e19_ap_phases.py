"""Open-phase 3^19 divisor progressions via AP seed-root search.

For phases t not excluded by any Fermat factor (t=14, 20, 24, ...) and odd
divisors d, seed roots are primes q = 1 mod 2*a0 (a0 = d*2^t) with
2^a0 == -1 (mod q).  For large a0 the smallest such prime can exceed any
feasible sieve bound B in the earlier scripts, but the AP itself is sparse:
candidates 1 + k*2*a0 up to B are tested directly (BPSW via sympy.isprime,
re-proved by GP inside verify()).  Roots then go through the same proved-
edge cascade (witness2) as h2_3e19_extend_divisors.py.
"""
import argparse
import json
from pathlib import Path

from sympy import isprime

from h2_fermat_partial_collisions import verify
from h2_3e19_extend_divisors import witness2


def ap_roots(a0, bound, limit):
    m = 2 * a0
    roots = []
    k = 1
    while True:
        q = 1 + m * k
        if q > bound:
            break
        k += 1
        if isprime(q) and pow(2, a0, q) == q - 1:
            roots.append(q)
            if len(roots) >= limit:
                break
    return roots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bound14", type=int, default=100_000_000_000)
    parser.add_argument("--bound20", type=int, default=1_000_000_000_000)
    parser.add_argument("--bound24", type=int, default=10_000_000_000_000)
    parser.add_argument("--roots", type=int, default=24)
    args = parser.parse_args()

    targets = []
    for d in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        targets.append((14, d, args.bound14))
    for d in (3, 5, 7, 9):
        targets.append((20, d, args.bound20))
    for d in (3, 9):
        targets.append((24, d, args.bound24))

    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["phase"], r["odd_divisor"]) for r in records}
    for t, d, bound in targets:
        if (t, d) in done:
            continue
        a0 = d << t
        roots = ap_roots(a0, bound, args.roots)
        print(f"t={t} d={d} a0={a0} roots<={bound}: {len(roots)} {roots[:3]}",
              flush=True)
        found = None
        for q in roots:
            found = witness2(t, [q], d, gp_timeout=30, node_cap=300)
            if found:
                break
        if not found and len(roots) > 1:
            found = witness2(t, roots, d, gp_timeout=30, node_cap=300)
        if found:
            verify(found)
            records.append(found)
            args.output.write_text(json.dumps(records, indent=1) + "\n")
            print(f"t={t} d={d} EXCLUDED via {found['collision']}", flush=True)
        else:
            print(f"t={t} d={d} unresolved (AP bound {bound})", flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()

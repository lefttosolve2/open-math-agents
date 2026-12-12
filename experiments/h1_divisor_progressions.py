"""H1 divisor progressions: exclude a by odd divisor and 2-adic phase.

For survivor (z, e=2), phase t=v2(a) and odd d | a: every prime
q | 2^(d*2^t)+1 divides 2^a+1, hence is a forced simple row.  A proved-edge
cascade from the z-row plus such seeds that demands >2 at z (else >1)
excludes every a = d*2^t*(odd).  Seeds come from cached cyclotomic pieces
of 2^(d*2^t)+1 when available, plus AP primes q = 1 mod 2*d*2^t up to a
bound with 2^(d*2^t) == -1 (mod q).  Each record is replayed by
h1_partial_witness.verify_record with a = d*2^t before being written.
"""
import argparse
import json
from pathlib import Path

from sympy import cyclotomic_poly, divisors, primerange, symbols

from h1_partial_witness import cascade, verify_record
from h2_3e19_extend_divisors import candidate_roots, sieve_primes

x = symbols("x")


def cached_seed_primes(a0, cache):
    seeds = set()
    for d in divisors(2 * a0):
        d = int(d)
        if a0 % d == 0:
            continue
        v = int(cyclotomic_poly(d, x).subs(x, 2))
        if v in cache:
            seeds.update(int(p) for p in cache[v] if int(p) != 2)
    return sorted(seeds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--zs", default="3,5,11,139,181,199,271")
    parser.add_argument("--phases", default="0,1,2,3")
    parser.add_argument("--max-divisor", type=int, default=199)
    parser.add_argument("--min-divisor", type=int, default=3)
    parser.add_argument("--bound", type=int, default=20_000_000)
    parser.add_argument("--roots-per-target", type=int, default=24)
    args = parser.parse_args()

    cache = {int(k): {int(p): e for p, e in v.items()}
             for k, v in json.load(open("experiments/reports/h1_factor_cache.json")).items()}
    primes = sieve_primes(args.bound)
    zs = [int(s) for s in args.zs.split(",")]
    phases = [int(s) for s in args.phases.split(",")]
    divisors_list = [int(p) for p in primerange(args.min_divisor, args.max_divisor + 1)]
    if args.min_divisor <= 3:
        divisors_list += [9, 25, 27, 49]

    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["z"], r["phase"], r["odd_divisor"]) for r in records}

    for z in zs:
        for t in phases:
            for d in divisors_list:
                if (z, t, d) in done:
                    continue
                a0 = d << t
                roots = candidate_roots(t, d, primes, args.bound,
                                        args.roots_per_target)
                cached = cached_seed_primes(a0, cache)
                all_roots = sorted(set(roots) | set(cached))
                found = None
                for q in all_roots[:16]:
                    found = cascade(z, [q])
                    if found:
                        break
                if not found and len(all_roots) > 1:
                    found = cascade(z, all_roots)
                if found:
                    found = {"z": z, "phase": t, "odd_divisor": d,
                             "seeds": found["seeds"], "edges": found["edges"],
                             "collision": found["collision"]}
                    verify_record(found, a0)
                    records.append(found)
                    args.output.write_text(json.dumps(records, indent=1) + "\n")
                    print(f"z={z} t={t} d={d} EXCLUDED via {found['collision']}",
                          flush=True)
                else:
                    print(f"z={z} t={t} d={d} unresolved ({len(all_roots)} roots)",
                          flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()

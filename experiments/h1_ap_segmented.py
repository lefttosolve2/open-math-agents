"""Segmented AP root search for stubborn Phi pieces (numpy sieve).

For unresolved (z, a) instances, find prime divisors q of 2^a+1 with
q = 1 mod d_piece up to a bound B via a segmented sieve over the AP
(removing composites with prime factors <= sqrt(B)), then pow-filter.
Roots are shared across survivors z for the same a; each root goes
through the proved-edge cascade (h1_partial_witness.cascade).
"""
import argparse
import json
import re
from math import gcd, isqrt
from pathlib import Path

import numpy as np
from sympy import primerange

from h1_partial_witness import cascade, seed_primes, verify_record


def ap_prime_roots(a, d_piece, bound, max_roots=8):
    m = d_piece
    n = bound // m
    alive = np.ones(n + 1, dtype=bool)
    alive[0] = False
    limit = isqrt(bound)
    for p in primerange(3, limit + 1):
        p = int(p)
        if gcd(m, p) != 1:
            continue
        inv = pow(m, -1, p)
        k_mod = (-inv) % p
        k_min = max(1, -(-(p * p - 1) // m))
        # first k >= k_min with k % p == k_mod
        r = k_min % p
        k_first = k_min + ((k_mod - r) % p)
        if k_first <= n:
            alive[k_first::p] = False
    qs = np.nonzero(alive)[0]
    roots = []
    for k in qs:
        q = 1 + m * int(k)
        if q > 2 and pow(2, a, q) == q - 1:
            roots.append(q)
            if len(roots) >= max_roots:
                break
    return roots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--log", default="experiments/reports/h1_sparse_513_1024.log")
    parser.add_argument("--bound", type=int, default=30_000_000_000)
    parser.add_argument("--max-a", type=int, default=1024)
    args = parser.parse_args()

    cache = {int(k): {int(p): e for p, e in v.items()}
             for k, v in json.load(open("experiments/reports/h1_factor_cache.json")).items()}
    # unresolved (z, a) from the shallow sparse log
    unresolved = {}
    for line in open(args.log):
        mm = re.match(r"z=(\d+) a=(\d+) unresolved \(.*?missing=\[([\d, ]+)\]\)", line)
        if mm:
            z, a = int(mm.group(1)), int(mm.group(2))
            pieces = [int(d) for d in mm.group(3).split(",") if d.strip()]
            unresolved.setdefault(a, (set(), set()))
            unresolved[a][0].add(z)
            unresolved[a][1].update(pieces)

    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["z"], r["a"]) for r in records}

    for a in sorted(unresolved):
        if a > args.max_a:
            continue
        zs, pieces = unresolved[a]
        seeds, _ = seed_primes(a, cache)
        extra = []
        for d_piece in sorted(pieces):
            roots = ap_prime_roots(a, d_piece, args.bound)
            print(f"a={a} piece d={d_piece}: AP roots<={args.bound}: {roots}",
                  flush=True)
            extra.extend(roots)
        all_seeds = sorted(set(seeds) | set(extra))
        for z in sorted(zs):
            if (z, a) in done:
                continue
            rec = cascade(z, all_seeds, gp_timeout=20, node_cap=600)
            if rec:
                rec["a"] = a
                verify_record(rec, a)
                records.append(rec)
                done.add((z, a))
                args.output.write_text(json.dumps(records, indent=1) + "\n")
                print(f"EXCLUDED z={z} a={a} via {rec['collision']}", flush=True)
            else:
                print(f"z={z} a={a} still unresolved", flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()

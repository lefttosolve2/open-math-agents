"""Extend 3^19 divisor-progression exclusions with GP-strength partial cascades.

For phase t=v2(a) and odd divisor d, any prime q with 2^(d*2^t) == -1 (mod q)
divides 2^a+1 for every a = d*2^t*(odd).  Starting a demand cascade from the
fixed 3^19 row (plus q, plus 17 when t=2 since 17 | 2^a+1 there) either
collides (demand exceeds capacity: 19 at 3, else 1) or ends.  Edges are
recorded only for *proved* prime factors: complete GP/sympy factorisation
when feasible within a timeout, otherwise trial-division-extracted prime
powers (plus a prime cofactor when primality-provable).  Dropped cofactors
can only lose collisions, never create false ones; every record is replayed
by h2_fermat_partial_collisions.verify before being written.

Boundary note (t=0, d=3): no seed prime q != 3 divides 2^(3m)+1 for all odd
m (gcd over m of 2^(3m)+1 is 9), so the exact-v3(a)=1 class at t=0 admits no
single-seed divisor witness.  The d=3 progression is therefore skipped here;
9 | a was already excluded by the earlier ledger.
"""
import argparse
import json
from collections import Counter, deque
from math import prod
from pathlib import Path

import numpy as np
from sympy import factorint, isprime, primerange

from h2_fermat_partial_collisions import verify
from h2_fixed_repeated_scan import FactorisationIncomplete, factors


KNOWN_ROOTS = {(0, 199): 267823007376498379256993682056860433753700498963798805883563}

SMALL_PRIMES = list(primerange(3, 100000))


def sieve_primes(bound):
    """Odd primes <= bound as a numpy array (bound <= ~2e8)."""
    n = (bound + 1) // 2
    sieve = bytearray(b"\x01") * n
    sieve[0] = 0
    for i in range(3, int(bound ** 0.5) + 1, 2):
        if sieve[i // 2]:
            step = i
            start = i * i // 2
            sieve[start::step] = b"\x00" * ((n - start + step - 1) // step)
    odds = np.arange(3, bound + 1, 2, dtype=np.int64)
    return odds[np.frombuffer(bytes(sieve), dtype=np.uint8)[1:] == 1]


_partial_cache = {}


def partial_factors(n, gp_timeout):
    """Proved prime-power factors of odd n (2s stripped by caller demand).

    Complete factorisation if GP finishes in time or n < 1e12; otherwise
    trial-division extraction up to 1e5 plus a prime cofactor if provable.
    """
    key = (n, gp_timeout)
    if key in _partial_cache:
        return _partial_cache[key]
    out = {}
    if n < 10**12:
        out = {int(p): int(k) for p, k in factorint(n).items()}
    else:
        try:
            out = factors(n, gp_timeout)
        except FactorisationIncomplete:
            m = n
            for p in SMALL_PRIMES:
                if p * p > m:
                    break
                while m % p == 0:
                    m //= p
                    out[p] = out.get(p, 0) + 1
            if m > 1 and isprime(m):
                out[int(m)] = out.get(int(m), 0) + 1
    _partial_cache[key] = out
    return out


def witness2(t, seeds, odd_divisor, gp_timeout=20, node_cap=160):
    demand = Counter(seeds)
    pending = deque([3, *seeds])
    seen = set(pending)
    edges = []
    expanded = 0
    while pending:
        source = pending.popleft()
        value = 3**19 + 1 if source == 3 else source + 1
        expanded += 1
        if expanded > node_cap:
            return None
        for p, k in partial_factors(value, gp_timeout).items():
            if p == 2:
                continue
            demand[p] += k
            edges.append([source, int(p), int(k)])
            if demand[p] > (19 if p == 3 else 1):
                return {"e": 19, "phase": t, "seeds": list(seeds),
                        "odd_divisor": odd_divisor, "edges": edges,
                        "collision": int(p)}
            if p not in seen:
                seen.add(p)
                pending.append(p)
    return None


def candidate_roots(t, d, primes, bound, limit, extra=()):
    a0 = d << t
    roots = [q for q in extra if pow(2, a0, q) == q - 1]
    if a0 >= 3:
        cand = primes[(primes <= bound) & (primes % (2 * a0) == 1)]
        for q in cand:
            qi = int(q)
            if qi == 3:
                continue
            if pow(2, a0, qi) == qi - 1:
                roots.append(qi)
                if len(roots) >= limit:
                    break
    return roots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bound", type=int, default=20_000_000)
    parser.add_argument("--roots-per-target", type=int, default=40)
    parser.add_argument("--gp-timeout", type=float, default=20)
    parser.add_argument("--t0-max-prime", type=int, default=997)
    parser.add_argument("--t2-max-prime", type=int, default=997)
    args = parser.parse_args()

    covered0 = {5, 7, 9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
                61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
                131, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 193, 197}
    covered2 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61,
                67, 71, 79, 83, 97, 103, 109, 113, 149, 151, 157, 163, 173,
                179, 181, 197,
                227, 229, 233, 257, 263, 269, 271, 277, 283, 311, 313, 331,
                337, 347, 349, 367, 373, 379, 383, 397}
    targets = []
    for d in primerange(211, args.t0_max_prime + 1):
        if int(d) not in covered0:
            targets.append((0, int(d)))
    targets.append((0, 199))
    for d in primerange(3, args.t2_max_prime + 1):
        if int(d) not in covered2:
            targets.append((2, int(d)))
    for t in (14, 20, 24):
        for d in (3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31):
            targets.append((t, d))

    print(f"sieving primes to {args.bound}...", flush=True)
    primes = sieve_primes(args.bound)
    print(f"{len(primes)} odd primes; {len(targets)} targets", flush=True)

    records = []
    for t, d in targets:
        extra = [KNOWN_ROOTS[(t, d)]] if (t, d) in KNOWN_ROOTS else []
        roots = candidate_roots(t, d, primes, args.bound,
                                args.roots_per_target, extra)
        seeds0 = ([17] if t == 2 else []) + roots
        found = None
        tried = 0
        for q in roots:
            tried += 1
            seeds = ([17] if t == 2 else []) + [q]
            rec = witness2(t, seeds, d, gp_timeout=args.gp_timeout)
            if rec:
                found = rec
                break
            if tried >= 12 and t not in (0, 2):
                break
        if found is None and len(roots) > 1:
            seeds = ([17] if t == 2 else []) + roots
            try:
                found = witness2(t, seeds, d, gp_timeout=args.gp_timeout)
            except AssertionError:
                found = None
        if found:
            verify(found)
            records.append(found)
            print(f"t={t} d={d} EXCLUDED via {found['collision']} "
                  f"(seeds={len(found['seeds'])})", flush=True)
        else:
            print(f"t={t} d={d} unresolved ({len(roots)} roots)", flush=True)
    args.output.write_text(json.dumps(records, indent=1) + "\n")
    print(f"Verified {len(records)} new progressions -> {args.output}")


if __name__ == "__main__":
    main()

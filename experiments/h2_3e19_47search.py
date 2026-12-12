"""3^19 divisor progressions via the forced binary prime 47.

Upstream note #2353736 (Baseball6438, 2026-12-11): for any sole repeated
3^19, simple 47 lies in the binary forest (demand 1 already supplied).
Hence any seed-root cascade path reaching 47 demands a second copy and
collides -- in every phase t, unlike terminal 17 (phase 2 only).
Search: AP seed roots q | 2^(d*2^t)+1 (t=0: primes >997; t=2: primes
>967), cascade with initial demand {47: 1} (+17 seed at t=2).
Records are re-verified with the same initial demand before writing.
"""
import argparse
import json
from collections import Counter, deque
from pathlib import Path

from sympy import primerange

from h2_3e19_extend_divisors import candidate_roots, partial_factors, sieve_primes


def witness47(t, seeds, odd_divisor, gp_timeout=20, node_cap=300):
    demand = Counter(seeds)
    demand[47] += 1
    if demand[47] > 1:
        return None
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
                        "collision": int(p), "initial47": 1}
            if p not in seen:
                seen.add(p)
                pending.append(p)
    return None


def verify47(record):
    from h2_fixed_repeated_scan import factors
    e, t = record["e"], record["phase"]
    d = record["odd_divisor"]
    for q in record["seeds"]:
        assert factors(q, 30) == {q: 1}, q
        assert pow(2, d << t, q) == q - 1, q
    demand = Counter(record["seeds"])
    demand[47] += 1
    seen = set()
    for source, target, weight in record["edges"]:
        assert source == 3 or demand[source] > 0
        assert factors(target, 30) == {target: 1}, target
        assert (source, target) not in seen
        value = 3**e + 1 if source == 3 else source + 1
        assert value % target**weight == 0
        seen.add((source, target))
        demand[target] += weight
    c = record["collision"]
    assert demand[c] > (e if c == 3 else 1)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bound", type=int, default=20_000_000)
    parser.add_argument("--t0-min", type=int, default=1009)
    parser.add_argument("--t0-max", type=int, default=1999)
    parser.add_argument("--t2-min", type=int, default=971)
    parser.add_argument("--t2-max", type=int, default=1999)
    args = parser.parse_args()

    primes = sieve_primes(args.bound)
    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["phase"], r["odd_divisor"]) for r in records}

    targets = []
    for d in primerange(args.t0_min, args.t0_max + 1):
        targets.append((0, int(d)))
    for d in primerange(args.t2_min, args.t2_max + 1):
        targets.append((2, int(d)))

    for t, d in targets:
        if (t, d) in done:
            continue
        roots = candidate_roots(t, d, primes, args.bound, 40)
        found = None
        for q in roots[:16]:
            seeds = ([17] if t == 2 else []) + [q]
            found = witness47(t, seeds, d)
            if found:
                break
        if not found and len(roots) > 1:
            seeds = ([17] if t == 2 else []) + roots
            found = witness47(t, seeds, d)
        if found:
            verify47(found)
            records.append(found)
            args.output.write_text(json.dumps(records, indent=1) + "\n")
            print(f"t={t} d={d} EXCLUDED via {found['collision']}", flush=True)
        else:
            print(f"t={t} d={d} unresolved ({len(roots)} roots)", flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()

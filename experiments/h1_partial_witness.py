"""H1 partial-witness exclusions for ILP-incomplete a values.

For a unique-repeated-prime candidate n = 2^a * z^2 * (simple odd primes),
every prime factor of 2^a+1 and the z-row are forced in the support, and
successors are forced level by level.  If a *partial* cascade (proved prime
edges only, from h2_3e19_extend_divisors.partial_factors) already demands
more than capacity (2 at z, else 1), the (z, a) instance is excluded --
independently of any unfactored cofactor.  This needs no complete
factorisation of 2^a+1 or of successor values.
"""
import argparse
import json
import subprocess
from collections import Counter, deque
from pathlib import Path

from sympy import cyclotomic_poly, divisors, isprime, symbols

from h2_3e19_extend_divisors import partial_factors
from h2_fixed_repeated_scan import factors

x = symbols("x")
SURVIVORS = [3, 5, 11, 139, 181, 199, 271]


def seed_primes(a, cache):
    """(known odd prime factors of 2^a+1, missing piece indices d)."""
    seeds, missing = set(), []
    for d in divisors(2 * a):
        d = int(d)
        if a % d == 0:
            continue
        v = int(cyclotomic_poly(d, x).subs(x, 2))
        if v in cache:
            seeds.update(int(p) for p in cache[v] if int(p) != 2)
        else:
            missing.append(d)
    return sorted(seeds), missing


def cascade(z, seeds, gp_timeout=8, node_cap=400):
    demand = Counter(seeds)
    pending = deque(dict.fromkeys([z, *seeds]))
    seen = set(pending)
    edges = []
    expanded = 0
    while pending:
        source = pending.popleft()
        value = z * z + 1 if source == z else source + 1
        expanded += 1
        if expanded > node_cap:
            return None
        for p, k in partial_factors(value, gp_timeout).items():
            if p == 2:
                continue
            demand[p] += k
            edges.append([source, int(p), int(k)])
            if demand[p] > (2 if p == z else 1):
                return {"z": z, "seeds": list(seeds), "edges": edges,
                        "collision": int(p)}
            if p not in seen:
                seen.add(p)
                pending.append(p)
    return None


def verify_record(rec, a):
    z = rec["z"]
    for q in rec["seeds"]:
        assert factors(q, 30) == {q: 1}, q
        assert pow(2, a, q) == q - 1, q
    demand = Counter(rec["seeds"])
    seen = set()
    for source, target, weight in rec["edges"]:
        assert source == z or demand[source] > 0
        assert factors(target, 30) == {target: 1}, target
        assert (source, target) not in seen
        value = z * z + 1 if source == z else source + 1
        assert value % target**weight == 0
        seen.add((source, target))
        demand[target] += weight
    c = rec["collision"]
    assert demand[c] > (2 if c == z else 1)
    return True


def ap_roots(a, d_piece, bound):
    roots = []
    k = 1
    while True:
        q = 1 + d_piece * k
        if q > bound:
            break
        k += 1
        if isprime(q) and pow(2, a, q) == q - 1:
            roots.append(q)
    return roots


def ecm_factor(n, b1, timeout):
    try:
        r = subprocess.run(["gp", "-q"], input=f"print(ecm({n},{b1})); quit\n",
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    import re
    for tok in re.findall(r"\d+", r.stdout):
        f = int(tok)
        if 1 < f < n and n % f == 0:
            return f
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--group", choices=["successor", "phi"], default="successor")
    parser.add_argument("--zs", default="3,5,11,139,181,199,271")
    parser.add_argument("--ap-bound", type=int, default=10**9)
    parser.add_argument("--max-a", type=int, default=512)
    args = parser.parse_args()

    cache = {int(k): {int(p): e for p, e in v.items()}
             for k, v in json.load(open("experiments/reports/h1_factor_cache.json")).items()}
    res = json.load(open("experiments/reports/h1_ilp_321_512.json"))
    incomplete = sorted(int(a) for a, s in res["3"].items() if s != "INFEASIBLE")
    zs = [int(s) for s in args.zs.split(",")]

    records = []
    if args.output.exists():
        records = json.loads(args.output.read_text())
    done = {(r["z"], r["a"]) for r in records}

    for a in incomplete:
        if a > args.max_a:
            continue
        seeds, missing = seed_primes(a, cache)
        if args.group == "successor" and missing:
            continue
        if args.group == "phi" and not missing:
            continue
        extra = []
        if missing:
            for d_piece in missing:
                val = int(cyclotomic_poly(d_piece, x).subs(x, 2))
                f = ecm_factor(val, 10**6, 120)
                if f:
                    extra.append(f)
                    val //= f
                    if isprime(val):
                        extra.append(val)
                roots = ap_roots(a, d_piece, args.ap_bound)
                extra.extend(roots)
                print(f"a={a} piece d={d_piece}: ecm/ap roots={extra}", flush=True)
        all_seeds = sorted(set(seeds) | {q for q in extra if q > 2})
        for z in zs:
            if (z, a) in done:
                continue
            rec = cascade(z, all_seeds)
            if rec:
                rec["a"] = a
                verify_record(rec, a)
                records.append(rec)
                args.output.write_text(json.dumps(records, indent=1) + "\n")
                print(f"EXCLUDED z={z} a={a} via {rec['collision']}", flush=True)
            else:
                print(f"z={z} a={a} no partial collision "
                      f"({len(all_seeds)} seeds, missing={missing})", flush=True)
    print(f"total {len(records)}")


if __name__ == "__main__":
    main()

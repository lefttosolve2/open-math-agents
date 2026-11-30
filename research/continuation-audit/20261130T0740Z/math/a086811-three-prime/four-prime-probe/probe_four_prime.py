#!/usr/bin/env python3
"""Exact all-power certificate for odd support {3,5,7,r}, every prime r>7.

This is not a formalization or catalogue proof. The base core data are from
the frozen reviewed three-prime packet. New cores are independently built
from Euler factors and from the prime-extension quotient identity.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import importlib.util
import hashlib
import json
import sys

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent.parent
DEPENDENCIES = {
    "three_prime_positivity.py": "a93ea43e9ae0a5c5c1bf943d6e5985e38bd500880ecff4973a6863826a4d8ba3",
    "THREE_PRIME_CERTIFICATE.json": "573cc512413db93da7d3748226d87b5912bf22f28206ef239e2797d3508d8be6",
    "THREE_PRIME_POSITIVITY.md": "46eebad62a5a46ab65f42c59bb32692f10a76030e4399d61ff9fb9d26d080e6c",
}
for name, digest in DEPENDENCIES.items():
    assert hashlib.sha256((BASE / name).read_bytes()).hexdigest() == digest
spec = importlib.util.spec_from_file_location("reviewed_odd", BASE / "three_prime_positivity.py")
odd = importlib.util.module_from_spec(spec)
spec.loader.exec_module(odd)


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def extension_arrays(base_primes, r, limit):
    """Independent construction from C_D(x^r)/C_D(x) and its reciprocal."""
    if base_primes:
        base = odd.core_certificate(tuple(base_primes))
        d = base["modulus"]
        a = base["cyclotomic_coefficients"]
        b = base["inverse_period"]
    else:
        d, a, b = 1, [1, -1], [1]
    polynomial = [0]*(limit+1)
    reciprocal = [0]*(limit+1)
    partial = [0]*d
    for j, aj in enumerate(a):
        if aj:
            for residue in range(d):
                partial[residue] += aj*b[(residue-j*r) % d]
        for n in range(j*r, min((j+1)*r, limit+1)):
            polynomial[n] = partial[n % d]
        if aj:
            for ell in range((limit-j)//r+1):
                reciprocal[j+ell*r] += aj*b[ell % d]
    assert not any(partial)
    return polynomial, reciprocal


def core(primes, r):
    m = prod(primes)
    c, inverse = odd.euler_pair(primes, 2*m)
    if r in primes:
        other_c, other_inverse = extension_arrays(tuple(p for p in primes if p != r), r, 2*m)
        assert c == other_c and inverse == other_inverse
    else:
        old = odd.core_certificate(primes)
        assert c[:old["degree"]+1] == old["cyclotomic_coefficients"]
        assert inverse[:m] == old["inverse_period"]
    degree = prod(p-1 for p in primes)
    assert len(c) == 2*m+1 and c[degree] == 1
    assert not any(c[degree+1:])
    assert inverse == [inverse[k % m] for k in range(2*m+1)]
    minima = {}
    for k in range(1, 2*m+1):
        missing = tuple(p for p in primes if k % p)
        candidate = (c[k]+inverse[k], k)
        if missing not in minima or candidate < minima[missing]:
            minima[missing] = candidate
    assert len(minima) == 2**len(primes)
    return {"modulus": m, "primes": primes, "degree": degree,
            "c": c[:degree+1], "inverse_period": inverse[:m], "minima": minima}


def one_prime(r):
    primes = (3, 5, 7, r)
    cores, bounds, class_rows, core_rows = {}, {}, [], []
    for mask in range(1, 16):
        support = tuple(primes[i] for i in range(4) if mask >> i & 1)
        data = core(support, r)
        cores[mask] = data
        payload = json.dumps({"cyclotomic_coefficients": data["c"],
                              "inverse_period": data["inverse_period"]},
                             separators=(",", ":"), sort_keys=True).encode()
        core_rows.append({"modulus": data["modulus"], "primes": list(support),
                          "degree": data["degree"], "arrays_sha256": hashlib.sha256(payload).hexdigest()})
        for missing, (twice_minimum, witness) in data["minima"].items():
            u = sum(1 << i for i in range(4) if primes[i] in missing)
            bounds[mask, u] = Q(twice_minimum, 2)
            class_rows.append({"core": data["modulus"], "missing_primes": list(missing),
                               "minimum": str(Q(twice_minimum, 2)), "witness": witness})
    vertices, lookup = [], {}
    for states in product((0, 1, 2), repeat=4):
        value = Q(1, 2)
        for mask in range(1, 16):
            ids = tuple(i for i in range(4) if mask >> i & 1)
            if any(states[i] == 0 for i in ids):
                continue
            missing = sum(1 << i for i in ids if states[i] == 1)
            weight = prod(Q(1, primes[i] if states[i] == 1 else primes[i]-1) for i in ids)
            value += bounds[mask, missing]*weight
        lookup[states] = value
        vertices.append({"states": list(states), "value": str(value)})
    boundary = lookup[(1, 1, 1, 1)]
    other_minimum = min(value for states, value in lookup.items() if states != (1, 1, 1, 1))
    restricted = []
    for i, p in enumerate(primes):
        states = tuple(2 if j == i else 1 for j in range(4))
        mixture = boundary/p + (1-Q(1, p))*lookup[states]
        restricted.append({"prime": p, "interior_vertex": str(lookup[states]),
                           "restricted_vertex": str(mixture)})

    # The zero-valuation case retains the same n across all divisors.
    m = prod(primes)
    smallest = None
    count = 0
    for n in range(2, 2*m+1):
        if gcd(n, m) != 1:
            continue
        numerator = m  # d=1 contributes1/2, denominator2m
        for data in cores.values():
            c = data["c"]
            coefficient = (c[n] if n < len(c) else 0) + data["inverse_period"][n % data["modulus"]]
            numerator += (m//data["modulus"])*coefficient
        candidate = (numerator, n)
        if smallest is None or candidate < smallest:
            smallest = candidate
        count += 1
    coupled = Q(smallest[0], 2*m)
    repaired = min(other_minimum, coupled,
                   *(Q(row["restricted_vertex"]) for row in restricted))
    assert other_minimum > 0
    assert count == 2*prod(p-1 for p in primes)-1
    return {"r": r, "support": list(primes), "classes": class_rows,
            "core_arrays": core_rows,
            "new_core_coefficient_comparisons": sum(2*(2*c["modulus"]+1)
                                                    for c in cores.values() if r in c["primes"]),
            "vertices": vertices, "all_boundary_vertex": str(boundary),
            "other_vertex_minimum": str(other_minimum),
            "restricted_vertices": restricted,
            "coupled_coprime": {"minimum": str(coupled), "witness": smallest[1],
                                "finite_window": [2, 2*m], "candidate_count": count},
            "repaired_lower_bound": str(repaired), "pass": repaired > 0}


def main():
    parser = ArgumentParser()
    parser.add_argument("--output", default=str(Path(__file__).with_name("FOUR_PRIME_CERTIFICATE.json")))
    parser.add_argument("--progress", action="store_true")
    args = parser.parse_args()
    rows = []
    for r in range(11, 293):
        if not is_prime(r):
            continue
        row = one_prime(r)
        rows.append(row)
        if args.progress:
            print(json.dumps({key: row[key] for key in ("r", "all_boundary_vertex", "repaired_lower_bound", "pass")}), flush=True)
    assert len(rows) == 57 and max(row["r"] for row in rows) == 283
    core105 = odd.core_certificate((3, 5, 7))
    assert max(map(abs, core105["inverse_period"])) == 1
    assert sum(map(abs, core105["cyclotomic_coefficients"])) == 35
    high = Q(1, 105)-Q(131, 48*(293-1))
    assert high == Q(29, 163520) > 0
    finite_minimum = min(Q(row["repaired_lower_bound"]) for row in rows)
    assert finite_minimum == Q(59, 25410) > high
    other_minimum = min(Q(row["other_vertex_minimum"]) for row in rows)
    restricted_minimum = min(Q(item["restricted_vertex"]) for row in rows
                             for item in row["restricted_vertices"])
    coupled_minimum = min(Q(row["coupled_coprime"]["minimum"]) for row in rows)
    assert other_minimum == Q(5, 528)
    assert restricted_minimum == Q(59, 25410)
    assert coupled_minimum == Q(16, 77)
    assert all(row["pass"] for row in rows)
    out = {"status": "EXACT_FINITE_CERTIFICATE_PASS_NOT_LEAN", "finite_r_cases": len(rows),
           "claim": "For every prime r>7, all a,b,c,d>=0 and all n>=2, s_{3^a*5^b*7^c*r^d}(n)>=29/163520.",
           "one_factor2_corollary": "For the same odd M and n>=2, s_{2M}(n)>=29/327040.",
           "scope": "Fixed first three odd primes; arbitrary fourth prime, all odd exponents and all degrees; no arbitrary additional powers of2 and no general four-prime support claim.",
           "dependency_sha256": DEPENDENCIES,
           "core105_inverse_height": 1, "core105_polynomial_l1_norm": 35,
           "generic_added_prime_budget": "131/[48(r-1)]",
           "large_r_condition": "r>=293 prime", "large_r_lower_bound": str(high),
           "finite_minimum": str(finite_minimum),
           "aggregate_finite_bounds": {"non_all_boundary_vertices": str(other_minimum),
                                       "restricted_all_boundary_vertices": str(restricted_minimum),
                                       "correlated_coprime_coefficients": str(coupled_minimum)},
           "checks": {"finite_cores_with_repetitions": sum(len(row["core_arrays"]) for row in rows),
                      "distinct_squarefree_cores": len({c["modulus"] for row in rows for c in row["core_arrays"]}),
                      "new_core_coefficient_comparisons": sum(row["new_core_coefficient_comparisons"] for row in rows),
                      "class_minima_with_repetitions": sum(len(row["classes"]) for row in rows),
                      "vertices": sum(len(row["vertices"]) for row in rows),
                      "coupled_coprime_coefficients": sum(row["coupled_coprime"]["candidate_count"] for row in rows),
                      "largest_squarefree_core": 105*283,
                      "largest_degree_window_endpoint": 2*105*283,
                      "all_other_vertices_positive": True,
                      "all_valuation_restrictions_and_coupled_minima_positive": True},
           "all_finite_cases_pass": all(row["pass"] for row in rows), "cases": rows}
    Path(args.output).write_text(json.dumps(out, indent=2, sort_keys=True)+"\n")
    print(json.dumps({k: v for k, v in out.items() if k != "cases"}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

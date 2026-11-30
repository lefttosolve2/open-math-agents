#!/usr/bin/env python3
"""Exact certificate for arbitrary powers of 2 over three fixed odd supports.

The dependency is the separately reviewed and frozen odd-family core builder.
This script does not modify that builder or its certificate. See
DYADIC_EXTENSION.md for the all-degree/all-exponent reduction.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from pathlib import Path
import hashlib
import importlib.util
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
spec = importlib.util.spec_from_file_location("reviewed_odd_family", BASE / "three_prime_positivity.py")
odd = importlib.util.module_from_spec(spec)
spec.loader.exec_module(odd)


def h(core, k):
    polynomial = core["cyclotomic_coefficients"]
    cycle = core["inverse_period"]
    return Q((polynomial[k] if k < len(polynomial) else 0)
             + cycle[k % len(cycle)], 2)


def kernel(core, t, k):
    value = Q(3, 2) * h(core, (2**t)*k) - Q(1, 2**(t+1)) * h(core, k)
    for ell in range(1, t):
        value += Q(1, 2**(t-ell+1)) * h(core, (2**ell)*k)
    return value


def make_bounds(primes, t):
    bounds, rows = {}, []
    for mask in range(1, 8):
        indices = tuple(i for i in range(3) if mask >> i & 1)
        support = tuple(primes[i] for i in indices)
        core = odd.core_certificate(support)
        m = core["modulus"]
        for missing_mask in range(8):
            if missing_mask & ~mask:
                continue
            candidates = []
            for k in range(1, 3*m + 1, 2):
                if all((k % primes[i] != 0) == bool(missing_mask >> i & 1)
                       for i in indices):
                    candidates.append((kernel(core, t, k), k))
            minimum, witness = min(candidates)
            bounds[mask, missing_mask] = minimum
            rows.append({"core": m, "support_mask": mask,
                         "missing_mask": missing_mask,
                         "minimum": str(minimum), "witness_odd_k": witness,
                         "odd_degree_window": [1, 3*m],
                         "candidate_count": len(candidates)})
    return bounds, rows


def vertex(primes, t, states, bounds):
    value = Q(1) - Q(3, 2**(t+2))
    terms = []
    for mask in range(1, 8):
        indices = tuple(i for i in range(3) if mask >> i & 1)
        if any(states[i] == 0 for i in indices):
            continue
        missing = sum(1 << i for i in indices if states[i] == 1)
        weight = prod(Q(1, primes[i] if states[i] == 1 else primes[i]-1)
                      for i in indices)
        term = bounds[mask, missing] * weight
        value += term
        terms.append({"core": prod(primes[i] for i in indices),
                      "minimum": str(bounds[mask, missing]),
                      "weight": str(weight), "contribution": str(term)})
    return value, terms


def coupled_105():
    cores = [odd.core_certificate(tuple(p for i, p in enumerate((3, 5, 7))
                                        if mask >> i & 1))
             for mask in range(1, 8)]
    rows = []
    for k in range(1, 316, 2):
        if gcd(k, 105) != 1:
            continue
        # h_1(2k)=1/2. h_1(k)=0 at k=1, otherwise1/2.
        value = Q(3, 4) - (Q(1, 8) if k > 1 else 0)
        value += sum((kernel(core, 1, k) / core["modulus"]
                      for core in cores), Q())
        rows.append({"odd_k": k, "value": str(value)})
    minimum = min((Q(row["value"]), row["odd_k"]) for row in rows)
    assert minimum == (Q(13, 60), 53)
    return {"expression": "(3/2)*s_105(2k)-(1/4)*s_105(k)",
            "restriction": "k>=1 odd and gcd(k,105)=1",
            "finite_window": [1, 315], "candidate_count": len(rows),
            "minimum": str(minimum[0]), "witness_odd_k": minimum[1],
            "values": rows}


def make_certificate():
    cases = []
    special = None
    positive_minima = []
    expected = {
        (3, 5, 7): (Q(-11, 420), Q(29, 140), Q(143, 672), Q(53, 168), Q(1439, 4480)),
        (3, 5, 11): (Q(23, 660), Q(169, 660), Q(71, 220), Q(4007, 10560), Q(8131, 21120)),
        (3, 5, 13): (Q(7, 390), Q(881, 3120), Q(133, 390), Q(967, 2496), Q(207, 520)),
    }
    for primes in odd.EXCEPTIONS:
        for t in range(1, 6):
            bounds, bound_rows = make_bounds(primes, t)
            vertices = []
            lookup = {}
            for states in product((0, 1, 2), repeat=3):
                value, terms = vertex(primes, t, states, bounds)
                lookup[states] = value
                vertices.append({"states": list(states), "value": str(value),
                                 "terms": terms})
            minimum = min(lookup.values())
            assert minimum == expected[primes][t-1]
            if primes == (3, 5, 7) and t == 1:
                nonpositive = [states for states, value in lookup.items() if value <= 0]
                assert nonpositive == [(1, 1, 1)]
                other_minimum = min(v for st, v in lookup.items() if st != (1, 1, 1))
                assert other_minimum == Q(3, 20)
                restricted = []
                for i, p in enumerate(primes):
                    states = [1, 1, 1]
                    states[i] = 2
                    interior = lookup[tuple(states)]
                    mixture = lookup[(1, 1, 1)] / p + (1-Q(1, p))*interior
                    assert mixture > Q(3, 20)
                    restricted.append({"restricted_prime": p, "x_upper": str(Q(1, p)),
                                       "interior_vertex": str(interior),
                                       "restricted_vertex": str(mixture)})
                special = {"bad_vertex": str(lookup[(1, 1, 1)]),
                           "other_vertex_minimum": str(other_minimum),
                           "restricted_vertices": restricted,
                           "coupled_coprime_case": coupled_105(),
                           "corrected_uniform_lower_bound": str(Q(3, 20))}
                positive_minima.append(Q(3, 20))
            else:
                assert minimum > Q(1, 210)
                positive_minima.append(minimum)
            cases.append({"primes": list(primes), "two_valuation": t,
                          "base_lower_bound": str(Q(1)-Q(3, 2**(t+2))),
                          "class_minima": bound_rows,
                          "vertices": vertices, "raw_minimum": str(minimum)})
    assert min(positive_minima) == Q(7, 390)
    delta, upper = Q(1, 105), Q(5, 4)
    tail = (2-Q(1, 64))*delta - upper/Q(128)
    assert tail == Q(491, 53760) > Q(1, 210)
    return {
        "schema": "a086811-dyadic-exceptional-support-positivity-v1",
        "status": "EXACT_FINITE_CERTIFICATE_PASS_NOT_LEAN",
        "claim": "For r in {7,11,13}, a,b,c,d>=0 and n>=2, s_{2^a*3^b*5^c*r^d}(n)>=1/210.",
        "scope": "Three fixed prime-support families, unbounded powers and coefficient degree; not arbitrary three odd primes and not the general catalogue theorem.",
        "dependency_sha256": DEPENDENCIES,
        "vertex_states": {"0": "absent", "1": "boundary 1/p", "2": "interior 1/(p-1)"},
        "finite_cases": cases,
        "special_105_two_valuation1": special,
        "dyadic_tail": {"condition": "v2(n)>=6 and exponent_of2>=v2(n)+1",
                        "odd_lower_bound": str(delta), "odd_upper_bound": str(upper),
                        "minimum_tail_bound": str(tail),
                        "claimed_uniform_bound": str(Q(1, 210))},
        "checks": {"finite_valuation_cases": len(cases),
                   "raw_vertices": sum(len(c["vertices"]) for c in cases),
                   "class_minima_with_repeated_cores": sum(len(c["class_minima"]) for c in cases),
                   "raw_nonpositive_vertices": 1,
                   "nonpositive_vertex_resolved_by_valuation_split_and_coupling": True,
                   "positive_finite_case_minimum_after_resolution": str(min(positive_minima))},
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    certificate = make_certificate()
    if args.output:
        Path(args.output).write_text(json.dumps(certificate, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps({"status": certificate["status"], "checks": certificate["checks"],
                      "dyadic_tail": certificate["dyadic_tail"],
                      "special_case": {k: v for k, v in certificate["special_105_two_valuation1"].items()
                                       if k != "coupled_coprime_case"}}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

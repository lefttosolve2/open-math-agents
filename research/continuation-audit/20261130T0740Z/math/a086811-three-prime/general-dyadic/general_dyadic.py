#!/usr/bin/env python3
"""Exact certificate: complete divisor averages with at most3 odd primes.

Dependencies are separately frozen proof/certificate packets. This script
checks their hashes and never modifies them. All arithmetic is exact.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import isqrt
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
    "dyadic-extension/dyadic_extension.py": "e44791b5b38a2815c0faa16235a63be052530d8e959c1e4eed989c35523d4d14",
    "dyadic-extension/DYADIC_CERTIFICATE.json": "83d522de542c33278123528845b0673a72d726584da6550dc2211c628abd62d0",
    "dyadic-extension/DYADIC_EXTENSION.md": "2710dcaf70ea9efde143f1f079959237ddf40eeea8f560632891b03fbc89a920",
}
for name, digest in DEPENDENCIES.items():
    assert hashlib.sha256((BASE / name).read_bytes()).hexdigest() == digest
spec = importlib.util.spec_from_file_location("frozen_dyadic_extension", BASE / "dyadic-extension/dyadic_extension.py")
dyadic = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dyadic)
DELTA = Q(1, 153720)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def upper_bound(p, q, r):
    return (Q(1, 2) + sum((Q(1, 2*(v-1)) for v in (p, q, r)), Q())
            + Q(1, (p-1)*(q-1)) + Q(1, (p-1)*(r-1))
            + Q(2, (q-1)*(r-1)))


def generic_anchors():
    anchors = []
    expected = {(5, 7, 11): Q(2221, 36960),
                (3, 7, 61): DELTA,
                (3, 11, 17): Q(947, 59840)}
    for primes, target in expected.items():
        lower = dyadic.odd.crude_bound(*primes)
        upper = upper_bound(*primes)
        critical = Q(3, 2)*lower - upper/4
        assert critical == target >= DELTA
        assert lower > 0 and lower + upper/2 > 0
        anchors.append({"primes": list(primes), "odd_lower_L": str(lower),
                        "odd_upper_U": str(upper), "critical_B": str(critical)})
    return anchors


def two_prime_base():
    cases = []
    expected = (Q(3, 20), Q(23, 60), Q(209, 480), Q(59, 120), Q(95, 192))
    for t in range(1, 6):
        bounds, _ = dyadic.make_bounds((3, 5, 7), t)
        rows = []
        for pair in product((0, 1, 2), repeat=2):
            states = (*pair, 0)
            value, terms = dyadic.vertex((3, 5, 7), t, states, bounds)
            rows.append({"states_3_5": list(pair), "value": str(value), "terms": terms})
        minimum = min(Q(row["value"]) for row in rows)
        assert minimum == expected[t-1] >= Q(3, 20)
        cases.append({"two_valuation": t, "minimum": str(minimum), "vertices": rows})
    lower, upper = Q(13, 120), Q(1)
    tail = (2-Q(1, 64))*lower - upper/128
    assert tail == Q(1591, 7680) > Q(3, 20)
    absolute_budget = Q(1, 2) + Q(1, 2) + Q(1, 4) + Q(2, 2*4)
    assert absolute_budget == Q(3, 2)
    large_prime_lower = Q(3, 20) - 2*absolute_budget/(23-1)
    assert large_prime_lower == Q(3, 220) > DELTA
    return {"finite_cases": cases, "odd_lower_bound": str(lower),
            "odd_upper_bound": str(upper), "tail_at_two_valuation6": str(tail),
            "critical_uniform_lower_bound": str(Q(3, 20)),
            "added_r_budget_numerator": str(absolute_budget),
            "dyadic_absolute_weight_strict_upper_bound": 2,
            "large_r_condition": "r>=23 prime",
            "large_r_uniform_lower_bound": str(large_prime_lower)}


def finite_supports():
    supports = [(3, 5, r) for r in range(7, 23) if is_prime(r)]
    supports += [(3, 7, r) for r in range(11, 61) if is_prime(r)]
    supports += [(3, 11, 13)]
    assert len(supports) == 19
    assert all(len(set(ps)) == 3 and all(is_prime(p) for p in ps) for ps in supports)
    return supports


def finite_certificate():
    prior = json.loads((BASE / "dyadic-extension/DYADIC_CERTIFICATE.json").read_text())
    repair = prior["special_105_two_valuation1"]
    assert Q(repair["corrected_uniform_lower_bound"]) == Q(3, 20)
    assert Q(repair["coupled_coprime_case"]["minimum"]) == Q(13, 60)
    cases, core_map = [], {}
    raw_nonpositive = []
    adjusted_minima = []
    for primes in finite_supports():
        for mask in range(1, 8):
            support = tuple(p for i, p in enumerate(primes) if mask >> i & 1)
            core = dyadic.odd.core_certificate(support)
            core_map[core["modulus"]] = {
                "modulus": core["modulus"], "primes": list(support),
                "degree": core["degree"],
                "cyclotomic_coefficients": core["cyclotomic_coefficients"],
                "inverse_period": core["inverse_period"],
            }
        for t in range(1, 6):
            bounds, classes = dyadic.make_bounds(primes, t)
            rows = []
            for states in product((0, 1, 2), repeat=3):
                value, terms = dyadic.vertex(primes, t, states, bounds)
                rows.append({"states": list(states), "value": str(value), "terms": terms})
                if value <= 0:
                    raw_nonpositive.append((primes, t, states, value))
            minimum = min(Q(row["value"]) for row in rows)
            adjusted = Q(3, 20) if (primes, t) == ((3, 5, 7), 1) else minimum
            assert adjusted > DELTA
            adjusted_minima.append(adjusted)
            cases.append({"primes": list(primes), "two_valuation": t,
                          "base_lower_bound": str(Q(1)-Q(3, 2**(t+2))),
                          "class_minima": classes, "vertices": rows,
                          "raw_minimum": str(minimum), "resolved_lower_bound": str(adjusted)})
    assert raw_nonpositive == [((3, 5, 7), 1, (1, 1, 1), Q(-11, 420))]
    assert min(adjusted_minima) == Q(7, 390)
    # Recompute the correlated check rather than merely reading its old output.
    assert dyadic.coupled_105() == repair["coupled_coprime_case"]
    return {"supports": [list(ps) for ps in finite_supports()],
            "cores": [core_map[m] for m in sorted(core_map)],
            "cases": cases, "inherited_and_recomputed_critical_repair": repair,
            "minimum_after_repair": str(min(adjusted_minima)),
            "checks": {"supports": len(finite_supports()), "valuation_cases": len(cases),
                       "distinct_squarefree_cores": len(core_map),
                       "class_minima_with_repetitions": sum(len(case["class_minima"]) for case in cases),
                       "raw_vertices": sum(len(case["vertices"]) for case in cases),
                       "raw_nonpositive_vertices": len(raw_nonpositive),
                       "largest_core": max(core_map),
                       "largest_odd_k_window_endpoint": 3*max(core_map)}}


def make_certificate():
    finite = finite_certificate()
    tail = (2-Q(1, 64))*Q(1, 105) - Q(5, 4)/128
    assert tail == Q(491, 53760) > DELTA
    assert Q(1, 210) > DELTA
    return {
        "schema": "a086811-all-moduli-at-most-three-odd-primes-v1",
        "status": "EXACT_FINITE_CERTIFICATE_PASS_NOT_LEAN",
        "definition": "C1=1-x; Cd=Phi_d for d>1; s_M(n)=[x^n]sum_{d|M}(Cd+1/Cd)/(2d)",
        "claim": "For every positive integer M with at most three distinct odd prime divisors, and every integer n>=2, s_M(n)>=1/153720.",
        "quantifiers": "All choices of odd primes, all prime exponents including arbitrary exponent of2, and all coefficient degrees n>=2.",
        "scope": "Complete divisor-average auxiliary family; catalogue moduli eventually have more odd primes, so the general A086811 sign conjecture remains open.",
        "dependency_sha256": DEPENDENCIES,
        "generic_anchors": generic_anchors(),
        "large_r_after_3_5_base": two_prime_base(),
        "finite_remainder": finite,
        "universal_dyadic_tail_at_t6": str(tail),
        "uniform_lower_bound": str(DELTA),
        "range_partition": [
            "p>=5: monotone generic anchor(5,7,11)",
            "p=3,q=5,r>=23: 3/20 base minus3/(r-1)",
            "p=3,q=5,r<23: five listed finite supports",
            "p=3,q=7,r>=61: monotone generic anchor(3,7,61)",
            "p=3,q=7,r<61: thirteen listed finite supports",
            "p=3,q>=11,r>=17: monotone generic anchor(3,11,17)",
            "p=3,q=11,r=13: one listed finite support",
        ],
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    certificate = make_certificate()
    if args.output:
        Path(args.output).write_text(json.dumps(certificate, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps({"status": certificate["status"],
                      "claim": certificate["claim"],
                      "finite_checks": certificate["finite_remainder"]["checks"],
                      "finite_minimum_after_repair": certificate["finite_remainder"]["minimum_after_repair"],
                      "generic_anchors": certificate["generic_anchors"],
                      "large_r_lower": certificate["large_r_after_3_5_base"]["large_r_uniform_lower_bound"]},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

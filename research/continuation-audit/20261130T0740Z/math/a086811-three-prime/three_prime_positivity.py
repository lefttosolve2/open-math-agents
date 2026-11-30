#!/usr/bin/env python3
"""Exact finite certificate for an all-degree, all-prime-power positivity lemma.

Run with Python 3, no dependencies:
    python three_prime_positivity.py --output THREE_PRIME_CERTIFICATE.json

The mathematical reduction, scope, and external height theorems are in
THREE_PRIME_POSITIVITY.md.  The finite computations use integers and Fraction.
Two separate algorithms construct each cyclotomic polynomial:
Euler factors in truncated power series, and exact polynomial division of
x^m-1 by the recursively constructed proper cyclotomic factors.
"""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
import json

Q = Fraction
EXCEPTIONS = ((3, 5, 7), (3, 5, 11), (3, 5, 13))


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def exact_divide(a, b):
    """Integer long division, returning the quotient; require zero remainder."""
    a, b = trim(a), trim(b)
    assert b[-1] in (-1, 1)
    assert len(a) >= len(b)
    quotient = [0] * (len(a) - len(b) + 1)
    for shift in range(len(quotient) - 1, -1, -1):
        term = a[shift + len(b) - 1] // b[-1]
        quotient[shift] = term
        for j, value in enumerate(b):
            a[shift + j] -= term * value
    assert not any(a)
    return trim(quotient)


def all_divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


@lru_cache(None)
def recursive_cyclotomic(m):
    """Standard Phi_1=x-1; no Euler/Mobius factors in this algorithm."""
    numerator = [-1] + [0] * (m - 1) + [1]
    denominator = [1]
    for d in all_divisors(m):
        if d != m:
            denominator = multiply(denominator, recursive_cyclotomic(d))
    return tuple(exact_divide(numerator, denominator))


def euler_pair(primes, limit):
    """C_m and its inverse, through limit, from squarefree Euler factors."""
    c = [1] + [0] * limit
    inverse = [1] + [0] * limit
    for bits in product((0, 1), repeat=len(primes)):
        d = prod(p for p, bit in zip(primes, bits) if bit)
        mobius = (-1) ** (len(primes) - sum(bits))
        for a, exponent in ((c, mobius), (inverse, -mobius)):
            if exponent == 1:
                for n in range(limit, d - 1, -1):
                    a[n] -= a[n - d]
            else:
                for n in range(d, limit + 1):
                    a[n] += a[n - d]
    return c, inverse


@lru_cache(None)
def core_certificate(primes):
    m = prod(primes)
    degree = prod(p - 1 for p in primes)
    c, inverse = euler_pair(primes, 2 * m)
    recursive = list(recursive_cyclotomic(m))
    assert len(recursive) == degree + 1
    assert c[:degree + 1] == recursive
    assert not any(c[degree + 1:])

    # R=(1-x^m)/C_m has degree <m and integral coefficients.  Thus
    # C_m^{-1}=R/(1-x^m), so its infinite coefficient sequence is periodic.
    r = exact_divide([1] + [0] * (m - 1) + [-1], recursive)
    assert len(r) <= m
    cycle = r + [0] * (m - len(r))
    assert inverse == [cycle[k % m] for k in range(2 * m + 1)]
    assert multiply(recursive, r) == [1] + [0] * (m - 1) + [-1]

    # All positive degrees reduce either to the polynomial prefix k<m
    # or the purely periodic interval m<=k<2m. Divisibility classes are
    # preserved by translation by m.
    minima = {}
    for missing_bits in product((0, 1), repeat=len(primes)):
        candidates = []
        for k in range(1, 2 * m + 1):
            if all((k % p != 0) == bool(bit)
                   for p, bit in zip(primes, missing_bits)):
                candidates.append((Q(c[k] + inverse[k], 2), k))
        minimum, witness = min(candidates)
        missing = tuple(p for p, bit in zip(primes, missing_bits) if bit)
        minima[missing] = (minimum, witness)
    assert minima[()][0] == Q(1, 2)
    return {
        "modulus": m,
        "primes": primes,
        "degree": degree,
        "cyclotomic_coefficients": recursive,
        "inverse_period": cycle,
        "minima": minima,
    }


def crude_bound(p, q, r):
    return (Q(1, 2) - Q(1, 2*p) - Q(1, 2*q) - Q(1, 2*r)
            - Q(1, (p-1)*(q-1)) - Q(1, (p-1)*(r-1))
            - Q(2, (q-1)*(r-1)))


def vertex_value(primes, states):
    """0=absent, 1=boundary weight1/p, 2=interior weight1/(p-1)."""
    value = Q(1, 2)
    terms = []
    for mask in range(1, 1 << len(primes)):
        indices = tuple(i for i in range(len(primes)) if mask >> i & 1)
        if any(states[i] == 0 for i in indices):
            continue
        core = tuple(primes[i] for i in indices)
        missing = tuple(primes[i] for i in indices if states[i] == 1)
        minimum, witness = core_certificate(core)["minima"][missing]
        weight = prod(Q(1, primes[i] if states[i] == 1 else primes[i]-1)
                      for i in indices)
        contribution = minimum * weight
        value += contribution
        terms.append({"core": prod(core), "missing_primes": list(missing),
                      "minimum": str(minimum), "weight": str(weight),
                      "contribution": str(contribution), "witness": witness})
    return value, terms


def make_certificate():
    cases = []
    cores = {}
    expected = {EXCEPTIONS[0]: Q(1, 105), EXCEPTIONS[1]: Q(1, 15),
                EXCEPTIONS[2]: Q(16, 195)}
    for primes in EXCEPTIONS:
        vertices = []
        for states in product((0, 1, 2), repeat=3):
            value, terms = vertex_value(primes, states)
            assert value > 0
            vertices.append({"states": list(states), "value": str(value),
                             "terms": terms})
        minimum = min(Q(v["value"]) for v in vertices)
        assert minimum == expected[primes]
        cases.append({"primes": list(primes), "vertex_count": len(vertices),
                      "minimum": str(minimum), "vertices": vertices})
        for mask in range(1, 8):
            core = tuple(p for i, p in enumerate(primes) if mask >> i & 1)
            data = core_certificate(core)
            cores[data["modulus"]] = {
                "modulus": data["modulus"], "primes": list(core),
                "degree": data["degree"],
                "cyclotomic_coefficients": data["cyclotomic_coefficients"],
                "inverse_period": data["inverse_period"],
                "finite_degree_window": [1, 2*data["modulus"]],
                "minima": [{"missing_primes": list(missing),
                            "minimum": str(minimum), "witness": witness}
                           for missing, (minimum, witness)
                           in sorted(data["minima"].items())],
            }

    anchors = []
    for primes in ((3, 5, 17), (3, 7, 11), (5, 7, 11)):
        bound = crude_bound(*primes)
        assert bound > Q(1, 105)
        anchors.append({"primes": list(primes), "bound": str(bound)})
    assert Q(13, 120) > Q(1, 105)  # <=2 odd prime factors
    return {
        "schema": "a086811-odd-three-prime-positivity-v1",
        "status": "EXACT_FINITE_CERTIFICATE_PASS_NOT_LEAN",
        "definition": "C1=1-x; Cd=Phi_d for d>1; s_M(n)=[x^n]sum_{d|M}(Cd+1/Cd)/(2d)",
        "claim": "For all positive odd M with at most three distinct prime factors and all integers n>=2, s_M(n)>=1/105.",
        "corollary": "For every such odd M and n>=2, s_{2M}(n)>=1/210.",
        "scope": "Auxiliary full divisor-average family; not the unrestricted catalogue theorem; no arbitrary power of2 corollary.",
        "vertex_states": {"0": "absent", "1": "boundary 1/p",
                          "2": "interior 1/(p-1)"},
        "generic_anchors": anchors,
        "cores": [cores[m] for m in sorted(cores)],
        "exceptional_cases": cases,
        "checks": {
            "distinct_squarefree_cores": len(cores),
            "residue_minimum_classes": sum(len(v["minima"]) for v in cores.values()),
            "vertices": sum(c["vertex_count"] for c in cases),
            "coefficient_methods_agree": True,
            "inverse_period_polynomial_identity_exact": True,
            "all_vertices_strictly_positive": True,
        },
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    certificate = make_certificate()
    serialized = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w", encoding="utf-8") as output:
            output.write(serialized)
    print(json.dumps({"status": certificate["status"],
                      "checks": certificate["checks"],
                      "minima": [{"primes": c["primes"], "minimum": c["minimum"]}
                                 for c in certificate["exceptional_cases"]],
                      "generic_anchors": certificate["generic_anchors"]},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

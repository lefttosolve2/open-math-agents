#!/usr/bin/env python3
"""Full exact canonical A086811 coefficients through a specified degree.

Integer square-root-core U/V products retain every prime. Superset sums
retain all forced small primes; exact divisor-scale corrections then give
the canonical (not merely squarefree) coefficient. Two cutoffs are author
cross-checks, not an independent review or Lean verification.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path
import hashlib
import json
import time

HERE = Path(__file__).resolve().parent
INPUT_SHA = "f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727"
assert hashlib.sha256((HERE/"inputs/DEGREE_COMPLETE_UV_BALANCE.md").read_bytes()).hexdigest() == INPUT_SHA
PRIMITIVE_SHA = "47d5cc416095256b2c0d6417010b2ca00dbff19ff09c58252c495cdace693556"
assert hashlib.sha256((HERE/"inputs/CATALOGUE_PRIMITIVE_REDUCTION.md").read_bytes()).hexdigest() == PRIMITIVE_SHA
SOURCE_BINDINGS = {
    "square_root_factorization": {
        "commit": "b08702192719d7539f333f5aa3bb0af4f3ea2413",
        "path": "research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/sign-recurrence-review/diagonal-uv-balance/DEGREE_COMPLETE_UV_BALANCE.md",
        "git_blob": "0669a3e5e567b6d10d86f660423198e921570ad1",
        "local_snapshot": "inputs/DEGREE_COMPLETE_UV_BALANCE.md",
        "sha256": INPUT_SHA,
        "equations_used": [1, 2, 3, 5, 6, 8, 9],
    },
    "primitive_candidate": {
        "commit": "dfe5a624d34189b99b7e46f9a1c1e0402154f66d",
        "path": "research/math-fleet/workers/w10/runs/20261130T040152Z/catalogue-primitive-reduction/CATALOGUE_PRIMITIVE_REDUCTION.md",
        "git_blob": "7b8458c3bbf568101cc9f3d8a7f1e50f642aab37",
        "local_snapshot": "inputs/CATALOGUE_PRIMITIVE_REDUCTION.md",
        "sha256": PRIMITIVE_SHA,
        "equations_used": [1, 2, 3, 5, 6, 8, 9],
    },
}


def prime_list(n):
    sieve = bytearray(b"\1")*(n+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            for j in range(p*p, n+1, p):
                sieve[j] = 0
    return tuple(p for p in range(2, n+1) if sieve[p])


def prime_factors(n, primes):
    out = []
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        out.append(n)
    return tuple(out)


def mobius(n, primes):
    sign = 1
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
    return -sign if n > 1 else sign


def base_pair(selected, degree):
    """R_b=prod_{j|b}(1-x^j)^mu(j), F_b=1/R_b, through degree."""
    r, f = [1]+[0]*degree, [1]+[0]*degree
    for bits in product((0, 1), repeat=len(selected)):
        j = prod(p for p, bit in zip(selected, bits) if bit)
        if j > degree:
            continue
        exponent = (-1)**sum(bits)
        for a, power in ((r, exponent), (f, -exponent)):
            if power == 1:
                for k in range(degree, j-1, -1):
                    a[k] -= a[k-j]
            else:
                for k in range(j, degree+1):
                    a[k] += a[k-j]
    return r, f


def times_large_prime_factor(current, base, p, degree):
    """Multiply by p+base(x^p), retaining every cross term to degree."""
    out = [(p+1)*value for value in current]
    for j in range(1, degree//p+1):
        coefficient = base[j]
        if coefficient:
            shift = j*p
            for i in range(degree-shift+1):
                out[i+shift] += coefficient*current[i]
    return out


def array_hash(a):
    return hashlib.sha256(json.dumps(a, separators=(",", ":")).encode()).hexdigest()


def compute(degree, cutoff, progress=False):
    assert degree >= 2 and cutoff >= isqrt(degree)
    primes = prime_list(degree)
    small = tuple(p for p in primes if p <= cutoff)
    large = tuple(p for p in primes if p > cutoff)
    assert not large or large[0]**2 > degree
    denominator_large = prod(p+1 for p in large)
    denominator_all = prod(p+1 for p in primes)
    weighted_cores, core_rows = [], []
    for mask in range(1 << len(small)):
        selected = tuple(p for i, p in enumerate(small) if mask >> i & 1)
        rbase, fbase = base_pair(selected, degree)
        rpoly, fpoly = rbase, fbase
        for p in large:
            rpoly = times_large_prime_factor(rpoly, fbase, p, degree)
            fpoly = times_large_prime_factor(fpoly, rbase, p, degree)
        assert rpoly[0] == fpoly[0] == denominator_large
        assert rpoly[1]+fpoly[1] == 0
        small_weight = prod(p for i, p in enumerate(small) if not (mask >> i & 1))
        numerator = [small_weight*(a+b) for a, b in zip(rpoly, fpoly)]
        numerator[0] = 0  # H=(R+F)/2-1; positive degrees are unchanged.
        weighted_cores.append(numerator)
        core_rows.append({"mask": mask, "core": prod(selected),
                          "small_weight_numerator": small_weight,
                          "R_base_sha256": array_hash(rbase),
                          "F_base_sha256": array_hash(fbase),
                          "weighted_H_numerator_sha256": array_hash(numerator)})
        if progress and (mask+1) % 64 == 0:
            print(json.dumps({"cutoff": cutoff, "cores_done": mask+1,
                              "cores_total": 1 << len(small)}), flush=True)

    # In-place superset zeta transform. J_A is the joint expectation with
    # every small prime in A forced, before dividing by its probability.
    for bit in range(len(small)):
        for mask in range(1 << len(small)):
            if mask >> bit & 1:
                continue
            destination, source = weighted_cores[mask], weighted_cores[mask | (1 << bit)]
            for k in range(degree+1):
                destination[k] += source[k]
    assert all(a[1] == 0 for a in weighted_cores)
    joint_hashes = [array_hash(a) for a in weighted_cores]
    squarefree = [Q(value, 2*denominator_all) for value in weighted_cores[0]]
    full = [Q() for _ in range(degree+1)]
    scale_rows = []
    for a in range(1, degree//2+1):
        factors = prime_factors(a, primes)
        mask = sum(1 << i for i, p in enumerate(small) if p in factors)
        forced_large = tuple(p for p in factors if p > cutoff)
        assert all(p > degree//a for p in forced_large)
        forced_large_denominator = prod(p+1 for p in forced_large)
        denominator = 2*denominator_all*a*forced_large_denominator
        for k in range(2, degree//a+1):
            full[a*k] += Q(weighted_cores[mask][k], denominator)
        scale_rows.append({"scale": a, "forced_small_mask": mask,
                           "forced_large_primes": list(forced_large),
                           "forced_large_probability_denominator": forced_large_denominator,
                           "maximum_lower_degree": degree//a})
    return full, squarefree, {
        "cutoff": cutoff, "small_primes": list(small), "large_primes": list(large),
        "core_count": len(core_rows), "all_prime_normalizer_numerator": denominator_all,
        "core_hashes": core_rows, "joint_numerator_sha256": joint_hashes,
        "scale_accounting": scale_rows, "degree1_joint_coefficients_all_zero": True,
        "full_coefficients_sha256": array_hash([str(value) for value in full]),
        "squarefree_coefficients_sha256": array_hash([str(value) for value in squarefree]),
    }


def make_certificate(degree, cutoffs, progress):
    first, squarefree, first_meta = compute(degree, cutoffs[0], progress)
    second, second_squarefree, second_meta = compute(degree, cutoffs[1], progress)
    assert first == second and squarefree == second_squarefree
    known = {
        2: Q(1, 2), 3: Q(1, 6), 4: Q(1, 3), 5: Q(1, 8), 6: Q(7, 24),
        7: Q(1, 18), 8: Q(7, 24), 9: Q(19, 144), 10: Q(31, 160),
        11: Q(1, 16), 12: Q(55, 192), 13: Q(13, 288), 14: Q(61, 288),
        15: Q(2287, 20160), 16: Q(733, 4032), 17: Q(667, 8064),
        18: Q(79, 336), 19: Q(55, 1344), 20: Q(221, 960),
        21: Q(8207, 120960), 22: Q(8467, 95040),
        53: Q(1753484317, 36404121600),
        77: Q(5912364907323491, 102217531259289600),
        106: Q(28769568774539206967, 788792245221685985280),
    }
    for n, value in known.items():
        if n <= degree:
            assert first[n] == value, (n, first[n], value)
    primes = prime_list(degree)
    primitive = [Q() for _ in range(degree+1)]
    for divisor in range(1, degree+1):
        mu = mobius(divisor, primes)
        if mu:
            for k in range(1, degree//divisor+1):
                primitive[divisor*k] += Q(mu, divisor)*first[k]
    product_plus_one = 1
    rows = []
    for n in range(2, degree+1):
        if n in primes:
            product_plus_one *= n+1
        catalogue = n*product_plus_one*first[n]
        primitive_integer = n*product_plus_one*primitive[n]
        assert catalogue.denominator == primitive_integer.denominator == 1
        reconstructed = sum((primitive[n//d]/d for d in range(1, n+1) if n % d == 0), Q())
        assert reconstructed == first[n]
        rows.append({"n": n, "e_n": str(first[n]), "squarefree_h_n": str(squarefree[n]),
                     "prime_power_correction": str(first[n]-squarefree[n]),
                     "catalogue_integer_b_n": catalogue.numerator,
                     "primitive_a_n": str(primitive[n]),
                     "primitive_integer_A_n": primitive_integer.numerator,
                     "e_n_positive": first[n] > 0, "primitive_positive": primitive[n] > 0})
    minimum_e = min((first[n], n) for n in range(2, degree+1))
    minimum_primitive = min((primitive[n], n) for n in range(2, degree+1))
    complements = [
        {"p": p, "m": m, "n": p*m,
         "e_pm_minus_e_m_over_p": str(first[p*m]-first[m]/p)}
        for p in primes for m in range(2, degree//p+1)
    ]
    complement_minimum = min(
        ((Q(row["e_pm_minus_e_m_over_p"]), row["p"], row["m"]) for row in complements),
        default=None,
    )
    primitive_counterexample = None
    if degree >= 196:
        assert primitive[196] == first[196]-first[98]/2-first[28]/7+first[14]/14 < 0
        primitive_counterexample = {
            "n": 196, "a_n": str(primitive[196]), "e_n": str(first[196]),
            "identity": "a196=e196-e98/2-e28/7+e14/14",
            "input_e_values": {str(n): str(first[n]) for n in (14, 28, 98, 196)},
            "refuted_claim": "The complete ordinary Euler-partition gcd-one coefficient a_n is nonnegative for every n>=2.",
            "original_canonical_coefficient_remains_positive": first[196] > 0,
        }
    return {
        "schema": "a086811-canonical-interval-v1",
        "status": "EXACT_CANONICAL_INTERVAL_AUTHOR_CERTIFICATE",
        "degree_interval": [2, degree], "primes": list(primes),
        "input_factorization_sha256": INPUT_SHA,
        "source_repository": "tharunekam/open-math-agents",
        "source_bindings": SOURCE_BINDINGS,
        "normalization": "e_n=s_{n*primorial(n)}(n)/prod_{p<=n}(1+1/p); b(n,Q)=n*prod_{p<=n}(p+1)*e_n for prime Q>n.",
        "scope": "Ordinary finite exact coefficient result. No general sign theorem, Lean proof or catalogue acceptance. Two cutoff computations are author cross-checks.",
        "evaluations": [first_meta, second_meta], "rows": rows,
        "primitive_counterexample": primitive_counterexample,
        "single_prime_complements": {
            "scope": "Every prime p and integer m>=2 with p*m<=the certificate degree; finite ordinary Euler-partition complement excluding the all-p-divisible block.",
            "pair_count": len(complements), "rows": complements,
            "strictly_positive_count": sum(Q(row["e_pm_minus_e_m_over_p"]) > 0 for row in complements),
            "nonpositive_pairs": [[row["p"], row["m"]] for row in complements if Q(row["e_pm_minus_e_m_over_p"]) <= 0],
            "minimum": None if complement_minimum is None else {
                "value": str(complement_minimum[0]), "p": complement_minimum[1], "m": complement_minimum[2]},
        },
        "checks": {"two_author_cutoffs_agree": True,
                   "known_endpoint_comparisons": sum(n <= degree for n in known),
                   "all_catalogue_integers_integral": True,
                   "primitive_inverse_transform_all_rows": True,
                   "positive_canonical_count": sum(row["e_n_positive"] for row in rows),
                   "nonpositive_canonical_indices": [row["n"] for row in rows if not row["e_n_positive"]],
                   "positive_primitive_count": sum(row["primitive_positive"] for row in rows),
                   "nonpositive_primitive_indices": [row["n"] for row in rows if not row["primitive_positive"]],
                   "minimum_e_n": {"n": minimum_e[1], "value": str(minimum_e[0])},
                   "minimum_primitive_a_n": {"n": minimum_primitive[1], "value": str(minimum_primitive[0])}},
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("--degree", type=int, default=512)
    parser.add_argument("--cutoffs", type=int, nargs=2, default=(22, 23))
    parser.add_argument("--output", default=str(HERE/"CANONICAL_INTERVAL_512.json"))
    parser.add_argument("--progress", action="store_true")
    args = parser.parse_args()
    started = time.monotonic()
    certificate = make_certificate(args.degree, args.cutoffs, args.progress)
    Path(args.output).write_text(json.dumps(certificate, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": certificate["status"],
                      "interval": certificate["degree_interval"], "prime_count": len(certificate["primes"]),
                      "checks": certificate["checks"],
                      "elapsed_seconds_diagnostic_only": round(time.monotonic()-started, 3)}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

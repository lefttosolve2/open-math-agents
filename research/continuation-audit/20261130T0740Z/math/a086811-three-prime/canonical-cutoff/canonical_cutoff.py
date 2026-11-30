#!/usr/bin/env python3
"""Exact checks for cutoff reduction and a lifted existential counterexample.

The new finite checks use direct divisor Euler products, not another packet's
coefficient implementation. The existential negative coefficient at M_star
is an explicitly identified, separately reviewed repository input; this
script does not claim to compute its unknown degree or reprove its Fourier
certificate.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, isqrt, prod
from pathlib import Path
import json
import hashlib

M_STAR = 100280245065
PRIMES_STAR = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
Q_LIFT = 200560490131
HERE = Path(__file__).resolve().parent
INPUT_SHA256 = {
    "inputs/FINITE_MODULUS_OBSTRUCTION.md": "823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521",
    "inputs/PRIME_POWER_REDUCTION.md": "5b6a775bf6066e4ea630b6dcd37e090e8aaca1b8346f61fd6b69158b0f701c50",
}
for name, digest in INPUT_SHA256.items():
    assert hashlib.sha256((HERE/name).read_bytes()).hexdigest() == digest
SOURCE = {
    "repository": "tharunekam/open-math-agents",
    "commit": "96c1569854090874e2fe296785bb217dbc508f45",
    "path": "research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md",
    "git_blob_sha": "c122a7dc9869613d92bfe1e3cecd7e3921570271",
    "ordinary_proof_sha256": "823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521",
    "premise": "There exists n with M_star+2<=n<=2*M_star-1 and s_{M_star}(n)<-29/4.",
    "degree_witness_status": "Existential; no particular n is provided by this packet or its input.",
}


@lru_cache(None)
def factor(m):
    assert m >= 1
    factors = []
    p = 2
    while p*p <= m:
        exponent = 0
        while m % p == 0:
            m //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
        p = 3 if p == 2 else p+2
    if m > 1:
        factors.append((m, 1))
    return tuple(factors)


def is_prime(m):
    return m >= 2 and factor(m) == ((m, 1),)


def primes_upto(n):
    return tuple(p for p in range(2, n+1) if is_prime(p))


def valuation(n, p):
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


def divisors(m):
    values = [1]
    for p, exponent in factor(m):
        values = [old*p**e for old in values for e in range(exponent+1)]
    return values


@lru_cache(None)
def direct_pair(d, n):
    """Only nonzero Mobius factors, through degree n; C1=1-x is automatic."""
    c, inverse = [1]+[0]*n, [1]+[0]*n
    ps = tuple(p for p, _ in factor(d))
    for bits in product((0, 1), repeat=len(ps)):
        radical_divisor = prod(p for p, bit in zip(ps, bits) if bit)
        j = d//radical_divisor
        if j > n:
            continue
        mobius = (-1)**sum(bits)
        for a, exponent in ((c, mobius), (inverse, -mobius)):
            if exponent == 1:
                for k in range(n, j-1, -1):
                    a[k] -= a[k-j]
            else:
                for k in range(j, n+1):
                    a[k] += a[k-j]
    return c[n], inverse[n]


@lru_cache(None)
def s(m, n):
    return sum((Q(sum(direct_pair(d, n)), 2*d) for d in divisors(m)), Q())


def reduced_modulus(m, n):
    return prod(p**min(exponent, valuation(n, p)+1)
                for p, exponent in factor(m) if p <= n)


def high_prime_factor(m, n):
    return prod(Q(p+1, p) for p, _ in factor(m) if p > n)


def normalizer(m):
    return prod(Q(p+1, p) for p, _ in factor(m))


def structural_checks():
    checks = 0
    for n in range(2, 13):
        for m in range(1, 129):
            reduced = reduced_modulus(m, n)
            multiplier = high_prime_factor(m, n)
            assert s(m, n) == multiplier*s(reduced, n)
            assert s(m, n)/normalizer(m) == s(reduced, n)/normalizer(reduced)
            checks += 1
    saturated = []
    for n in range(2, 13):
        canonical = n*prod(primes_upto(n))
        q = n+1
        while not is_prime(q):
            q += 1
        r = q+1
        while not is_prime(r):
            r += 1
        extensions = (canonical*2**3, canonical*q, canonical*q**2*r)
        rows = []
        for m in extensions:
            assert reduced_modulus(m, n) == canonical
            multiplier = high_prime_factor(m, n)
            assert s(m, n) == multiplier*s(canonical, n)
            rows.append({"modulus": m, "positive_multiplier": str(multiplier),
                         "coefficient": str(s(m, n))})
        saturated.append({"degree": n, "canonical_modulus": canonical,
                          "canonical_coefficient": str(s(canonical, n)),
                          "extensions": rows})
    examples = [
        {"name": "adding a relevant prime decreases the coefficient", "degree": 4,
         "moduli": [1, 3], "coefficients": [str(s(1, 4)), str(s(3, 4))]},
        {"name": "raising an exponent to the effective threshold decreases the coefficient", "degree": 6,
         "moduli": [2, 4, 8], "coefficients": [str(s(m, 6)) for m in (2, 4, 8)]},
        {"name": "a prime above the degree contributes only one factor regardless of its exponent", "degree": 4,
         "moduli": [3, 15, 75], "coefficients": [str(s(m, 4)) for m in (3, 15, 75)],
         "normalized_coefficients": [str(s(m, 4)/normalizer(m)) for m in (3, 15, 75)]},
    ]
    assert examples[0]["coefficients"] == ["1/2", "1/3"]
    assert examples[1]["coefficients"] == ["3/4", "5/8", "5/8"]
    assert examples[2]["coefficients"] == ["1/3", "2/5", "2/5"]
    assert examples[2]["normalized_coefficients"] == ["1/4", "1/4", "1/4"]
    factorial_cases = []
    for n in range(2, 17):
        canonical = n*prod(primes_upto(n))
        factorial_modulus = factorial(n)
        assert s(factorial_modulus, n) == s(canonical, n)
        if is_prime(n):
            assert reduced_modulus(factorial_modulus, n) == canonical//n
            argument = "prime-degree missing p-square only contributes paired degree1 coefficients, which vanish"
        else:
            assert factorial_modulus % canonical == 0
            argument = "composite degree: canonical modulus divides factorial"
        factorial_cases.append({"degree": n, "factorial_modulus": factorial_modulus,
                                "canonical_modulus": canonical,
                                "common_coefficient": str(s(canonical, n)), "argument": argument})
    return {"arbitrary_small_modulus_cases": checks, "canonical_degrees_checked": len(saturated),
            "saturated_extensions_checked": sum(len(x["extensions"]) for x in saturated),
            "saturated_cases": saturated, "nonmonotonicity_and_high_prime_examples": examples,
            "factorial_identity_cases": factorial_cases}


def lifted_counterexample():
    assert prod(PRIMES_STAR) == M_STAR
    assert Q_LIFT == 2*M_STAR+1 and Q_LIFT % 2 == 1
    cutoff = isqrt(Q_LIFT)
    assert cutoff == 447839 and cutoff**2 <= Q_LIFT < (cutoff+1)**2
    trial_count = 0
    for divisor in range(3, cutoff+1, 2):
        assert Q_LIFT % divisor != 0
        trial_count += 1
    assert trial_count == 223919
    lower, upper = M_STAR+2, 2*M_STAR-1
    odd_lifted, even_lifted = Q_LIFT*M_STAR, 2*Q_LIFT*M_STAR
    assert upper < Q_LIFT < odd_lifted < even_lifted
    assert odd_lifted == 20112255100693193953515
    assert even_lifted == 40224510201386387907030
    assert odd_lifted % 37 and even_lifted % 37 and 37 < lower
    return {"inherited_input": SOURCE, "M_star": M_STAR, "prime_factors_M_star": list(PRIMES_STAR),
            "prime_lift_q": Q_LIFT, "q_is_prime": True,
            "primality_method": "Every odd trial divisor3..floor(sqrt(q)), with2 checked separately",
            "maximum_trial_divisor": cutoff, "odd_trial_divisors_checked": trial_count,
            "unknown_witness_degree_range": [lower, upper], "explicit_witness_degree": None,
            "odd_lifted_modulus": odd_lifted, "even_lifted_modulus": even_lifted,
            "odd_lifted_strict_upper_bound": str(-Q(29, 4)*Q(Q_LIFT+1, Q_LIFT)),
            "even_lifted_strict_upper_bound_valid_for_either_parity": str(-Q(29, 8)*Q(Q_LIFT+1, Q_LIFT)),
            "prefix_relation": "The same inherited degree n satisfies2<=n<q<q*M_star<2*q*M_star.",
            "arbitrary_growth_family": "For every a>=1, s_{q^a*M_star}(n)=(1+1/q)*s_{M_star}(n)<-29/4; similarly2*q^a*M_star has coefficient<-29/8.",
            "canonical_exclusion": "Prime37<=n divides neither lifted modulus, so neither is divisible by M_n=n*primorial(n)."}


def main():
    parser = ArgumentParser()
    parser.add_argument("--output", default=str(Path(__file__).with_name("CUTOFF_CERTIFICATE.json")))
    args = parser.parse_args()
    certificate = {
        "schema": "a086811-canonical-cutoff-and-prefix-obstruction-v1",
        "status": "EXACT_IDENTITY_AND_PRIME_CHECKS_PASS_INHERITS_EXISTENTIAL_COUNTEREXAMPLE",
        "definition": "C1=1-x; Cd=Phi_d for d>1; s_M(n)=[x^n]sum_{d|M}(Cd+1/Cd)/(2d)",
        "reduction_identity": "For n>=2, R_n(M)=prod_{p<=n}p^min(v_p(M),v_p(n)+1), and s_M(n)=prod_{p|M,p>n}(1+1/p)*s_{R_n(M)}(n).",
        "saturation_corollary": "If M_n divides M, then R_n(M)=M_n, so s_M(n) and s_{M_n}(n) have the same sign.",
        "factorial_corollary": "For every n>=2, s_{n!}(n)=s_{n*primorial(n)}(n). This is an exact reformulation, not a positivity proof.",
        "input_sha256": INPUT_SHA256,
        "structural_checks": structural_checks(),
        "lifted_counterexample": lifted_counterexample(),
        "scope": "The general identities are proved in CUTOFF_AND_PREFIX_OBSTRUCTION.md. Finite checks corroborate them. The prefix counterexample is a deduction from the separately reviewed existing existential Fourier obstruction, not a new evaluated negative catalogue coefficient.",
    }
    Path(args.output).write_text(json.dumps(certificate, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": certificate["status"],
                      "identity_checks": certificate["structural_checks"]["arbitrary_small_modulus_cases"],
                      "saturated_extension_checks": certificate["structural_checks"]["saturated_extensions_checked"],
                      "factorial_identity_checks": len(certificate["structural_checks"]["factorial_identity_cases"]),
                      "q": Q_LIFT, "odd_lifted_modulus": Q_LIFT*M_STAR,
                      "even_lifted_modulus": 2*Q_LIFT*M_STAR,
                      "trial_divisors_checked": certificate["lifted_counterexample"]["odd_trial_divisors_checked"],
                      "witness_degree": "Inherited existential degree, not identified"}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

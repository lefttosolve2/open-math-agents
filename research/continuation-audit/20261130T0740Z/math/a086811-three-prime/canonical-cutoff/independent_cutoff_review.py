#!/usr/bin/env python3
"""Independent exact review: Newton coefficients, sieve primality, Fourier bound.

No author module is imported.  The Fourier calculation uses interval Horner
evaluation at 128 bits, rather than the input author's 192-bit individual
Taylor-term calculation.  The ordinary all-index arguments are reviewed in
the receipt; finite examples alone do not prove those arguments.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json
import sys

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent
BOUND = {
    "CUTOFF_AND_PREFIX_OBSTRUCTION.md": "01ccf8e96da7addbbfa764a905b1ab6d6ff05e283ff3c76b7736721c739cf4af",
    "canonical_cutoff.py": "74d0bc281773ec8ef2f3062f23a2c473e005e904b4e6cfc4f680f08b303e7c71",
    "CUTOFF_CERTIFICATE.json": "ec29bc1c1b57e06661a10417f8bc4ed9cf786bb16986545e75d83cfa2c3c377a",
    "inputs/FINITE_MODULUS_OBSTRUCTION.md": "823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521",
    "inputs/PRIME_POWER_REDUCTION.md": "5b6a775bf6066e4ea630b6dcd37e090e8aaca1b8346f61fd6b69158b0f701c50",
}


@lru_cache(None)
def factor(n):
    out = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@lru_cache(None)
def divisors(n):
    out = [1]
    for p, e in factor(n):
        out = [a*p**i for a in out for i in range(e+1)]
    return tuple(out)


def mu(n):
    ff = factor(n)
    return 0 if any(e > 1 for _, e in ff) else (-1)**len(ff)


def vp(n, p):
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


@lru_cache(None)
def paired(d, n):
    # log(C_d) = -sum_{k>=1} c_d(k) x^k/k, including C_1=1-x.
    # Ramanujan's divisor formula gives an independent integer recurrence.
    ramanujan = [0] + [sum(a*mu(d//a) for a in divisors(gcd(d, k)))
                       for k in range(1, n+1)]
    c, inv = [1], [1]
    for k in range(1, n+1):
        a = -sum(ramanujan[j]*c[k-j] for j in range(1, k+1))
        b = sum(ramanujan[j]*inv[k-j] for j in range(1, k+1))
        assert a % k == b % k == 0
        c.append(a//k)
        inv.append(b//k)
    return c[n] + inv[n]


@lru_cache(None)
def s(m, n):
    return sum((F(paired(d, n), 2*d) for d in divisors(m)), F())


def normalizer(m):
    return prod(F(p+1, p) for p, _ in factor(m))


def reduction_checks(cert):
    checks = 0
    for n in range(2, 13):
        for m in range(1, 129):
            reduced = prod(p**min(e, vp(n, p)+1) for p, e in factor(m) if p <= n)
            high = prod(F(p+1, p) for p, _ in factor(m) if p > n)
            assert s(m, n) == high*s(reduced, n)
            assert s(m, n)/normalizer(m) == s(reduced, n)/normalizer(reduced)
            checks += 1
    data = cert["structural_checks"]
    assert checks == data["arbitrary_small_modulus_cases"] == 1408
    extensions = 0
    for row in data["saturated_cases"]:
        n, m = row["degree"], row["canonical_modulus"]
        expected = n*prod(p for p in range(2, n+1) if factor(p) == ((p, 1),))
        assert m == expected and s(m, n) == F(row["canonical_coefficient"])
        for ext in row["extensions"]:
            mm = ext["modulus"]
            high = prod(F(p+1, p) for p, _ in factor(mm) if p > n)
            assert mm % m == 0
            assert high == F(ext["positive_multiplier"])
            assert s(mm, n) == high*s(m, n) == F(ext["coefficient"])
            extensions += 1
    assert extensions == data["saturated_extensions_checked"] == 33
    for row in data["factorial_identity_cases"]:
        n = row["degree"]
        assert row["factorial_modulus"] == factorial(n)
        assert s(factorial(n), n) == s(row["canonical_modulus"], n) == F(row["common_coefficient"])
    for row in data["nonmonotonicity_and_high_prime_examples"]:
        vals = [s(m, row["degree"]) for m in row["moduli"]]
        assert vals == [F(x) for x in row["coefficients"]]
        if "normalized_coefficients" in row:
            assert [v/normalizer(m) for m, v in zip(row["moduli"], vals)] == [F(x) for x in row["normalized_coefficients"]]
    return {"arbitrary_modulus_cases": checks, "saturated_extensions": extensions,
            "factorial_cases": len(data["factorial_identity_cases"]),
            "coefficient_algorithm": "Ramanujan sums and signed integer Newton recurrences"}


def prime_lift_checks(cert):
    row = cert["lifted_counterexample"]
    m = prod((3, 5, 7, 11, 13, 17, 19, 23, 29, 31))
    q = 2*m + 1
    top = isqrt(q)
    sieve = bytearray(b"\1")*(top+1)
    sieve[0:2] = b"\0\0"
    for p in range(2, isqrt(top)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0"*((top-p*p)//p+1)
    primes = [p for p in range(2, top+1) if sieve[p]]
    assert all(q % p for p in primes)
    assert q == row["prime_lift_q"] == 200560490131
    assert m == row["M_star"] == 100280245065
    assert q*m == row["odd_lifted_modulus"] == 20112255100693193953515
    assert 2*q*m == row["even_lifted_modulus"] == 40224510201386387907030
    assert row["explicit_witness_degree"] is None
    assert row["unknown_witness_degree_range"] == [m+2, 2*m-1]
    assert 37 < m+2 < 2*m-1 < q < q*m and (2*q*m) % 37
    assert F(row["odd_lifted_strict_upper_bound"]) == -F(29, 4)*F(q+1, q)
    assert F(row["even_lifted_strict_upper_bound_valid_for_either_parity"]) == -F(29, 8)*F(q+1, q)
    return {"q": q, "is_prime": True, "sieve_trial_primes": len(primes),
            "trial_upper_bound": top, "explicit_negative_degree_computed": False}


# Intervals [lo/Q,hi/Q], with exact outward integer rounding.
Q = 1 << 128


def ceildiv(a, b):
    return -((-a)//b)


def interval_fraction(v):
    return v.numerator*Q//v.denominator, ceildiv(v.numerator*Q, v.denominator)


def mul(a, b):
    ends = [x*y for x in a for y in b]
    return min(ends)//Q, ceildiv(max(ends), Q)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def pi_interval():
    def atan_bounds(z):
        # 64-term alternating sum ends with a negative term.
        low = sum((F((-1)**j, (2*j+1)*z**(2*j+1)) for j in range(64)), F())
        return low, low + F(1, 129*z**129)
    a, b = atan_bounds(5), atan_bounds(239)
    lo, hi = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    out = lo.numerator*Q//lo.denominator, ceildiv(hi.numerator*Q, hi.denominator)
    assert 3*Q < out[0] <= out[1] < 4*Q
    return out


def twice_sine_interval(angle):
    assert 0 <= angle[0] <= angle[1] < 2*Q
    square = mul(angle, angle)
    accum = interval_fraction(F((-1)**23, factorial(47)))
    for j in range(22, -1, -1):
        accum = add(interval_fraction(F((-1)**j, factorial(2*j+1))), mul(square, accum))
    low, high = mul(angle, accum)
    # 24 terms end negative; the alternating remainder lies between
    # zero and x^49/49!, which is at most 2^49/49! on [0,2].
    high += ceildiv(Q*2**49, factorial(49))
    assert 0 < low <= high
    return 2*low, 2*high


def independent_fourier_bound():
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    m, k = prod(primes), 37327641992
    assert gcd(m, k) == 1
    pi = pi_interval()
    poslo = poshi = neglo = neghi = 1
    poscount = negcount = 0
    factors = []
    for bits in product((0, 1), repeat=10):
        d = prod(p for p, bit in zip(primes, bits) if bit)
        if d == 1:
            continue
        mobius = (-1)**sum(bits)
        r = min(k % d, d-k % d)
        assert 0 < 2*r < d
        angle = pi[0]*r//d, ceildiv(pi[1]*r, d)
        lo, hi = twice_sine_interval(angle)
        factors.append((d, mobius, r, lo, hi))
        if mobius == 1:
            poslo *= lo
            poshi *= hi
            poscount += 1
        else:
            neglo *= lo
            neghi *= hi
            negcount += 1
    assert (poscount, negcount) == (511, 512)
    lower = F(m*m*Q*poslo, neghi)
    upper = F(m*m*Q*poshi, neglo)
    assert F(1, 40) < lower <= upper < F(1, 30)
    den = 10**12
    short = [lower.numerator*den//lower.denominator,
             ceildiv(upper.numerator*den, upper.denominator)]
    assert short == [26672938146, 26672938147]
    return {"method": "Independent 128-bit interval Horner evaluation; 64-term Machin arctangents; 24 sine terms",
            "factors_checked": len(factors), "positive_factors": poscount,
            "negative_factors": negcount, "primitive_root_numerator": k,
            "bounded_quantity": "M_star*abs(C_M_star'(exp(2*pi*i*K/M_star)))",
            "rational_enclosure": {"numerators": short, "denominator": den},
            "strictly_between": ["1/40", "1/30"],
            "factor_intervals_sha256": sha256(json.dumps(sorted(factors)).encode()).hexdigest(),
            "negative_coefficient_consequence": "Existential n in [M_star+2,2*M_star-1], with s_M_star(n)<-29/4; degree not identified"}


def main():
    for name, expected in BOUND.items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    cert = json.loads((ROOT/"CUTOFF_CERTIFICATE.json").read_text())
    result = {"schema": "independent-a086811-cutoff-review-v1", "status": "PASS",
              "bound_inputs": BOUND, "author_code_imported": False,
              "coefficient_checks": reduction_checks(cert),
              "prime_and_lift_checks": prime_lift_checks(cert),
              "inherited_fourier_premise_recomputed": independent_fourier_bound(),
              "ordinary_proof_review": {
                  "exponent_cutoff": "Substitution by p^(e-1) forces zero unless p^(e-1) divides n.",
                  "high_prime_multiplier": "For p>n, C_pd agrees with 1/C_d through degree n; only exponents zero and one contribute.",
                  "factorial_composite_case": "The elementary valuation estimates in the note prove M_n divides n! for composite n.",
                  "factorial_prime_case": "At n=p the only missing effective p-power contributes h_pd(1)=0, so equality still holds.",
                  "fourier_implication": "A_M has degree below M, sum M and positive coefficients at residues 0 and 1. Its primitive-root modulus exceeds 30M, so its total negative mass exceeds 29M/2 and one residue r>=2 has a_r<-29/2. The next-period coefficient is a_r/2.",
                  "lift_and_scope": "q>n multiplies by 1+1/q, then parity by 1/2 or 3/2. Missing prime37 excludes the canonical saturated class. No coefficient sign for the canonical target is inferred."},
              "limitations": ["Ordinary proof and exact arithmetic review, not a Lean kernel check.",
                              "No specific negative witness degree is computed.",
                              "General canonical nonnegativity remains open."],
              "reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    path = ROOT/"INDEPENDENT_REVIEW.json"
    path.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": result["status"],
                      "coefficient_checks": result["coefficient_checks"],
                      "prime_and_lift_checks": result["prime_and_lift_checks"],
                      "fourier_bound": result["inherited_fourier_premise_recomputed"]["rational_enclosure"],
                      "receipt_sha256": sha256(path.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()

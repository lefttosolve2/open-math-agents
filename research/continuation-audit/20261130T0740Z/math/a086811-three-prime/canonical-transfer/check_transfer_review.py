#!/usr/bin/env python3
"""Bind the independent boundary and analytic transfer review; exact small checks.

This lightweight check does not rerun the2048-core boundary. Its separately
bound independent receipt supplies that computation. The all-index identities
are justified by the analytic arguments recorded in the output, not by these
small cases alone.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
BOUND = {
    "CANONICAL_TRANSFER.md": "1f7798e4b5185aadffa6a281dbd345c2d01567244ded70e80107c478adeba3ae",
    "targeted_dyadic.py": "99ab75d7da1fcb381b5b3af6783bcb30709dd63083d7e98ce9cd34b696b71956",
    "DYADIC_1024_AUTHOR_PROBE.json": "9499371f236f13693c752c0568531bd93340abfbc82df6895f921392ac135d64",
    "INDEPENDENT_DYADIC_1024_REVIEW.json": "1d45f23ecaabeb78a729c8512c1cef6b53c3a79944fc758567907ed6ca74ef16",
    "../canonical-coefficients/CANONICAL_INTERVAL_512.json": "ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb",
    "../canonical-coefficients/INDEPENDENT_REVIEW.json": "b0fb8ee3a3dc637b3a7da447ad545f29e329e4ae4f42e5b07067a8359584f300",
}


@lru_cache(None)
def factors(n):
    out = []
    p = 2
    while p*p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            out.append((p, a))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@lru_cache(None)
def divisors(n):
    ds = [1]
    for p, a in factors(n):
        ds = [x*p**i for x in ds for i in range(a+1)]
    return tuple(ds)


def mu(n):
    ff = factors(n)
    return 0 if any(a > 1 for _, a in ff) else (-1)**len(ff)


def vp(n, p):
    return dict(factors(n)).get(p, 0)


@lru_cache(None)
def h(d, n):
    c, inverse = [1], [1]
    ram = [0]+[sum(a*mu(d//a) for a in divisors(gcd(d, k))) for k in range(1, n+1)]
    for k in range(1, n+1):
        x = -sum(ram[j]*c[k-j] for j in range(1, k+1))
        y = sum(ram[j]*inverse[k-j] for j in range(1, k+1))
        assert x % k == y % k == 0
        c.append(x//k); inverse.append(y//k)
    return F(c[n]+inverse[n], 2)-(1 if n == 0 else 0)


def primes(n):
    return [p for p in range(2, n+1) if factors(p) == ((p, 1),)]


@lru_cache(None)
def odd_mean(n):
    if n == 1:
        return F()
    pp = [p for p in primes(n) if p > 2]
    modulus = (n//2**vp(n, 2))*prod(pp)
    return sum((h(d, n)/d for d in divisors(modulus)), F())/prod(F(p+1, p) for p in pp)


def main():
    for name, digest in BOUND.items():
        assert sha256((HERE/name).read_bytes()).hexdigest() == digest, name
    boundary = json.loads((HERE/"INDEPENDENT_DYADIC_1024_REVIEW.json").read_text())
    assert boundary["status"] == "PASS" and boundary["small_core_count"] == 2048
    assert sha256((HERE/"independent_dyadic_boundary.py").read_bytes()).hexdigest() == boundary["reviewer_sha256"]
    interval = json.loads((HERE.parent/"canonical-coefficients/CANONICAL_INTERVAL_512.json").read_text())
    e = {1: F(), **{row["n"]: F(row["e_n"]) for row in interval["rows"]}}
    a = {1: F(), **{row["n"]: F(row["primitive_a_n"]) for row in interval["rows"]}}
    transfer_cases = []
    for n in range(2, 17):
        normalization = prod(F(p+1, p) for p in primes(n))
        modulus = n*prod(primes(n))
        for p, exponent in factors(n):
            m = n//p
            other = modulus//p**(exponent+1)
            direct = sum(((p*h(r, n)+h(p*r, n)-h(r, m))/r for r in divisors(other)), F())/(p*normalization)
            assert direct == e[n]-e[m]/p
            primitive_block = sum((d*a[d] for d in divisors(n) if vp(d, p) == exponent), F())/n
            assert primitive_block == direct
            transfer_cases.append({"n": n, "p": p, "m": m, "value": str(direct)})
    for m in range(1, 9):
        assert e[2*m]-e[m]/2 == odd_mean(2*m)-odd_mean(m)/3
    for n in range(1, 17, 2):
        assert e[n] == odd_mean(n)/3
    for n in range(2, 17, 2):
        t = vp(n, 2); u = n//2**t
        value = odd_mean(n) + sum((F(1, 3*2**j)*odd_mean(n//2**j) for j in range(1, t)), F()) - odd_mean(u)/(3*2**t)
        assert value == e[n]
    assert 3*h(3, 4)-h(3, 2) == -2
    assert 3*h(1, 4)-h(1, 2) == 1
    assert e[4]-e[2]/2 == F(1, 12)
    e1024, e512, b = F(boundary["e_1024"]), F(boundary["e_512"]), F(boundary["B_2_512"])
    assert e512 == e[512] and b == e1024-e512/2
    assert F(2, 25) < e1024 < F(1, 12) and b > F(1, 54)
    result = {
        "schema": "canonical-transfer-independent-analytic-review-v1", "status": "PASS",
        "bound_inputs": BOUND,
        "independent_boundary_reviewer_sha256": boundary["reviewer_sha256"],
        "analytic_arguments_reviewed": {
            "canonical_cutoff_extension": "m*primorial(n) differs from M_m only by primes above m with exponent one. Their positive divisor factors cancel exactly against D_n/D_m, including when p>m.",
            "prime_power_cancellation": "Split divisors of M_n by p-adic exponent; pair each j>=2 term with the j-1 term of e_m/p using C_(p^j*r)(x)=C_(p*r)(x^(p^(j-1))). Only p*H_r+H_(p*r)-H_r(x^p) remains over p*r*D_n.",
            "degree_one": "H_d has zero linear coefficient for every d, so the normalized extension e1=0 covers m=1 without an endpoint substitution into the excluded catalogue formula.",
            "dyadic_identity": "For odd r, H_(2r)(x)=H_r(-x). At degree2m the numerator is3*h_r(2m)-h_r(m), and D_(2m)=(3/2)*Dodd_(2m). High-prime stabilization at degree m gives B_(2,m)=O_(2m)-O_m/3.",
            "dyadic_closed_form": "Iterating e_(2m)=e_m/2+O_(2m)-O_m/3 from odd e_u=O_u/3 gives the stated positive intermediate weights and the retained negative endpoint -O_u/(3*2^t).",
            "primitive_divisor_block": "Subtract m*e_m=sum_{d|m}d*a_d from n*e_n=sum_{d|n}d*a_d. Exactly divisors with v_p(d)=v_p(n) remain; at prime powers this is a single primitive term.",
            "local_kernel_counterexample": "The canonical n4,p2 summand r3 has numerator-2, while r1 has numerator1; their weighted total remains B_(2,2)=1/12. A termwise nonnegative-kernel argument fails."},
        "finite_transfer_cases": transfer_cases,
        "dyadic_identity_cases": 8, "odd_base_cases": 8, "dyadic_closed_form_cases": 8,
        "selected_boundary": {"e1024_strict_interval": ["2/25", "1/12"],
            "B2_512_strict_lower_bound": "1/54", "equals_primitive_a1024": True,
            "e_1024": str(e1024), "B_2_512": str(b)},
        "scope": "All-index identities are ordinary analytic deductions. Positivity is asserted only on the previously certified interval and at the selected1024 boundary, not at every intervening index or universally. No Lean/kernel/catalogue closure.",
        "reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    out = HERE/"TRANSFER_REVIEW.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "transfer_cases": len(transfer_cases),
                      "dyadic_identity_cases": 8, "selected_exact_bounds_pass": True,
                      "receipt_sha256": sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()

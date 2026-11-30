#!/usr/bin/env python3
"""Independent exact all-prime coefficient review, with no author imports.

Core series use signed Newton recurrences. Large-prime mixtures are multiplied
in descending prime order. Scaled contributions are accumulated directly per
core, without the author's superset transform, as integer multiples of the
eventual catalogue coefficient. Selected degrees additionally use literal
canonical divisors and Euler products, without square-root factorization.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
from functools import lru_cache
import json
import sys

HERE = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent
N = 512
BOUND_INPUTS = {
    "CANONICAL_INTERVAL_512.md": "386674a8d4326e13a2ea5f00e9fc280bacd3c8c8c4356539c69447d17a21c9d7",
    "canonical_interval.py": "af6fd4c2b02d8bc33b9ceca183d674038d51c646d7ef303124e9e0c38912cb57",
    "CANONICAL_INTERVAL_512.json": "ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb",
    "inputs/DEGREE_COMPLETE_UV_BALANCE.md": "f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727",
    "inputs/CATALOGUE_PRIMITIVE_REDUCTION.md": "47d5cc416095256b2c0d6417010b2ca00dbff19ff09c58252c495cdace693556",
}


def primes_through(n):
    flags = bytearray(b"\1")*(n+1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = b"\0"*((n-p*p)//p+1)
    return [p for p in range(2, n+1) if flags[p]]


def vp(n, p):
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


def mu(n):
    count = 0
    for p in primes_through(isqrt(n)):
        if n % p:
            continue
        n //= p
        count += 1
        if n % p == 0:
            return 0
    return (-1)**(count + (n > 1))


def core_series(selected):
    # R_b=prod_{d|b}(1-x^d)^mu(d).
    # -k*[x^k]log R_b = sum_{d|gcd(b,k)} d*mu(d)
    #                         = prod_{p|gcd(b,k)} (1-p).
    c = [0] + [prod(1-p for p in selected if k % p == 0) for k in range(1, N+1)]
    r, f = [1], [1]
    for k in range(1, N+1):
        rr = -sum(c[j]*r[k-j] for j in range(1, k+1))
        ff = sum(c[j]*f[k-j] for j in range(1, k+1))
        assert rr % k == ff % k == 0
        r.append(rr//k)
        f.append(ff//k)
    assert r[1] == -1 and f[1] == 1
    return r, f


def multiply_mixture(target, source, p):
    # target *= p+source(x^p). Descending updates keep every lower entry
    # at its OLD value until all its uses in this multiplication finish.
    terms = [(p*j, source[j]) for j in range(1, N//p+1) if source[j]]
    for k in range(N, -1, -1):
        value = target[k]*(p+1)
        for step, coefficient in terms:
            if step > k:
                break
            value += coefficient*target[k-step]
        target[k] = value


def all_core_coefficients():
    primes = primes_through(N)
    small = [p for p in primes if p <= isqrt(N)]
    large = [p for p in primes if p > isqrt(N)]
    assert len(primes) == 97 and small == [2, 3, 5, 7, 11, 13, 17, 19]
    assert all(p*q > N for i, p in enumerate(large) for q in large[i+1:])
    denominator = prod(p+1 for p in primes)
    scales = []
    for a in range(1, N//2+1):
        mask = sum(1 << i for i, p in enumerate(small) if a % p == 0)
        high_forced = prod(p+1 for p in large if a % p == 0)
        assert all(N//a < p for p in large if a % p == 0)
        scales.append((a, mask, high_forced))
    sums = [0]*(N+1)
    squarefree = [0]*(N+1)
    core_digests = []
    for mask in range(1 << len(small)):
        selected = [p for i, p in enumerate(small) if mask & (1 << i)]
        weight = prod(p for i, p in enumerate(small) if not (mask & (1 << i)))
        r, f = core_series(selected)
        left, right = list(r), list(f)
        for p in reversed(large):
            multiply_mixture(left, f, p)
            multiply_mixture(right, r, p)
        h = [a+b for a, b in zip(left, right)]
        assert h[1] == 0
        for k in range(2, N+1):
            squarefree[k] += weight*h[k]
        for a, forced, high_forced in scales:
            if mask & forced != forced:
                continue
            # Every forced large prime exceeds k, so its mixture factor
            # has only its constant p+1 through degree k. Forcing its
            # inclusion replaces that constant by 1, with exact division.
            for k in range(2, N//a+1):
                assert h[k] % high_forced == 0
                sums[a*k] += weight*k*(h[k]//high_forced)
        core_digests.append(sha256(json.dumps(h).encode()).hexdigest())
        if mask % 64 == 63:
            print(json.dumps({"independent_cores_completed": mask+1, "of": 256}), flush=True)
    e, hvalues, integers = [F()]*(N+1), [F()]*(N+1), [0]*(N+1)
    prefix = 1
    for n in range(2, N+1):
        if n in primes:
            prefix *= n+1
        divisor = 2*(denominator//prefix)
        assert sums[n] % divisor == 0
        integers[n] = sums[n]//divisor
        e[n] = F(integers[n], n*prefix)
        hvalues[n] = F(squarefree[n], 2*denominator)
        assert e[n] > 0
    return primes, e, hvalues, integers, core_digests


def literal_canonical(n):
    primes = primes_through(n)
    # Enumerate EVERY divisor of n*primorial(n), retaining exact valuations.
    factors = [(p, vp(n, p)+1) for p in primes]
    ds = [(1, ())]
    for p, maximum in factors:
        ds = [(d*p**a, ff+((p, a),) if a else ff)
              for d, ff in ds for a in range(maximum+1)]
    total = F()
    for d, ff in ds:
        c, inv = [1]+[0]*n, [1]+[0]*n
        for j in range(1, n+1):
            if d % j:
                continue
            quotient = d//j
            sign = 1
            for p, _ in ff:
                power = vp(quotient, p)
                if power > 1:
                    sign = 0
                    break
                if power:
                    sign = -sign
            if not sign:
                continue
            for coeffs, exponent in ((c, sign), (inv, -sign)):
                if exponent == 1:
                    for k in range(n, j-1, -1):
                        coeffs[k] -= coeffs[k-j]
                else:
                    for k in range(j, n+1):
                        coeffs[k] += coeffs[k-j]
        total += F(c[n]+inv[n], 2*d)
    normalization = prod(F(p+1, p) for p in primes)
    return total/normalization, len(ds)


def main():
    for name, digest in BOUND_INPUTS.items():
        assert sha256((HERE/name).read_bytes()).hexdigest() == digest, name
    source = HERE/"inputs/DEGREE_COMPLETE_UV_BALANCE.md"
    assert sha256(source.read_bytes()).hexdigest() == "f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727"
    author = json.loads((HERE/"CANONICAL_INTERVAL_512.json").read_text())
    primes, e, h, integers, digests = all_core_coefficients()
    assert author["primes"] == primes and author["degree_interval"] == [2, N]
    assert [x["n"] for x in author["rows"]] == list(range(2, N+1))
    primitive = [F()]*(N+1)
    bad = []
    prefix = 1
    for row in author["rows"]:
        n = row["n"]
        if n in primes:
            prefix *= n+1
        primitive[n] = sum((F(mu(d), d)*e[n//d] for d in range(1, n+1) if n % d == 0), F())
        primitive_integer = n*prefix*primitive[n]
        assert primitive_integer.denominator == 1
        assert e[n] == F(row["e_n"])
        assert h[n] == F(row["squarefree_h_n"])
        assert e[n]-h[n] == F(row["prime_power_correction"])
        assert integers[n] == row["catalogue_integer_b_n"]
        assert primitive[n] == F(row["primitive_a_n"])
        assert primitive_integer.numerator == row["primitive_integer_A_n"]
        assert row["e_n_positive"] is (e[n] > 0)
        assert row["primitive_positive"] is (primitive[n] > 0)
        if primitive[n] <= 0:
            bad.append(n)
    assert bad == [196]
    expected = -F(297525028481406550528162218414793, 260632040290383829159356034292121600)
    assert primitive[196] == expected
    assert primitive[196] == e[196]-e[98]/2-e[28]/7+e[14]/14
    complement_rows = []
    for p in primes:
        for m in range(2, N//p+1):
            value = e[p*m]-e[m]/p
            assert value > 0
            complement_rows.append({"p": p, "m": m, "n": p*m,
                                    "e_pm_minus_e_m_over_p": str(value)})
    block = author["single_prime_complements"]
    assert complement_rows == block["rows"]
    assert len(complement_rows) == block["pair_count"] == block["strictly_positive_count"] == 936
    assert block["nonpositive_pairs"] == []
    minimum_complement = min(complement_rows, key=lambda x: F(x["e_pm_minus_e_m_over_p"]))
    assert {"p": minimum_complement["p"], "m": minimum_complement["m"],
            "value": minimum_complement["e_pm_minus_e_m_over_p"]} == block["minimum"]
    assert (minimum_complement["p"], minimum_complement["m"]) == (2, 128)
    literal = []
    for n in (35, 36, 40):
        value, count = literal_canonical(n)
        assert value == e[n]
        literal.append({"n": n, "divisors_enumerated": count, "e_n": str(value)})
    minimum_degree = min(range(2, N+1), key=lambda k: e[k])
    assert minimum_degree == 211 and e[minimum_degree] > F(1, 81)
    rows = [{"n": n, "e_n": str(e[n]), "squarefree_h_n": str(h[n]),
             "catalogue_integer_b_n": integers[n], "primitive_a_n": str(primitive[n])}
            for n in range(2, N+1)]
    result = {
        "schema": "independent-a086811-canonical-interval-review-v1", "status": "PASS",
        "bound_inputs": BOUND_INPUTS,
        "author_modules_imported": False, "degree_interval": [2, N],
        "all_511_exact_rows_match": True, "all_canonical_coefficients_strictly_positive": True,
        "small_core_count": len(digests), "all_primes_retained": primes,
        "core_algorithm": "Signed Newton recurrences; descending large-prime mixture multiplication; direct per-core scaled integer accumulation without superset transform",
        "literal_canonical_divisor_checks": literal,
        "catalogue_integer_normalization": "b_n=n*prod_{p<=n}(p+1)*e_n, integral and positive for every checked n",
        "minimum": {"degree": minimum_degree, "e_n": str(e[minimum_degree])},
        "uniform_strict_lower_bound_on_checked_interval": "1/81",
        "single_prime_complement_review": {"exact_values_checked": len(complement_rows),
            "all_strictly_positive": True, "minimum": block["minimum"],
            "scope": "Every prime p and m>=2 with p*m<=512; no universal sign assertion."},
        "primitive_nonpositive_degrees": bad,
        "primitive_counterexample": {"n": 196, "a_n": str(expected),
            "identity": "a196=e196-e98/2-e28/7+e14/14",
            "input_e_values": {str(n): str(e[n]) for n in (196, 98, 28, 14)}},
        "core_array_hashes": digests,
        "exact_recomputed_rows_sha256": sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest(),
        "factorization_source_sha256": sha256(source.read_bytes()).hexdigest(),
        "author_certificate_sha256": sha256((HERE/"CANONICAL_INTERVAL_512.json").read_bytes()).hexdigest(),
        "reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "limitations": ["Finite ordinary exact certificate, not an all-index sign proof.",
                        "No Lean kernel or catalogue acceptance is claimed.",
                        "The negative primitive coefficient refutes that auxiliary positivity claim, not the positive canonical coefficient e196."]}
    out = HERE/"INDEPENDENT_REVIEW.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "degrees_checked": len(rows),
                      "minimum": result["minimum"], "primitive_counterexample": result["primitive_counterexample"],
                      "literal_checks": literal, "receipt_sha256": sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()

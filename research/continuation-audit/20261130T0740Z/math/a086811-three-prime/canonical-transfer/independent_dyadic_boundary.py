#!/usr/bin/env python3
"""Independently verify the selected 1024 dyadic boundary, not a new interval.

Reuse only the prior independent reviewer's signed Newton and reverse mixture
arithmetic. No author evaluator is imported. The two needed full coefficients
are accumulated directly from dyadic scales, and the complement is additionally
computed by its cancellation formula before any division.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import importlib.util
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/"canonical-coefficients"
PREVIOUS_REVIEW_SHA = "b0fb8ee3a3dc637b3a7da447ad545f29e329e4ae4f42e5b07067a8359584f300"
N = 1024


def main():
    receipt_path = BASE/"INDEPENDENT_REVIEW.json"
    assert sha256(receipt_path.read_bytes()).hexdigest() == PREVIOUS_REVIEW_SHA
    receipt = json.loads(receipt_path.read_text())
    core_source = BASE/"independent_interval_review.py"
    assert sha256(core_source.read_bytes()).hexdigest() == receipt["reviewer_sha256"]
    for name, digest in receipt["bound_inputs"].items():
        assert sha256((BASE/name).read_bytes()).hexdigest() == digest, name
    spec = importlib.util.spec_from_file_location("previous_independent_reviewer", core_source)
    arithmetic = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(arithmetic)
    arithmetic.N = N  # Parameterize the reusable arithmetic; frozen source is unchanged.
    primes = arithmetic.primes_through(N)
    small = [p for p in primes if p <= isqrt(N)]
    large = [p for p in primes if p > isqrt(N)]
    assert len(primes) == 172 and len(small) == 11 and len(large) == 161
    assert small == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    assert all(p*q > N for i, p in enumerate(large) for q in large[i+1:])
    normalizer = prod(p+1 for p in primes)
    raw = {512: 0, 1024: 0}
    complement_raw = squarefree_raw = 0
    core_hashes = []
    for mask in range(1 << len(small)):
        selected = [p for i, p in enumerate(small) if mask & (1 << i)]
        weight = prod(p for i, p in enumerate(small) if not mask & (1 << i))
        r, f = arithmetic.core_series(selected)
        left, right = list(r), list(f)
        for p in reversed(large):
            arithmetic.multiply_mixture(left, f, p)
            arithmetic.multiply_mixture(right, r, p)
        h = [a+b for a, b in zip(left, right)]
        assert h[1] == 0
        squarefree_raw += weight*h[1024]
        for degree in raw:
            value = degree*h[degree]
            if mask & 1:
                k = degree//2
                while k >= 2:
                    value += k*h[k]
                    k //= 2
            raw[degree] += weight*value
        # e1024-e512/2 cancels every scale after the first one involving2.
        complement_raw += weight*(2*h[1024] - (h[512] if not mask & 1 else 0))
        core_hashes.append(sha256(json.dumps(h).encode()).hexdigest())
        if mask % 256 == 255:
            print(json.dumps({"independent_1024_cores": mask+1, "total": 2048}), flush=True)
    values = {n: F(value, 2*n*normalizer) for n, value in raw.items()}
    complement = F(complement_raw, 4*normalizer)
    assert complement == values[1024]-values[512]/2 > 0
    assert values[1024] > 0
    previous = json.loads((BASE/"CANONICAL_INTERVAL_512.json").read_text())
    assert values[512] == F(next(x["e_n"] for x in previous["rows"] if x["n"] == 512))
    author_path = HERE/"DYADIC_1024_AUTHOR_PROBE.json"
    author = json.loads(author_path.read_text())
    assert values[512] == F(author["e_512"])
    assert values[1024] == F(author["e_1024"])
    assert complement == F(author["B_2_512"])
    squarefree = F(squarefree_raw, 2*normalizer)
    assert squarefree == F(author["squarefree_h_1024"])
    assert values[1024]-squarefree == F(author["prime_power_correction_1024"])
    result = {
        "schema": "independent-selected-dyadic-boundary-v1", "status": "PASS",
        "author_evaluator_imported": False,
        "arithmetic": "Prior independent signed Newton recurrences and reverse prime mixtures; new direct dyadic accumulation and separate cancellation formula",
        "all_primes_retained": primes, "small_core_count": len(core_hashes),
        "e_512": str(values[512]), "e_1024": str(values[1024]),
        "squarefree_h_1024": str(squarefree),
        "B_2_512": str(complement), "e_1024_and_B_2_512_positive": True,
        "previous_independent_receipt_sha256": PREVIOUS_REVIEW_SHA,
        "reused_independent_arithmetic_sha256": receipt["reviewer_sha256"],
        "author_probe_sha256": sha256(author_path.read_bytes()).hexdigest(),
        "all_core_arrays_digest": sha256(json.dumps(core_hashes).encode()).hexdigest(),
        "reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "The selected coefficients e512,e1024 and B_(2,512), not positivity of every degree through1024 and not a universal transfer inequality.",
        "lean_or_catalogue_acceptance_claimed": False,
    }
    out = HERE/"INDEPENDENT_DYADIC_1024_REVIEW.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "core_count": len(core_hashes),
                      "both_selected_signs_positive": True,
                      "receipt_sha256": sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()

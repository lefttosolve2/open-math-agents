#!/usr/bin/env python3
"""Bind the analytic review and replay its critical exact arithmetic.

This is not a third coefficient evaluator or a formal proof checker. The
complete numerical replay is independently preserved in INDEPENDENT_REVIEW.json.
The all-degree analytic arguments are written in ANALYTIC_REVIEW.md.
"""
from fractions import Fraction as F
from hashlib import sha1, sha256
from math import isqrt, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "CANONICAL_INTERVAL_512.md": "386674a8d4326e13a2ea5f00e9fc280bacd3c8c8c4356539c69447d17a21c9d7",
    "canonical_interval.py": "af6fd4c2b02d8bc33b9ceca183d674038d51c646d7ef303124e9e0c38912cb57",
    "CANONICAL_INTERVAL_512.json": "ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb",
    "inputs/DEGREE_COMPLETE_UV_BALANCE.md": "f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727",
    "inputs/CATALOGUE_PRIMITIVE_REDUCTION.md": "47d5cc416095256b2c0d6417010b2ca00dbff19ff09c58252c495cdace693556",
    "INDEPENDENT_REVIEW.json": "b0fb8ee3a3dc637b3a7da447ad545f29e329e4ae4f42e5b07067a8359584f300",
    "independent_interval_review.py": "83f40b99310bd3f960132ef6016c797e23900f18a37b2b81f1c38541ee181f11",
    "ANALYTIC_REVIEW.md": "35603aec57346414cfe485378c577b2886a7d716b86ef2aa4dad62d1b44b3ee6",
    "analytic-sources/SOURCE_BINDINGS.json": "2f11271c41407c7ab5ad46ac10d44095a2f823e6e1c4b1d6b60afa7d1e7c36c0",
}


def identity(path):
    data = (ROOT/path).read_bytes()
    return {"bytes": len(data), "sha256": sha256(data).hexdigest()}


def main():
    bindings = {}
    for path, expected in EXPECTED.items():
        actual = identity(path)
        assert actual["sha256"] == expected, path
        bindings[path] = actual
    sources = json.loads((ROOT/"analytic-sources/SOURCE_BINDINGS.json").read_text())
    assert len(sources["files"]) == 5
    for row in sources["files"]:
        assert row["repository"] == "tharunekam/open-math-agents"
        path = "analytic-sources/"+row["local_file"]
        data = (ROOT/path).read_bytes()
        actual = identity(path)
        assert actual == {"bytes": row["bytes"], "sha256": row["sha256"]}
        assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == row["git_blob"]
        if row.get("matches_input_file"):
            assert data == (ROOT/row["matches_input_file"]).read_bytes()
        bindings[path] = actual

    cert = json.loads((ROOT/"CANONICAL_INTERVAL_512.json").read_text())
    numerical = json.loads((ROOT/"INDEPENDENT_REVIEW.json").read_text())
    assert numerical["status"] == "PASS" and numerical["author_modules_imported"] is False
    assert numerical["author_certificate_sha256"] == EXPECTED["CANONICAL_INTERVAL_512.json"]
    assert numerical["reviewer_sha256"] == EXPECTED["independent_interval_review.py"]
    assert numerical["all_511_exact_rows_match"] is True
    assert numerical["single_prime_complement_review"]["exact_values_checked"] == 936
    assert numerical["single_prime_complement_review"]["all_strictly_positive"] is True
    assert cert["degree_interval"] == numerical["degree_interval"] == [2, 512]
    assert [row["n"] for row in cert["rows"]] == list(range(2, 513))
    rows = {row["n"]: row for row in cert["rows"]}
    e = {n: F(row["e_n"]) for n, row in rows.items()}
    # A bounded receipt check of already recomputed values, not a new evaluator.
    minimum = min(e, key=e.get)
    assert minimum == 211 and e[minimum] > F(1, 81)
    assert e[minimum] == F(numerical["minimum"]["e_n"])

    # Independent trial division for the small finite cutoff metadata.
    primes = [n for n in range(2, 513)
              if all(n % d for d in range(2, isqrt(n)+1))]
    assert primes == cert["primes"] == numerical["all_primes_retained"]
    assert len(primes) == 97 and primes[-1] == 509
    for evaluation in cert["evaluations"]:
        cutoff = evaluation["cutoff"]
        small = [p for p in primes if p <= cutoff]
        large = [p for p in primes if p > cutoff]
        assert evaluation["small_primes"] == small and evaluation["large_primes"] == large
        assert large[0]**2 > 512
        assert evaluation["core_count"] == 2**len(small)
        scales = evaluation["scale_accounting"]
        assert [row["scale"] for row in scales] == list(range(1, 257))
        for row in scales:
            a = row["scale"]
            forced_large = [p for p in large if a % p == 0]
            assert row["forced_large_primes"] == forced_large
            assert all(512//a < p for p in forced_large)
            assert row["forced_large_probability_denominator"] == prod(p+1 for p in forced_large)
            assert row["maximum_lower_degree"] == 512//a
        assert evaluation["degree1_joint_coefficients_all_zero"] is True

    # The critical primitive identity has precisely four nonzero Mobius terms.
    assert e[14] == F(61, 288)
    assert e[28] == F(84047, 483840)
    assert e[98] == F(219331915233022223, 1431045437630054400)
    assert e[196] == F(22200220218846077411914958483556983,
                       260632040290383829159356034292121600)
    primitive = e[196]-e[98]/2-e[28]/7+e[14]/14
    assert primitive == -F(297525028481406550528162218414793,
                          260632040290383829159356034292121600)
    assert primitive == F(rows[196]["primitive_a_n"]) == F(numerical["primitive_counterexample"]["a_n"])
    assert primitive < 0 < e[196]
    q196 = prod(p+1 for p in primes if p <= 196)
    b196, a196_integer = 196*q196*e[196], 196*q196*primitive
    assert b196.denominator == a196_integer.denominator == 1
    assert b196.numerator == rows[196]["catalogue_integer_b_n"] > 0
    assert a196_integer.numerator == rows[196]["primitive_integer_A_n"] < 0
    complements_at_196 = {2: e[196]-e[98]/2, 7: e[196]-e[28]/7}
    assert all(x > 0 for x in complements_at_196.values())
    complement_rows = cert["single_prime_complements"]["rows"]
    actual_pairs = {(row["p"], row["m"]) for row in complement_rows}
    expected_pairs = {(p, m) for p in primes for m in range(2, 512//p+1)}
    assert actual_pairs == expected_pairs and len(complement_rows) == len(actual_pairs) == 936
    for p, value in complements_at_196.items():
        row = next(row for row in complement_rows if row["p"] == p and row["n"] == 196)
        assert F(row["e_pm_minus_e_m_over_p"]) == value

    note = (ROOT/"CANONICAL_INTERVAL_512.md").read_text()
    assert "supersedes the preserved input note's historical sentence" in note
    assert "Their reciprocals, however," in note and "differ in sign and are not interchangeable" in note
    assert "no all-index proof, Lean proof, or catalogue" in note
    bindings[Path(__file__).name] = identity(Path(__file__).name)
    receipt = {
        "schema": "a086811-canonical-interval-analytic-review-v1",
        "status": "PASS",
        "repository_scope": "tharunekam/open-math-agents",
        "review_method": "Independent manual algebraic and exact-source review; bounded source-binding, boundary and four-term arithmetic replay. No author modules imported and no third full coefficient evaluator run.",
        "analytical_checks": [
            "The literal all-index guard and pinned notes use the same canonical modulus n*primorial(n), with n>=2 and auxiliary prime q>n.",
            "For d=1, Phi_q supplies C_1 inverse; only the polynomial coefficients Phi_1 and C_1 are interchangeable above degree one. Their reciprocals are not substituted for each other.",
            "The factorization discards only substitution factors with degrees above 512, retains all large-prime probability factors and all additive cross terms, and stabilizes smaller-degree coefficients.",
            "Writing d=s*rad(d) yields the exact divisor-scale bijection. Forced small-prime probabilities are already in the joint numerator; forced large primes retain their additional probability factors even when inert at lower degree.",
            "Every omitted lower-degree-one paired coefficient is zero; constant terms cannot enter a positive-degree substitution.",
            "Ordinary partition scaling gives W_(gm)(g*lambda)=W_m(lambda)/g by exact cancellation of newly available prime weights against the normalizer.",
            "Grouping by the unique gcd and Mobius inversion identifies the numerical transform with the source's complete gcd-one ordinary Euler-partition candidate.",
            "The complete all-p-divisible partition block is e_m/p, so each stated single-prime complement has the exact claimed partition interpretation.",
            "The original primitive candidate's historical status is explicitly superseded while all immutable source inputs remain unchanged."
        ],
        "numerical_premise": {
            "receipt": "INDEPENDENT_REVIEW.json", "receipt_sha256": EXPECTED["INDEPENDENT_REVIEW.json"],
            "checker": "independent_interval_review.py", "checker_sha256": EXPECTED["independent_interval_review.py"],
            "canonical_degrees": [2, 512], "exact_rows": 511,
            "literal_complete_divisor_checks": numerical["literal_canonical_divisor_checks"],
            "single_prime_complement_exact_values": 936
        },
        "critical_arithmetic": {
            "identity": "a196=e196-e98/2-e28/7+e14/14", "a196": str(primitive), "e196": str(e[196]),
            "canonical_b196": b196.numerator, "primitive_A196": a196_integer.numerator,
            "individual_prime_complements_at196": {str(p): str(value) for p, value in complements_at_196.items()},
            "finite_interval_minimum_degree": minimum, "finite_interval_minimum_value": str(e[minimum]),
            "finite_interval_minimum_strictly_greater_than_one_over_81": True
        },
        "proved_scope": [
            "Finite exact canonical positivity e_n>1/81 for 2<=n<=512, supported by the separately bound independent numerical replay.",
            "The auxiliary assertion a_n>=0 for every n>=2 is refuted by the complete gcd-one contribution at n=196.",
            "Within the finite interval, 196 is the only nonpositive primitive index; all 936 specified single-prime complements are positive."
        ],
        "limits": [
            "No all-index sign theorem and no negative canonical coefficient are established.",
            "No Lean kernel check, catalogue acceptance or parent closure is claimed for this packet.",
            "The finite complement evidence is not a proof of an all-index complement inequality.",
            "Analytic reasoning is recorded in the review note; this receipt checker is not a formal proof verifier.",
            "Historical native acceptance is not newly re-audited; the pinned Lean guard is used for literal statement identity."
        ],
        "bound_files": bindings
    }
    target = ROOT/"ANALYTIC_REVIEW.json"
    target.write_text(json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "bound_files": len(bindings),
                      "receipt_bytes": target.stat().st_size,
                      "receipt_sha256": sha256(target.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()

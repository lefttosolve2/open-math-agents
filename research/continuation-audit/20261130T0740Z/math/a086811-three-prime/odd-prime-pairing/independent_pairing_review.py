#!/usr/bin/env python3
"""Independent exact review of the prime-37 partition obstruction.

Uses multiplicity vectors and the repeated-Mobius-class rule. It imports
neither the author evaluator nor any earlier coefficient implementation.
The uniform statement is justified in the accompanying analytic review;
finite arithmetic here checks its five symbolic row types and prime 37.
"""
from fractions import Fraction
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
Q = Fraction
EXPECTED = {
    "ODD_PRIME_PAIRING_OBSTRUCTION.md": "7377b3494734c2b86e4c6c4329c6d89532e155e828e665ddd0341cc5df583139",
    "signed_partition_fiber.py": "dd78f88c199e63fefdca469f1c2af50171c4262dafa5e956e95887e996cc694a",
    "ODD_PRIME_PAIRING_CERTIFICATE.json": "ba01700c0aa5e9dd4fd8042e0d69140f419fbbc1958cfdaa353cb6fc7945cd03",
    "../canonical-coefficients/CANONICAL_INTERVAL_512.json": "ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb",
}


def factor(n):
    powers = {}
    candidate = 2
    while candidate * candidate <= n:
        while n % candidate == 0:
            powers[candidate] = powers.get(candidate, 0) + 1
            n //= candidate
        candidate += 1
    if n > 1:
        powers[n] = powers.get(n, 0) + 1
    return powers


def mu(n):
    powers = factor(n)
    if any(e > 1 for e in powers.values()):
        return 0
    return (-1) ** len(powers)


def weight(vector):
    """Theorem-5 contribution to e_q at odd prime total q."""
    assert vector and all(j % 2 and m > 0 for j, m in vector)
    repetitions = [(j, m) for j, m in vector if m > 1]
    if not repetitions or any(mu(j) == 0 for j, _ in vector):
        return Q(0)
    assert gcd(*(j for j, _ in vector)) == 1
    repeated_signs = {mu(j) for j, _ in repetitions}
    if len(repeated_signs) != 1:
        return Q(0)
    repeated_sign = repeated_signs.pop()
    # A repeated part forces Euler exponent -1. The surviving sign has
    # epsilon*mu(d)=-repeated_sign, so each singleton coefficient is
    # -epsilon*mu(d)*mu(j)=repeated_sign*mu(j).
    sign = prod(repeated_sign * mu(j) for j, m in vector if m == 1)
    support = {p for j, _ in vector for p in factor(j)}
    return Q(sign, 6 * prod(p + 1 for p in support))


def vectors(n):
    """Iterative integer multiplicity-vector enumeration; no tuple recursion."""
    stack = [(1, n, ())]
    while stack:
        part, remaining, used = stack.pop()
        if remaining == 0:
            yield used
            continue
        if part > remaining:
            continue
        for multiplicity in range(remaining // part + 1):
            extension = used + (((part, multiplicity),) if multiplicity else ())
            stack.append((part + 2, remaining - part * multiplicity, extension))


def image(vector):
    if any(mu(j) == 0 for j, _ in vector):
        return None
    ones = sum(j * m for j, m in vector if mu(j) == -1)
    positive = {j: m for j, m in vector if mu(j) == 1}
    ones += positive.pop(1, 0)
    return tuple(sorted(((1, ones), *positive.items())))


def main():
    bindings = {}
    for name, expected in EXPECTED.items():
        data = (HERE / name).read_bytes()
        actual = sha256(data).hexdigest()
        assert actual == expected, (name, actual)
        bindings[name] = {"sha256": actual, "bytes": len(data)}
    author = json.loads((HERE / "ODD_PRIME_PAIRING_CERTIFICATE.json").read_text())
    frozen = json.loads((HERE / "../canonical-coefficients/CANONICAL_INTERVAL_512.json").read_text())
    expected_e37 = Q(next(row["e_n"] for row in frozen["rows"] if row["n"] == 37))
    rows = [(v, weight(v)) for v in vectors(37)]
    assert len(rows) == 760
    total = sum((w for _, w in rows), Q())
    assert total == expected_e37 == Q(19073, 544320)
    target = ((1, 7), (15, 2))
    fiber = sorted((v, w) for v, w in rows if image(v) == target)
    assert len(fiber) == 5
    assert sorted(w for _, w in fiber) == sorted(map(Q, ["1/144", "-1/144", "-1/144", "-1/1152", "0"]))
    assert sum((w for _, w in fiber), Q()) == Q(-1, 128)
    author_rows = {tuple(sorted((int(j), m) for j, m in r["multiplicities"].items())): r for r in author["fiber_rows"]}
    for vector, value in fiber:
        record = author_rows[vector]
        assert value == Q(record["reduced_prime_contribution"])
        assert 3 * value == Q(record["literal_full_canonical_partition_contribution"])
    # For every t>=1, 15 occurs 2t times; its repetition class never changes.
    # Residual total seven has exactly these five representations using
    # odd squarefree negative-Mobius parts (3,5,7) and ones.
    residual = []
    for c3 in range(3):
        for c5 in range(2):
            for c7 in range(2):
                c1 = 7 - 3*c3 - 5*c5 - 7*c7
                if c1 >= 0:
                    residual.append(tuple((j, m) for j, m in [(1,c1),(3,c3),(5,c5),(7,c7)] if m))
    assert len(residual) == 5
    assert sorted(tuple((j, m) for j, m in v if j != 15) for v, _ in fiber) == sorted(residual)
    signed_counts = {label: sum(test(w) for _, w in rows) for label, test in {
        "positive": lambda w:w>0, "negative":lambda w:w<0, "zero":lambda w:w==0}.items()}
    for label, count in signed_counts.items():
        assert count == author["complete_odd_partition_formula"][label+"_weight_count"]
    result = {
        "status": "PASS_INDEPENDENT_EXACT_ARITHMETIC_AND_UNIFORM_ROW_TYPES",
        "scope": "Specified flattening-fiber obstruction. Not a proof or disproof of canonical coefficient nonnegativity.",
        "method": "Independent iterative multiplicity vectors, trial-division Mobius signs, repeated-class rule; no author imports.",
        "bindings": bindings,
        "prime_degree": 37,
        "partitions_checked": len(rows),
        "signed_counts": signed_counts,
        "e37": str(total),
        "fiber_sum": "-1/128",
        "ordinary_partition_fiber_sum": "-3/128",
        "fiber_rows": [{"multiplicities": dict(v), "e37_reduced_weight":str(w)} for v,w in fiber],
        "uniform_argument": "For q=30t+7 prime with t>=1, the fixed 15 multiplicity 2t is at least two. All five residual types and repeated/singleton Mobius signs are unchanged, giving the same weights. Exhaustiveness uses that a negative part greater than seven cannot fit the residual.",
        "normalization": "e_q is one third of the signed odd-part sum in Theorem 5 after removing its factor 2/pi^2. Each listed reduced weight is one third of that partition's ordinary canonical weight. The reduced fiber is not an unchanged subset of the full ordinary partition decomposition.",
        "reviewer_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (HERE / "INDEPENDENT_PAIRING_REVIEW.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status":result["status"], "partitions":len(rows), "e37":str(total), "fiber":"-1/128", "receipt_sha256":sha256((HERE / "INDEPENDENT_PAIRING_REVIEW.json").read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()

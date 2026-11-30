#!/usr/bin/env python3
"""Replay identities and evidence bindings for the independent literature review.

No author code is imported. This checks frozen bytes, exact theorem parameters,
and generic polynomial identities. Primary-source applicability was reviewed
manually at the locations in the ledger; this is not an automatic proof audit
of the papers or a new exhaustive literature search.
"""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import argparse
import json


EXPECTED = {
    "PRIMARY_LITERATURE_H3_CHECK.md": "82aa4a1aeac777151a4a4e73de03135a382c0488ccc913aa67b8d5c9b88903b3",
    "PRIMARY_LITERATURE_SOURCES.json": "fb14462c9c63bf6ba7c2cfa9851c5cbae3b084743b1ba64285aea0761c3afc3f",
    "LITERATURE_REVIEW_MANIFEST.json": "15df17efae4943fcd07fec3feeb8ed28b4808de982cb86190798da5c2dc3c144",
    "LITERATURE_INDEPENDENT_REVIEW.md": "c68e7482e16a863e93ec97f7db5460f44ba99ddad79a97b384d622f421733113",
    "INDEPENDENT_SOURCE_REFERENCES.json": "2ba0b164f2cab45b7ba9f1d97b3bbc623a94b47ec07135b5480eda8ea76979b7",
}


def var(name):
    return {(name,): 1}


def add(*terms):
    result = {}
    for term in terms:
        for monomial, value in term.items():
            result[monomial] = result.get(monomial, 0) + value
    return {k: v for k, v in result.items() if v}


def mul(a, b):
    result = {}
    for u, x in a.items():
        for v, y in b.items():
            key = tuple(sorted(u + v))
            result[key] = result.get(key, 0) + x * y
    return {k: v for k, v in result.items() if v}


def scale(a, k):
    return {m: v * k for m, v in a.items() if v * k}


def minus(a, b):
    return add(a, scale(b, -1))


def square(a):
    return mul(a, a)


def describe(a):
    return {"*".join(m): v for m, v in sorted(a.items())}


def review():
    base = Path(__file__).resolve().parent
    inputs = []
    for name, expected in EXPECTED.items():
        data = (base / name).read_bytes()
        assert sha256(data).hexdigest() == expected, name
        inputs.append({"file": name, "bytes": len(data), "sha256": expected})
    data = Path(__file__).read_bytes()
    inputs.append({"file": Path(__file__).name, "bytes": len(data), "sha256": sha256(data).hexdigest()})
    ledger = json.loads((base / "INDEPENDENT_SOURCE_REFERENCES.json").read_text())
    assert ledger["exhaustive_search"] is False
    assert len(ledger["sources"]) == 14
    assert len({s["id"] for s in ledger["sources"]}) == 14
    for s in ledger["sources"]:
        assert s["url"].startswith("https://") and s["reviewer_retrieval_refs"]
        assert s["location"] and s["finding"]
    r, h, multiplicity, m = 3, 2, 2, 5
    assert Fraction(2 * r - 1, r - h) == 5
    assert Fraction(1, r - h) == 1
    assert multiplicity * m ** 5 == 6250
    # The following are polynomial identities in independent indeterminates,
    # not numerical examples or imported symbolic computations.
    px, py, cx, cy = map(var, ("px", "py", "cx", "cy"))
    norm_difference = minus(add(square(minus(px, cx)), square(minus(py, cy))),
                            add(square(cx), square(cy)))
    circle_through_zero = minus(add(square(px), square(py)),
                                scale(add(mul(cx, px), mul(cy, py)), 2))
    assert norm_difference == circle_through_zero
    # Multiplying c.q=1/2 by 2|p|^2, q=p/|p|^2, yields this same equation.
    assert minus(scale(add(mul(cx, px), mul(cy, py)), 2),
                 add(square(px), square(py))) == scale(circle_through_zero, -1)
    alpha, beta, gamma = map(var, ("alpha", "beta", "gamma"))
    R2, S2, a2, b2, lam, mu = map(var, ("R2", "S2", "a2", "b2", "lambda", "mu"))
    radial = add(square(alpha), square(beta))
    dual_R = minus(mul(R2, radial), square(gamma))
    dual_S = minus(mul(S2, radial), square(gamma))
    assert minus(dual_R, dual_S) == mul(minus(R2, S2), radial)
    dual_lam = minus(add(mul(minus(a2, lam), square(alpha)),
                         mul(minus(b2, lam), square(beta))), square(gamma))
    dual_mu = minus(add(mul(minus(a2, mu), square(alpha)),
                        mul(minus(b2, mu), square(beta))), square(gamma))
    assert minus(dual_lam, dual_mu) == mul(minus(mu, lam), radial)
    # Eliminate beta^2=-alpha^2 on the common-tangent equations.
    remainder = minus(dual_lam, mul(minus(b2, lam), radial))
    assert remainder == minus(mul(minus(a2, b2), square(alpha)), square(gamma))
    return {
        "status": "PASS_WITH_EXPLICIT_SCOPE_LIMITS",
        "review_date": "2026-11-30",
        "reviewer": "independent workspace_audit agent",
        "inputs": inputs,
        "primary_sources": ledger["sources"],
        "manual_review": {
            "sunflower_hypotheses": "Strong general position gives fixed-chord multiplicity at most two; theorem parameters (3,2,2) apply.",
            "finite_threshold": "No explicit 37-point consequence is supplied by the inspected 2015 theorem with unspecified constant.",
            "auxiliary_hypergraph": "Every five-set is independent in a six-uniform hypergraph, so that alone cannot certify rainbow five.",
            "inversion": "Circle through the apex maps to an edge line tangent to the centered circle of radius 1/(2R).",
            "saturated_dual_rings": "Degree cap two plus 36 edges on 36 vertices forces a union of cycles; GP ensures 36 distinct centers and two on each dual line.",
            "projective_obstruction": "Distinct concentric circles have two distinct common complex tangent lines; generic noncircular confocal conics have four. Projectivity cannot identify these pairs.",
            "structural_theorems": "The inspected Poncelet and pentagram hypotheses do not follow from arbitrary saturated fans.",
            "bounded_negative_finding": "The inspected primary items provide no usable finite repair; no exhaustive nonexistence claim is made.",
        },
        "exact_replay": {
            "uniformity": r, "common_core": h, "maximum_core_multiplicity": multiplicity,
            "power_of_target_size": 5, "inverse_log_power": 1,
            "finite_constant_requirement": "c3 <= 37*log(5)/6250",
            "circle_through_zero_polynomial": describe(circle_through_zero),
            "dual_circle_difference": describe(minus(dual_R, dual_S)),
            "dual_confocal_difference": describe(minus(dual_lam, dual_mu)),
            "confocal_elimination_remainder": describe(remainder),
        },
        "limits": [
            "No proof that no later finite repair exists; author search queries are not all independently repeated.",
            "The full journal version of the 2014 paper was not available for comparison.",
            "The 2015 theorem is used as a primary stated theorem, not re-proved or kernel-verified here.",
            "The separate recent n4 formalization was not accessed or rebuilt.",
            "The generic projective obstruction does not exclude all simultaneous saturated fans.",
            "K=58 is a special research branch; the registered H3 and parent remain unresolved.",
        ],
        "dependencies": "Python standard library only; offline replay does not refetch sources.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = review()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = Path(__file__).with_name("LITERATURE_INDEPENDENT_REVIEW.json")
    if args.write:
        target.write_text(encoded)
    else:
        assert target.read_text() == encoded, "independent literature receipt differs"
    print("PASS: frozen evidence, 14 primary-source records, exact theorem parameters and generic polynomial identities.")
    print("Scope: applicability review; no finite 37-point proof or exhaustive literature nonexistence claim.")


if __name__ == "__main__":
    main()

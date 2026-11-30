#!/usr/bin/env python3
"""Independent symbolic/interval review of the exact GP6 five-cycle example.

Rebuild coordinates with SymPy, compute ordinary determinants and radii,
reduce equality numerators modulo the cubic, and bound rational functions
with interval Horner arithmetic. No author module is imported; the author
uses separate polynomial arrays and centered Taylor bounds.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
BOUND = {
    "GP6_C5_SHORTCUT_OBSTRUCTION.md": "5dc2a659be51d430d94fa40ae1b9e34d022284959ae133b35adccef85b2700b1",
    "certify_gp6_c5.py": "e975cef23cf7c85bdc5fe9f98c0502a5b0d01afde68afb8527150774d4ecda99",
    "GP6_C5_CERTIFICATE.json": "8c90d4954e002a91356c10f73550187f6e41b1aae22888b86a98b096057c7d39",
}
t = sp.Symbol("t", real=True)
f = 49077*t**3-112135*t**2+193364*t-78127
modulus = sp.Poly(f, t, domain=sp.QQ)
LOW, HIGH = F(528588213195958, 10**15), F(528588213195959, 10**15)


def rational(x):
    return F(int(sp.numer(x)), int(sp.denom(x)))


def mul(a, b):
    ends = [x*y for x in a for y in b]
    return min(ends), max(ends)


def polynomial_interval(expr):
    out = (F(), F())
    for coefficient in sp.Poly(expr, t, domain=sp.QQ).all_coeffs():
        out = mul(out, (LOW, HIGH))
        c = rational(coefficient)
        out = out[0]+c, out[1]+c
    return out


def interval(expr):
    numerator, denominator = sp.cancel(expr).as_numer_denom()
    a, b = polynomial_interval(numerator), polynomial_interval(denominator)
    assert b[0] > 0 or b[1] < 0
    ends = [x/y for x in a for y in b]
    return min(ends), max(ends)


def absolute_lower(bounds):
    a, b = bounds
    assert a > 0 or b < 0
    return min(abs(a), abs(b))


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def unit(q):
    return ((1-q*q)/(1+q*q), 2*q/(1+q*q))


def polynomial_from_strings(values):
    return sum(sp.Rational(x)*t**i for i, x in enumerate(values))


def main():
    for name, digest in BOUND.items():
        assert sha256((HERE/name).read_bytes()).hexdigest() == digest, name
    author = json.loads((HERE/"GP6_C5_CERTIFICATE.json").read_text())
    lo, hi = sp.Rational(LOW.numerator, LOW.denominator), sp.Rational(HIGH.numerator, HIGH.denominator)
    assert f.subs(t, lo) < 0 < f.subs(t, hi)
    derivative = sp.diff(f, t)
    discriminant = sp.discriminant(derivative, t)
    assert discriminant < 0 and sp.Poly(derivative, t).LC() > 0
    assert polynomial_from_strings(author["root_polynomial_low_to_high"]) == f
    assert list(map(F, author["root_interval"])) == [LOW, HIGH]
    centers = [unit(q) for q in (sp.Integer(0), sp.Rational(1, 5), sp.Rational(7, 10), sp.Rational(3, 2), t)]
    assert all(sp.cancel(dot(c, c)-1) == 0 for c in centers)
    points = [(sp.Integer(0), sp.Integer(0))]
    for i in range(5):
        points.append(tuple(sp.cancel(x+y) for x, y in zip(centers[i-1], centers[i])))
    common = 1+t*t
    for point, claimed in zip(points, author["coordinate_numerators"]):
        for coordinate, coefficients in zip(point, claimed):
            assert sp.cancel(coordinate*common-polynomial_from_strings(coefficients)) == 0
    triples = list(combinations(range(6), 3))
    quadruples = list(combinations(range(6), 4))
    areas = {abc: sp.cancel(cross(sub(points[abc[1]], points[abc[0]]),
                                sub(points[abc[2]], points[abc[0]]))) for abc in triples}
    circles = {q: sp.cancel(sp.Matrix([[points[i][0], points[i][1], dot(points[i], points[i]), 1]
                                      for i in q]).det()) for q in quadruples}
    area_min = min(absolute_lower(interval(x)) for x in areas.values())
    circle_min = min(absolute_lower(interval(x)) for x in circles.values())
    assert area_min > F(1, 100) and circle_min > F(1, 100)
    for row in author["general_position"]["area_numerators_over_D2"]:
        assert sp.cancel(areas[tuple(row["triple"])]*common**2-polynomial_from_strings(row["polynomial"])) == 0
    for row in author["general_position"]["cyclic_numerators_over_D8"]:
        assert sp.cancel(circles[tuple(row["four_set"])]*common**8-polynomial_from_strings(row["polynomial"])) == 0
    radii = {}
    for abc in triples:
        a, b, c = [points[i] for i in abc]
        sides = [dot(v, v) for v in (sub(a, b), sub(a, c), sub(b, c))]
        radii[abc] = sp.cancel(sp.prod(sides)/(4*areas[abc]**2))
    radius_bounds = {abc: interval(r) for abc, r in radii.items()}
    assert all(bounds[0] > 0 for bounds in radius_bounds.values())
    fan = sorted(tuple(sorted((0, i+1, (i+1) % 5+1))) for i in range(5))
    assert all(sp.cancel(radii[abc]-1) == 0 for abc in fan)
    assert [list(x) for x in fan] == author["fan_triangles_radius_one"]
    a, b, c, d = [points[i] for i in (1, 2, 3, 4)]
    chord, wc, wd = sub(b, a), sub(c, a), sub(d, a)
    offset = (dot(wc, wc)-dot(chord, wc))*cross(chord, wd) + (dot(wd, wd)-dot(chord, wd))*cross(chord, wc)
    assert sp.cancel(offset-sp.Rational(112, 3751969)*(5*t-1)*f/common**2) == 0
    equal, gaps = [], []
    for abc, abd in combinations(triples, 2):
        numerator = sp.cancel(radii[abc]-radii[abd]).as_numer_denom()[0]
        remainder = sp.Poly(numerator, t, domain=sp.QQ).rem(modulus)
        if remainder.is_zero:
            equal.append((abc, abd))
        else:
            aa, bb = radius_bounds[abc], radius_bounds[abd]
            gap = max(aa[0]-bb[1], bb[0]-aa[1])
            assert gap > 0, (abc, abd)
            gaps.append(gap)
    expected = set(combinations(fan, 2)) | {((1, 2, 3), (1, 2, 4))}
    assert set(equal) == expected
    assert [[[int(i) for i in a], [int(i) for i in b]] for a, b in equal] == author["all_equal_pairs"]
    assert len(equal) == 11 and len(gaps) == 179
    counts = Counter(len(set(a) | set(b)) for a, b in equal)
    assert counts == {4: 6, 5: 5}
    witnesses = {}
    for y in combinations(range(6), 5):
        witnesses[y] = [(a, b) for a, b in equal if set(a) | set(b) <= set(y)]
        assert witnesses[y]
    distribution = Counter(len(v) for v in witnesses.values())
    assert distribution == {1: 1, 3: 4, 4: 1}
    monochromatic = [q for q in quadruples if all((a, b) in expected for a, b in combinations(list(combinations(q, 3)), 2))]
    assert monochromatic == []
    result = {
        "schema": "independent-gp6-c5-review-v1", "status": "PASS",
        "bound_inputs": BOUND, "author_modules_imported": False,
        "method": "Symbolic rational-function coordinates, determinant formulas, polynomial remainders modulo cubic, rational interval Horner bounds",
        "root_existence_and_uniqueness": {"interval": [str(LOW), str(HIGH)],
            "derivative_discriminant": str(discriminant), "opposite_endpoint_signs": True},
        "noncollinear_triples": len(areas), "nonconcyclic_four_sets": len(circles),
        "minimum_area_absolute_lower_bound": str(area_min),
        "minimum_circle_determinant_absolute_lower_bound": str(circle_min),
        "equal_pairs_checked_by_exact_polynomial_remainder": len(equal),
        "nonprescribed_radius_pairs_separated": len(gaps), "minimum_radius_gap": str(min(gaps)),
        "N4": 6, "N5": 5, "N6": 0, "E1": 34,
        "unit_fan_is_exactly_C5": True, "all_six_five_sets_bad": True,
        "five_set_collision_distribution": dict(sorted(distribution.items())),
        "monochromatic_four_sets": 0, "triangle_component_marks_W": 0,
        "reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Refutes only the size-independent C5-completion-rainbow shortcut. Not a13-edge or37-point counterexample, not a new best lower bound, and not a Lean proof."}
    out = HERE/"INDEPENDENT_REVIEW.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "triples": len(areas), "four_sets": len(circles),
                      "exact_equal_pairs": len(equal), "unequal_pairs_separated": len(gaps),
                      "all_six_five_sets_bad": True,
                      "receipt_sha256": sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()

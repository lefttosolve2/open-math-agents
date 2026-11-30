"""Exact rational audit of the shared-edge multiplicity in the n5 counting map.

This checks a finite general-position example. It does not claim a counterexample
to n5 <= 37 or a Lean/kernel verdict. The set deliberately contains a rainbow five.
Run: python3 check_shared_edge_multiplicity.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path


def orientation(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0]))


def cyclic_determinant(a, b, c, d):
    # Translate a to the origin in the exact circle determinant.
    u, v, w = [(p[0] - a[0], p[1] - a[1]) for p in (b, c, d)]
    un, vn, wn = [p[0] ** 2 + p[1] ** 2 for p in (u, v, w)]
    return (u[0] * (v[1] * wn - vn * w[1])
            - u[1] * (v[0] * wn - vn * w[0])
            + un * (v[0] * w[1] - v[1] * w[0]))


def radius_squared(a, b, c):
    det = orientation(a, b, c)
    assert det != 0
    lengths = [sum((u[i] - v[i]) ** 2 for i in (0, 1))
               for u, v in ((a, b), (b, c), (c, a))]
    return Fraction(lengths[0] * lengths[1] * lengths[2], 4 * det * det)


def fraction_text(value):
    return f"{value.numerator}/{value.denominator}"


def main():
    points = [(0, 0), (10, 0), (0, 10), (6, -12), (2, 4)]
    selected_parameters = []
    rejected_parameters = []
    parameter = 100
    while len(points) < 37:
        p = (parameter, parameter * parameter)
        noncollinear = all(orientation(a, b, p) != 0
                           for a, b in combinations(points, 2))
        noncyclic = noncollinear and all(cyclic_determinant(a, b, c, p) != 0
                                        for a, b, c in combinations(points, 3))
        if noncyclic:
            points.append(p)
            selected_parameters.append(parameter)
        else:
            rejected_parameters.append(parameter)
        parameter += 1

    assert len(set(points)) == 37
    collinear = [idx for idx in combinations(range(37), 3)
                 if orientation(*(points[i] for i in idx)) == 0]
    concyclic = [idx for idx in combinations(range(37), 4)
                if cyclic_determinant(*(points[i] for i in idx)) == 0]
    assert not collinear and not concyclic

    radii = {idx: radius_squared(*(points[i] for i in idx))
             for idx in combinations(range(37), 3)}
    assert radii[(0, 1, 2)] == radii[(0, 1, 3)] == radii[(0, 2, 4)] == 50
    fan_50 = [idx for idx, radius in radii.items() if 0 in idx and radius == 50]
    assert fan_50 == [(0, 1, 2), (0, 1, 3), (0, 2, 4)]

    # A=0, B=1, C=2, D=3, E=4. Assign the shared ABC/ABD collision first.
    family = {}
    for q in range(4, 37):
        y = tuple(sorted((0, 1, 2, 3, q)))
        family[y] = (0, 1, 3)
    for q in range(5, 37):
        y = tuple(sorted((0, 1, 2, 4, q)))
        assert y not in family
        family[y] = (0, 2, 4)
    assert len(family) == 65
    for y, partner in family.items():
        assert set((0, 1, 2)) <= set(y) and set(partner) <= set(y)
        assert radii[(0, 1, 2)] == radii[partner]
    partner_multiplicities = Counter(family.values())
    assert sorted(partner_multiplicities.values()) == [32, 33]

    # Independent direct five-set count versus the corrected global identity.
    n4 = 0
    for q in combinations(range(37), 4):
        colors = Counter(radii[t] for t in combinations(q, 3))
        n4 += sum(comb(m, 2) for m in colors.values())
    fan_pair_sum = 0
    for a in range(37):
        colors = Counter(radius for t, radius in radii.items() if a in t)
        fan_pair_sum += sum(comb(m, 2) for m in colors.values())
    n5 = fan_pair_sum - 2 * n4
    assert n5 >= 0
    direct_five_collision_sum = 0
    bad_five_count = 0
    rainbow_witness = None
    for y in combinations(range(37), 5):
        colors = Counter(radii[t] for t in combinations(y, 3))
        collisions = sum(comb(m, 2) for m in colors.values())
        direct_five_collision_sum += collisions
        bad_five_count += collisions > 0
        if collisions == 0 and rainbow_witness is None:
            rainbow_witness = y
    assert direct_five_collision_sum == 33 * n4 + n5
    assert rainbow_witness is not None

    result = {
        "scope": "Exact finite audit of a counting-map multiplicity, not a counterexample to n5 <= 37 and not a Lean verdict.",
        "primary_source": "https://arxiv.org/pdf/1402.6276, section 3, proof of the second part of Theorem 1.2",
        "points": points,
        "appended_parabola_parameters": selected_parameters,
        "rejected_parameters": rejected_parameters,
        "general_position": {"distinct_points": 37, "triples_checked": comb(37, 3), "collinear_triples": len(collinear), "four_sets_checked": comb(37, 4), "concyclic_four_sets": len(concyclic)},
        "seed_equal_radius_squared": "50/1",
        "radius_50_fan_at_A": fan_50,
        "selected_five_sets": len(family),
        "selected_partner_multiplicities": {str(k): v for k, v in partner_multiplicities.items()},
        "anchor": {"apex": 0, "fixed_pair": [1, 2], "distinct_other_partners": 2},
        "corrected_global_identity": {"N4": n4, "N5": n5, "fan_pair_sum_N5_plus_2N4": fan_pair_sum, "direct_sum_of_five_set_collision_counts": direct_five_collision_sum, "33_N4_plus_N5": 33 * n4 + n5, "bad_five_sets": bad_five_count, "all_five_sets": comb(37, 5)},
        "rainbow_witness_indices": rainbow_witness,
        "rainbow_witness_radius_squared": {str(t): fraction_text(radii[t]) for t in combinations(rainbow_witness, 3)},
    }
    output = Path(__file__).with_name("SHARED_EDGE_MULTIPLICITY_AUDIT.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "points": len(points), "selected_five_sets": len(family), "distinct_other_partners": 2, "N4": n4, "N5": n5, "collision_identity": direct_five_collision_sum, "rainbow_witness": rainbow_witness}, indent=2))


if __name__ == "__main__":
    main()

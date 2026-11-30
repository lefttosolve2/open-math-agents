"""Independent exact review of the algebraic GP10 all-bad construction.

Usage: python3 independent_gp10.py /path/to/next-core [--output review.json]
Uses SymPy's Q(sqrt(73921)) field rather than the author's Q(alpha) arithmetic.
The input packet is only read. This is not a Lean/kernel certificate.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import comb, prod
from pathlib import Path

import sympy as s
from sympy.polys.domains import QQ


def mathematical_identities():
    t, u, v, w = s.symbols("t u v w", nonzero=True, real=True)
    point = lambda z: (z, 1 / z)
    a, b, c = map(point, (t, u, v))
    area2 = s.factor((b[0] - a[0]) * (c[1] - a[1])
                     - (b[1] - a[1]) * (c[0] - a[0]))
    assert s.factor(area2 - (u-t)*(v-t)*(v-u)/(t*u*v)) == 0
    side_product = prod((p[0]-q[0])**2 + (p[1]-q[1])**2
                        for p, q in [(a, b), (b, c), (c, a)])
    radius_squared = s.factor(side_product / (4 * area2**2))
    expected_radius = ((1+t*t*u*u)*(1+t*t*v*v)*(1+u*u*v*v)
                       / (4*t*t*u*u*v*v))
    assert s.factor(radius_squared - expected_radius) == 0
    rows = [[z, 1/z, z*z + 1/(z*z), 1] for z in (t, u, v, w)]
    determinant = 0
    for permutation in permutations(range(4)):
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(4) for j in range(i+1, 4))
        determinant += (-1)**inversions * prod(rows[i][permutation[i]] for i in range(4))
    vandermonde = prod(y-x for x, y in combinations((t, u, v, w), 2))
    assert s.factor(determinant - vandermonde * (1-t*u*v*w)/(t*u*v*w)**2) == 0
    return {
        "triangle_area_identity": "det(p(u)-p(t),p(v)-p(t))=(u-t)(v-t)(v-u)/(tuv)",
        "circumradius_identity": "R^2=(1+t^2u^2)(1+t^2v^2)(1+u^2v^2)/(4t^2u^2v^2)",
        "four_point_circle_identity": "det([t,1/t,t^2+t^-2,1])=Vandermonde(t,u,v,w)*(1-tuvw)/(tuvw)^2",
        "verification": "Exact symbolic simplification of independent coordinate expressions",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    packet = args.packet.resolve()
    certificate_path = packet / "GP10_ALL_BAD_CERTIFICATE.json"
    certificate = json.loads(certificate_path.read_text())
    identities = mathematical_identities()

    field = QQ.algebraic_field(s.sqrt(73921))
    one, zero, four = field.one, field.zero, field.convert(4)
    alpha = field.from_sympy((271 + s.sqrt(73921)) / 240)
    assert field.convert(120)*alpha*alpha - field.convert(271)*alpha - one == zero
    assert 271**2 < 73921 < 272**2
    assert 120*2**2 - 271*2 - 1 < 0 < 120*3**2 - 271*3 - 1
    magnitudes = [one, alpha, field.convert(3), field.convert(4), field.convert(10)]
    expected_names = ["1", "alpha", "3", "4", "10"]
    for label, point in enumerate(certificate["points"]):
        assert point == {"label": label, "squared_parameter": expected_names[label//2],
                         "sign": 1 if label % 2 == 0 else -1}
    assert len(certificate["points"]) == 10

    def radius(magnitudes_in_triangle):
        a, b, c = magnitudes_in_triangle
        return ((one+a*b)*(one+a*c)*(one+b*c)) / (four*a*b*c)

    radii = {triangle: radius([magnitudes[i//2] for i in triangle])
             for triangle in combinations(range(10), 3)}
    claimed_radii = {tuple(row["triangle"]): row["squared_radius"]
                    for row in certificate["triangle_radii"]}
    assert set(claimed_radii) == set(radii)
    for triangle, value in radii.items():
        claimed = claimed_radii[triangle]
        q = field.from_sympy(s.Rational(claimed["constant"]))
        q += field.from_sympy(s.Rational(claimed["alpha_coefficient"])) * alpha
        assert value == q

    lower = [1, 2, 3, 4, 10]
    four_product_bounds = [prod(lower[i//2] for i in q)
                           for q in combinations(range(10), 4)]
    assert len(four_product_bounds) == 210 and min(four_product_bounds) == 4
    # The positive root lies in (2,3), so every actual squared product is at
    # least its positive bound, which is >1. The circle determinant cannot vanish.
    assert all(x > 1 for x in four_product_bounds)
    assert radii[(0,2,8)] == radii[(2,4,6)]

    groups = defaultdict(list)
    magnitude_groups = defaultdict(set)
    for triangle, value in radii.items():
        groups[value].append(triangle)
        magnitude_groups[value].add(tuple(sorted(i//2 for i in triangle)))
    merged = [sorted(types) for types in magnitude_groups.values() if len(types) > 1]
    assert merged == [[(0,1,4), (1,2,3)]]
    assert len(groups) == 29
    assert Counter(map(len, groups.values())) == {2: 20, 8: 8, 16: 1}
    union_counts = Counter()
    for triangles in groups.values():
        for a, b in combinations(triangles, 2):
            union_counts[len(set(a) | set(b))] += 1
    assert union_counts == {4: 140, 5: 152, 6: 72}

    witness_records = {tuple(row["five_set"]): row for row in certificate["witnesses_for_every_five_set"]}
    all_fives = list(combinations(range(10), 5))
    assert set(witness_records) == set(all_fives) and len(witness_records) == 252
    distribution = Counter()
    only_shared_edge = []
    selected_bucket = defaultdict(list)
    options = {}
    for five in all_fives:
        record = witness_records[five]
        pairs = [(a,b) for a,b in combinations(combinations(five,3),2) if radii[a] == radii[b]]
        assert pairs and len(pairs) == record["collision_count"]
        distribution[len(pairs)] += 1
        if all(len(set(a) & set(b)) == 2 for a,b in pairs):
            only_shared_edge.append(five)
        # Capacity-one resources model a globally injective full selection.
        options[five] = [(apex, a, b) for a,b in pairs for apex in sorted(set(a) & set(b))]
        for entry, apex in [(record["triangles"], None),
                            (record["full_selection"]["triangles"], record["full_selection"]["apex"])]:
            a,b = map(tuple, entry)
            assert a != b and set(a) <= set(five) and set(b) <= set(five)
            assert radii[a] == radii[b]
            if apex is not None:
                assert apex in set(a) & set(b)
                for fixed, partner in [(a,b),(b,a)]:
                    selected_bucket[(apex, tuple(x for x in fixed if x != apex))].append((five, partner))
    assert distribution == {1:32,3:160,8:60}
    assert len(only_shared_edge) == 160
    bucket = selected_bucket[(0,(4,6))]
    assert len(bucket) == 11
    assert sorted(Counter(partner for _,partner in bucket).values()) == [5,6]
    fan_energy, max_fan = 0, 0
    for apex in range(10):
        counts = Counter(value for triangle,value in radii.items() if apex in triangle)
        fan_energy += sum(n*(n-1) for n in counts.values())
        max_fan = max(max_fan, max(counts.values()))
    assert fan_energy == 864 and max_fan == 8
    assert sum(k*v for k,v in distribution.items()) == 992 == 6*union_counts[4]+union_counts[5]

    # Verify the author's emitted matching directly, without using its search.
    claimed_matching = certificate["injective_full_selection"]
    all_resources = {resource for values in options.values() for resource in values}
    incidences = sum(map(len, options.values()))
    assert len(all_resources) == claimed_matching["available_resources"] == 432
    assert incidences == claimed_matching["adjacency_incidences"] == 1832
    assert incidences == 2*union_counts[4]*(10-4) + union_counts[5]
    assignments = claimed_matching["assignments"]
    assert len(assignments) == claimed_matching["matched_five_sets"] == 252
    assert claimed_matching["resource_capacity"] == 1
    assigned_fives, assigned_resources = set(), set()
    for assignment in assignments:
        five = tuple(assignment["five_set"])
        a,b = sorted(map(tuple, assignment["triangles"]))
        resource = (assignment["apex"], a, b)
        assert five in options and resource in options[five]
        assert five not in assigned_fives and resource not in assigned_resources
        assigned_fives.add(five)
        assigned_resources.add(resource)
    assert assigned_fives == set(all_fives)

    # This independent existence check prevents interpreting a bad selected map
    # as a nonexistence theorem about all possible selections.
    resource_owner = {}
    def augment(five, seen):
        for resource in options[five]:
            if resource in seen:
                continue
            seen.add(resource)
            if resource not in resource_owner or augment(resource_owner[resource], seen):
                resource_owner[resource] = five
                return True
        return False
    matched_count = sum(augment(five, set()) for five in all_fives)
    assert matched_count == 252
    assert len(set(resource_owner.values())) == 252
    assert all(resource in options[five] for resource,five in resource_owner.items())
    hall_arithmetic = {}
    for n in (35,37):
        lower = 2*comb(n,5)
        upper = 3*(n-2)*comb(n,3)
        assert lower > upper
        hall_arithmetic[str(n)] = {"required_lower": lower, "fan_upper": upper,
                                  "strict_gap": lower-upper}
    assert hall_arithmetic["35"] == {"required_lower":649264,"fan_upper":647955,"strict_gap":1309}
    assert hall_arithmetic["37"] == {"required_lower":871794,"fan_upper":815850,"strict_gap":55944}

    result = {
        "result": "PASS for the GP10 all-bad construction and explicitly scoped selection-map claims",
        "identities": identities,
        "independent_arithmetic": "SymPy exact Q(sqrt(73921)), using the factored radius formula",
        "triangle_radii_checked": len(radii), "distinct_radius_values": len(groups),
        "magnitude_types": sum(len(g) for g in magnitude_groups.values()),
        "sole_merged_magnitude_types": [[list(t) for t in g] for g in merged],
        "radius_class_sizes": dict(sorted(Counter(map(len, groups.values())).items())),
        "noncollinear_triples": comb(10,3), "nonconcyclic_four_sets": len(four_product_bounds),
        "minimum_squared_parameter_product_lower_bound": min(four_product_bounds),
        "bad_five_sets": len(all_fives), "collision_distribution": dict(sorted(distribution.items())),
        "N4": union_counts[4], "N5": union_counts[5], "N6": union_counts[6],
        "fan_energy": fan_energy, "maximum_fan_size": max_fan,
        "five_sets_with_only_shared_edge_collisions": len(only_shared_edge),
        "example_only_shared_edge_five_set": list(only_shared_edge[0]),
        "author_selected_bucket_five_sets": len(bucket), "author_selected_bucket_partners": 2,
        "author_injective_matching_assignments_verified": len(assignments),
        "capacity_one_resources": len(all_resources), "adjacency_incidences": incidences,
        "independently_found_globally_injective_selection_size": matched_count,
        "conditional_unproved_Hall_bound_arithmetic": hall_arithmetic,
        "scope": ["All 252 five-sets in this GP10 set are bad.",
                  "160 five-sets have no equal-radius pair meeting in exactly one vertex.",
                  "The displayed full selection is not injective, but another globally injective selection exists.",
                  "No GP37 counterexample, GP37 target closure, literature-priority claim, or Lean acceptance follows."],
        "inputs": [{"path": p.name, "bytes": len(p.read_bytes()),
                    "sha256": sha256(p.read_bytes()).hexdigest()}
                   for p in [packet / "ALL_BAD_GP10_AND_SELECTION.md",
                             packet / "verify_all_bad_gp10.py", certificate_path]],
    }
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()

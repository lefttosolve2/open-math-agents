"""Exact GP10/all-bad-five certificate in Q(alpha).

alpha is the positive root of 120 alpha^2 - 271 alpha - 1 = 0.
Points are p(+-sqrt(U))=(+-sqrt(U), +-1/sqrt(U)), U in {1,alpha,3,4,10}.
No floating point, search tolerance, or Lean/kernel claim is used.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path


@dataclass(frozen=True)
class Quad:
    a: F = F(0)
    b: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "a", F(self.a))
        object.__setattr__(self, "b", F(self.b))

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Quad) else Quad(F(x))

    def __add__(self, other):
        q = self.coerce(other)
        return Quad(self.a + q.a, self.b + q.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        q = self.coerce(other)
        # alpha^2 = 1/120 + (271/120) alpha.
        return Quad(self.a * q.a + self.b * q.b / 120,
                    self.a * q.b + self.b * q.a + F(271, 120) * self.b * q.b)

    __rmul__ = __mul__

    def inverse(self):
        norm = self.a * self.a + F(271, 120) * self.a * self.b - self.b * self.b / 120
        assert norm != 0
        return Quad((self.a + F(271, 120) * self.b) / norm, -self.b / norm)

    def __truediv__(self, other):
        return self * self.coerce(other).inverse()

    def dump(self):
        return {"constant": str(self.a), "alpha_coefficient": str(self.b)}


def main():
    discriminant = 271 ** 2 + 480
    assert discriminant == 73921 and isqrt(discriminant) ** 2 != discriminant
    assert 120 * 2 ** 2 - 271 * 2 - 1 < 0 < 120 * 3 ** 2 - 271 * 3 - 1
    alpha = Quad(0, 1)
    assert 120 * alpha * alpha - 271 * alpha - 1 == Quad()
    assert alpha.inverse() == 120 * alpha - 271

    magnitudes = [Quad(1), alpha, Quad(3), Quad(4), Quad(10)]
    magnitude_names = ["1", "alpha", "3", "4", "10"]
    strict_lower_bounds = [1, 2, 3, 4, 10]
    labels = [(i, sign) for i in range(5) for sign in (1, -1)]
    triangles = list(combinations(range(10), 3))
    five_sets = list(combinations(range(10), 5))

    def radius(t):
        u, v, w = [magnitudes[labels[i][0]] for i in t]
        product = u * v * w
        expanded = (product + product.inverse() + u + u.inverse()
                    + v + v.inverse() + w + w.inverse()) / 4
        factored = ((u * v + 1) * (u * w + 1) * (v * w + 1)) / (4 * product)
        assert expanded == factored
        return expanded

    radii = {t: radius(t) for t in triangles}
    # Noncollinearity follows from three distinct points on xy=1. For no four
    # concyclic, signed parameter product=1 would force squared product=1.
    # At most two labels have U=1; all others have U>1.
    gp_product_bounds = []
    for q in combinations(range(10), 4):
        lower = 1
        for i in q:
            lower *= strict_lower_bounds[labels[i][0]]
        assert lower > 1
        gp_product_bounds.append(lower)

    # The chosen cross-magnitude equality.
    assert radius((0, 2, 8)) == radius((2, 4, 6))

    groups = defaultdict(list)
    for t, r in radii.items():
        groups[r].append(t)
    magnitude_type_radii = {}
    for t, r in radii.items():
        magnitude_type = tuple(sorted(labels[i][0] for i in t))
        assert magnitude_type not in magnitude_type_radii or magnitude_type_radii[magnitude_type] == r
        magnitude_type_radii[magnitude_type] = r
    assert len(magnitude_type_radii) == 30 and len(groups) == 29
    merged_types = [(a, b) for a, b in combinations(magnitude_type_radii, 2)
                    if magnitude_type_radii[a] == magnitude_type_radii[b]]
    assert merged_types == [((0, 1, 4), (1, 2, 3))]
    equal_pairs = []
    union_counts = Counter()
    for r, group in groups.items():
        for t, u in combinations(group, 2):
            union_size = len(set(t) | set(u))
            union_counts[union_size] += 1
            equal_pairs.append((t, u, r, union_size))
    assert union_counts == {4: 140, 5: 152, 6: 72}

    # Keep every five-set witness, not only aggregate counts.
    witnesses = []
    collision_distribution = Counter()
    only_shared_edge = []
    for y in five_sets:
        by_magnitude = defaultdict(list)
        for i in y:
            by_magnitude[labels[i][0]].append(i)
        repeated = [v for v in by_magnitude.values() if len(v) == 2]
        if repeated:
            pair = min(repeated)
            other = sorted(set(y) - set(pair))[:2]
            t = tuple(sorted([pair[0], *other]))
            u = tuple(sorted([pair[1], *other]))
            reason = "antipodal shared-edge collision"
        else:
            assert len(by_magnitude) == 5
            a, b, c, d, e = [by_magnitude[i][0] for i in range(5)]
            t, u = tuple(sorted((a, b, e))), tuple(sorted((b, c, d)))
            reason = "quadratic cross-magnitude equality"
        assert t != u and set(t) <= set(y) and set(u) <= set(y)
        assert radii[t] == radii[u]
        actual = [(p, q) for p, q in combinations(combinations(y, 3), 2)
                  if radii[p] == radii[q]]
        assert actual
        if all(len(set(p) & set(q)) == 2 for p, q in actual):
            only_shared_edge.append(y)
        collision_distribution[len(actual)] += 1
        witnesses.append({"five_set": list(y), "triangles": [list(t), list(u)],
                          "squared_radius": radii[t].dump(), "reason": reason,
                          "collision_count": len(actual)})
    assert len(witnesses) == 252
    assert collision_distribution == {1: 32, 3: 160, 8: 60}
    assert len(only_shared_edge) == 160

    # A full selection on all 252 five-sets, with a deliberately repeated bucket.
    apex, fixed_pair = 0, (4, 6)
    fixed_triangle = (0, 4, 6)
    other_pairs = [b for b in combinations(range(1, 10), 2)
                   if b != fixed_pair and radii[tuple(sorted((apex, *b)))] == radii[fixed_triangle]]
    assert other_pairs == [(4, 7), (5, 6), (5, 7)]
    bucket = {}
    for y in five_sets:
        if not set(fixed_triangle) <= set(y):
            continue
        partners = [b for b in other_pairs if set(b) <= set(y)]
        if partners:
            bucket[y] = min(partners)
    assert len(bucket) == 11
    partner_counts = Counter(bucket.values())
    assert partner_counts == {(4, 7): 6, (5, 6): 5}
    for record in witnesses:
        y = tuple(record["five_set"])
        if y in bucket:
            partner = tuple(sorted((apex, *bucket[y])))
            selected = (fixed_triangle, partner)
            selected_apex = apex
        else:
            selected = tuple(tuple(t) for t in record["triangles"])
            selected_apex = min(set(selected[0]) & set(selected[1]))
        assert radii[selected[0]] == radii[selected[1]]
        record["full_selection"] = {"apex": selected_apex,
                                    "triangles": [list(t) for t in selected]}

    # Also preserve the important limitation: a different globally injective
    # choice DOES exist for this example. A resource is an unordered equal-radius
    # triangle pair together with one shared apex. Each resource has capacity one.
    resources = sorted((t, u, a) for t, u, _, k in equal_pairs if k <= 5
                       for a in sorted(set(t) & set(u)))
    assert len(resources) == len(set(resources)) == 432
    adjacency = {y: [atom for atom in resources
                     if set(atom[0]) | set(atom[1]) <= set(y)]
                 for y in five_sets}
    assert sum(map(len, adjacency.values())) == 1832
    matched_resource = {}

    def augment(y, seen):
        for atom in adjacency[y]:
            if atom in seen:
                continue
            seen.add(atom)
            if atom not in matched_resource or augment(matched_resource[atom], seen):
                matched_resource[atom] = y
                return True
        return False

    for y in sorted(five_sets, key=lambda y: (len(adjacency[y]), y)):
        assert augment(y, set())
    matching = {y: atom for atom, y in matched_resource.items()}
    assert set(matching) == set(five_sets) and len(matched_resource) == 252
    # Check the output itself independently of the augmenting algorithm.
    assert len(set(matching.values())) == 252
    for y, (t, u, a) in matching.items():
        assert t < u and t != u and radii[t] == radii[u]
        assert a in set(t) & set(u) and set(t) | set(u) <= set(y)
    matching_records = [{"five_set": list(y), "apex": matching[y][2],
                         "triangles": [list(matching[y][0]), list(matching[y][1])]}
                        for y in five_sets]

    n4, n5 = union_counts[4], union_counts[5]
    collision_sum = sum(r["collision_count"] for r in witnesses)
    assert collision_sum == 6 * n4 + n5 == 992
    fan_energy = 0
    max_fan = 0
    for a in range(10):
        counts = Counter(r for t, r in radii.items() if a in t)
        fan_energy += sum(m * (m - 1) for m in counts.values())
        max_fan = max(max_fan, max(counts.values()))
    assert fan_energy == 4 * n4 + 2 * n5 == 864
    assert max_fan == 8
    result = {
        "scope": "GP10 with every five-set bad; obstruction to cardinality-independent injectivity/one-common-vertex selection claims. Not a GP37 counterexample or a proof of its H3; no novelty or Lean claim.",
        "field": {"relation": "120*alpha^2-271*alpha-1=0", "root": "(271+sqrt(73921))/240", "isolating_interval": [2, 3], "irreducible_discriminant": discriminant},
        "point_definition": "label i has t=sign*sqrt(U), point=(t,1/t)",
        "points": [{"label": i, "squared_parameter": magnitude_names[m], "sign": sign} for i, (m, sign) in enumerate(labels)],
        "general_position_certificate": {"distinct_signed_parameters": 10, "noncollinear_triples_via_hyperbola": comb(10, 3), "four_sets_with_squared_product_greater_than_one": len(gp_product_bounds), "minimum_certified_lower_product": min(gp_product_bounds)},
        "radius_identity": "4*R^2(U,V,W)=UVW+1/(UVW)+U+1/U+V+1/V+W+1/W",
        "cross_magnitude_equality": {"triangles_by_magnitude": [["alpha", "1", "10"], ["alpha", "3", "4"]], "four_R_squared_difference": "-2*alpha+1/(60*alpha)+271/60=0", "squared_radius": radii[(0, 2, 8)].dump()},
        "triangle_radii": [{"triangle": list(t), "squared_radius": r.dump()} for t, r in radii.items()],
        "counts": {"N4": n4, "N5": n5, "N6": union_counts[6], "magnitude_types": len(magnitude_type_radii), "distinct_radii": len(groups), "bad_five_sets": len(witnesses), "all_five_sets": len(five_sets), "five_set_collision_sum": collision_sum, "fan_energy": fan_energy, "maximum_fan_size": max_fan, "five_sets_with_only_shared_edge_collisions": len(only_shared_edge), "collision_distribution": dict(sorted(collision_distribution.items()))},
        "repeated_selection_bucket": {"apex": apex, "fixed_pair": list(fixed_pair), "available_partner_pairs": [list(b) for b in other_pairs], "selected_five_sets": len(bucket), "distinct_selected_partners": len(partner_counts), "selected_partner_multiplicities": [{"pair": list(b), "count": count} for b, count in partner_counts.items()], "five_sets": [list(y) for y in bucket]},
        "witnesses_for_every_five_set": witnesses,
        "injective_full_selection": {"resource_definition": "unordered equal-radius triangle pair plus a shared apex", "resource_capacity": 1, "available_resources": len(resources), "adjacency_incidences": sum(map(len, adjacency.values())), "matched_five_sets": len(matching), "limitation": "An injective choice exists for this GP10 example. This finite matching neither proves nor refutes a universal Hall condition for arbitrary all-bad general-position sets.", "assignments": matching_records},
    }
    output = Path(__file__).with_name("GP10_ALL_BAD_CERTIFICATE.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "counts": result["counts"], "bucket": result["repeated_selection_bucket"]}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact GP9 hyperbola certificate with two saturated eight-edge fans.

All squared parameters and squared circumradii lie in Q(sqrt(1705),sqrt(2130)).
Coordinates themselves are defined using positive square roots of the certified
positive parameters. General position is certified by the hyperbola identities
and rational intervals excluding every four-parameter product from one.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import argparse
import hashlib
import json

D1, D2 = 1705, 2130


@dataclass(frozen=True)
class F:
    c: tuple

    def __init__(self, c=0):
        if isinstance(c, F):
            object.__setattr__(self, "c", c.c)
        elif isinstance(c, (tuple, list)):
            assert len(c) == 4
            object.__setattr__(self, "c", tuple(map(Q, c)))
        else:
            object.__setattr__(self, "c", (Q(c), Q(0), Q(0), Q(0)))

    def __add__(self, other):
        other = F(other)
        return F(tuple(a + b for a, b in zip(self.c, other.c)))

    __radd__ = __add__

    def __neg__(self):
        return F(tuple(-a for a in self.c))

    def __sub__(self, other):
        return self + -F(other)

    def __rsub__(self, other):
        return F(other) + -self

    def __mul__(self, other):
        other = F(other)
        ans = [Q(0)] * 4
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c):
                repeated = i & j
                factor = (D1 if repeated & 1 else 1) * (D2 if repeated & 2 else 1)
                ans[i ^ j] += a * b * factor
        return F(ans)

    __rmul__ = __mul__

    def conjugate(self, mask):
        return F(tuple(value * (-1 if (i & mask).bit_count() % 2 else 1)
                       for i, value in enumerate(self.c)))

    def inverse(self):
        numerator = self.conjugate(1) * self.conjugate(2) * self.conjugate(3)
        norm = self * numerator
        assert norm.c[0] and norm.c[1:] == (0, 0, 0)
        return F(tuple(a / norm.c[0] for a in numerator.c))

    def __truediv__(self, other):
        return self * F(other).inverse()

    def __rtruediv__(self, other):
        return F(other) * self.inverse()

    def __pow__(self, n):
        assert n >= 0
        ans = F(1)
        for _ in range(n):
            ans = ans * self
        return ans

    def emit(self):
        return [str(x) for x in self.c]


def add_interval(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul_interval(a, b):
    v = [x * y for x in a for y in b]
    return min(v), max(v)


def scale_interval(a, r):
    return mul_interval(a, (Q(r), Q(r)))


def sqrt_interval(d, digits=12):
    scale = 10 ** digits
    low_num = isqrt(d * scale * scale)
    low, high = Q(low_num, scale), Q(low_num + 1, scale)
    assert low * low < d < high * high
    return low, high


def evaluate_interval(x, root_a, root_b):
    basis = [(Q(1), Q(1)), root_a, root_b, mul_interval(root_a, root_b)]
    ans = Q(0), Q(0)
    for c, v in zip(F(x).c, basis):
        ans = add_interval(ans, scale_interval(v, c))
    return ans


def emit_interval(v):
    return [str(x) for x in v]


def squared_radius(u, v, w):
    return ((u * v + 1) * (v * w + 1) * (w * u + 1)) / (4 * u * v * w)


def components(edges):
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    unseen = set(adj)
    result = []
    while unseen:
        seed = unseen.pop()
        reached, stack = {seed}, [seed]
        while stack:
            for v in adj[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    reached.add(v)
                    stack.append(v)
        result.append(sorted(reached))
    return sorted(result)


def certificate():
    assert all(isqrt(d) ** 2 != d for d in [D1, D2, D1 * D2])
    a, b = F((0, 1, 0, 0)), F((0, 0, 1, 0))
    U = [(105 + 2 * a) / 145, (360 + 7 * b) / 290,
         (360 - 7 * b) / 290, (105 - 2 * a) / 145]
    apex = F(6)
    for value in [U[0], U[3]]:
        assert 145 * value ** 2 - 210 * value + 29 == F(0)
    for value in [U[1], U[2]]:
        assert 290 * value ** 2 - 720 * value + 87 == F(0)
    assert U[0] + U[3] == F(Q(42, 29)) and U[0] * U[3] == F(Q(1, 5))
    assert U[1] + U[2] == F(Q(72, 29)) and U[1] * U[2] == F(Q(3, 10))
    P, Qp, L = F(Q(1, 5)), F(Q(3, 10)), F(Q(54, 25))
    A, B = U[0] + U[3], U[1] + U[2]
    assert L == apex ** 2 * P * Qp
    assert A * (L - 1) == 2 * apex * P * (1 - Qp)
    assert B * (L - 1) == 2 * apex * Qp * (1 - P)

    root_a, root_b = sqrt_interval(D1), sqrt_interval(D2)
    Ui = [evaluate_interval(u, root_a, root_b) for u in U]
    assert all(lo > 0 for lo, hi in Ui)
    all_magnitudes = [(Q(6), Q(6))] + Ui
    assert all(x[1] < y[0] or y[1] < x[0] for x, y in combinations(all_magnitudes, 2))
    # Labels: 0 is sqrt(6); labels (1,2),(3,4),(5,6),(7,8) are +/-sqrt(U_i).
    point_parameters = [{"label": 0, "sign": 1, "squared_parameter": apex.emit(), "magnitude_name": "w"}]
    sq = [apex]
    sq_intervals = [(Q(6), Q(6))]
    for i, u in enumerate(U):
        for sign in [1, -1]:
            label = len(point_parameters)
            point_parameters.append({"label": label, "sign": sign, "squared_parameter": u.emit(),
                                     "magnitude_name": f"U{i+1}"})
            sq.append(u)
            sq_intervals.append(Ui[i])
    gp_rows = []
    minimum_product_separation = None
    for quad in combinations(range(9), 4):
        prod = F(1)
        bound = Q(1), Q(1)
        for i in quad:
            prod = prod * sq[i]
            bound = mul_interval(bound, sq_intervals[i])
        assert prod != F(1)
        assert bound[1] < 1 or bound[0] > 1
        gap = 1 - bound[1] if bound[1] < 1 else bound[0] - 1
        minimum_product_separation = gap if minimum_product_separation is None else min(gap, minimum_product_separation)
        gp_rows.append({"labels": list(quad), "squared_product_interval": emit_interval(bound),
                        "separation_from_one": str(gap)})
    assert minimum_product_separation > Q(8, 100)

    triangles = list(combinations(range(9), 3))
    radii = {tri: squared_radius(*(sq[i] for i in tri)) for tri in triangles}
    for tri, radius in radii.items():
        u, v, w = [sq[i] for i in tri]
        assert 4 * radius == u * v * w + 1 / (u * v * w) + u + 1 / u + v + 1 / v + w + 1 / w
        assert evaluate_interval(radius, root_a, root_b)[0] > 0
    assert len(triangles) == 84
    radius_groups = defaultdict(list)
    for tri in triangles:
        radius_groups[radii[tri]].append(tri)
    groups = sorted(radius_groups.items(), key=lambda item: item[1][0])
    radius_index = {radius: i for i, (radius, tris) in enumerate(groups)}
    equal_pairs = []
    pair_union_counts = Counter()
    for radius, tris in groups:
        for t1, t2 in combinations(tris, 2):
            pair_union_counts[len(set(t1) | set(t2))] += 1
            equal_pairs.append({"triangles": [list(t1), list(t2)], "radius_class": radius_index[radius],
                                "union_size": len(set(t1) | set(t2))})

    R = squared_radius(apex, U[0], U[1])
    S = squared_radius(apex, U[0], U[2])
    assert R == squared_radius(apex, U[2], U[3])
    assert S == squared_radius(apex, U[1], U[3])
    assert R == F((Q(120001, 20184), 0, 0, Q(553, 756900)))
    assert S == F((Q(120001, 20184), 0, 0, Q(-553, 756900)))
    assert R != S
    RI, SI = evaluate_interval(R, root_a, root_b), evaluate_interval(S, root_a, root_b)
    assert SI[1] < RI[0]
    expected_R = {tuple(sorted((i, j))) for left, right in [([1, 2], [3, 4]), ([5, 6], [7, 8])]
                  for i in left for j in right}
    expected_S = {tuple(sorted((i, j))) for left, right in [([1, 2], [5, 6]), ([3, 4], [7, 8])]
                  for i in left for j in right}
    fans = []
    max_fan = 0
    for apex_label in range(9):
        fan_groups = defaultdict(list)
        for tri, radius in radii.items():
            if apex_label in tri:
                fan_groups[radius].append(tuple(v for v in tri if v != apex_label))
        for radius, edges in fan_groups.items():
            deg = Counter(v for e in edges for v in e)
            assert max(deg.values()) <= 2
            max_fan = max(max_fan, len(edges))
            if apex_label == 0 and radius in [R, S]:
                expected = expected_R if radius == R else expected_S
                assert set(edges) == expected
                assert len(edges) == 8 and set(deg) == set(range(1, 9))
                assert all(value == 2 for value in deg.values())
                assert sorted(map(len, components(edges))) == [4, 4]
                fans.append({"apex": 0, "name": "R" if radius == R else "S", "radius_squared": radius.emit(),
                             "radius_squared_interval": emit_interval(evaluate_interval(radius, root_a, root_b)),
                             "edges": [list(e) for e in sorted(edges)], "components": components(edges),
                             "degrees": {str(v): deg[v] for v in sorted(deg)}})
    assert max_fan == 8 and len(fans) == 2
    assert expected_R.isdisjoint(expected_S)

    five_rows = []
    for labels in combinations(range(9), 5):
        choices = list(combinations(labels, 3))
        witness = next(((t1, t2) for t1, t2 in combinations(choices, 2) if radii[t1] == radii[t2]), None)
        assert witness is not None
        five_rows.append({"labels": list(labels), "witness": [list(t) for t in witness],
                          "radius_class": radius_index[radii[witness[0]]]})
    four_types = Counter()
    for quad in combinations(range(9), 4):
        multiplicities = tuple(sorted(Counter(radii[t] for t in combinations(quad, 3)).values()))
        four_types[str(multiplicities)] += 1
    assert four_types.get("(2, 2)", 0) == 6
    assert four_types.get("(4,)", 0) == 0
    assert four_types == Counter({"(1, 1, 1, 1)": 48, "(1, 1, 2)": 72, "(2, 2)": 6})
    assert len(groups) == 24 and len(equal_pairs) == 192
    assert pair_union_counts == Counter({4: 84, 5: 92, 6: 16})
    assert len(five_rows) == 126
    # Nonconcentric tangency: opposite completion points have unequal squared
    # distances to the apex, since their difference is 4*(sqrt(6U)+1/sqrt(6U))>0.
    opposite_gap_argument = {
        "positive_squared_parameter": U[0].emit(),
        "apex_squared_parameter": "6",
        "difference_of_squared_distances": "4*(sqrt(6*U1)+1/sqrt(6*U1))",
        "strictly_positive_reason": "U1>0, and the square roots denote positive real roots",
        "dual_line_distance_squared_difference": "sqrt(6*U1)+1/sqrt(6*U1)",
    }
    return {
        "scope": "GP9, all126 five-sets bad, two saturated8-edge fans at one apex; not the >=13 or36-edge target",
        "field": {"basis": ["1", "sqrt(1705)", "sqrt(2130)", "sqrt(1705*2130)"],
                  "radicands": [D1, D2], "degree": 4,
                  "root_intervals": [emit_interval(root_a), emit_interval(root_b)],
                  "nonsquares": [D1, D2, D1 * D2]},
        "coordinate_definition": "point(label)=(t,1/t), t=sign*positive_sqrt(squared_parameter)",
        "points": point_parameters, "U_intervals": [emit_interval(i) for i in Ui],
        "parameter_identities": {"w": "6", "P": "1/5", "Q": "3/10", "L": "54/25", "A": "42/29", "B": "72/29",
                                 "quadratic_A": [145, -210, 29], "quadratic_B": [290, -720, 87]},
        "general_position": {"distinct_nonzero_parameters": True,
                             "collinearity_proof": "det[t_i,1/t_i,1]=product_(i<j)(t_j-t_i)/product_i(t_i)",
                             "four_circle_criterion": "four distinct hyperbola parameters are concyclic iff product(t_i)=1",
                             "squared_product_checks": gp_rows,
                             "minimum_squared_product_separation": str(minimum_product_separation)},
        "radius_classes": [{"id": i, "radius_squared": radius.emit(), "triangles": [list(t) for t in tris]}
                           for i, (radius, tris) in enumerate(groups)],
        "equal_radius_pairs": equal_pairs,
        "fan_certificate": sorted(fans, key=lambda item: item["name"]),
        "all_five_set_witnesses": five_rows,
        "counts": {"points": 9, "triangles": 84, "four_sets": 126, "five_sets": 126,
                   "radius_classes": len(groups), "equal_radius_pairs": len(equal_pairs),
                   "pair_union_counts": dict(sorted(pair_union_counts.items())), "four_face_types": dict(sorted(four_types.items())),
                   "maximum_fan_size": max_fan, "target_apex_saturated_fans": 2,
                   "all_five_sets_bad": True, "x_d22": 6, "y_d4": 0},
        "no_concentric_incircle_argument": opposite_gap_argument,
        "all_checks_passed": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = certificate()
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = Path(__file__).with_name("GP9_TWO_SATURATED_FANS_CERTIFICATE.json")
    if args.emit:
        target.write_text(text)
    elif target.exists():
        assert target.read_text() == text
    print(json.dumps(result["counts"], sort_keys=True))
    print("PASS: exact biquadratic radii, rational GP intervals, two full8-edge fans, all126 bad five-sets")

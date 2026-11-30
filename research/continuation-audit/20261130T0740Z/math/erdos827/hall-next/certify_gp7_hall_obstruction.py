"""Exact interval existence and collision certificate for a GP7 Hall obstruction.

Only rational arithmetic is used. A six-variable polynomial system has a unique
real root in the recorded rational box, certified by a contraction map. This
script checks the numerical inequalities used in the accompanying ordinary
Banach fixed-point proof; it is not a Lean/kernel verification.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
from pathlib import Path


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        object.__setattr__(self, "lo", Q(self.lo))
        object.__setattr__(self, "hi", Q(self.hi))
        assert self.lo <= self.hi

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Interval) else Interval(Q(x), Q(x))

    def __add__(self, x):
        x = self.coerce(x)
        return Interval(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-self.coerce(x))

    def __rsub__(self, x):
        return self.coerce(x) - self

    def __mul__(self, x):
        x = self.coerce(x)
        endpoints = [a * b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return Interval(min(endpoints), max(endpoints))

    __rmul__ = __mul__

    def inverse(self):
        assert self.lo > 0 or self.hi < 0
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, x):
        return self * self.coerce(x).inverse()

    def square(self):
        if self.lo <= 0 <= self.hi:
            return Interval(0, max(self.lo * self.lo, self.hi * self.hi))
        return Interval(min(self.lo * self.lo, self.hi * self.hi),
                        max(self.lo * self.lo, self.hi * self.hi))

    def abs_upper(self):
        return max(abs(self.lo), abs(self.hi))

    def abs_lower(self):
        assert self.lo > 0 or self.hi < 0
        return min(abs(self.lo), abs(self.hi))

    def dump(self):
        return [str(self.lo), str(self.hi)]


CORE = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(-6, 5))]
CONSTRAINTS = [(0, 1, 4, 5), (2, 3, 4, 5), (0, 2, 4, 6),
               (1, 3, 4, 6), (0, 3, 5, 6), (1, 2, 5, 6)]
CENTER = list(map(Q, ["0.130252802497175", "0.633525215631169",
                     "0.166629215848263", "0.209171319077488",
                     "0.617102403464958", "-0.442745209185145"]))
RADIUS = Q(1, 10**9)


def points(z):
    return CORE + [(z[0], z[1]), (z[2], z[3]), (z[4], z[5])]


def chord_data(a, b, z):
    vx, vy = b[0] - a[0], b[1] - a[1]
    x, y = z[0] - a[0], z[1] - a[1]
    n = x * x + y * y - vx * x - vy * y
    d = vx * y - vy * x
    dn = (2 * x - vx, 2 * y - vy)
    dd = (-vy, vx)
    return n, d, dn, dd


def evaluate(z):
    p = points(z)
    result = []
    for a, b, c, d in CONSTRAINTS:
        nc, dc, _, _ = chord_data(p[a], p[b], p[c])
        nd, dd, _, _ = chord_data(p[a], p[b], p[d])
        result.append(nc * dd + nd * dc)
    return result


def jacobian(z):
    p = points(z)
    result = []
    for a, b, c, d in CONSTRAINTS:
        nc, dc, dnc, ddc = chord_data(p[a], p[b], p[c])
        nd, dd, dnd, ddd = chord_data(p[a], p[b], p[d])
        row = [Q(0)] * 6
        for k in range(2):
            row[2 * (c - 4) + k] = dnc[k] * dd + nd * ddc[k]
            row[2 * (d - 4) + k] = dnd[k] * dc + nc * ddd[k]
        result.append(row)
    return result


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col] != 0)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [x / scale for x in rows[col]]
        for i in range(n):
            if i != col:
                scale = rows[i][col]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[col])]
    assert all(rows[i][j] == Q(i == j) for i in range(n) for j in range(n))
    return [row[n:] for row in rows]


def multiply(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def determinant(matrix):
    n = len(matrix)
    total = Q(0)
    for permutation in permutations(range(n)):
        sign = (-1) ** sum(permutation[i] > permutation[j] for i in range(n) for j in range(i + 1, n))
        term = Q(sign)
        for i, j in enumerate(permutation):
            term *= matrix[i][j]
        total += term
    return total


def square(x):
    return x.square() if isinstance(x, Interval) else x * x


def squared_distance(a, b):
    return square(a[0] - b[0]) + square(a[1] - b[1])


def doubled_area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def main():
    box = [Interval(c - RADIUS, c + RADIUS) for c in CENTER]
    j0 = jacobian(CENTER)
    a = inverse(j0)
    identity = [[Q(i == j) for j in range(6)] for i in range(6)]
    assert multiply(a, j0) == multiply(j0, a) == identity
    f0 = evaluate(CENTER)
    shift = [sum(a[i][k] * f0[k] for k in range(6)) for i in range(6)]
    b = max(map(abs, shift))
    ji = [[Interval.coerce(x) for x in row] for row in jacobian(box)]
    aj = multiply(a, ji)
    error = [[Q(i == j) - aj[i][j] for j in range(6)] for i in range(6)]
    row_bounds = [sum(x.abs_upper() for x in row) for row in error]
    q = max(row_bounds)
    image_bound = b + q * RADIUS
    assert q < Q(1, 4)
    assert b < RADIUS / 4
    assert image_bound < RADIUS
    assert q < Q(1, 10**6)
    assert b < Q(1, 10**15)
    assert image_bound < Q(2, 10**15)

    # The fixed rational core has the seventh, prescribed equality exactly.
    n2, d2, _, _ = chord_data(CORE[0], CORE[1], CORE[2])
    n3, d3, _, _ = chord_data(CORE[0], CORE[1], CORE[3])
    assert n2 * d3 + n3 * d2 == 0
    prescribed = [(0, 1, 2, 3)] + CONSTRAINTS
    forced_pairs = {tuple(sorted((tuple(sorted((i, j, k))), tuple(sorted((i, j, l))))))
                    for i, j, k, l in prescribed}
    assert len(forced_pairs) == 7
    assert len({t for pair in forced_pairs for t in pair}) == 14

    p = [tuple(Interval.coerce(x) for x in point) for point in points(box)]
    triangles = list(combinations(range(7), 3))
    four_sets = list(combinations(range(7), 4))
    area = {t: doubled_area(*(p[i] for i in t)) for t in triangles}
    assert all(d.lo > 0 or d.hi < 0 for d in area.values())
    min_area = min(d.abs_lower() for d in area.values())
    circles = {s: determinant([[p[i][0], p[i][1], square(p[i][0]) + square(p[i][1]), Q(1)]
                               for i in s]) for s in four_sets}
    assert all(d.lo > 0 or d.hi < 0 for d in circles.values())
    min_circle = min(d.abs_lower() for d in circles.values())
    radii = {}
    for t in triangles:
        u, v, w = [p[i] for i in t]
        numerator = squared_distance(u, v) * squared_distance(u, w) * squared_distance(v, w)
        radii[t] = numerator / (4 * area[t].square())
        assert radii[t].lo > 0

    separations = []
    for t, u in combinations(triangles, 2):
        if (t, u) in forced_pairs:
            assert radii[t].lo <= radii[u].hi and radii[u].lo <= radii[t].hi
        else:
            gap = max(radii[t].lo - radii[u].hi, radii[u].lo - radii[t].hi)
            assert gap > 0, (t, u, radii[t], radii[u])
            separations.append(gap)
    assert len(separations) == 588
    assert min_area > Q(1, 100)
    assert min_circle > Q(1, 100)
    minimum_radius_gap = min(separations)
    assert minimum_radius_gap > Q(1, 1000)

    witnesses = []
    for y in combinations(range(7), 5):
        available = [(t, u) for t, u in sorted(forced_pairs) if set(t) | set(u) <= set(y)]
        assert len(available) == 1
        t, u = available[0]
        witnesses.append({"five_set": list(y), "triangles": [list(t), list(u)],
                          "common_apices": sorted(set(t) & set(u))})
    resources = sorted((t, u, apex) for t, u in forced_pairs for apex in set(t) & set(u))
    assert len(resources) == 14
    deficient_family = [record for record in witnesses if set((0, 1, 2, 3)) <= set(record["five_set"])]
    deficient_neighborhood = {(tuple(record["triangles"][0]), tuple(record["triangles"][1]), apex)
                              for record in deficient_family for apex in record["common_apices"]}
    assert len(deficient_family) == 3 and len(deficient_neighborhood) == 2
    # Complements of the seven bad four-sets form a Fano plane: each pair of
    # labels lies in exactly one complement triple.
    fano_lines = sorted(tuple(sorted(set(range(7)) - (set(t) | set(u)))) for t, u in forced_pairs)
    assert all(sum(set(pair) <= set(line) for line in fano_lines) == 1
               for pair in combinations(range(7), 2))

    result = {
        "scope": "Exact ordinary proof of a GP7 all-bad configuration refuting a size-independent geometric Hall selection lemma. No contradiction to n>=37, the registered H3, or Lean acceptance is claimed.",
        "point_definition": "Points0..3 are fixed rational core; points4..6 are the unique real root of the six recorded cubic equations in the closed rational box. Existence and uniqueness follow from the verified Banach inequalities.",
        "fixed_core": [[str(x) for x in point] for point in CORE],
        "variable_order": ["x4", "y4", "x5", "y5", "x6", "y6"],
        "center": list(map(str, CENTER)),
        "box_radius": str(RADIUS),
        "box": [x.dump() for x in box],
        "polynomial_definition": "For chord ab: v=b-a, N_ab(z)=|z-a|^2-v dot(z-a), D_ab(z)=det(v,z-a). F_abcd=N_ab(c)*D_ab(d)+N_ab(d)*D_ab(c).",
        "six_cubic_equations_by_indices": [list(x) for x in CONSTRAINTS],
        "core_equality_by_indices": [0, 1, 2, 3],
        "jacobian_at_center": [[str(x) for x in row] for row in j0],
        "exact_inverse_A": [[str(x) for x in row] for row in a],
        "F_at_center": list(map(str, f0)),
        "A_F_at_center": list(map(str, shift)),
        "jacobian_interval": [[x.dump() for x in row] for row in ji],
        "I_minus_A_J_interval": [[x.dump() for x in row] for row in error],
        "contraction_certificate": {"row_sum_bounds": list(map(str, row_bounds)), "q": str(q), "b": str(b), "image_bound_b_plus_qr": str(image_bound), "q_less_than": "1/1000000", "b_less_than": "1/1000000000000000", "image_bound_less_than": "1/500000000000000", "radius": str(RADIUS)},
        "general_position": {"noncollinear_triples": len(area), "nonconcyclic_four_sets": len(circles), "minimum_area_determinant_absolute_lower_bound": str(min_area), "minimum_cyclic_determinant_absolute_lower_bound": str(min_circle), "all_triple_area_intervals": [{"triple": list(t), "interval": d.dump()} for t, d in area.items()], "all_four_set_cyclic_intervals": [{"four_set": list(s), "interval": d.dump()} for s, d in circles.items()]},
        "squared_circumradius_intervals": [{"triangle": list(t), "interval": r.dump()} for t, r in radii.items()],
        "prescribed_equal_pairs": [[list(t), list(u)] for t, u in sorted(forced_pairs)],
        "strict_separation_of_every_other_pair": {"pairs_checked": len(separations), "minimum_gap": str(minimum_radius_gap), "minimum_gap_greater_than": "1/1000"},
        "counts": {"triangles": len(triangles), "distinct_radii": 28, "N4": 7, "N5": 0, "N6": 0, "five_sets": len(witnesses), "bad_five_sets": len(witnesses), "collision_count_in_every_five_set": 1, "apex_resources": len(resources), "fan_energy": 28},
        "witnesses_for_every_five_set": witnesses,
        "hall_deficiency": {"five_sets": [record["five_set"] for record in deficient_family], "resources": [{"triangles": [list(t), list(u)], "apex": a} for t, u, a in sorted(deficient_neighborhood)], "left_cardinality": 3, "neighborhood_cardinality": 2},
        "complement_fano_lines": [list(line) for line in fano_lines],
    }
    output = Path(__file__).with_name("GP7_HALL_OBSTRUCTION_CERTIFICATE.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "counts": result["counts"],
                      "rational_checks": {"q<1/4": q < Q(1, 4), "b<r/4": b < RADIUS / 4,
                                          "b+q*r<r": image_bound < RADIUS,
                                          "minimum_GP_area>1/100": min_area > Q(1, 100),
                                          "minimum_GP_circle>1/100": min_circle > Q(1, 100),
                                          "588_nonprescribed_radius_pairs_separated": minimum_radius_gap > 0}}, indent=2))


if __name__ == "__main__":
    main()

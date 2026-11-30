"""Exact univariate GP6/C5 obstruction; standard library only, no floats."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json


def poly(values):
    values = list(map(Q, values))
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return tuple(values)


ZERO, ONE = poly([0]), poly([1])


def add(a, b):
    return poly([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def scale(a, c):
    return poly(c * x for x in a)


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    result = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return poly(result)


def power(a, n):
    out = ONE
    for _ in range(n):
        out = mul(out, a)
    return out


def value(a, x):
    result = Q(0)
    for c in reversed(a):
        result = result * x + c
    return result


LO = Q("0.528588213195958")
HI = Q("0.528588213195959")


def enclosure(a):
    center, radius = (LO + HI) / 2, (HI - LO) / 2
    constant = value(a, center)
    error = Q(0)
    for k in range(1, len(a)):
        coefficient = sum(a[j] * comb(j, k) * center ** (j - k) for j in range(k, len(a)))
        error += abs(coefficient) * radius ** k
    return constant - error, constant + error


def abs_lower(interval):
    lo, hi = interval
    assert lo > 0 or hi < 0
    return min(abs(lo), abs(hi))


def divide_positive(numerator, denominator):
    nl, nh = enclosure(numerator)
    dl, dh = enclosure(denominator)
    assert nl > 0 and dl > 0
    return nl / dh, nh / dl


def vadd(a, b):
    return tuple(add(x, y) for x, y in zip(a, b))


def vsub(a, b):
    return tuple(sub(x, y) for x, y in zip(a, b))


def dot(a, b):
    return add(mul(a[0], b[0]), mul(a[1], b[1]))


def cross(a, b):
    return sub(mul(a[0], b[1]), mul(a[1], b[0]))


def determinant(matrix):
    out = ZERO
    n = len(matrix)
    for perm in permutations(range(n)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = poly([sign])
        for i, j in enumerate(perm):
            term = mul(term, matrix[i][j])
        out = add(out, term)
    return out


def dump_poly(p):
    return list(map(str, p))


def main():
    f = poly([-78127, 193364, -112135, 49077])
    derivative = poly([193364, -224270, 147231])
    discriminant = derivative[1] ** 2 - 4 * derivative[0] * derivative[2]
    assert discriminant < 0 and derivative[2] > 0
    assert value(f, LO) < 0 < value(f, HI)
    denominator = poly([1, 0, 1])
    d2 = power(denominator, 2)
    centers = []
    for t in [Q(0), Q(1, 5), Q(7, 10), Q(3, 2)]:
        centers.append((scale(denominator, (1 - t * t) / (1 + t * t)),
                        scale(denominator, 2 * t / (1 + t * t))))
    centers.append((poly([1, 0, -1]), poly([0, 2])))
    assert all(dot(c, c) == d2 for c in centers)
    ring = [vadd(centers[i - 1], centers[i]) for i in range(5)]
    points = [(ZERO, ZERO), *ring]
    fan_triangles = []
    for i in range(5):
        assert dot(vsub(ring[i], centers[i]), vsub(ring[i], centers[i])) == d2
        assert dot(vsub(ring[(i + 1) % 5], centers[i]), vsub(ring[(i + 1) % 5], centers[i])) == d2
        fan_triangles.append(tuple(sorted((0, i + 1, (i + 1) % 5 + 1))))

    # The additional collision between123 and124: signed-center equation.
    a, b, c, d = [points[i] for i in (1, 2, 3, 4)]
    chord, wc, wd = vsub(b, a), vsub(c, a), vsub(d, a)
    nc, nd = sub(dot(wc, wc), dot(chord, wc)), sub(dot(wd, wd), dot(chord, wd))
    dc, dd = cross(chord, wc), cross(chord, wd)
    signed_center = add(mul(nc, dd), mul(nd, dc))
    factorization = scale(mul(mul(poly([-1, 5]), f), d2), Q(112, 3751969))
    assert signed_center == factorization

    triples = list(combinations(range(6), 3))
    four_sets = list(combinations(range(6), 4))
    area_numerators = {t: cross(vsub(points[t[1]], points[t[0]]),
                                vsub(points[t[2]], points[t[0]])) for t in triples}
    _, d2_upper = enclosure(d2)
    areas = {t: enclosure(p) for t, p in area_numerators.items()}
    min_area = min(abs_lower(i) / d2_upper for i in areas.values())
    circle_numerators = {}
    for s in four_sets:
        rows = [[mul(points[i][0], denominator), mul(points[i][1], denominator),
                 dot(points[i], points[i]), d2] for i in s]
        circle_numerators[s] = determinant(rows)
    _, d8_upper = enclosure(power(denominator, 8))
    circles = {s: enclosure(p) for s, p in circle_numerators.items()}
    min_circle = min(abs_lower(i) / d8_upper for i in circles.values())
    assert min_area > Q(1, 100) and min_circle > Q(1, 100)

    radii = {}
    for t in triples:
        i, j, k = t
        sides = [vsub(points[x], points[y]) for x, y in [(i, j), (i, k), (j, k)]]
        numerator = mul(mul(dot(sides[0], sides[0]), dot(sides[1], sides[1])), dot(sides[2], sides[2]))
        den = scale(mul(power(area_numerators[t], 2), d2), 4)
        radii[t] = divide_positive(numerator, den)
    prescribed = {tuple(sorted(pair)) for pair in combinations(sorted(fan_triangles), 2)}
    prescribed.add(((1, 2, 3), (1, 2, 4)))
    assert len(prescribed) == 11
    gaps = []
    for t, u in combinations(triples, 2):
        if (t, u) in prescribed:
            assert radii[t][0] <= radii[u][1] and radii[u][0] <= radii[t][1]
        else:
            gap = max(radii[t][0] - radii[u][1], radii[u][0] - radii[t][1])
            assert gap > 0
            gaps.append(gap)
    assert len(gaps) == 179
    counts = Counter(len(set(t) | set(u)) for t, u in prescribed)
    assert counts == {4: 6, 5: 5}
    witnesses = []
    distribution = Counter()
    for y in combinations(range(6), 5):
        pairs = [(t, u) for t, u in sorted(prescribed) if set(t) | set(u) <= set(y)]
        assert pairs
        distribution[len(pairs)] += 1
        witnesses.append({"five_set": list(y), "equal_pairs": [[list(t), list(u)] for t, u in pairs]})
    assert distribution == {1: 1, 3: 4, 4: 1}
    for s in four_sets:
        faces = list(combinations(s, 3))
        assert any(tuple(sorted((t, u))) not in prescribed for t, u in combinations(faces, 2))
    result = {"scope": "GP6 with every five-set bad, a full C5 fan, and no monochromatic four-set. Refutes only the size-independent C5-completion-rainbow shortcut; no claim concerning13-edge or37-point hypotheses.",
              "root_polynomial_low_to_high": dump_poly(f), "root_interval": [str(LO), str(HI)],
              "polynomial_at_interval_endpoints": [str(value(f, LO)), str(value(f, HI))],
              "derivative_quadratic_discriminant": str(discriminant),
              "coordinate_definition": "u(q)=((1-q^2)/(1+q^2),2q/(1+q^2)); q=(0,1/5,7/10,3/2,alpha); point0=(0,0); point i+1=u(q_(i-1))+u(q_i), modulo5.",
              "common_coordinate_denominator": dump_poly(denominator),
              "coordinate_numerators": [[dump_poly(x), dump_poly(y)] for x, y in points],
              "fan_triangles_radius_one": [list(t) for t in sorted(fan_triangles)],
              "signed_center_factorization": "F_1234=112*(5*alpha-1)*f(alpha)/(3751969*(1+alpha^2)^2)=0",
              "signed_center_numerator_over_D4": dump_poly(signed_center),
              "general_position": {"noncollinear_triples": 20, "nonconcyclic_four_sets": 15,
                                   "minimum_area_absolute_lower_bound": str(min_area),
                                   "minimum_cyclic_absolute_lower_bound": str(min_circle),
                                   "area_numerators_over_D2": [{"triple": list(t), "polynomial": dump_poly(p), "interval": list(map(str, areas[t]))} for t, p in area_numerators.items()],
                                   "cyclic_numerators_over_D8": [{"four_set": list(s), "polynomial": dump_poly(p), "interval": list(map(str, circles[s]))} for s, p in circle_numerators.items()]},
              "squared_radius_intervals": [{"triangle": list(t), "interval": list(map(str, i))} for t, i in radii.items()],
              "all_equal_pairs": [[list(t), list(u)] for t, u in sorted(prescribed)],
              "nonprescribed_pairs_separated": len(gaps), "minimum_separation_gap": str(min(gaps)),
              "counts": {"N4": 6, "N5": 5, "N6": 0, "fan_energy": 34, "monochromatic_four_sets": 0,
                         "five_sets": 6, "bad_five_sets": 6, "five_set_collision_distribution": dict(sorted(distribution.items()))},
              "all_five_set_witnesses": witnesses}
    out = Path(__file__).with_name("GP6_C5_CERTIFICATE.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(out), "counts": result["counts"],
                      "minimum_area_gt_1_over_100": min_area > Q(1, 100),
                      "minimum_cyclic_gt_1_over_100": min_circle > Q(1, 100)}, indent=2))


if __name__ == "__main__":
    main()

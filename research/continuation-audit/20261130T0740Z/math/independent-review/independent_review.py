"""Independent finite audit of two ordinary mathematical research packets.

No author module is imported and no source packet is modified. This script is
an arithmetic/reproducibility review, not a Lean/kernel certificate.
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations
from math import comb, isqrt, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent


def digest(path):
    b = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(b),
            "sha256": sha256(b).hexdigest()}


def factorize(n):
    factors = []
    p = 2
    while p * p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            factors.append((p, a))
        p += 1
    if n > 1:
        factors.append((n, 1))
    return factors


def divisors_from_factors(factors):
    ds = [1]
    for p, a in factors:
        ds = [d * p ** b for d in ds for b in range(a + 1)]
    return sorted(ds)


def mobius(n):
    factors = factorize(n)
    return 0 if any(a > 1 for _, a in factors) else (-1) ** len(factors)


def convolve(a, b, degree):
    out = [0] * (degree + 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b[:degree + 1 - i]):
            out[i + j] += av * bv
    return out


def divide_series(numerator, denominator, degree):
    assert denominator[0] == 1
    quotient = [0] * (degree + 1)
    for k in range(degree + 1):
        quotient[k] = numerator[k] - sum(
            denominator[j] * quotient[k - j] for j in range(1, k + 1))
    assert convolve(quotient, denominator, degree) == numerator
    return quotient


def cyclotomic_pair_by_rational_division(d, degree):
    # Form two finite integer polynomials, then use ordinary series division.
    # This avoids both the author's prime-power Ramanujan formula and its
    # in-place ascending/descending Euler-factor update implementation.
    numerator = [1] + [0] * degree
    denominator = numerator.copy()
    for j in range(1, degree + 1):
        if d % j:
            continue
        mu = mobius(d // j)
        factor = [1] + [0] * degree
        factor[j] = -1
        if mu == 1:
            numerator = convolve(numerator, factor, degree)
        elif mu == -1:
            denominator = convolve(denominator, factor, degree)
    a = divide_series(numerator, denominator, degree)
    b = divide_series(denominator, numerator, degree)
    assert convolve(a, b, degree) == [1] + [0] * degree
    return a[degree], b[degree]


def integer_root(g, order):
    h = [F(1)] + [F(0)] * (len(g) - 1)
    for n in range(1, len(g)):
        lower = [F(1)] + [F(0)] * n
        for _ in range(order):
            lower = convolve(lower, h[:n + 1], n)
        h[n] = (g[n] - lower[n]) / order
    powered = [F(1)] + [F(0)] * (len(g) - 1)
    for _ in range(order):
        powered = convolve(powered, h, len(g) - 1)
    assert powered == g
    return h


def review_a086811():
    source = ROOT / "green-work/a086811-total"
    certificate = json.loads((source / "EXACT_CERTIFICATE.json").read_text())
    computed = [F(1), F(0)]
    matched_divisors = 0
    for n in range(2, 23):
        primes = [p for p in range(2, n + 1)
                  if all(p % q for q in range(2, isqrt(p) + 1))]
        factors = dict(factorize(n))
        for p in primes:
            factors[p] = factors.get(p, 0) + 1
        ds = divisors_from_factors(sorted(factors.items()))
        assert prod(p ** a for p, a in factors.items()) == n * prod(primes)
        summand = sum((F(sum(cyclotomic_pair_by_rational_division(d, n)), d)
                       for d in ds), F(0))
        computed.append(summand / (2 * prod(F(p + 1, p) for p in primes)))
        matched_divisors += len(ds)
        assert len(ds) == certificate["divisor_counts"][n]
    assert computed == list(map(F, certificate["e"]))
    assert matched_divisors == 3779
    square = integer_root(computed, 2)
    cube = integer_root(computed, 3)
    assert square == list(map(F, certificate["fractional_powers"]["1/2"]["coefficients"]))
    assert cube == list(map(F, certificate["fractional_powers"]["1/3"]["coefficients"]))
    assert square[22] == F(-213925486319, 215258392166400)
    assert cube[11] == F(-181, 104976)
    assert all(v >= 0 for v in square[:22])
    assert all(v >= 0 for v in cube[:11])
    tail = [F(0)] + computed[1:]
    tail2 = convolve(tail, tail, 22)
    tail3 = convolve(tail2, tail, 22)
    assert (tail[7], tail2[7], tail3[7]) == (F(1, 18), F(17, 72), F(1, 8))
    assert tail[7] - tail2[7] / 2 + tail3[7] / 3 == F(-1, 48)
    degree11 = []
    power = [F(1)] + [F(0)] * 22
    for _ in range(5):
        power = convolve(power, tail, 22)
        degree11.append(power[11])
    assert degree11 == list(map(F, ["1/16", "293/864", "109/288", "103/432", "5/96"]))
    c0, c1, alpha = F(147, 242), F(2, 3), F(1, 100)
    bracket = lambda c: 8 + 17 * c * (alpha - 1) + 3 * c*c * (alpha - 1) * (alpha - 2)
    derivative = lambda c: 17 * (alpha - 1) + 6 * c * (alpha - 1) * (alpha - 2)
    assert derivative(c0) < derivative(c1) < 0
    assert bracket(c0) == F(-2257043, 53240000)
    assert alpha * c0 * bracket(c0) / 144 == F(-110595107, 61843584000000)
    assert 6 * F(3, 5)**2 - 17 * F(3, 5) + 8 == -F(1, 25)
    assert 12 * c1 - 17 < 0
    return {
        "verdict": "PASS for the stated formal-power obstruction; original sign conjecture remains open",
        "inputs": [digest(source / name) for name in [
            "TOTAL_SERIES_CONVOLUTION_OBSTRUCTION.md", "total_obstruction.py", "EXACT_CERTIFICATE.json"]],
        "independent_method": "Explicit integer numerator/denominator polynomial products and series division, plus direct coefficient comparison in H^2=G and H^3=G",
        "divisor_cases": matched_divisors,
        "coefficients_through_degree_22": list(map(str, computed)),
        "square_root_first_negative": {"degree": 22, "coefficient": str(square[22])},
        "cube_root_first_negative": {"degree": 11, "coefficient": str(cube[11])},
        "degree_7_tail_powers": list(map(str, [tail[7], tail2[7], tail3[7]])),
        "degree_11_tail_powers": list(map(str, degree11)),
        "mean_normalization_100th_root_upper_bound": str(alpha * c0 * bracket(c0) / 144),
        "primary_source_checked": "https://arxiv.org/pdf/0803.2483v1: Definition 1, Theorem 4, Table 2",
        "scope_checks": [
            "G has explicitly chosen constant 1 and scaled coefficients e_n",
            "Modified cyclotomic convention at d=1 agrees with the primary definition",
            "Every integer root obstruction is claimed for G, not for G_mean",
            "For G_mean only the stated logarithmic and 100th-root obstructions are established",
            "Neither obstruction refutes coefficient nonnegativity or asserts Lean acceptance"],
    }


def circle_integer_data(a, b, c):
    # The circle center is (u/den, v/den). Compute it by two linear equations.
    bx, by = b[0] - a[0], b[1] - a[1]
    cx, cy = c[0] - a[0], c[1] - a[1]
    den = 2 * (bx * cy - by * cx)
    assert den != 0
    norm = lambda p: p[0] * p[0] + p[1] * p[1]
    nb, nc = norm(b) - norm(a), norm(c) - norm(a)
    u, v = nb * cy - nc * by, bx * nc - cx * nb
    r2 = F((u - den * a[0])**2 + (v - den * a[1])**2, den**2)
    return den, u, v, r2


def circle_power_numerator(a, d, data):
    den, u, v, _ = data
    return den * (d[0]**2 + d[1]**2 - a[0]**2 - a[1]**2) - 2 * u * (d[0] - a[0]) - 2 * v * (d[1] - a[1])


def review_gp37():
    source = ROOT / "erdos-work"
    certificate = json.loads((source / "SHARED_EDGE_MULTIPLICITY_AUDIT.json").read_text())
    points = [(0, 0), (10, 0), (0, 10), (6, -12), (2, 4)] + [(t, t*t) for t in range(100, 132)]
    assert points == [tuple(p) for p in certificate["points"]]
    circles, groups = {}, defaultdict(list)
    for ids in combinations(range(37), 3):
        data = circle_integer_data(*(points[i] for i in ids))
        circles[ids] = data
        groups[data[3]].append(ids)
    four_sets = 0
    for a, b, c, d in combinations(range(37), 4):
        assert circle_power_numerator(points[a], points[d], circles[(a, b, c)]) != 0
        four_sets += 1
    collisions, covered_fives = [], defaultdict(int)
    n4 = n5 = n6 = 0
    for radius, triples in groups.items():
        for t, u in combinations(triples, 2):
            union = set(t) | set(u)
            collisions.append({"triangles": [list(t), list(u)], "radius_squared": str(radius), "union_size": len(union)})
            if len(union) == 4:
                n4 += 1
                for spare in set(range(37)) - union:
                    covered_fives[tuple(sorted(union | {spare}))] += 1
            elif len(union) == 5:
                n5 += 1
                covered_fives[tuple(sorted(union))] += 1
            else:
                n6 += 1
    assert (n4, n5, n6) == (2, 1, 0)
    assert len(covered_fives) == 65 and sum(covered_fives.values()) == 67
    assert covered_fives[(0, 1, 2, 3, 4)] == 3
    assert sorted(covered_fives.values()) == [1] * 64 + [3]
    assert set(covered_fives) == {
        tuple(sorted({0, 1, 2, 3, q})) for q in range(4, 37)
    } | {
        tuple(sorted({0, 1, 2, 4, q})) for q in range(3, 37) if q != 4
    }
    fan = [t for t, data in circles.items() if 0 in t and data[3] == 50]
    assert fan == [(0, 1, 2), (0, 1, 3), (0, 2, 4)]
    witness = (0, 1, 2, 5, 6)
    assert len({circles[t][3] for t in combinations(witness, 3)}) == 10
    assert list(witness) == certificate["rainbow_witness_indices"]
    for t in combinations(witness, 3):
        assert circles[t][3] == F(certificate["rainbow_witness_radius_squared"][str(t)])
    arithmetic = {}
    for n in (37, 63):
        n4cap = comb(n, 2) * ((n - 2) // 2)
        ecap = (n - 2) * 3 * comb(n, 3)
        upper = ecap + 2 * (n - 6) * n4cap
        lower = 2 * comb(n, 5)
        arithmetic[str(n)] = {"N4_upper": n4cap, "E1_upper": ecap,
                              "upper": upper, "lower": lower, "lower_minus_upper": lower - upper}
    assert arithmetic["63"]["lower_minus_upper"] == 111321
    assert arithmetic["37"]["upper"] == 1517814
    assert F(2 * comb(37, 5), 37 * comb(36, 2)) == F(187, 5)
    return {
        "verdict": "PASS for multiplicity audit and GP63 consequence; GP37 theorem is not refuted or proved",
        "inputs": [digest(source / name) for name in [
            "SHARED_EDGE_COUNTING_GAP.md", "check_shared_edge_multiplicity.py",
            "SHARED_EDGE_MULTIPLICITY_AUDIT.json", "certify_gp_extension.py", "GP_EXTENSION_POLYNOMIALS.json"]],
        "independent_method": "Circumcenters from linear equations, circle-power tests of fourth points, complete radius grouping, and reconstruction of all bad five-sets from triangle-pair unions",
        "noncollinear_triples": len(circles), "nonconcyclic_four_sets": four_sets,
        "all_equal_radius_pairs": collisions,
        "N4": n4, "N5": n5, "N6": n6,
        "bad_five_sets": len(covered_fives), "five_set_collision_sum": sum(covered_fives.values()),
        "rainbow_witness": list(witness), "global_bound_arithmetic": arithmetic,
        "primary_source_checked": "https://arxiv.org/pdf/1402.6276v1: Section 3, proof of second part of Theorem 1.2, PDF page 3",
        "scope_checks": [
            "37-point example refutes generic injectivity of a selected-bad-five-set map",
            "Example contains rainbow five-sets and does not satisfy the paper's contradiction hypothesis",
            "An additional structural argument using that stronger hypothesis is not excluded",
            "No claimed closure of the registered H3 core or Lean acceptance"],
    }


def review_symbolic_gp():
    import sympy as s
    source = ROOT / "erdos-work/GP_EXTENSION_POLYNOMIALS.json"
    certificate = json.loads(source.read_text())
    seed = [(0, 0), (10, 0), (0, 10), (6, -12), (2, 4)]
    t, u, x, y = s.symbols("t u x y")
    for record in certificate["two_parabola_two_seed_determinants"]:
        i, j = record["seed_indices"]
        rows = [[a, b, a*a + b*b, 1] for a, b in [seed[i], seed[j], (t, t*t), (u, u*u)]]
        det = 0
        for permutation in permutations(range(4)):
            inversions = sum(permutation[a] > permutation[b] for a in range(4) for b in range(a + 1, 4))
            det += (-1)**inversions * prod(rows[k][permutation[k]] for k in range(4))
        q_shift = sum(v["coefficient"] * x**v["x_power"] * y**v["y_power"] for v in record["shifted_coefficients"])
        assert s.expand(det - (u - t) * q_shift.subs({x: t - 100, y: u - 100})) == 0
        sign = record["strict_sign_for_x_y_nonnegative"]
        assert all(sign * v["coefficient"] > 0 for v in record["shifted_coefficients"])
        assert sign * q_shift.subs({x: 0, y: 0}) > 0
    centers = []
    for ids in combinations(range(5), 3):
        den, a, b, r2 = circle_integer_data(*(seed[i] for i in ids))
        centers.append((F(a, den), F(b, den)))
        assert abs(F(b, den)) <= 40 and r2 <= 22100
    assert len(set(centers)) == 10
    power_upper = 180 + 10 * 8 * 131**3 + 12 * (6 * 131**2 + 1) - 3 * 100**4
    assert power_upper == -118916936
    assert (10000 - 40)**2 == 99201600 > 22100
    v, z = s.symbols("v z")
    S = t + u + v
    alpha = (t + u) * (t + v) * (u + v)
    beta = -1 - (t*t + u*u + v*v + t*u + t*v + u*v)
    gamma = -t*u*v*S
    assert s.expand((z - t)*(z - u)*(z - v)*(z + S) - (z**4 + (1 + beta)*z*z + alpha*z + gamma)) == 0
    return {"verdict": "PASS", "polynomial_identities": 10,
            "method": "Independent permutation determinant expansion against certificate coefficient arrays",
            "seed_centers_distinct": 10, "one_seed_three_parabola_power_upper": power_upper,
            "three_seed_one_parabola_distance_lower": 99201600,
            "quartic_factorization_verified": True}


def main():
    result = {"reviewer": "workspace_audit", "lean_checked": False,
              "A086811": review_a086811(), "Erdos827": review_gp37(),
              "GP_symbolic_certificate": review_symbolic_gp()}
    output = Path(__file__).with_name("INDEPENDENT_REVIEW.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "sha256": digest(output)["sha256"],
                      "A086811": result["A086811"]["verdict"],
                      "Erdos827": result["Erdos827"]["verdict"],
                      "GP_symbolic_certificate": result["GP_symbolic_certificate"]["verdict"]}, indent=2))


if __name__ == "__main__":
    main()

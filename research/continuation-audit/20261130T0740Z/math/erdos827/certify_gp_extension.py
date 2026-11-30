"""Symbolic certificate for the 37-point example's general position.

Uses exact integer/rational algebra. This is not a Lean certificate.
"""

from itertools import combinations
import json
from pathlib import Path
import sympy as sp


def main():
    t, u, x, y = sp.symbols("t u x y")
    seed = [(0, 0), (10, 0), (0, 10), (6, -12), (2, 4)]
    pair_records = []
    seed_lines = []
    for i, j in combinations(range(5), 2):
        a, b = seed[i], seed[j]
        matrix = sp.Matrix([[p[0], p[1], p[0] ** 2 + p[1] ** 2, 1]
                            for p in (a, b, (t, t * t), (u, u * u))])
        determinant = sp.expand(matrix.det())
        quotient, remainder = sp.div(determinant, u - t, t, u)
        assert remainder == 0
        shifted = sp.Poly(sp.expand(quotient.subs({t: x + 100, u: y + 100})), x, y)
        coefficients = shifted.coeffs()
        sign = 1 if all(c > 0 for c in coefficients) else -1
        assert all(sign * c > 0 for c in coefficients)
        assert sign * shifted.coeff_monomial(1) > 0
        pair_records.append({
            "seed_indices": [i, j],
            "identity": "det([X,Y,X^2+Y^2,1] at seed_i,seed_j,(t,t^2),(u,u^2)) = (u-t) Q(t,u)",
            "Q": str(sp.factor(quotient)),
            "shift": "t=x+100, u=y+100",
            "strict_sign_for_x_y_nonnegative": sign,
            "shifted_coefficients": [{"x_power": int(mon[0]), "y_power": int(mon[1]), "coefficient": int(coef)} for mon, coef in shifted.terms()],
        })
        if a[0] == b[0]:
            seed_lines.append({"indices": [i, j], "vertical_x": a[0]})
            assert a[0] < 100
        else:
            slope = sp.Rational(b[1] - a[1], b[0] - a[0])
            intercept = a[1] - slope * a[0]
            assert abs(slope) <= 4 and abs(intercept) <= 30
            seed_lines.append({"indices": [i, j], "slope": str(slope), "intercept": str(intercept)})

    seed_circles = []
    cx, cy = sp.symbols("cx cy")
    for ids in combinations(range(5), 3):
        a, b, c = [seed[i] for i in ids]
        det = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        assert det != 0
        equations = [2 * cx * (p[0] - a[0]) + 2 * cy * (p[1] - a[1])
                     - (p[0] ** 2 + p[1] ** 2 - a[0] ** 2 - a[1] ** 2)
                     for p in (b, c)]
        center = sp.solve(equations, (cx, cy))
        radius2 = (center[cx] - a[0]) ** 2 + (center[cy] - a[1]) ** 2
        assert abs(center[cy]) <= 40 and radius2 <= 22100
        seed_circles.append({"indices": list(ids), "orientation": det, "center": [str(center[cx]), str(center[cy])], "radius_squared": str(radius2)})

    assert len({tuple(record["center"]) for record in seed_circles}) == 10
    three_parabola_bound = 180 + 10 * 8 * 131 ** 3 + 12 * (6 * 131 ** 2 + 1) - 3 * 100 ** 4
    assert three_parabola_bound < 0
    one_parabola_distance2_lower_bound = (100 ** 2 - 40) ** 2
    assert one_parabola_distance2_lower_bound > 22100
    result = {
        "scope": "Exact algebraic certificates used by SHARED_EDGE_COUNTING_GAP.md; not a Lean/kernel result.",
        "seed_lines": seed_lines,
        "seed_circles": seed_circles,
        "two_parabola_two_seed_determinants": pair_records,
        "three_parabola_one_seed_circle_power_upper_bound": three_parabola_bound,
        "one_parabola_three_seed_distance2_lower_bound": one_parabola_distance2_lower_bound,
    }
    output = Path(__file__).with_name("GP_EXTENSION_POLYNOMIALS.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "determinant_identities": len(pair_records), "three_parabola_bound": three_parabola_bound, "one_parabola_distance2_bound": one_parabola_distance2_lower_bound}, indent=2))


if __name__ == "__main__":
    main()

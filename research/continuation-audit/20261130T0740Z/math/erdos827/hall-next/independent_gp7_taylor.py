"""Independent exact Taylor/Banach and geometric audit of the GP7 packet.

No author code or interval implementation is imported. Requires SymPy.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
FROZEN = {
    "GP7_GEOMETRIC_HALL_OBSTRUCTION.md": "87e7b62841c8d6838bdcb79e7c7ecf8ab5b5cffa74a310faa6f17d3cafbb3423",
    "GP7_HALL_OBSTRUCTION_CERTIFICATE.json": "3a290e76ef94375775586e9ffbf61622635434599bfbdb0acc110023797ca92a",
    "certify_gp7_hall_obstruction.py": "dc73ec767b401516480ffcb57890f09287ca1bd2f470758a538b3d369ed20376",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def rational(value):
    return sp.Rational(str(value))


def main():
    inputs = []
    for name, expected in FROZEN.items():
        data = (HERE / name).read_bytes()
        require(sha256(data).hexdigest() == expected, "Changed frozen input: " + name)
        inputs.append({"path": name, "bytes": len(data), "sha256": expected})
    data = json.loads((HERE / "GP7_HALL_OBSTRUCTION_CERTIFICATE.json").read_text())
    x = sp.symbols("x4 y4 x5 y5 x6 y6")
    h = sp.symbols("h0:6")
    center = [rational(c) for c in data["center"]]
    radius = rational(data["box_radius"])
    require(radius == sp.Rational(1, 10**9), "Unexpected box radius")
    core = [tuple(map(rational, p)) for p in data["fixed_core"]]
    require(core == [(0,0), (1,0), (0,1), (sp.Rational(3,5),sp.Rational(-6,5))],
            "Unexpected rational core")
    points = core + [(x[0],x[1]), (x[2],x[3]), (x[4],x[5])]
    equations = [(0,1,4,5),(2,3,4,5),(0,2,4,6),(1,3,4,6),(0,3,5,6),(1,2,5,6)]
    require([list(q) for q in equations] == data["six_cubic_equations_by_indices"],
            "Unexpected constraints")
    shift = dict(zip(x, [c+v for c,v in zip(center,h)]))

    def chord(a,b,z):
        v = [b[i]-a[i] for i in range(2)]
        w = [z[i]-a[i] for i in range(2)]
        return sum(wi**2 for wi in w)-sum(vi*wi for vi,wi in zip(v,w)), v[0]*w[1]-v[1]*w[0]

    system = []
    for a,b,c,d in equations:
        nc,dc = chord(points[a],points[b],points[c])
        nd,dd = chord(points[a],points[b],points[d])
        system.append(sp.expand(nc*dd+nd*dc))
    F = sp.Matrix(system)
    J = F.jacobian(x)
    at_center = dict(zip(x,center))
    J0 = J.subs(at_center)
    A = sp.Matrix([[rational(v) for v in row] for row in data["exact_inverse_A"]])
    require(A*J0 == sp.eye(6) and J0*A == sp.eye(6), "Recorded inverse is not exact")
    require(J0 == sp.Matrix([[rational(v) for v in row] for row in data["jacobian_at_center"]]),
            "Symbolically differentiated Jacobian disagrees")
    F0 = F.subs(at_center)
    require(F0 == sp.Matrix(list(map(rational,data["F_at_center"]))), "Center residual differs")

    # Directly expand the centered fixed-point map. The author's method instead
    # encloses the full Jacobian by interval arithmetic and uses a mean-value bound.
    translated_F = F.subs(shift, simultaneous=True)
    centered_map = sp.Matrix(h) - A*translated_F
    map_bounds, derivative_bounds, constant_bounds, monomial_counts = [], [], [], []
    for expression in centered_map:
        polynomial = sp.Poly(sp.expand(expression), *h, domain=sp.QQ)
        image = sp.Rational(0)
        derivative = sp.Rational(0)
        constant = sp.Rational(0)
        for powers, coefficient in polynomial.terms():
            degree = sum(powers)
            require(degree != 1 or coefficient == 0, "Linear Taylor term did not cancel")
            image += abs(coefficient)*radius**degree
            if degree:
                derivative += degree*abs(coefficient)*radius**(degree-1)
            else:
                constant = abs(coefficient)
        map_bounds.append(image)
        derivative_bounds.append(derivative)
        constant_bounds.append(constant)
        monomial_counts.append(len(polynomial.terms()))
    image_bound, lipschitz = max(map_bounds), max(derivative_bounds)
    require(image_bound < radius and lipschitz < 1, "Banach inequalities failed")
    require(lipschitz < sp.Rational(1,10**6), "Advertised coarse contraction bound failed")
    require(max(constant_bounds) < sp.Rational(1,10**15), "Center shift too large")

    def polynomial_interval(expression):
        polynomial = sp.Poly(sp.expand(expression.subs(shift,simultaneous=True)), *h, domain=sp.QQ)
        value, error = sp.Rational(0), sp.Rational(0)
        for powers, coefficient in polynomial.terms():
            degree = sum(powers)
            if degree:
                error += abs(coefficient)*radius**degree
            else:
                value = coefficient
        return value-error, value+error

    def abs_lower(interval):
        lo,hi = interval
        require(lo > 0 or hi < 0, "A determinant enclosure includes zero")
        return min(abs(lo),abs(hi))

    def distance2(a,b):
        return sum((a[i]-b[i])**2 for i in range(2))

    def area2(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

    triangles = list(combinations(range(7),3))
    area_intervals, circle_intervals, radii = {}, {}, {}
    for triple in triangles:
        p,q,r = [points[i] for i in triple]
        determinant = area2(p,q,r)
        area_intervals[triple] = polynomial_interval(determinant)
        abs_lower(area_intervals[triple])
        numerator = distance2(p,q)*distance2(p,r)*distance2(q,r)
        nlo,nhi = polynomial_interval(numerator)
        dlo,dhi = polynomial_interval(4*determinant**2)
        require(nlo > 0 and dlo > 0, "Squared-radius quotient is not strictly positive")
        radii[triple] = (nlo/dhi,nhi/dlo)
    for four in combinations(range(7),4):
        matrix = sp.Matrix([[points[i][0],points[i][1],sum(v**2 for v in points[i]),1] for i in four])
        circle_intervals[four] = polynomial_interval(matrix.det(method="domain-ge"))
        abs_lower(circle_intervals[four])
    min_area = min(map(abs_lower,area_intervals.values()))
    min_circle = min(map(abs_lower,circle_intervals.values()))
    require(min_area > sp.Rational(1,100) and min_circle > sp.Rational(1,100),
            "Advertised GP determinant margins failed")

    # Check the geometric identity establishing each prescribed equality.
    vx,vy,wx,wy = sp.symbols("vx vy wx wy")
    N = wx**2+wy**2-vx*wx-vy*wy
    D = vx*wy-vy*wx
    require(sp.expand((wx**2+wy**2)*((wx-vx)**2+(wy-vy)**2)-N**2-D**2) == 0,
            "Signed-center circumradius identity failed")
    nc,dc = chord(core[0],core[1],core[2])
    nd,dd = chord(core[0],core[1],core[3])
    require(nc*dd+nd*dc == 0, "Fixed seventh equality failed")
    forced = {tuple(sorted((tuple(sorted((a,b,c))),tuple(sorted((a,b,d))))))
              for a,b,c,d in [(0,1,2,3)]+equations}
    require(len(forced) == 7, "Wrong number of prescribed pairs")
    separations = []
    for left,right in combinations(triangles,2):
        llo,lhi = radii[left]
        rlo,rhi = radii[right]
        if (left,right) in forced:
            require(llo <= rhi and rlo <= lhi, "A forced equality has disjoint enclosures")
        else:
            gap = max(llo-rhi,rlo-lhi)
            require(gap > sp.Rational(1,1000), "Unwanted squared-radius coincidence not excluded")
            separations.append(gap)
    require(len(separations) == 588, "Wrong comparison count")

    witnesses = {}
    for five in combinations(range(7),5):
        pairs = [pair for pair in forced if set(pair[0])|set(pair[1]) <= set(five)]
        require(len(pairs) == 1, "A five-set does not have exactly one collision")
        witnesses[five] = pairs[0]
    for row in data["witnesses_for_every_five_set"]:
        require(witnesses[tuple(row["five_set"])] == tuple(tuple(t) for t in row["triangles"]),
                "Recorded five-set witness differs")
    family = [(0,1,2,3,i) for i in (4,5,6)]
    neighborhood = {(pair[0],pair[1],apex) for five in family for pair in forced
                    if set(pair[0])|set(pair[1]) <= set(five)
                    for apex in set(pair[0])&set(pair[1])}
    require(len(neighborhood) == 2 < len(family), "Explicit Hall deficiency failed")
    require(all(len(set(a)&set(b)) == 2 for a,b in forced), "A prescribed pair does not share an edge")
    require(len({t for pair in forced for t in pair}) == 14, "A triangle occurs in two prescribed pairs")

    receipt = {
        "result": "PASS: an actual Euclidean GP7 configuration exists and violates the size-independent Hall condition",
        "inputs": inputs,
        "independent_reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "method": "Independent symbolic differentiation and centered Taylor coefficients; exact rational monomial bounds; no author interval code imported",
        "existence": {
            "radius": str(radius), "exact_inverse_verified_both_sides": True,
            "linear_taylor_terms_cancel": True, "monomials_per_centered_component": monomial_counts,
            "lipschitz_upper_bound": str(lipschitz), "image_radius_upper_bound": str(image_bound),
            "constant_shift_upper_bound": str(max(constant_bounds)),
            "strictly_contracting": True, "closed_box_maps_into_itself": True,
            "conclusion": "Banach gives a unique fixed point in the closed rational box; invertibility of A makes it exactly a zero of the six cubics",
        },
        "geometry": {
            "circumradius_identity_symbolically_verified": True,
            "noncollinear_triples": len(area_intervals), "nonconcyclic_four_sets": len(circle_intervals),
            "minimum_area_absolute_lower_bound": str(min_area),
            "minimum_cyclic_absolute_lower_bound": str(min_circle),
            "squared_radius_intervals": [{"triangle":list(t),"interval":[str(v) for v in interval]} for t,interval in radii.items()],
            "prescribed_equal_pairs": len(forced), "other_pairs_separated": len(separations),
            "minimum_squared_radius_gap": str(min(separations)),
        },
        "combinatorics": {
            "five_sets": len(witnesses), "every_five_set_has_exactly_one_collision": True,
            "N4":7, "N5":0, "N6":0, "distinct_radii":28, "apex_resources":14,
            "hall_left_family":[list(t) for t in family],
            "hall_neighborhood":[{"triangles":[list(a),list(b)],"apex":apex} for a,b,apex in sorted(neighborhood)],
            "hall_left_cardinality":3, "hall_neighborhood_cardinality":2,
        },
        "scope": {"universal_size_independent_geometric_Hall_statement":"refuted by this configuration",
                  "37_point_statement":"not refuted or proved", "registered_dense_fan_H3":"not refuted or proved",
                  "lean_checked":False,"new_catalogue_closure":False},
    }
    output = HERE / "INDEPENDENT_TAYLOR_REVIEW.json"
    output.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({"result":receipt["result"],"GP_triples":35,"GP_four_sets":35,
                      "unwanted_radius_pairs_excluded":588,"Hall_family":3,"Hall_neighborhood":2,
                      "receipt_sha256":sha256(output.read_bytes()).hexdigest()},indent=2))


if __name__ == "__main__":
    main()

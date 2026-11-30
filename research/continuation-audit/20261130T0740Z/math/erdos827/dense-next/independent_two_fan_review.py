"""Independent review support for the two-radius six-cycle exclusion.

The geometry is an ordinary analytic proof, reviewed separately below.
This standard-library script checks its linear identities, exhausts all
3-by-3 bipartite graphs and energy partitions, proves the finite packing
charge by dynamic programming, and verifies the source-bound arithmetic.
No author implementation or exploratory numerical search is imported.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1, sha256
from itertools import product
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    "TWO_RADIUS_SIX_CYCLE_EXCLUSION.md": "27b631aa385fef066a68b6bc8e1dbc43760c6d880ca8a8fd4605eb41aad1180b",
    "verify_two_fan_counts.py": "79288116e63dadc31a66b8ce452b9c25c24934b971f4b00542ff1658316c780d",
    "TWO_FAN_COUNT_CERTIFICATE.json": "2e3547d86013a722ab77b9f1db529fb0ce1d9f5cff2619d03ab51884dc2ebee9",
    "independent-sources/SOURCE_BINDINGS.json": "1a3f756f7321372ebca800421abf37b47bfc344386d2ed617cac6dad84320305",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(HERE)), "bytes": len(data), "sha256": sha256(data).hexdigest()}


def linear(**coefficients):
    return {name: Q(value) for name, value in coefficients.items() if value}


def add(*expressions):
    output = {}
    for expression in expressions:
        for name, value in expression.items():
            output[name] = output.get(name, Q(0))+value
    return {name: value for name, value in output.items() if value}


def scale(value, expression):
    return {name: Q(value)*coefficient for name, coefficient in expression.items() if value*coefficient}


def vector_identities():
    apex = linear(a=1)
    centers = [linear(**{f"c{i}": 1}) for i in range(6)]
    vertices = [add(centers[i-1], centers[i], scale(-1, apex)) for i in range(6)]
    alternating = add(*(scale((-1)**i, vertices[i]) for i in range(6)))
    require(alternating == {}, "C6 alternating center cancellation failed")
    parity0 = scale(Q(1, 2), add(*(vertices[i] for i in (0, 2, 4)), scale(-1, apex)))
    parity1 = scale(Q(1, 2), add(*(vertices[i] for i in (1, 3, 5)), scale(-1, apex)))
    require(parity0 == parity1, "Parity circumcenters differ")
    u, v, w = linear(u=1), linear(v=1), linear(w=1)
    cuv = scale(Q(1, 2), add(apex, u, v, scale(-1, w)))
    cvw = scale(Q(1, 2), add(apex, v, w, scale(-1, u)))
    cwu = scale(Q(1, 2), add(apex, w, u, scale(-1, v)))
    require(add(cuv, cvw) == add(apex, v) and add(cvw, cwu) == add(apex, w)
            and add(cwu, cuv) == add(apex, u), "Fan-triangle center equations failed")
    circumcenter = scale(Q(1, 2), add(u, v, w, scale(-1, apex)))
    for vertex, opposite in ((u, cvw), (v, cwu), (w, cuv)):
        require(add(circumcenter, scale(-1, vertex)) == add(opposite, scale(-1, apex)),
                "Fan-triangle radius transport failed")
    return {"C6_alternating_identity": "v0+v2+v4=v1+v3+v5",
            "fan_triangle_circumcenter": "(u+v+w-a)/2",
            "radius_transport_identities": 3, "equal_parity_circumcenters": True,
            "interpretation": "Formal linear identities only; GP, distinct centers, and equal positive radii are checked in the analytic review."}


def bipartite_graphs():
    histogram = Counter()
    six_edge_masks = []
    for mask in range(1 << 9):
        adjacency = [set() for _ in range(6)]
        for i, j in product(range(3), repeat=2):
            if mask >> (3*i+j) & 1:
                adjacency[i].add(3+j)
                adjacency[3+j].add(i)
        if any(len(neighbors) > 2 for neighbors in adjacency):
            continue
        edges = mask.bit_count()
        histogram[edges] += 1
        require(edges <= 6, "Degree cap did not imply six-edge bound")
        if edges == 6:
            require(all(len(neighbors) == 2 for neighbors in adjacency), "Six-edge graph not regular")
            reached, pending = {0}, [0]
            while pending:
                current = pending.pop()
                for neighbor in adjacency[current]-reached:
                    reached.add(neighbor)
                    pending.append(neighbor)
            require(len(reached) == 6, "Six-edge graph is not a single C6")
            six_edge_masks.append(mask)
    require(histogram == {0: 1, 1: 9, 2: 36, 3: 78, 4: 90, 5: 45, 6: 6},
            "Independent graph inventory differs")
    return {"all_labeled_graphs": 512, "degree_at_most_two_graphs": sum(histogram.values()),
            "edge_count_histogram": dict(sorted(histogram.items())),
            "six_edge_graphs": len(six_edge_masks), "all_six_edge_graphs_are_C6": True,
            "six_edge_masks": six_edge_masks, "cap_after_geometric_C6_exclusion": 5}


def energy_partitions(certificate):
    result = {}
    for cap in (5, 6):
        values = {}
        # Multiplicity-vector enumeration is separate from the author's
        # recursive enumeration of descending parts.
        for counts in product(*(range(9//k+1) for k in range(1, cap+1))):
            if sum(k*counts[k-1] for k in range(1, cap+1)) != 9:
                continue
            parts = tuple(k for k in range(cap, 0, -1) for _ in range(counts[k-1]))
            values[parts] = sum(k*(k-1)*counts[k-1] for k in range(1, cap+1))
        published = certificate["partition_bounds"][str(cap)]
        actual = {tuple(row["parts"]): row["energy"] for row in published["all_partitions"]}
        require(len(actual) == len(published["all_partitions"]) and actual == values,
                "Partition inventory or energy differs")
        maximum = max(values.values())
        maximizers = [list(parts) for parts in sorted(values, reverse=True) if values[parts] == maximum]
        require(maximum == published["maximum"] == (32 if cap == 5 else 36)
                and maximizers == published["maximizers"], "Maximum energy differs")
        result[str(cap)] = {"partitions": len(values), "maximum": maximum, "maximizers": maximizers}
    coloring = certificate["graph_only_5_plus_4_coloring"]
    red, blue = (set(map(tuple, coloring[color])) for color in ("red", "blue"))
    require(len(red) == 5 and len(blue) == 4 and not red & blue
            and red | blue == set(product(range(3), repeat=2)), "Invalid 5+4 edge partition")
    for edges in (red, blue):
        require(all(sum(i == u for u, v in edges) <= 2 for i in range(3))
                and all(sum(j == v for u, v in edges) <= 2 for j in range(3)),
                "Sharp numerical partition violates a graph degree bound")
    return result


def packing_charge():
    def gap(m):
        return m*(12-m) if m <= 12 else (36-m)*(m+24)
    # An unbounded integer knapsack recurrence covers every partition of
    # the 630 triangles at an apex into radius fibers of sizes 1..36.
    cost = {m: gap(m)-53*int(13 <= m <= 35) for m in range(1, 37)}
    best = [0]+[10**9]*630
    for total in range(1, 631):
        best[total] = min(best[total-m]+cost[m] for m in range(1, min(36, total)+1))
    require(best[630] == 36, "The universal F_a>=53p packing charge failed")
    require(min(gap(m) for m in range(13, 36)) == 59
            and min(gap(m) for m in range(13, 35)) == 116, "Partial-fiber gap bound differs")
    require(6*35+35*12 == 630 and 6*gap(35)+35*gap(12)-36 == 53*6 == 318,
            "Numerical sharpness witness failed")
    return {"fiber_sizes": [1, 36], "total_triangles_per_apex": 630,
            "minimum_of_sum_gap_minus_53_partial_count": best[630],
            "normalizing_subtraction_per_apex": 36, "result": "F_a>=53p, hence F>=53q",
            "sharp_numerical_witness": {"size35_fibers": 6, "size12_fibers": 35, "F_a": 318},
            "provenance": "Existing PACKING_RESIDUAL.md section 7; independently rechecked, not a new lemma."}


def retained_arithmetic(certificate):
    lam = Q(44, 3)
    g = linear(one=1332, x=4, delta=2, y=20)
    h_bound = linear(R=Q(1, 2), F=-Q(1, 2), x=-Q(3, 2), delta=-Q(19, 2),
                     y=-113, M3=Q(1, 14))
    expression = add(scale(3, g), linear(x=7), scale(lam, h_bound), linear(M3=-lam/14))
    require(expression == linear(one=3996, R=Q(22, 3), F=-Q(22, 3), x=-3,
                                 delta=-Q(400, 3), y=-Q(4792, 3)),
            "Retained-budget substitution failed")
    coefficients = {name: str(expression[name]) for name in ("F", "x", "delta", "y")}
    require(coefficients == certificate["retained_coefficients"], "Recorded retained coefficients differ")
    constant = 3*(23310-3996)
    require(constant == 57942, "Wrong rearrangement constant")
    rhs = 22*(864*58-46620)-constant
    caps = {"budget_rhs": rhs, "F_at_most": rhs//22,
            "even_delta_at_most": 2*(rhs//800), "y_at_most": rhs//4792}
    caps["partial_dense_fans_at_most"] = caps["F_at_most"]//53
    caps["saturated_dense_fans_at_least"] = 58-caps["partial_dense_fans_at_most"]
    caps["W_at_most"] = comb(caps["y_at_most"], 2)
    caps["P_at_most"] = 32*caps["W_at_most"]
    caps["unrefined_P_cap"] = 36*caps["W_at_most"]
    require(caps == certificate["K58_boundary"], "Published endpoint bounds differ")
    require(caps == {"budget_rhs": 18882, "F_at_most": 858, "even_delta_at_most": 46,
                     "y_at_most": 3, "partial_dense_fans_at_most": 16,
                     "saturated_dense_fans_at_least": 42, "W_at_most": 3,
                     "P_at_most": 96, "unrefined_P_cap": 108}, "Independent endpoint arithmetic failed")
    return {"coefficient_identity": coefficients, "constant": constant, "boundary": caps,
            "conditional_on": "The source-bound retained K>=58 argument and budgets; no reclassification of its geometric hypotheses."}


def main():
    input_rows = []
    for name, expected in INPUTS.items():
        row = binding(HERE/name)
        require(row["sha256"] == expected, "Frozen review input changed: "+name)
        input_rows.append(row)
    source_manifest = json.loads((HERE/"independent-sources/SOURCE_BINDINGS.json").read_text())
    for row in source_manifest["sources"]:
        data = (HERE/"independent-sources"/row["local_name"]).read_bytes()
        require(len(data) == row["bytes"] and sha256(data).hexdigest() == row["sha256"],
                "Retained source bytes changed")
        blob = sha1(("blob "+str(len(data))+"\0").encode()+data).hexdigest()
        require(blob == row["git_blob_sha1"], "Retained source Git blob identity differs")
    require(source_manifest["sources"][0]["git_blob_sha1"] == "1248d1e17e49d400e3e317b370a8e9fcf9a16a66"
            and source_manifest["sources"][1]["git_blob_sha1"] == "41b6aa1f743ae8c4347603ae90b63b2b194f8d1a",
            "Current retained H3 or weighted-link source changed")
    note = (HERE/"TWO_RADIUS_SIX_CYCLE_EXCLUSION.md").read_text()
    require("x=d₂₂" in note and "K58_ENDPOINT.md" in note and "already recorded" in note,
            "The source-definition or attribution amendment is missing")
    certificate = json.loads((HERE/"TWO_FAN_COUNT_CERTIFICATE.json").read_text())
    identities = vector_identities()
    graphs = bipartite_graphs()
    energies = energy_partitions(certificate)
    packing = packing_charge()
    arithmetic = retained_arithmetic(certificate)
    result = {
        "result": "PASS: analytic geometry and independent exact finite review of the two-radius six-cycle exclusion and marked energy bound",
        "inputs": input_rows, "independent_reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "retained_source_snapshot": source_manifest,
        "linear_geometry_checks": identities, "bipartite_graph_enumeration": graphs,
        "partition_energy_checks": energies, "packing_charge_check": packing,
        "retained_arithmetic": arithmetic,
        "analytic_geometry_review": {
            "inversion": "PASS: each fan edge becomes a determined tangent line to the circle of radius 1/(2r); original GP excludes all line degeneracies used in this argument.",
            "degree_bound": "PASS: at most two tangent lines through an inverted point and no three inverted completion points on a line give maximum fan degree two.",
            "adjacent_center_distinctness": "PASS: coincident adjacent circumcenters would place the apex and three distinct completion vertices on one circle, contradicting GP.",
            "center_sum": "PASS: the two distinct radius-R centers through the fixed chord are reflected in its midpoint, so their sum is a+v; the diameter case cannot support two adjacent edges.",
            "fan_triangle_center": "PASS: the three center-sum equations give center (u+v+w-a)/2 for the completion triangle, with the same positive radius.",
            "C6_exclusion": "PASS: alternating the six center-sum equations makes the parity-triangle centers equal; their common radius then puts six distinct points on one circle.",
            "cross_edge_equivalence": "PASS: a six-edge simple bipartite graph on 3+3 vertices with degree at most two is a single C6; any such crossing C6 has the two triangle components as its parity classes.",
            "marked_count": "PASS: all nine cross edges have unique radii, none is the component radius, each color class has size at most five, and the ordered energy is at most 32.",
            "four_set_injection": "PASS: a fan triangle corresponds to a monochromatic four-set, giving sum t=4y; a mark gives an unordered pair of such four-sets intersecting exactly at its apex, which uniquely recovers the mark. Hence W<=choose(y,2).",
        },
        "source_and_novelty_audit": {
            "observed_main_ref": source_manifest["observed_main_ref"],
            "retained_h3_hull_weighted_and_refined_sources": "Read directly at the observed immutable main commit; no explicit two-radius C6 exclusion or marked cross-block cap occurs in these inspected files.",
            "existing_geometry": "The older locally reviewed H2 assembly already contains chord_sum, third_face_forces_fourth, and complete_block; the note credits these existing single-radius ingredients.",
            "existing_endpoint": "The exact retained-F inequality and bounds F<=858, even delta<=46, y<=3, partial fans<=16, and saturated fans>=42 already occur in K58_ENDPOINT.md at the preserved continuation commit.",
            "existing_packing_charge": "F>=53q is already proved in PACKING_RESIDUAL.md section 7; the independent dynamic program is verification, not a new theorem claim.",
            "definition_amendment": "The reviewed final note correctly defines x=d22 as the two-pair four-set count, matching the retained source.",
            "additional_result_in_this_packet": "The two-radius C6 exclusion, cross-edge cap 5, and P<=32W<=32*choose(y,2), yielding P<=96 on the existing K=58 boundary.",
            "global_novelty_claim": False,
        },
        "scope": {
            "geometry_requires": "Seven distinct planar points in general position, positive finite circumradii, a common apex, a fan C6, and parity triples that are triangles of the other fan.",
            "no_rainbow_hypothesis_for_local_lemma": False,
            "K58_consequences": "Conditional necessary bounds for the hypothetical no-rainbow GP37 configuration in the retained ordinary argument.",
            "no_subtraction_from_unmarked_energy": True,
            "remaining_issue": "No proved multiplicity bridge converts the marked energy improvement into an improvement of the retained global budgets.",
            "two_saturated_fans_proved_impossible": False,
            "registered_H3_closed": False, "parent_Erdos827_closed": False, "lean_checked": False,
            "exploratory_numerics_used": False,
        },
    }
    output = HERE/"INDEPENDENT_REVIEW.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"result": result["result"], "graphs": graphs,
                      "energies": energies, "boundary": arithmetic["boundary"],
                      "receipt": binding(output)}, indent=2))


if __name__ == "__main__":
    main()

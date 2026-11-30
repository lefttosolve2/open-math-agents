#!/usr/bin/env python3
"""Independent exact replay accompanying the ordinary parity proof review.

Uses explicit matrices, a fraction-free determinant, incidence matrices, and
direct unordered-pair counts. Does not import or execute author code. Default
mode compares the deterministic receipt; --emit writes only our own receipt.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    "SATURATED_FAN_PARITY_CONSTRAINT.md": "08015994e805251bb4b132b6e0231b2f47f27612dab4972635d4ce92969be7c6",
    "verify_saturated_fan_parity.py": "a6c0fce031c61d259125463c3b76e13bb061176f074e907a51e786c9bc78f986",
    "SATURATED_FAN_PARITY_CERTIFICATE.json": "c794e43e5e3ddb315012a945b6f20f6e775dae3f0cd2ac77e28dae0f5624b6b1",
    "AUTHOR_MANIFEST.json": "3eed3711c08d6d9f9282e3fffca2a7a8c067ce4cab2f9aef8bf294ae51145b9b",
    "../dense-next/independent-sources/K58_ENDPOINT.md": "469adaae059f34e9c6a5e13ab86385607d974fb471c14ebca7f9439f3cb095a1",
    "../dense-next/TWO_RADIUS_SIX_CYCLE_EXCLUSION.md": "27b631aa385fef066a68b6bc8e1dbc43760c6d880ca8a8fd4605eb41aad1180b",
    "../endpoint-relaxation/ZERO_MARK_ENDPOINT_RELAXATION.md": "583cb4235c5ee4aab54ced8d0ae9e5fa662562a5e42a7d398800ae6b2c215a8e",
    "../endpoint-relaxation/next-link/LINK_WEDGE_REFINEMENT.md": "8aa19057d93629b8d4e25b9cf24b8e2554841070fddf50961860efd3703a8fde",
    "../endpoint-relaxation/ZERO_MARK_RELAXATION_CERTIFICATE.json": "a4bb0024481728f1dfd520aca368319cb58fd082938f9a28297ff695d049e6e8",
    "../endpoint-relaxation/next-link/LINK_WEDGE_REFINEMENT_CERTIFICATE.json": "bfab9f2747925d6676e13f69c2b72a882dafe43cf4d8bcd3443aeae2be834f25",
    "../endpoint-relaxation/SCALAR_INDEPENDENT_REVIEW.json": "8407f27c94f1f800ee1ae69e1352c80ed1ab023ce8fe1d438d248d03701e400b",
    "../endpoint-relaxation/next-link/WEDGE_INDEPENDENT_REVIEW.json": "277dcaa53e5e64f40b453e16087340fb5078a7357abc41a50dac0af12cf33df1",
    "../endpoint-relaxation/review-inputs/10_Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.lean": "94847a3396857c8dd25836ae58933955716cc44aea6869284f3af98cf81c837b",
}


def digest(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def read_json(name):
    return json.loads((HERE / name).read_text())


def rref_binary(rows):
    """Ordinary row reduction on lists of residues, not bitmask elimination."""
    a = [row[:] for row in rows]
    if not a:
        return a, []
    pivots = []
    for col in range(len(a[0])):
        pivot = next((i for i in range(len(pivots), len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        at = len(pivots)
        a[at], a[pivot] = a[pivot], a[at]
        for i in range(len(a)):
            if i != at and a[i][col]:
                a[i] = [(x + y) % 2 for x, y in zip(a[i], a[at])]
        pivots.append(col)
    return a, pivots


def determinant(rows):
    """Bareiss elimination over integers; every division is checked exact."""
    a = [row[:] for row in rows]
    n = len(a)
    previous, sign = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        v = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = v * a[i][j] - a[i][k] * a[k][j]
                assert num % previous == 0
                a[i][j] = num // previous
            a[i][k] = 0
        previous = v
    return sign * a[-1][-1]


def cycle(length, offset=0):
    return [(offset + i, offset + (i + 1) % length) for i in range(length)]


def two_edge_paths(number, offset=0):
    return [(offset + 3 * k + j, offset + 3 * k + j + 1)
            for k in range(number) for j in range(2)]


def inspect_graph(raw_edges):
    edges = [tuple(sorted(e)) for e in raw_edges]
    assert len(set(edges)) == len(edges) and all(u != v for u, v in edges)
    vertices = sorted({v for edge in edges for v in edge})
    assert all(0 <= v < 36 for v in vertices)
    # Obtain line-graph adjacency from the vertex-edge incidence matrix.
    incidence = [[int(v in edge) for edge in edges] for v in vertices]
    degree = [sum(row) for row in incidence]
    assert max(degree) <= 2
    size = len(edges)
    adj = [[int(i != j and sum(row[i] * row[j] for row in incidence) == 1)
            for j in range(size)] for i in range(size)]
    neighbors = [[j for j in range(size) if adj[i][j]] for i in range(size)]
    common = [[sum(adj[i][k] * adj[k][j] for k in range(size))
               for j in range(size)] for i in range(size)]
    middle = sum(len(ns) == 2 and not adj[ns[0]][ns[1]] for ns in neighbors)
    isolated = sum(not ns for ns in neighbors)
    triangle = sum(len(ns) == 2 and adj[ns[0]][ns[1]] for ns in neighbors)
    two_step = sum(i != j and not adj[i][j] and common[i][j] > 0
                   for i in range(size) for j in range(size))
    double = sum(i != j and not adj[i][j] and common[i][j] == 2
                 for i in range(size) for j in range(size))
    # Independent original normalization: two-step count - open middles + isolates.
    phi = two_step - middle + isolated
    degree_one = sum(len(ns) == 1 for ns in neighbors)
    assert phi + degree_one + triangle + double == size
    clean = sum(not adj[i][j] and common[i][j] == 0 for i, j in combinations(range(size), 2))
    point_adj = {v: set() for v in vertices}
    for u, v in edges:
        point_adj[u].add(v)
        point_adj[v].add(u)
    unseen = set(vertices)
    components = []
    while unseen:
        seen = {min(unseen)}
        todo = list(seen)
        while todo:
            for v in point_adj[todo.pop()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        unseen -= seen
        components.append(len(seen))
    return {
        "vertices": len(vertices), "edges": size,
        "degree_two_vertices": degree.count(2),
        "energy": size * (size - 1),
        "ordered_adjacency_mass": sum(map(sum, adj)),
        "degree_one_triangle_vertices": degree_one,
        "triangle_flags": triangle, "double_common_flags": double,
        "ordered_two_step_mass": two_step, "Phi": phi,
        "component_sizes": sorted(components),
        "all_even_components": all(n % 2 == 0 for n in components),
        "edge_list": [list(e) for e in edges],
        "clean_pair_capacity": clean,
        "open_middles": middle, "isolated_triangle_vertices": isolated,
    }


def review():
    bindings = []
    for name, expected in INPUTS.items():
        item = digest(HERE / name)
        assert item["sha256"] == expected, name
        bindings.append({"file": name, **item})
    author = read_json("SATURATED_FAN_PARITY_CERTIFICATE.json")
    manifest = read_json("AUTHOR_MANIFEST.json")
    for item in manifest["files"]:
        assert digest(HERE / item["file"]) == {k: item[k] for k in ("bytes", "sha256")}
    for item in manifest["unchanged_source_snapshots"]:
        assert digest(HERE / item["local_path"]) == {k: item[k] for k in ("bytes", "sha256")}
    # Row labels and columns are explicit; a permutation covers arbitrary apex subsets.
    matrix = [[int(i != j) for j in range(37)] for i in range(37)]
    assert ["".join(map(str, reversed(row))) for row in matrix] == author["canonical_mod2_rows"]
    ranks = [len(rref_binary(matrix[:k])[1]) for k in range(38)]
    assert ranks == [min(k, 36) for k in range(38)]
    assert author["rank_checks"] == [{"distinct_apices": k, "rank_over_F2": r}
                                     for k, r in enumerate(ranks)]
    minor34 = [row[:34] for row in matrix[:34]]
    minor35 = [[row[j] for j in list(range(34)) + [35]] for row in matrix[:35]]
    det34, det35 = determinant(minor34), determinant(minor35)
    assert det34 == -33 and abs(det35) == 1
    assert all(sum(minor34[i][k] * minor34[k][j] for k in range(34)) % 2 == int(i == j)
               for i in range(34) for j in range(34))
    reduced, pivots = rref_binary(matrix[:34])
    assert pivots == list(range(34))
    kernel = []
    for free in range(34, 37):
        vector = [0] * 37
        vector[free] = 1
        for row, pivot in zip(reduced, pivots):
            vector[pivot] = row[free]
        assert all(sum(x * y for x, y in zip(row, vector)) % 2 == 0 for row in matrix[:34])
        kernel.append(vector)
    equality = author["equality_case"]
    assert equality["A_labels"] == list(range(34)) and equality["B_labels"] == [34, 35, 36]
    assert equality["apex_submatrix_rank"] == 34 and equality["apex_submatrix_is_own_inverse"]
    assert equality["kernel_basis"] == ["".join(map(str, reversed(v))) for v in kernel]
    support_rows = []
    for parity in range(2):
        for mask in range(8):
            bits = [(mask >> j) % 2 for j in range(3)]
            vector = [parity] + [0] * 33 + bits
            orthogonal = all(sum(x * y for x, y in zip(vector, v)) % 2 == 0 for v in kernel)
            assert orthogonal == (bits == [parity] * 3)
            support_rows.append({"support_parity_on_A": parity, "exceptional_support_bits": bits,
                                 "belongs_to_rowspace": orthogonal})
    assert support_rows == equality["all_support_parity_cases"]
    # Symbolic center coefficients cancel on every possible even cycle size in GP37.
    cancellation_lengths = []
    for length in range(4, 37, 2):
        signs = [(-1) ** i for i in range(length)]
        assert sum(signs) == 0
        assert all(signs[i] + signs[(i + 1) % length] == 0 for i in range(length))
        cancellation_lengths.append(length)
    completions = [[1, 1, -1], [1, -1, 1], [-1, 1, 1]]
    assert author["parallelogram_completions"] == completions
    mids = []
    for i, j in combinations(range(3), 2):
        total = [x + y for x, y in zip(completions[i], completions[j])]
        midpoint = [Fraction(v, 2) for v in total]
        assert sorted(midpoint) == [0, 0, 1]
        mids.append({"completion_indices": [i, j], "coefficient_sum": total,
                     "midpoint_original_index": midpoint.index(1)})
    assert mids == author["completion_midpoint_checks"]
    even = inspect_graph(cycle(36))
    odd = inspect_graph(cycle(5) + cycle(31, 5))
    comparison = author["local_inventory_comparison"]
    for name, own in [("all_even_fan", even), ("odd_component_fan", odd)]:
        expected = comparison[name]
        assert expected == {key: own[key] for key in expected}
    same_fields = sorted(set(comparison["all_even_fan"]) - {"component_sizes", "all_even_components", "edge_list"})
    assert same_fields == comparison["unchanged_count_fields"]
    assert all(even[key] == odd[key] for key in same_fields)
    assert even["clean_pair_capacity"] == odd["clean_pair_capacity"] == 558
    assert even["open_middles"] == odd["open_middles"] == 36
    # Reconstruct all relevant profile shapes independently, including the k=0 extension.
    c12 = inspect_graph(cycle(12))
    specials = [inspect_graph(two_edge_paths(6)), inspect_graph(two_edge_paths(6)),
                inspect_graph(cycle(6) + two_edge_paths(3, 6)), inspect_graph(two_edge_paths(3))]
    data = author["redistributed_even_inventory"]
    profiles = {}
    fields = sorted(set(data["per_apex_profiles"]["0"]) - {"dense_count"})
    for k in range(3):
        result = {key: k * even[key] + (49 - 3 * k) * c12[key] + sum(s[key] for s in specials)
                  for key in fields}
        result["dense_count"] = k
        assert result == data["per_apex_profiles"][str(k)]
        assert result["energy"] == 6894 + 864 * k
        assert result["clean_pair_capacity"] == 2241 + 432 * k
        profiles[str(k)] = result
    distributions = {"original": {"0": 0, "1": 16, "2": 21},
                     "redistributed": {"0": 8, "1": 0, "2": 29}}
    assert distributions == data["apex_distributions"]
    totals = {}
    for name, weights in distributions.items():
        assert sum(weights.values()) == 37
        totals[name] = {key: sum(weights[k] * profiles[k][key] for k in weights) for key in profiles["0"]}
        assert totals[name] == data["global_counts"][name]
    assert totals["original"] == totals["redistributed"]
    assert data["saturated_apex_support_counts"] == {"original": 37, "redistributed": 29}
    parent = read_json("../endpoint-relaxation/ZERO_MARK_RELAXATION_CERTIFICATE.json")
    shifted = read_json("../endpoint-relaxation/next-link/LINK_WEDGE_REFINEMENT_CERTIFICATE.json")
    translations = {"Phi": "phi", "degree_two_vertices": "degree_two_fan_vertices",
                    "ordered_adjacency_mass": "adjacency_mass", "ordered_two_step_mass": "two_step_ordered_pairs"}
    for k in ("1", "2"):
        for key, value in profiles[k].items():
            assert parent["apex_profiles"][k]["aggregates"][translations.get(key, key)] == value
    for key, value in totals["original"].items():
        assert parent["global_fan_totals"][translations.get(key, key)] == value
    allocations = {"original_E": [1924] + [2241] * 7 + [3105] * 29,
                   "shifted_E": [2016] + [2241] * 7 + [3105] * 29}
    assert allocations == data["clean_five_allocations"]
    assert parent["five_face_histogram_M0_through_M5"][0] == sum(allocations["original_E"]) == 107656
    assert shifted["replacement"]["M0_through_M5"][0] == sum(allocations["shifted_E"]) == 107748
    caps = [2241] * 8 + [3105] * 29
    assert all(0 <= v <= cap for row in allocations.values() for v, cap in zip(row, caps))
    assert sum(caps) == 107973
    expected_results = {"maximum_all_even_saturated_apices": 34,
                        "maximum_all_C4_saturated_apices": 33, "exceptional_points_at_34": 3,
                        "K58_all_even_conditional_excess": 8, "K58_all_C4_conditional_excess": 9}
    assert author["results"] == expected_results and author["all_checks_passed"]
    review_files = [{"file": name, **digest(HERE / name)}
                    for name in ["PARITY_INDEPENDENT_REVIEW.md", Path(__file__).name]]
    return {
        "schema": "open-math-agents.independent-parity-review.v1",
        "status": "PASS_ORDINARY_PROOF_AND_INDEPENDENT_EXACT_REPLAY",
        "repository": "tharunekam/open-math-agents", "reviewer": "/root/workspace_audit",
        "inputs": bindings, "review_files": review_files,
        "results": expected_results,
        "linear_algebra": {"prefix_ranks_0_through_37": ranks,
                           "canonical_integer_minor_34_determinant": det34,
                           "canonical_integer_minor_35_determinant": det35,
                           "exceptional_kernel_dimension": 3, "support_cases": support_rows,
                           "center_cancellation_cycle_lengths": cancellation_lengths},
        "individual_graphs": {"C36": even, "C5_plus_C31": odd},
        "redistributed_profiles": profiles, "global_counts": totals,
        "allocations": {key: {"total": sum(row), "total_unused_capacity": sum(caps) - sum(row)}
                        for key, row in allocations.items()},
        "analytic_review": [
            "No-three-collinear and no-four-concyclic hypotheses give nondegenerate triangles, degree at most two and distinct adjacent circumcenters.",
            "Adjacent equal-radius circumcenters sum to apex plus shared vertex; alternating even-cycle relations are integer affine dependencies.",
            "Thirty-five apex rows have rank at least35 over the reals, contradicting the three independent affine-coordinate kernel vectors in37 columns.",
            "At34 apices the apex minor has odd determinant; rational coefficients have odd denominators, so their reduction modulo two is legitimate.",
            "Every even cycle in every radius fan has exceptional support empty or all three points; the apex may itself be exceptional.",
            "A noncollinear triple has at most one parallelogram completion inside a no-three-collinear set, forcing a contradiction at that fourth apex for34 all-C4 apices.",
            "The K58 count of at least42 saturated pairs is inherited with its existing conditional hypotheses and is not a new proof of that endpoint.",
            "The original37-apex C36 inventories are excluded, while the29-apex redistribution and C5+C31 replacement show why support counts do not close scalar feasibility.",
        ],
        "limits": ["No simultaneous edge partition, global coloring, actual pair-link system, or Euclidean realization is constructed.",
                   "Other even-cycle relations can still obstruct the29-apex redistribution.",
                   "No upper bound on saturated radii per apex, no sharpness claim, and no conclusion excluding all odd-cycle fans.",
                   "No new Lean elaboration, hosted proof acceptance, H3 closure, or GP37 counterexample."],
        "dependencies": "Python standard library only; preserve sibling source layout.",
        "author_code_imported_or_executed": False,
        "parent_full_numerical_reviews_repeated": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = review()
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    receipt = HERE / "PARITY_INDEPENDENT_REVIEW.json"
    if args.emit:
        receipt.write_text(text)
    else:
        assert receipt.read_text() == text
    print(json.dumps({"status": result["status"], "all_even_apex_bound": 34,
                      "all_C4_apex_bound": 33, "redistributed_support": 29,
                      "receipt_sha256": hashlib.sha256(text.encode()).hexdigest()}))

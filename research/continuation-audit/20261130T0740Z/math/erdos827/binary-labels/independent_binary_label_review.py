#!/usr/bin/env python3
"""Independent bounded replay of the binary-label and endpoint assessment.

No author module is imported or executed. The default mode is read-only;
--emit writes only this reviewer's deterministic receipt.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "BINARY_LABEL_ASSESSMENT.md": "ef09913a6796d741d9402b904268c2937c388d0f7e16157789c00cec0a724485",
    "verify_binary_label_assessment.py": "4fbb05cabdbe9126702cefdbfac597edabf708768048b0b75a31312c8bb45a49",
    "BINARY_LABEL_ASSESSMENT_CERTIFICATE.json": "81a9bd4f1d39b90b7b33bc05a54e5d0acea5d7fc04d3d6cff142db31ee15940c",
    "AUTHOR_MANIFEST.json": "f3e1b4428ef020d33f2f2ef9df6aef0512f21a4ea7026af8deba41efc0a19fd8",
    "../parity-fans/SATURATED_FAN_PARITY_CONSTRAINT.md": "08015994e805251bb4b132b6e0231b2f47f27612dab4972635d4ce92969be7c6",
    "../parity-fans/SATURATED_FAN_PARITY_CERTIFICATE.json": "c794e43e5e3ddb315012a945b6f20f6e775dae3f0cd2ac77e28dae0f5624b6b1",
    "../parity-fans/PARITY_INDEPENDENT_REVIEW.md": "eae2f53909b1f5cf676f49fbad2d15628f78807a62b1b2abb9d267f59f6247d4",
    "../parity-fans/PARITY_INDEPENDENT_REVIEW.json": "0fcfe33c167f32d247570a46bafbf9fece8dd3c8cc700bf04ba84056002fc5ad",
}


def binary_rank(vectors):
    rows = [list(v) for v in vectors]
    pivot_row = 0
    for column in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(pivot_row, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[pivot_row], rows[pivot] = rows[pivot], rows[pivot_row]
        for i in range(len(rows)):
            if i != pivot_row and rows[i][column]:
                rows[i] = [(a + b) % 2 for a, b in zip(rows[i], rows[pivot_row])]
        pivot_row += 1
    return pivot_row


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % 2


def edge_graph(cycle_lengths, number_of_paths):
    edges, offset = [], 0
    for length in cycle_lengths:
        assert length >= 5
        vertices = list(range(offset, offset + length))
        edges += list(zip(vertices, vertices[1:] + vertices[:1]))
        offset += length
    for _ in range(number_of_paths):
        edges += [(offset, offset+1), (offset+1, offset+2)]
        offset += 3
    assert offset <= 36
    edges = [tuple(sorted(edge)) for edge in edges]
    assert len(set(edges)) == len(edges)
    incidence = [[int(vertex in edge) for edge in edges] for vertex in range(offset)]
    degrees = [sum(row) for row in incidence]
    m = len(edges)
    adjacency = [[int(i != j and sum(row[i]*row[j] for row in incidence) > 0)
                  for j in range(m)] for i in range(m)]
    neighbors = [[j for j in range(m) if adjacency[i][j]] for i in range(m)]
    two_steps = [[sum(adjacency[i][k]*adjacency[k][j] for k in range(m))
                  for j in range(m)] for i in range(m)]
    middle = sum(len(ns) == 2 and not adjacency[ns[0]][ns[1]] for ns in neighbors)
    isolates = sum(not ns for ns in neighbors)
    triangle = sum(len(ns) == 2 and adjacency[ns[0]][ns[1]] for ns in neighbors)
    ordered_two_step = sum(i != j and not adjacency[i][j] and two_steps[i][j] > 0
                           for i in range(m) for j in range(m))
    double = sum(i != j and not adjacency[i][j] and two_steps[i][j] == 2
                 for i in range(m) for j in range(m))
    result = {
        "edges": m,
        "degree_two_vertices": degrees.count(2),
        "energy": m*(m-1),
        "adjacency": sum(map(sum, adjacency)),
        "two_step": ordered_two_step,
        "degree_one_triangle_vertices": sum(len(ns) == 1 for ns in neighbors),
        "triangle_flags": triangle,
        "double_common_flags": double,
        # Original graph-slack normalization, independently of the author's
        # equivalent edge-count-minus-flags expression.
        "Phi": ordered_two_step - middle + isolates,
        "clean_pair_capacity": sum(not adjacency[i][j] and not two_steps[i][j]
                                   for i, j in combinations(range(m), 2)),
    }
    ell, t = sum(cycle_lengths), number_of_paths
    assert result["degree_two_vertices"] == ell+t
    assert result["adjacency"] == 2*(ell+t)
    assert result["two_step"] == 2*ell
    assert result["Phi"] == ell
    assert result["clean_pair_capacity"] == m*(m-1)//2 - 2*ell - t
    assert result["triangle_flags"] == result["double_common_flags"] == 0
    return result


def weighted_sum(shapes):
    return {key: sum(mult*shape[key] for mult, shape in shapes) for key in shapes[0][1]}


def review():
    bindings = []
    for name, expected in EXPECTED.items():
        data = (HERE/name).read_bytes()
        assert sha256(data).hexdigest() == expected, name
        bindings.append({"path": name, "sha256": expected, "bytes": len(data)})
    author = json.loads((HERE/"BINARY_LABEL_ASSESSMENT_CERTIFICATE.json").read_text())
    manifest = json.loads((HERE/"AUTHOR_MANIFEST.json").read_text())
    for entry in manifest["files"]:
        assert EXPECTED[entry["file"]] == entry["sha256"]
        assert (HERE/entry["file"]).stat().st_size == entry["bytes"]
    for entry in manifest["source_snapshots"]:
        assert EXPECTED[entry["local_path"]] == entry["sha256"]

    # Enumerate actual two-dimensional linear codes, rather than only integer
    # color-count inequalities. Each code is stored as its three nonzero words.
    words = [v for v in product((0, 1), repeat=8) if sum(v) in (4, 6, 8)]
    codes, ordered_colors = {}, set()
    for a, b in combinations(words, 2):
        c = tuple((x+y) % 2 for x, y in zip(a, b))
        if sum(c) < 4:
            continue
        key = tuple(sorted((a, b, c)))
        labels = Counter(zip(a, b))
        counts = tuple(labels[label] for label in ((1, 0), (0, 1), (1, 1)))
        codes[key] = tuple(sorted(counts))
        # The two ordered bases a,b and b,a are both represented here.
        ordered_colors.add(counts)
        ordered_colors.add((counts[1], counts[0], counts[2]))
    frequencies = Counter(codes.values())
    assert len(words) == 99 and len(codes) == 1225
    assert frequencies == Counter({(0, 4, 4): 35, (1, 3, 3): 560,
                                   (2, 2, 2): 420, (2, 2, 4): 210})
    assert sorted(ordered_colors) == [tuple(v) for v in author["allowed_ordered_nonzero_color_counts"]]
    assert sorted(frequencies) == [tuple(v) for v in author["allowed_counts_up_to_permutation"]]
    assert min(map(sum, ordered_colors)) == 6
    assert 9*16 <= 256 < 9*32
    assert author["code_bounds"] == {
        "exceptional_length": 8, "minimum_distance_for_eighteen_two_edge_paths": 4,
        "even_nullspace_dimension_min": 2, "even_nullspace_dimension_max": 4,
        "binary_cycle_rank_min": 32, "binary_cycle_rank_max": 34,
        "additional_rank_beyond_full_fans_min": 3,
    }

    one = (1,)*37
    h1 = tuple(int(29 <= i < 33) for i in range(37))
    h2 = tuple(int(33 <= i < 37) for i in range(37))
    checks = [one, h1, h2]
    full_rows = [tuple(int(i != apex) for i in range(37)) for apex in range(29)]
    assert binary_rank(checks) == 3 and binary_rank(full_rows) == 29
    assert all(dot(row, check) == 0 for row in full_rows for check in checks)
    # An explicit basis of W0 consists of pairs inside the three color classes.
    ambient_basis = []
    for group in (range(29), range(29, 33), range(33, 37)):
        first, *rest = group
        for other in rest:
            ambient_basis.append(tuple(int(i in (first, other)) for i in range(37)))
    assert binary_rank(ambient_basis) == 34
    assert all(dot(row, check) == 0 for row in ambient_basis for check in checks)
    assert binary_rank(ambient_basis + full_rows) == 34
    actual_colors = Counter(zip(h1, h2))
    example = author["explicit_ambient_example"]
    assert {str(label): count for label, count in actual_colors.items()} == example["color_counts"]
    assert example["ambient_dimension"] == 34 and example["full_row_rank"] == 29
    assert example["even_code_nonzero_weights"] == [4, 4, 8]
    assert example["parity_check_rows"] == ["".join(map(str, reversed(row))) for row in checks]

    # In the endpoint-once reduction, relabel v=0 and its partner u=1.
    # A perfect matching on the other 34 endpoints can be put in this form
    # by relabeling. No search over global fan partitions is needed.
    centered = [(i, 0, i+1) for i in range(2, 36, 2)]
    prefix_edges = [tuple(sorted(edge)) for a, b, c in centered for edge in ((a, b), (b, c))]
    assert Counter(x for a, b, c in centered for x in (a, c)) == Counter(range(2, 36))
    assert len(set(prefix_edges)) == 34
    collisions = []
    for z in range(2, 36):
        edge_counts = Counter(prefix_edges + [(0, z), (1, z)])
        repeated = [list(edge) for edge, count in edge_counts.items() if count > 1]
        assert repeated == [[0, z]]
        collisions.append({"remaining_path": [0, z, 1], "repeated_edge": [0, z]})
    endpoint = author["endpoint_partition_check"]
    assert endpoint["normalized_centered_paths"] == [list(row) for row in centered]
    assert endpoint["all_forced_duplicate_edges"] == collisions
    longer = endpoint["longer_path_scope_counterexample_on_K4"]
    longer_edges = [tuple(sorted(edge)) for path in longer for edge in zip(path, path[1:])]
    assert all(len(path) == len(set(path)) == 4 for path in longer)
    assert sorted(longer_edges) == list(combinations(range(4), 2))
    assert Counter(v for path in longer for v in (path[0], path[-1])) == Counter(range(4))

    C36, C12, C6 = (edge_graph((n,), 0) for n in (36, 12, 6))
    six_paths, mixed_old, three_paths = edge_graph((), 6), edge_graph((6,), 3), edge_graph((), 3)
    mixed_new = edge_graph((10,), 1)
    profiles = {}
    for k in range(3):
        old = weighted_sum([(k, C36), (49-3*k, C12), (2, six_paths), (1, mixed_old), (1, three_paths)])
        new = weighted_sum([(k, C36), (34-3*k, C12), (18, mixed_new), (1, C6)])
        assert old == new
        claimed = author["profile_comparison"][str(k)]
        assert old == claimed["original"] == claimed["regrouped"]
        assert claimed["original_path_fibers"] == 4 and claimed["regrouped_path_fibers"] == 18
        profiles[str(k)] = old
    previous = json.loads((HERE/"../parity-fans/SATURATED_FAN_PARITY_CERTIFICATE.json").read_text())
    old_profiles = previous["redistributed_even_inventory"]["per_apex_profiles"]
    for k, profile in profiles.items():
        for field in ("edges", "degree_two_vertices", "energy", "Phi", "clean_pair_capacity"):
            assert profile[field] == old_profiles[k][field]

    # Verify that no author or source file changed during the replay.
    for name, expected in EXPECTED.items():
        assert sha256((HERE/name).read_bytes()).hexdigest() == expected
    return {
        "status": "PASS_INDEPENDENT_BINARY_LABEL_AND_ENDPOINT_REVIEW",
        "scope": "Conditional rank and code constraints on both 29-apex inventories with exactly 18 two-edge paths and otherwise even cycles; no complete fan partition, geometry, H3 proof, or official acceptance.",
        "author_code_imported_or_executed": False,
        "bindings": bindings,
        "method": "Tuple-vector Gaussian elimination; complete bounded enumeration of two-dimensional length-eight codes; vertex-edge incidence matrices; original graph-slack normalization; direct endpoint-collision checks.",
        "code_enumeration": {
            "admissible_nonzero_even_words": len(words), "distinct_two_dimensional_codes": len(codes),
            "nonzero_color_patterns": [{"counts": list(pattern), "codes": count} for pattern, count in sorted(frequencies.items())],
            "ordered_color_patterns": [list(v) for v in sorted(ordered_colors)],
            "hamming_ball_products": {"dimension_four": 144, "dimension_five": 288, "ambient_size": 256},
        },
        "ambient_space": {"full_fan_row_rank": 29, "parity_check_rank": 3, "explicit_ambient_basis_rank": 34,
                          "even_code_nonzero_weights": [4, 4, 8], "color_counts": example["color_counts"]},
        "endpoint_check": {"normalized_centered_paths": 17, "distinct_prefix_edges": 34,
                           "possible_final_centers": len(collisions), "all_force_duplicate_edge": True,
                           "longer_path_K4_counterexample_verified": True},
        "independent_per_apex_profiles": profiles,
        "review_note_sha256": sha256((HERE/"INDEPENDENT_BINARY_LABEL_REVIEW.md").read_bytes()).hexdigest(),
        "reviewer_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = review()
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    output = HERE/"INDEPENDENT_BINARY_LABEL_REVIEW.json"
    if args.emit:
        output.write_text(data)
    else:
        assert output.read_text() == data
    print(json.dumps({"status": result["status"], "codes": 1225,
                      "receipt_sha256": sha256(data.encode()).hexdigest()}))

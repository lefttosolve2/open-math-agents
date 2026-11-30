#!/usr/bin/env python3
"""Small exact checks for the binary-label assessment; no search for geometry."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                break
    return len(basis)


def dot(x, y):
    return (x & y).bit_count() % 2


def cycle(n, offset=0):
    return [(offset + i, offset + (i + 1) % n) for i in range(n)]


def paths(count, offset=0):
    return [(offset + 3 * j + i, offset + 3 * j + i + 1) for j in range(count) for i in range(2)]


def shape(edges):
    edges = [frozenset(e) for e in edges]
    assert len(set(edges)) == len(edges)
    deg = Counter(v for e in edges for v in e)
    assert max(deg.values()) <= 2
    adj = [{j for j, f in enumerate(edges) if i != j and e & f} for i, e in enumerate(edges)]
    triangles = 0
    for neighbors in adj:
        if len(neighbors) == 2:
            u, v = sorted(neighbors)
            triangles += v in adj[u]
    double = sum(i != j and j not in adj[i] and len(adj[i] & adj[j]) == 2
                 for i in range(len(edges)) for j in range(len(edges)))
    two_step = sum(i != j and j not in adj[i] and bool(adj[i] & adj[j])
                   for i in range(len(edges)) for j in range(len(edges)))
    one = sum(len(s) == 1 for s in adj)
    energy = len(edges) * (len(edges) - 1)
    adjacency = sum(map(len, adj))
    return {"edges": len(edges), "degree_two_vertices": sum(d == 2 for d in deg.values()),
            "energy": energy, "adjacency": adjacency, "two_step": two_step,
            "degree_one_triangle_vertices": one, "triangle_flags": triangles,
            "double_common_flags": double, "Phi": len(edges) - one - triangles - double,
            "clean_pair_capacity": (energy - adjacency - two_step) // 2}


def certificate():
    allowed = []
    for triple in product(range(9), repeat=3):
        if sum(triple) > 8:
            continue
        weights = [triple[0] + triple[2], triple[1] + triple[2], triple[0] + triple[1]]
        if all(w >= 4 and w % 2 == 0 for w in weights):
            allowed.append(triple)
    canonical = sorted(set(tuple(sorted(row)) for row in allowed))
    assert canonical == [(0, 4, 4), (1, 3, 3), (2, 2, 2), (2, 2, 4)]
    assert min(map(sum, allowed)) == 6
    assert 9 * 2 ** 4 <= 2 ** 8 < 9 * 2 ** 5
    assert 4 * 2 < 35 and 18 * 2 >= 35
    assert 17 * 2 + 1 == 35
    # Normalize the hypothetical cycle-free vertex to0 and its endpoint partner
    # to1. The other17 endpoint pairs are all centered at0. Every possible
    # center of the remaining two-edge path repeats an existing edge.
    centered_paths = [(i, 0, i + 1) for i in range(2, 36, 2)]
    used_edges = {frozenset((path[i], path[i + 1])) for path in centered_paths for i in range(2)}
    assert len(centered_paths) == 17 and len(used_edges) == 34
    forced_duplicates = []
    for z in range(2, 36):
        assert frozenset((0, z)) in used_edges
        forced_duplicates.append({"remaining_path": [0, z, 1], "repeated_edge": [0, z]})
    longer_paths = [[0, 1, 2, 3], [2, 0, 3, 1]]
    longer_edges = [frozenset((path[i], path[i + 1])) for path in longer_paths for i in range(3)]
    assert len(set(longer_edges)) == 6 and len(longer_edges) == 6
    assert Counter(v for path in longer_paths for v in (path[0], path[-1])) == Counter(range(4))
    all_mask = (1 << 37) - 1
    h1 = sum(1 << i for i in range(29, 33))
    h2 = sum(1 << i for i in range(33, 37))
    assert rank([all_mask, h1, h2]) == 3
    assert sorted(h.bit_count() for h in [h1, h2, h1 ^ h2]) == [4, 4, 8]
    full_rows = [all_mask ^ (1 << a) for a in range(29)]
    assert rank(full_rows) == 29
    assert all(dot(row, h) == 0 for row in full_rows for h in [all_mask, h1, h2])
    colors = Counter(((h1 >> i) & 1, (h2 >> i) & 1) for i in range(37))
    assert colors == Counter({(0, 0): 29, (1, 0): 4, (0, 1): 4})
    C36, C12, C6 = shape(cycle(36)), shape(cycle(12)), shape(cycle(6))
    old_special = [shape(paths(6)), shape(paths(6)), shape(cycle(6) + paths(3, 6)), shape(paths(3))]
    mixed = shape(cycle(10) + paths(1, 10))
    profiles = {}
    for k in range(3):
        old = {f: k * C36[f] + (49 - 3 * k) * C12[f] + sum(s[f] for s in old_special) for f in C36}
        new = {f: k * C36[f] + (34 - 3 * k) * C12[f] + 18 * mixed[f] + C6[f] for f in C36}
        assert old == new
        assert old["edges"] == 630 and old["degree_two_vertices"] == 612
        assert old["energy"] == 6894 + 864 * k and old["Phi"] == 594
        assert old["clean_pair_capacity"] == 2241 + 432 * k
        assert old["triangle_flags"] == old["double_common_flags"] == 0
        profiles[str(k)] = {"original": old, "regrouped": new, "original_path_fibers": 4,
                            "regrouped_path_fibers": 18}
    return {
        "scope": "Necessary code constraints on both29-apex profiles with18 two-edge paths; no coloring or geometry constructed",
        "code_bounds": {"exceptional_length": 8, "minimum_distance_for_eighteen_two_edge_paths": 4,
                        "even_nullspace_dimension_min": 2, "even_nullspace_dimension_max": 4,
                        "binary_cycle_rank_min": 32, "binary_cycle_rank_max": 34,
                        "additional_rank_beyond_full_fans_min": 3},
        "allowed_ordered_nonzero_color_counts": allowed,
        "allowed_counts_up_to_permutation": canonical,
        "explicit_ambient_example": {"parity_check_rows": [format(v, "037b") for v in [all_mask, h1, h2]],
                                     "ambient_dimension": 34, "full_row_rank": 29,
                                     "even_code_nonzero_weights": [4, 4, 8],
                                     "color_counts": {str(c): n for c, n in sorted(colors.items())}},
        "profile_comparison": profiles,
        "endpoint_partition_check": {"normalized_centered_paths": centered_paths,
                                     "all_forced_duplicate_edges": forced_duplicates,
                                     "longer_path_scope_counterexample_on_K4": longer_paths},
        "regrouping_status": "The quick four-fiber bound disappears, but the endpoint-once argument preserves minimum distance4 and rank32..34.",
        "remaining_boundary": "The ambient binary space is feasible; no simultaneous radius-fiber partition or GP37 realization is supplied or excluded.",
        "all_checks_passed": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = certificate()
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = Path(__file__).with_name("BINARY_LABEL_ASSESSMENT_CERTIFICATE.json")
    if args.emit:
        target.write_text(data)
    elif target.exists():
        assert target.read_text() == data
    print("PASS: four color-count patterns, explicit binary ambient space, code arithmetic, three exact regrouped profiles")
    print("Both checked profiles require binary cycle rank32..34; no general endpoint contradiction follows.")

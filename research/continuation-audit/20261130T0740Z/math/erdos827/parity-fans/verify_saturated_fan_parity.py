#!/usr/bin/env python3
"""Exact finite checks for the ordinary cross-apex parity proof.

This is not a Lean proof and does not construct simultaneous geometric fans.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json


def binary_rank(rows):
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


def dot(a, b):
    return (a & b).bit_count() % 2


def cycle_edges(length, offset=0):
    return [(offset + i, offset + (i + 1) % length) for i in range(length)]


def path_edges(count, offset=0):
    return [(offset + 3 * j + i, offset + 3 * j + i + 1)
            for j in range(count) for i in range(2)]


def inspect_fan(edges):
    edges = [frozenset(e) for e in edges]
    deg = Counter(v for e in edges for v in e)
    adj = [{j for j, f in enumerate(edges) if j != i and e & f} for i, e in enumerate(edges)]
    triangle_flags = 0
    for neighbors in adj:
        if len(neighbors) == 2:
            a, b = sorted(neighbors)
            triangle_flags += b in adj[a]
    double_common = sum(i != j and j not in adj[i] and len(adj[i] & adj[j]) == 2
                        for i in range(len(edges)) for j in range(len(edges)))
    two_step = sum(i != j and j not in adj[i] and bool(adj[i] & adj[j])
                   for i in range(len(edges)) for j in range(len(edges)))
    degree_one = sum(len(neighbors) == 1 for neighbors in adj)
    phi = len(edges) - degree_one - triangle_flags - double_common
    point_adj = defaultdict(set)
    for e in edges:
        a, b = sorted(e)
        point_adj[a].add(b)
        point_adj[b].add(a)
    unseen = set(point_adj)
    component_sizes = []
    while unseen:
        seed = unseen.pop()
        reached, stack = {seed}, [seed]
        while stack:
            for v in point_adj[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    reached.add(v)
                    stack.append(v)
        component_sizes.append(len(reached))
    return {
        "vertices": len(deg), "edges": len(edges), "degree_two_vertices": sum(d == 2 for d in deg.values()),
        "energy": len(edges) * (len(edges) - 1), "ordered_adjacency_mass": sum(map(len, adj)),
        "degree_one_triangle_vertices": degree_one, "triangle_flags": triangle_flags,
        "double_common_flags": double_common, "ordered_two_step_mass": two_step, "Phi": phi,
        "component_sizes": sorted(component_sizes), "all_even_components": all(n % 2 == 0 for n in component_sizes),
        "edge_list": [sorted(e) for e in edges],
    }


def certificate():
    n = 37
    all_mask = (1 << n) - 1
    rows = [all_mask ^ (1 << a) for a in range(n)]
    ranks = []
    for count in range(n + 1):
        rank = binary_rank(rows[:count])
        assert rank == min(count, n - 1)
        ranks.append({"distinct_apices": count, "rank_over_F2": rank})
    # Any subset of the same size is carried to this canonical one by relabeling.
    assert ranks[35]["rank_over_F2"] > 37 - 3
    A = set(range(34))
    B = set(range(34, 37))
    A_mask = (1 << 34) - 1
    apex_matrix = [row & A_mask for row in rows[:34]]
    assert binary_rank(apex_matrix) == 34
    for i in range(34):
        for j in range(34):
            assert dot(apex_matrix[i], apex_matrix[j]) == int(i == j)
    kernel = [A_mask | (1 << b) for b in sorted(B)]
    assert binary_rank(kernel) == 3
    assert all(dot(row, v) == 0 for row in rows[:34] for v in kernel)
    assert kernel[0] ^ kernel[1] ^ kernel[2] == all_mask
    parity_cases = []
    for parity_A in [0, 1]:
        for mask_B in range(8):
            bits_B = [(mask_B >> i) & 1 for i in range(3)]
            orthogonal = all((parity_A + bit) % 2 == 0 for bit in bits_B)
            assert orthogonal == (bits_B == [parity_A] * 3)
            parity_cases.append({"support_parity_on_A": parity_A, "exceptional_support_bits": bits_B,
                                 "belongs_to_rowspace": orthogonal})
    # The three potential fourth points of a parallelogram on an affinely
    # independent triple, recorded as formal coefficients of (u,v,w).
    completions = [(1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    midpoint_rows = []
    for i, j in combinations(range(3), 2):
        total = [completions[i][k] + completions[j][k] for k in range(3)]
        assert sorted(total) == [0, 0, 2]
        midpoint_rows.append({"completion_indices": [i, j], "coefficient_sum": total,
                              "midpoint_original_index": total.index(2)})
    even = inspect_fan(cycle_edges(36))
    odd = inspect_fan(cycle_edges(5) + cycle_edges(31, 5))
    ignored = {"component_sizes", "all_even_components", "edge_list"}
    count_fields = sorted(set(even) - ignored)
    assert all(even[key] == odd[key] for key in count_fields)
    assert even["all_even_components"] and not odd["all_even_components"]
    assert even["vertices"] == even["edges"] == even["degree_two_vertices"] == 36
    assert even["triangle_flags"] == even["double_common_flags"] == 0
    assert even["Phi"] == 36
    special = [inspect_fan(path_edges(6)), inspect_fan(path_edges(6)),
               inspect_fan(cycle_edges(6) + path_edges(3, 6)), inspect_fan(path_edges(3))]
    C12 = inspect_fan(cycle_edges(12))
    profile_fields = ["edges", "degree_two_vertices", "energy", "ordered_adjacency_mass",
                      "degree_one_triangle_vertices", "triangle_flags", "double_common_flags",
                      "ordered_two_step_mass", "Phi"]
    profiles = {}
    for k in range(3):
        counts = {f: k * even[f] + (49 - 3 * k) * C12[f] + sum(s[f] for s in special)
                  for f in profile_fields}
        counts["dense_count"] = k
        counts["clean_pair_capacity"] = (counts["energy"] - counts["ordered_adjacency_mass"]
                                          - counts["ordered_two_step_mass"]) // 2
        assert counts["edges"] == 630 and counts["degree_two_vertices"] == 612
        assert counts["Phi"] == 594 and counts["energy"] == 6894 + 864 * k
        assert counts["clean_pair_capacity"] == 2241 + 432 * k
        profiles[str(k)] = counts
    distributions = {"original": {"0": 0, "1": 16, "2": 21},
                     "redistributed": {"0": 8, "1": 0, "2": 29}}
    global_profiles = {}
    for name, distribution in distributions.items():
        assert sum(distribution.values()) == 37
        global_profiles[name] = {f: sum(distribution[k] * profiles[k][f] for k in distribution)
                                 for f in profiles["0"]}
    assert global_profiles["original"] == global_profiles["redistributed"]
    assert global_profiles["redistributed"]["dense_count"] == 58
    assert global_profiles["redistributed"]["clean_pair_capacity"] == 107973
    allocations = {"original_E": [1924] + [2241] * 7 + [3105] * 29,
                   "shifted_E": [2016] + [2241] * 7 + [3105] * 29}
    assert sum(allocations["original_E"]) == 107656
    assert sum(allocations["shifted_E"]) == 107748
    assert all(value <= (2241 if i < 8 else 3105) for row in allocations.values()
               for i, value in enumerate(row))
    return {
        "scope": "Exact linear-algebra and individual-graph checks for the ordinary GP37 parity lemma",
        "results": {"maximum_all_even_saturated_apices": 34, "maximum_all_C4_saturated_apices": 33,
                    "exceptional_points_at_34": 3,
                    "K58_all_even_conditional_excess": 42 - 34,
                    "K58_all_C4_conditional_excess": 42 - 33},
        "canonical_mod2_rows": [format(r, "037b") for r in rows], "rank_checks": ranks,
        "equality_case": {"A_labels": sorted(A), "B_labels": sorted(B),
                          "apex_submatrix_rank": 34, "apex_submatrix_is_own_inverse": True,
                          "kernel_basis": [format(v, "037b") for v in kernel],
                          "all_support_parity_cases": parity_cases},
        "parallelogram_completions": completions, "completion_midpoint_checks": midpoint_rows,
        "local_inventory_comparison": {"all_even_fan": even, "odd_component_fan": odd,
                                       "unchanged_count_fields": count_fields},
        "redistributed_even_inventory": {"per_apex_profiles": profiles, "apex_distributions": distributions,
                                         "global_counts": global_profiles, "clean_five_allocations": allocations,
                                         "saturated_apex_support_counts": {"original": 37, "redistributed": 29},
                                         "scope": "same aggregate counts only; no simultaneous labeled or geometric realization"},
        "not_claimed": ["all saturated fans are even", "every aggregate inventory is impossible",
                        "a simultaneous coloring realizing the odd replacement", "closure of H3"],
        "all_checks_passed": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = certificate()
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = Path(__file__).with_name("SATURATED_FAN_PARITY_CERTIFICATE.json")
    if args.emit:
        target.write_text(data)
    elif target.exists():
        assert target.read_text() == data
    print("PASS: F2 ranks0..37, odd-determinant minor, exceptional support kernel, midpoint identities, cycle inventory comparison")
    print("Ordinary GP37 constraints: <=34 all-even saturated apices; <=33 all-C4 saturated apices. H3 remains open.")

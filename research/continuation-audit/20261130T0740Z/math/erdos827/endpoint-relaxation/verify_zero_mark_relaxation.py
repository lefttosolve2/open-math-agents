#!/usr/bin/env python3
"""Exact feasibility certificate for a stated numerical relaxation of GP37.

No point set, global triangle colouring, or simultaneous fan decomposition is
constructed. Every assertion below is an integer/rational equality, inequality,
or a finite computation on an individual abstract fan shape.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json


def rat(x):
    x = Q(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def cycle(n, offset=0):
    return [(offset + i, offset + (i + 1) % n) for i in range(n)]


def paths(count, offset=0):
    # Each component has two edges and three vertices.
    return [(offset + 3 * j + i, offset + 3 * j + i + 1)
            for j in range(count) for i in range(2)]


def inspect_shape(edges):
    edges = [frozenset(e) for e in edges]
    assert len(set(edges)) == len(edges)
    assert all(len(e) == 2 and min(e) >= 0 and max(e) < 36 for e in edges)
    deg = Counter(v for e in edges for v in e)
    assert max(deg.values()) <= 2
    adj = [{j for j, f in enumerate(edges) if j != i and e & f}
           for i, e in enumerate(edges)]
    assert all(len(s) <= 2 for s in adj)
    triangle_flags = sum(len(s) == 2 and next(iter(s - {min(s)})) in adj[min(s)]
                         for s in adj)
    double_common = sum(i != j and j not in adj[i] and len(adj[i] & adj[j]) == 2
                        for i in range(len(edges)) for j in range(len(edges)))
    two_step = sum(i != j and j not in adj[i] and bool(adj[i] & adj[j])
                   for i in range(len(edges)) for j in range(len(edges)))
    degree_one = sum(len(s) == 1 for s in adj)
    phi = len(edges) - degree_one - triangle_flags - double_common
    adjacency_mass = sum(map(len, adj))
    assert adjacency_mass + phi == len(edges) + triangle_flags + two_step
    return {
        "edges": len(edges), "degree_two_fan_vertices": sum(v == 2 for v in deg.values()),
        "degree_one_fan_vertices": sum(v == 1 for v in deg.values()),
        "energy": len(edges) * (len(edges) - 1),
        "adjacency_mass": adjacency_mass, "degree_one_triangle_vertices": degree_one,
        "triangle_flags": triangle_flags, "double_common_flags": double_common,
        "two_step_ordered_pairs": two_step, "phi": phi,
        "clean_pair_capacity": (len(edges) * (len(edges) - 1) - adjacency_mass - two_step) // 2,
        "edge_list": [sorted(e) for e in edges],
    }


def certificate():
    shapes = {
        "C36": inspect_shape(cycle(36)),
        "C12": inspect_shape(cycle(12)),
        "six_two_edge_paths": inspect_shape(paths(6)),
        "C6_plus_three_two_edge_paths": inspect_shape(cycle(6) + paths(3, 6)),
        "three_two_edge_paths": inspect_shape(paths(3)),
    }
    numerical_fields = [k for k in shapes["C36"] if k != "edge_list"]
    profiles = {}
    for k in (1, 2):
        multiplicities = {"C36": k, "C12": 49 - 3 * k,
                          "six_two_edge_paths": 2,
                          "C6_plus_three_two_edge_paths": 1,
                          "three_two_edge_paths": 1}
        aggregate = {field: sum(m * shapes[name][field] for name, m in multiplicities.items())
                     for field in numerical_fields}
        assert aggregate["edges"] == 630
        assert aggregate["degree_two_fan_vertices"] == 612
        assert aggregate["degree_one_fan_vertices"] == 36
        assert aggregate["degree_one_triangle_vertices"] == 36
        assert aggregate["phi"] == 594
        assert aggregate["triangle_flags"] == aggregate["double_common_flags"] == 0
        aggregate["dense_count"] = k
        aggregate["dense_excess"] = 864 * k
        aggregate["packing_slack"] = 6894 + 864 * k - aggregate["energy"]
        assert aggregate["packing_slack"] == 0
        profiles[str(k)] = {"multiplicities": multiplicities, "aggregates": aggregate}

    # Sixteen apices have one saturated fan; twenty-one have two.
    apex_profile_counts = {"1": 16, "2": 21}
    totals = {field: sum(apex_profile_counts[k] * profiles[k]["aggregates"][field]
                         for k in apex_profile_counts)
              for field in profiles["1"]["aggregates"]}
    K, F, delta, x, y, C, B, W, P, P4 = 58, 0, 0, 0, 0, 0, 0, 0, 0, 0
    A, d, E1, H, Phi, hull = 22644, 11322, 305190, 1429, 21978, 3
    M = [107656, 316116, 5, 1085, 930, 10105]
    extension_histogram = {5: 1332, 6: 6438}
    U = sum(comb(n, 2) + 15 - 5 * n for n, count in extension_histogram.items()
            for _ in range(count))
    g = sum((6 - n) * count for n, count in extension_histogram.items())
    V, T = 3 * M[2] + 4 * M[3] + 3 * M[4], 3 * M[2] + 6 * M[3] + 6 * M[4]
    Qhigh = sum(max(n - 6, 0) * count for n, count in extension_histogram.items())
    old_high = sum((n - 5) * count for n, count in extension_histogram.items() if n >= 7)
    pair_high = sum(comb(n, 2) * max(n - 6, 0) * count for n, count in extension_histogram.items())
    block_order, K7_components = 7595, 1085
    N4, N5, R = A // 2, (E1 - 2 * A) // 2, 864 * K - 46620
    checks = []

    def eq(name, lhs, rhs, source):
        assert lhs == rhs, (name, lhs, rhs)
        checks.append({"name": name, "relation": "=", "lhs": rat(lhs), "rhs": rat(rhs),
                       "source": source})

    def le(name, lhs, rhs, source):
        assert lhs <= rhs, (name, lhs, rhs)
        checks.append({"name": name, "relation": "<=", "lhs": rat(lhs), "rhs": rat(rhs),
                       "slack": rat(rhs - lhs), "source": source})

    eq("apex count", sum(apex_profile_counts.values()), 37, "fan inventory")
    eq("fan edge mass", totals["edges"], 3 * comb(37, 3), "fan inventory")
    eq("dense count", totals["dense_count"], K, "fan inventory")
    eq("fan energy", totals["energy"], E1, "fan inventory")
    eq("degree-two fan vertex count", totals["degree_two_fan_vertices"], A, "fan inventory")
    eq("ordered shared-chord adjacency", totals["adjacency_mass"], 2 * A, "fan inventory")
    eq("exact source graph slack", totals["phi"], Phi, "source_phi_partition")
    eq("zero triangle flags", totals["triangle_flags"], 12 * y, "source_phi_partition")
    eq("zero double-common flags", totals["double_common_flags"], B, "source_phi_partition")
    eq("source degree/slack identity", 2 * A + Phi, 23310 + 12 * y + totals["two_step_ordered_pairs"],
       "source_degree_identity")
    eq("source slack partition", Phi + totals["degree_one_triangle_vertices"] + 12 * y + B,
       23310, "source_phi_partition")
    eq("packing identity", E1 + F, 255078 + 864 * K, "PACKING_RESIDUAL (2)")
    eq("chord profile", A, comb(37, 2) * 2 * 17, "PACKING_RESIDUAL section 9")
    eq("third-point chord profile", 2 * 17 + 1, 35, "PACKING_RESIDUAL section 9")
    eq("chord deficit", A + delta, 22644, "PACKING_RESIDUAL (1)")
    eq("four-set collision identity", A, 2 * d + 2 * x + 10 * y, "PACKING_RESIDUAL (1)")
    eq("shared-apex pair identity", E1, 4 * N4 + 2 * N5, "shared-edge counting identity")
    eq("triple histogram size", sum(extension_histogram.values()), comb(37, 3), "PACKING_RESIDUAL (10)")
    eq("triple containment mass", sum(n * count for n, count in extension_histogram.items()), 4 * d,
       "PACKING_RESIDUAL (10)")
    eq("five-set histogram size", sum(M), comb(37, 5), "PACKING_RESIDUAL (10)")
    eq("five-set containment mass", sum(j * M[j] for j in range(6)), 33 * d, "PACKING_RESIDUAL (10)")
    eq("exact pair-shadow identity", sum(comb(n, 2) * count for n, count in extension_histogram.items()),
       sum(comb(j, 2) * M[j] for j in range(6)), "PACKING_RESIDUAL (11)")
    eq("shadow slack definition", H, M[0] + 25 * d - 389277, "PACKING_RESIDUAL (2)")
    eq("shadow slack identity", 5 * H, 2 * U + V, "PACKING_RESIDUAL (13)")
    eq("link path count", T, sum(comb(j, 2) * (5 - j) * M[j] for j in range(6)), "GP_SHADOW_K57 section 1")
    eq("extension deficit", g, 1332 + 4 * x + 2 * delta + 20 * y, "GP_SHADOW_K58 section 4")
    eq("block orders are seven times components", block_order, 7 * K7_components, "chosen scalar block data")
    le("original excess hypothesis", 23310 + 21 * delta, totals["dense_excess"], "registered H3")
    le("original hull hypothesis", 38 * hull, 222 + delta, "registered H3")
    le("original weighted-link hypothesis", 778554, 46 * d + E1, "registered H3")
    le("original fan hypothesis", E1 + 18 * delta, 803862, "registered H3")
    le("actual retained vertex budget", 2 * M[0] + 4 * A + Phi, E1 + 23310 + 12 * y,
       "PACKING_RESIDUAL (3)")
    le("retained graph profile", 21978, Phi + 2 * delta + 12 * y + B, "CONIC_INCIDENCE (1) derivation")
    le("retained budget before eliminating Phi", 24642 + F + 2 * H + 21 * delta + 50 * x + 238 * y + Phi,
       864 * K, "PACKING_RESIDUAL (4)")
    le("retained conic budget", 46620 + F + 19 * delta + 50 * x + 226 * y + 2 * H,
       864 * K + B, "CONIC_INCIDENCE (1)")
    le("arbitrary-family shadow refinement", 9 * g, 1750 * H, "PACKING_RESIDUAL (19)")
    le("K57 link cover", 23310, 7 * K7_components + T + 3 * g + 3 * old_high, "GP_SHADOW_K57 (2)")
    le("K57 K7 charge", 36 * K7_components, 12 * M[3] + 28 * M[4] + Q(1, 2) * pair_high,
       "GP_SHADOW_K57 (3)")
    le("K57 mixed shadow bound", 23310, 3 * g + Q(85, 4) * H - Q(26, 3) * M[3], "GP_SHADOW_K57 (4)")
    le("K58 link cover", 23310, 3 * g + 3 * Qhigh + T + block_order, "GP_SHADOW_K58 (2)")
    le("K58 first block bound", block_order, Q(7, 36) * (28 * M[4] + 12 * M[3] + Q(1, 2) * pair_high),
       "GP_SHADOW_K58 (3)")
    le("K58 second block bound", block_order, 7 * (M[3] + 2 * x), "GP_SHADOW_K58 (4)")
    le("K58 combined block bound", 23310, 3 * g + 7 * x + Q(44, 3) * H - Q(22, 21) * M[3],
       "GP_SHADOW_K58 (5)")
    le("unconditional conic bound", B, 132 * x, "GEOMETRIC_FLAG_CAP")
    le("mixed conic bound", B, 8 * x + Q(3, 8) * V, "MIXED_FIVE_FLAG_BUDGET (1)")
    le("K57 conic bound", B, 48 * x + Q(1, 5) * M[3], "GP_SHADOW_K57 (5)")
    le("K58 conic bound", B, 47 * x + Q(1, 7) * M[3], "GP_SHADOW_K58 (6)")
    le("mixed-conic retained budget", 46620 + F + 19 * delta + 42 * x + 226 * y + Q(4, 5) * U + Q(1, 40) * V,
       864 * K, "MIXED_FIVE_FLAG_BUDGET (5)")
    le("retained K58 endpoint", 9 * x + 400 * delta + 4792 * y + 22 * F, 18882, "K58_ENDPOINT (1)")
    le("partial dense charge", 53 * 0, F, "PACKING_RESIDUAL (22)")
    le("saturated-fan lower bound", 42, K, "K58_ENDPOINT")
    le("triangle mark count", W, comb(y, 2), "TWO_RADIUS_SIX_CYCLE_EXCLUSION")
    le("triangle marked energy", P, 32 * W, "TWO_RADIUS_SIX_CYCLE_EXCLUSION")
    le("upper marked multiplicity", P, 4 * N4 + 4 * N5, "MULTIPLICITY_AND_FOUR_CYCLE_FOLLOWUP (1)")
    eq("no four-cycle marks", P4, 0, "C=0 in the individual fan inventory")
    le("all-five collision coverage", comb(37, 5), 33 * N4 + N5, "corrected five-set collision count")
    le("proper collisions cover clean five-sets", M[0], N5, "no-rainbow branch")
    clean_apex_counts = [2356] + [2673] * 15 + [3105] * 21
    eq("clean-five witness allocation", sum(clean_apex_counts), M[0], "chosen apex-wise scalar allocation")
    for i, value in enumerate(clean_apex_counts):
        k = "1" if i < 16 else "2"
        le(f"apex {i}: clean-pair budget", value, profiles[k]["aggregates"]["clean_pair_capacity"],
           "individual fan inventory and retained vertex budget")
    assert all(int(v) >= 0 for v in M)
    assert all(0 <= n <= 34 for n in extension_histogram)
    assert delta % 2 == 0 and B == 4 * C
    assert apex_profile_counts["2"] > 0
    return {
        "scope": "Exact feasible point of the explicitly listed numerical relaxation only",
        "not_constructed": ["GP37 point set", "global colouring of triples", "family of bad four-sets",
                            "simultaneous labeled fan decomposition", "actual link graphs"],
        "scalar_values": {"K": K, "F": F, "delta": delta, "x_d22": x, "y_d4": y, "C": C, "B": B,
                          "W": W, "P": P, "P4": P4, "A": A, "d": d, "E1": E1, "H": H, "Phi": Phi,
                          "hull": hull, "g": g, "U": U, "V": V, "T": T, "N4": N4, "N5": N5,
                          "R": R, "block_order": block_order, "K7_components": K7_components},
        "triple_extension_histogram": extension_histogram, "five_face_histogram_M0_through_M5": M,
        "apex_profile_counts": apex_profile_counts, "individual_shapes": shapes,
        "apex_profiles": profiles, "global_fan_totals": totals,
        "clean_five_apex_allocation": clean_apex_counts,
        "checks": checks, "check_count": len(checks), "all_passed": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true", help="write the reproducible certificate next to this script")
    args = parser.parse_args()
    result = certificate()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = Path(__file__).with_name("ZERO_MARK_RELAXATION_CERTIFICATE.json")
    if args.emit:
        target.write_text(encoded)
    elif target.exists():
        assert target.read_text() == encoded, "certificate differs from exact recomputation"
    print(f"PASS: {result['check_count']} exact scalar checks and five individual graph shapes")
    print("Scope: a numerical relaxation; no geometric configuration or global colouring is constructed.")

#!/usr/bin/env python3
"""Independent, standard-library replay of the frozen scalar relaxation.

Author Python is neither imported nor executed.  Edge lists are input data;
incidence matrices, line-graph products, graph components, exact moments, and
every displayed scalar row are recomputed.  The original source definition of
Phi is used, not its rearranged partition identity.  No geometric or common
coloring realization is asserted.  Run with --write to create this review's
receipt; without it, compare the deterministic receipt with the saved one.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1, sha256
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json


EXPECTED = {
    "ZERO_MARK_ENDPOINT_RELAXATION.md": "583cb4235c5ee4aab54ced8d0ae9e5fa662562a5e42a7d398800ae6b2c215a8e",
    "verify_zero_mark_relaxation.py": "10d07ae14f221e183b214b374582c58e398b47601bb5dbfd260865e92e4ea221",
    "ZERO_MARK_RELAXATION_CERTIFICATE.json": "a4bb0024481728f1dfd520aca368319cb58fd082938f9a28297ff695d049e6e8",
    "SOURCE_MANIFEST.json": "c3ad1021a3cc58f7a8e77744d7b1df5d90b16fce6b5f0adeac61949b9f4cf4e8",
    "AUTHOR_MANIFEST.json": "36b126a52ce086fe7d10118086fd5afd0a695a42eb236d54c63eb635e6a68ed4",
    "REVIEW_SOURCE_BINDINGS.json": "529e21502cf53b5b30155183c21943916c5f215b0fd68691a0b5c15e5e28e6a6",
}


def identity(path, relative):
    data = path.read_bytes()
    return {"file": relative, "bytes": len(data), "sha256": sha256(data).hexdigest()}


def inspect_edges(record):
    edges = tuple(tuple(e) for e in record["edge_list"])
    assert all(len(e) == 2 and 0 <= e[0] < e[1] < 36 for e in edges)
    assert len(set(edges)) == len(edges)
    m = len(edges)
    incidence = [[int(v in edge) for edge in edges] for v in range(36)]
    fan_degrees = list(map(sum, incidence))
    assert max(fan_degrees) <= 2
    # Components are reconstructed from the input edge set, including isolates.
    fan_adj = [[False] * 36 for _ in range(36)]
    for u, v in edges:
        fan_adj[u][v] = fan_adj[v][u] = True
    unseen = set(range(36))
    components = Counter()
    while unseen:
        component = {min(unseen)}
        queue = list(component)
        while queue:
            u = queue.pop()
            for v in range(36):
                if fan_adj[u][v] and v not in component:
                    component.add(v)
                    queue.append(v)
        unseen -= component
        component_edges = sum(fan_degrees[v] for v in component) // 2
        if component_edges:
            cycle = all(fan_degrees[v] == 2 for v in component)
            assert component_edges == len(component) - (not cycle)
            components[("C" if cycle else "P") + str(len(component))] += 1
    # Off-diagonal part of incidence transpose times incidence is the line graph.
    adjacency = [[int(i != j and sum(incidence[v][i] * incidence[v][j]
                                     for v in range(36)) > 0)
                  for j in range(m)] for i in range(m)]
    degree = list(map(sum, adjacency))
    assert max(degree) <= 2
    common = [[sum(adjacency[i][k] * adjacency[k][j] for k in range(m))
               for j in range(m)] for i in range(m)]
    two_step_pairs = [(i, j) for i in range(m) for j in range(m)
                      if i != j and not adjacency[i][j] and common[i][j]]
    middle = sum(any(adjacency[v][i] and adjacency[v][j] and not adjacency[i][j]
                     for i, j in combinations(range(m), 2)) for v in range(m))
    isolated = degree.count(0)
    two_step = len(two_step_pairs)
    assert two_step >= middle  # Nat subtraction in the original Lean definition.
    phi = two_step - middle + isolated
    triangle_flags = sum(degree[v] >= 2 and not any(
        adjacency[v][i] and adjacency[v][j] and not adjacency[i][j]
        for i, j in combinations(range(m), 2)) for v in range(m))
    double_common = sum(common[i][j] == 2 for i, j in two_step_pairs)
    capacity = sum(not adjacency[i][j] and common[i][j] == 0
                   for i, j in combinations(range(m), 2))
    result = {
        "edges": m,
        "degree_two_fan_vertices": fan_degrees.count(2),
        "degree_one_fan_vertices": fan_degrees.count(1),
        "energy": 2 * comb(m, 2),
        "adjacency_mass": sum(degree),
        "degree_one_triangle_vertices": degree.count(1),
        "triangle_flags": triangle_flags,
        "double_common_flags": double_common,
        "two_step_ordered_pairs": two_step,
        "phi": phi,
        "clean_pair_capacity": capacity,
    }
    assert result == {k: v for k, v in record.items() if k != "edge_list"}
    assert phi + degree.count(1) + triangle_flags + double_common == m
    assert sum(degree) + phi == m + triangle_flags + two_step
    assert 2 * capacity + sum(degree) + two_step == 2 * comb(m, 2)
    return result, {"components": dict(sorted(components.items())),
                    "two_step_pairs": two_step, "open_middles": middle,
                    "isolated_line_vertices": isolated, "phi_from_definition": phi}


def replay(base):
    inputs = []
    for name, expected in EXPECTED.items():
        row = identity(base / name, name)
        assert row["sha256"] == expected, (name, row)
        inputs.append(row)
    authored = json.loads((base / "AUTHOR_MANIFEST.json").read_text())
    for row in authored["files"]:
        assert identity(base / row["file"], row["file"]) == row
    manifest = json.loads((base / "SOURCE_MANIFEST.json").read_text())
    binding = json.loads((base / "REVIEW_SOURCE_BINDINGS.json").read_text())
    assert len(binding["sources"]) == len(manifest["sources"]) == 12
    source_checks = []
    for copied, original in zip(binding["sources"], manifest["sources"]):
        data = (base / copied["file"]).read_bytes()
        assert len(data) == copied["bytes"] == original["bytes"]
        assert sha256(data).hexdigest() == copied["sha256"] == original["sha256"]
        blob = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert blob == copied["git_blob_sha1"]
        expected_blob = original.get("git_blob_sha1", original.get("git_blob"))
        if expected_blob:
            assert expected_blob == blob
        assert copied["author_local_path"] == original["local_path"]
        source_checks.append(copied)
    c = json.loads((base / "ZERO_MARK_RELAXATION_CERTIFICATE.json").read_text())
    shapes, graph_details = {}, {}
    for name, value in c["individual_shapes"].items():
        shapes[name], graph_details[name] = inspect_edges(value)
    required_components = {
        "C36": {"C36": 1}, "C12": {"C12": 1},
        "six_two_edge_paths": {"P3": 6},
        "C6_plus_three_two_edge_paths": {"C6": 1, "P3": 3},
        "three_two_edge_paths": {"P3": 3},
    }
    assert {k: v["components"] for k, v in graph_details.items()} == required_components
    profiles, packing = {}, {}
    for k in (1, 2):
        multiplicity = {"C36": k, "C12": 49 - 3 * k, "six_two_edge_paths": 2,
                        "C6_plus_three_two_edge_paths": 1, "three_two_edge_paths": 1}
        assert c["apex_profiles"][str(k)]["multiplicities"] == multiplicity
        totals = {field: sum(multiplicity[name] * shapes[name][field] for name in shapes)
                  for field in shapes["C36"]}
        masses = [shapes[name]["edges"] for name in shapes for _ in range(multiplicity[name])]
        dense = [m for m in masses if m >= 13]
        thin = [m for m in masses if m <= 12]
        Qthin = sum(m * (12 - m) for m in thin)
        Ldense = sum((36 - m) * (m + 24) for m in dense)
        totals.update(dense_count=len(dense), dense_excess=sum(m * (m - 12) for m in dense),
                      packing_slack=Qthin + Ldense - 36)
        assert totals == c["apex_profiles"][str(k)]["aggregates"]
        assert (totals["edges"], totals["phi"], totals["clean_pair_capacity"]) == (
            630, 594, 2673 if k == 1 else 3105)
        assert (Qthin, Ldense, totals["packing_slack"]) == (36, 0, 0)
        profiles[str(k)] = totals
        packing[str(k)] = {"thin_loss": Qthin, "dense_loss": Ldense, "partial_dense": 0,
                           "saturated_dense": len(dense), "F_a": Qthin + Ldense - 36}
    assert c["apex_profile_counts"] == {"1": 16, "2": 21}
    global_counts = {f: 16 * profiles["1"][f] + 21 * profiles["2"][f] for f in profiles["1"]}
    assert global_counts == c["global_fan_totals"]
    s = c["scalar_values"]
    K, F, delta, x, y = (s[v] for v in ("K", "F", "delta", "x_d22", "y_d4"))
    A, d, energy, H, phi = (s[v] for v in ("A", "d", "E1", "H", "Phi"))
    B, C, W, P, P4, N4, N5 = (s[v] for v in ("B", "C", "W", "P", "P4", "N4", "N5"))
    assert (K, A, d, energy, H, phi) == (58, 22644, 11322, 305190, 1429, 21978)
    assert (F, delta, x, y, B, C, W, P, P4) == (0,) * 9
    assert all(isinstance(v, int) and v >= 0 for v in s.values())
    assert delta % 2 == 0 and B == 4 * C and s["hull"] == 3
    M = c["five_face_histogram_M0_through_M5"]
    extension = {int(n): count for n, count in c["triple_extension_histogram"].items()}
    assert M == [107656, 316116, 5, 1085, 930, 10105]
    assert extension == {5: 1332, 6: 6438}
    assert all(0 <= n <= 34 and count >= 0 for n, count in extension.items())
    U = sum(count * (n - 5) * (n - 6) // 2 for n, count in extension.items())
    V = sum((5 * j - 2 * comb(j, 2) - 5 * (j > 0)) * M[j] for j in range(6))
    g = sum((6 - n) * count for n, count in extension.items())
    T = sum(comb(j, 2) * (5 - j) * M[j] for j in range(6))
    assert (U, V, g, T) == (s["U"], s["V"], s["g"], s["T"])
    high = sum(max(n - 6, 0) * count for n, count in extension.items())
    old_high = sum((n - 5) * count for n, count in extension.items() if n >= 7)
    pair_high = sum(comb(n, 2) * max(n - 6, 0) * count for n, count in extension.items())
    assert high == old_high == pair_high == 0
    S, blocks = s["block_order"], s["K7_components"]
    assert s["R"] == 864 * K - 46620 == 3492
    # Independently evaluated left and right sides, indexed by the author labels
    # solely to compare the frozen certificate without executing author code.
    rows = {}

    def row(name, lhs, relation, rhs):
        assert name not in rows
        lhs, rhs = Q(lhs), Q(rhs)
        assert (lhs == rhs if relation == "=" else lhs <= rhs), (name, lhs, rhs)
        rows[name] = (lhs, relation, rhs)

    equalities = [
        ("apex count", 16 + 21, 37),
        ("fan edge mass", global_counts["edges"], 3 * comb(37, 3)),
        ("dense count", global_counts["dense_count"], K),
        ("fan energy", global_counts["energy"], energy),
        ("degree-two fan vertex count", global_counts["degree_two_fan_vertices"], A),
        ("ordered shared-chord adjacency", global_counts["adjacency_mass"], 2 * A),
        ("exact source graph slack", global_counts["phi"], phi),
        ("zero triangle flags", global_counts["triangle_flags"], 12 * y),
        ("zero double-common flags", global_counts["double_common_flags"], B),
        ("source degree/slack identity", 2 * A + phi, 23310 + 12 * y + global_counts["two_step_ordered_pairs"]),
        ("source slack partition", phi + global_counts["degree_one_triangle_vertices"] + 12 * y + B, 23310),
        ("packing identity", energy + F, 255078 + 864 * K),
        ("chord profile", A, comb(37, 2) * 34),
        ("third-point chord profile", 17 * 2 + 1, 37 - 2),
        ("chord deficit", A + delta, 22644),
        ("four-set collision identity", A, 2 * d + 2 * x + 10 * y),
        ("shared-apex pair identity", energy, 4 * N4 + 2 * N5),
        ("triple histogram size", sum(extension.values()), comb(37, 3)),
        ("triple containment mass", sum(n * count for n, count in extension.items()), 4 * d),
        ("five-set histogram size", sum(M), comb(37, 5)),
        ("five-set containment mass", sum(j * M[j] for j in range(6)), 33 * d),
        ("exact pair-shadow identity", sum(comb(n, 2) * count for n, count in extension.items()), sum(comb(j, 2) * M[j] for j in range(6))),
        ("shadow slack definition", H, M[0] + 25 * d - 389277),
        ("shadow slack identity", 5 * H, 2 * U + V),
        ("link path count", T, 3 * M[2] + 6 * M[3] + 6 * M[4]),
        ("extension deficit", g, 1332 + 4 * x + 2 * delta + 20 * y),
        ("block orders are seven times components", S, 7 * blocks),
        ("no four-cycle marks", P4, 0),
    ]
    inequalities = [
        ("original excess hypothesis", 23310 + 21 * delta, global_counts["dense_excess"]),
        ("original hull hypothesis", 38 * s["hull"], 222 + delta),
        ("original weighted-link hypothesis", 778554, 46 * d + energy),
        ("original fan hypothesis", energy + 18 * delta, 803862),
        ("actual retained vertex budget", 2 * M[0] + 4 * A + phi, energy + 23310 + 12 * y),
        ("retained graph profile", 21978, phi + 2 * delta + 12 * y + B),
        ("retained budget before eliminating Phi", 24642 + F + 2 * H + 21 * delta + 50 * x + 238 * y + phi, 864 * K),
        ("retained conic budget", 46620 + F + 19 * delta + 50 * x + 226 * y + 2 * H, 864 * K + B),
        ("arbitrary-family shadow refinement", 9 * g, 1750 * H),
        ("K57 link cover", 23310, 7 * blocks + T + 3 * g + 3 * old_high),
        ("K57 K7 charge", 36 * blocks, 12 * M[3] + 28 * M[4] + Q(pair_high, 2)),
        ("K57 mixed shadow bound", 23310, 3 * g + Q(85, 4) * H - Q(26, 3) * M[3]),
        ("K58 link cover", 23310, 3 * g + 3 * high + T + S),
        ("K58 first block bound", S, Q(7, 36) * (28 * M[4] + 12 * M[3] + Q(pair_high, 2))),
        ("K58 second block bound", S, 7 * (M[3] + 2 * x)),
        ("K58 combined block bound", 23310, 3 * g + 7 * x + Q(44, 3) * H - Q(22, 21) * M[3]),
        ("unconditional conic bound", B, 132 * x),
        ("mixed conic bound", B, 8 * x + Q(3, 8) * V),
        ("K57 conic bound", B, 48 * x + Q(M[3], 5)),
        ("K58 conic bound", B, 47 * x + Q(M[3], 7)),
        ("mixed-conic retained budget", 46620 + F + 19 * delta + 42 * x + 226 * y + Q(4, 5) * U + Q(V, 40), 864 * K),
        ("retained K58 endpoint", 9 * x + 400 * delta + 4792 * y + 22 * F, 18882),
        ("partial dense charge", 53 * sum((16 if k == "1" else 21) * packing[k]["partial_dense"] for k in packing), F),
        ("saturated-fan lower bound", 42, K),
        ("triangle mark count", W, comb(y, 2)),
        ("triangle marked energy", P, 32 * W),
        ("upper marked multiplicity", P, 4 * N4 + 4 * N5),
        ("all-five collision coverage", comb(37, 5), 33 * N4 + N5),
        ("proper collisions cover clean five-sets", M[0], N5),
    ]
    for name, lhs, rhs in equalities:
        row(name, lhs, "=", rhs)
    for name, lhs, rhs in inequalities:
        row(name, lhs, "<=", rhs)
    allocation = c["clean_five_apex_allocation"]
    assert allocation == [2356] + [2673] * 15 + [3105] * 21
    row("clean-five witness allocation", sum(allocation), "=", M[0])
    per_apex_slacks = []
    for i, value in enumerate(allocation):
        profile = profiles["1" if i < 16 else "2"]
        row(f"apex {i}: clean-pair budget", value, "<=", profile["clean_pair_capacity"])
        vertex_slack = profile["energy"] + 630 + profile["triangle_flags"] - (
            2 * value + 2 * profile["adjacency_mass"] + profile["phi"])
        assert vertex_slack >= 0
        assert vertex_slack == 2 * (profile["clean_pair_capacity"] - value)
        per_apex_slacks.append(vertex_slack)
    assert len(rows) == c["check_count"] == len(c["checks"]) == 95
    assert len({r["name"] for r in c["checks"]}) == 95
    for r in c["checks"]:
        lhs, relation, rhs = rows[r["name"]]
        assert (Q(r["lhs"]), r["relation"], Q(r["rhs"])) == (lhs, relation, rhs)
        if relation == "<=":
            assert Q(r["slack"]) == rhs - lhs
    assert sum(per_apex_slacks) == 634
    # Zero flags are also structural in the independent component lists.
    assert all("C3" not in details["components"] and "C4" not in details["components"]
               for details in graph_details.values())
    assert c["all_passed"] is True
    inputs += [identity(base / "SCALAR_INDEPENDENT_REVIEW.md", "SCALAR_INDEPENDENT_REVIEW.md"),
               identity(Path(__file__), Path(__file__).name)]
    return {
        "status": "PASS",
        "date": "2026-11-30",
        "reviewer": "independent workspace_audit agent",
        "scope": "Feasibility of the explicitly enumerated scalar relaxation and five individual abstract graph shapes only.",
        "registered_target": "Erdos827 retained H3 remains unresolved; no Lean check or official acceptance is claimed.",
        "method": ["No author code imported or executed", "Incidence-matrix line graphs and matrix-product common-neighbor counts",
                   "Phi recomputed from twoStep minus middle plus isolated, including original natural subtraction",
                   "Connected-component reconstruction and direct clean-pair enumeration", "Independent exact rational evaluation of all 95 certificate rows",
                   "Manual comparison of source formulas with byte-bound repository snapshots"],
        "inputs": inputs,
        "source_bindings": source_checks,
        "arithmetic": {"checked_scalar_rows": len(rows), "graph_shapes": graph_details,
                       "apex_profiles": profiles, "packing_by_profile": packing,
                       "global_fan_totals": global_counts,
                       "per_apex_vertex_slacks": per_apex_slacks,
                       "moment_values": {"triple_mass": 45288, "five_face_mass": 373626,
                                         "pair_shadow": 109890, "U": U, "V": V, "H": H, "g": g, "T": T},
                       "both_unreduced_K58_block_bounds": {"left": S, "first_right": 7595, "second_right": 7595},
                       "unreduced_link_cover_slack": 386, "retained_budget_slack": 634,
                       "clean_capacity": 107973, "allocated_clean_count": M[0]},
        "author_revision_checked": "Marked upper-cap limitation explicitly requires a nonnegative right-hand side at the displayed point.",
        "not_established": c["not_constructed"] + ["geometric realizability of the individual shapes", "complete registered H3 or n_five_le", "inconsistency of all stronger compatibility constraints"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    receipt = replay(base)
    encoded = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    target = base / "SCALAR_INDEPENDENT_REVIEW.json"
    if args.write:
        target.write_text(encoded)
    else:
        assert target.read_text() == encoded, "independent receipt differs"
    print("PASS: 95 exact scalar rows, 5 graphs, 2 apex profiles, 12 source bindings.")
    print("Phi=21978 from the original definition; retained slack=634; no GP37 realization asserted.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Independent exact review of the link-wedge refinement.

No author modules are imported or executed. Targeted graphs exercise degree-six
cores, both ports, high-degree neighbors, and overlapping candidate blocks.
The universal claim rests on the separately documented proof review, not finite
testing. The parent's frozen independent receipt supplies unchanged fan data.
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
    "LINK_WEDGE_REFINEMENT.md": "8aa19057d93629b8d4e25b9cf24b8e2554841070fddf50961860efd3703a8fde",
    "verify_link_wedge_refinement.py": "d4d1b1c057c93233a9afa476238a455ecc878aad6982d483f18fe121570b8a76",
    "LINK_WEDGE_REFINEMENT_CERTIFICATE.json": "bfab9f2747925d6676e13f69c2b72a882dafe43cf4d8bcd3443aeae2be834f25",
    "AUTHOR_MANIFEST.json": "671d6e32a000cd6dc0e2b7af56d714b5ab1ce5e66070bda44e48af0ee14c0ac3",
    "../ZERO_MARK_ENDPOINT_RELAXATION.md": "583cb4235c5ee4aab54ced8d0ae9e5fa662562a5e42a7d398800ae6b2c215a8e",
    "../ZERO_MARK_RELAXATION_CERTIFICATE.json": "a4bb0024481728f1dfd520aca368319cb58fd082938f9a28297ff695d049e6e8",
    "../verify_zero_mark_relaxation.py": "10d07ae14f221e183b214b374582c58e398b47601bb5dbfd260865e92e4ea221",
    "../SOURCE_MANIFEST.json": "c3ad1021a3cc58f7a8e77744d7b1df5d90b16fce6b5f0adeac61949b9f4cf4e8",
    "../SCALAR_INDEPENDENT_REVIEW.json": "8407f27c94f1f800ee1ae69e1352c80ed1ab023ce8fe1d438d248d03701e400b",
    "../independent_endpoint_review.py": "f0f193fc40c16fc1e1afb2a30e0c316a7f054532937e986d7f61609b0e23b2eb",
    "../SCALAR_INDEPENDENT_REVIEW.md": "c2aafe5ac30cedc5da8a3c99380e5a12252c0800dd02d1ee5f4dcb958f2ca97d",
    "../REVIEW_SOURCE_BINDINGS.json": "529e21502cf53b5b30155183c21943916c5f215b0fd68691a0b5c15e5e28e6a6",
}


def inspect(n, edges):
    edges = {tuple(sorted(e)) for e in edges}
    assert all(0 <= a < b < n for a, b in edges)
    adjacent = [[int(tuple(sorted((a, b))) in edges) if a != b else 0
                 for b in range(n)] for a in range(n)]
    degree = list(map(sum, adjacent))
    # Enumerate unordered triples once, assigning each induced path to its middle.
    local_paths = [0] * n
    for triple in combinations(range(n), 3):
        inside = {v: sum(adjacent[v][w] for w in triple if w != v) for v in triple}
        if sorted(inside.values()) == [1, 1, 2]:
            local_paths[next(v for v in triple if inside[v] == 2)] += 1
    neighbors = [{w for w in range(n) if adjacent[v][w]} for v in range(n)]
    unseen, components = set(range(n)), []
    while unseen:
        block = {min(unseen)}
        while True:
            enlarged = block.union(*(neighbors[v] for v in block))
            if enlarged == block:
                break
            block = enlarged
        unseen -= block
        components.append(block)
    complete_sevens = [b for b in components if len(b) == 7 and all(degree[v] == 6 for v in b)]
    high_vertices = {v for v in range(n) if degree[v] >= 7}
    blocks = {}
    for v in range(n):
        if degree[v] == 6 and local_paths[v] == 1 and not (neighbors[v] & high_vertices):
            H = frozenset(neighbors[v] | {v})
            missing = [pair for pair in combinations(sorted(H), 2) if pair not in edges]
            assert len(H) == 7 and len(missing) == 1
            ports = set(missing[0])
            core = set(H) - ports
            assert len(core) == 5
            for u in core:
                assert degree[u] == 6 and local_paths[u] == 1
                assert neighbors[u] | {u} == H
            for p in ports:
                assert (degree[p], local_paths[p]) in ((5, 0), (6, 5))
                if degree[p] == 6:
                    outer = neighbors[p] - H
                    assert len(outer) == 1
                    assert not (neighbors[next(iter(outer))] & core)
            z = sum(degree[p] == 5 for p in ports)
            assert sum(local_paths[u] for u in H) == 15 - 5 * z
            assert sum(local_paths[u] for u in H) + Q(9, 2) * z - 14 == 1 - Q(z, 2)
            blocks[H] = {"core": core, "ports": ports, "z": z}
    block_sets = list(blocks)
    assert all(not (a & b) for a, b in combinations(block_sets, 2))
    removed = set().union(*complete_sevens, *block_sets)
    charged = set()
    for v in set(range(n)) - removed:
        if degree[v] == 6 and not (neighbors[v] & high_vertices):
            assert local_paths[v] >= 2
        elif degree[v] != 5:
            charged.add(v)
    z5 = degree.count(5)
    bad = sum(d not in (5, 6) for d in degree)
    high = sum(degree[v] for v in high_vertices)
    U = sum((d - 5) * (d - 6) // 2 for d in degree)
    T = sum(local_paths)
    assert len(charged) <= bad + high
    rhs1 = 14 * len(complete_sevens) + T + Q(9, 2) * z5 + 2 * bad + 2 * high
    rhs2 = 14 * len(complete_sevens) + T + Q(9, 2) * z5 + 16 * U
    assert 2 * n <= rhs1 <= rhs2
    # This matches the author's numerical convention: twice each inequality.
    comparable = {"n": n, "degrees": degree, "T": T, "N7": len(complete_sevens),
                  "z5": z5, "bad": bad, "high": high, "U": U,
                  "first_doubled_slack": int(2 * (rhs1 - 2 * n)),
                  "second_doubled_slack": int(2 * (rhs2 - 2 * n))}
    detail = dict(comparable, almost_complete_blocks=len(blocks),
                  degree_five_ports_by_block=sorted(v["z"] for v in blocks.values()),
                  charged_remaining_vertices=len(charged), local_path_counts=local_paths)
    return comparable, detail


def complete(labels):
    return set(combinations(sorted(labels), 2))


def generated_checks(author_boundaries):
    groups = {}
    examples = {}
    count = 0
    digest = sha256()

    def run(group, name, n, edges, retain=False):
        nonlocal count
        record, detail = inspect(n, edges)
        count += 1
        summary = groups.setdefault(group, {"count": 0, "first_tight": 0, "second_tight": 0,
                                            "minimum_first_doubled_slack": None,
                                            "minimum_second_doubled_slack": None})
        summary["count"] += 1
        for stem in ("first", "second"):
            value = record[stem + "_doubled_slack"]
            summary[stem + "_tight"] += value == 0
            key = "minimum_" + stem + "_doubled_slack"
            summary[key] = value if summary[key] is None else min(summary[key], value)
        digest.update((json.dumps([group, name, n, sorted(edges), detail], sort_keys=True) + "\n").encode())
        if retain:
            examples[name] = detail
        if name in author_boundaries:
            assert record == author_boundaries[name], name

    full7 = complete(range(7))
    punctured = full7 - {(0, 1)}
    named = [
        ("K7", 7, full7),
        ("K7_minus_one_edge", 7, punctured),
        ("K7_minus_two_disjoint_edges", 7, full7 - {(0, 1), (2, 3)}),
        ("K7_with_one_external_port_edge", 8, full7 | {(0, 7)}),
        ("K8_minus_matching", 8, complete(range(8)) - {(0, 1), (2, 3), (4, 5), (6, 7)}),
        ("one_port_external_leaf", 8, punctured | {(0, 7)}),
        ("two_ports_distinct_leaves", 9, punctured | {(0, 7), (1, 8)}),
        ("two_ports_common_neighbor", 8, punctured | {(0, 7), (1, 7)}),
        ("two_K7_joined_by_edge", 14, full7 | complete(range(7, 14)) | {(0, 7)}),
    ]
    # Two almost-complete blocks sharing a port: the shared port becomes high,
    # so the apparent overlapping neighborhoods must not be removed as blocks.
    first = complete([0, 1, 2, 3, 4, 5, 6]) - {(0, 1)}
    second = complete([0, 7, 8, 9, 10, 11, 12]) - {(0, 7)}
    named.append(("candidate_blocks_shared_port_high_degree", 13, first | second))
    for name, n, edges in named:
        run("named_boundary_graphs", name, n, edges, True)
    for missing_count in range(4):
        for deleted in combinations(sorted(full7), missing_count):
            run("K7_delete_at_most_three_edges", str(deleted), 7, full7 - set(deleted))
    for label, base_edges in (("K7", full7), ("K7_minus_one", punctured)):
        for mask in range(128):
            attachment = {(v, 7) for v in range(7) if mask & (1 << v)}
            run(label + "_all_external_neighbor_sets", str(mask), 8, base_edges | attachment)
    port_edges = [(0, 7), (0, 8), (1, 7), (1, 8), (7, 8)]
    for mask in range(32):
        run("two_external_vertices_all_port_connections", str(mask), 9,
            punctured | {e for i, e in enumerate(port_edges) if mask & (1 << i)})
    second_punctured = complete(range(7, 14)) - {(7, 8)}
    cross_ports = [(0, 7), (0, 8), (1, 7), (1, 8)]
    for mask in range(16):
        run("two_blocks_all_cross_port_edges", str(mask), 14,
            punctured | second_punctured | {e for i, e in enumerate(cross_ports) if mask & (1 << i)})
    for n in (9, 10, 11, 12, 13, 14, 15, 20, 35):
        edges = {tuple(sorted((v, (v + step) % n))) for v in range(n) for step in (1, 2, 3)}
        run("six_regular_longer_graphs", str(n), n, edges, True)
    for whole in range(6):
        edges = set()
        for component in range(5):
            start = 7 * component
            edges |= complete(range(start, start + 7))
            if component >= whole:
                edges.remove((start, start + 1))
        run("35_vertex_equality_mixtures", str(whole), 35, edges, True)
    return {"graph_count": count, "graph_count_semantics": "Constructed cases; named examples and systematic families may overlap.",
            "groups": groups, "boundary_examples": examples,
            "full_generated_trace_sha256": digest.hexdigest(),
            "six_vertex_exhaustive_replay": False,
            "proof_partition_checks": "Every generated graph also checks candidate block structure, disjointness, and residual charges."}


def replay(base):
    inputs = []
    for name, expected in EXPECTED.items():
        data = (base / name).read_bytes()
        actual = sha256(data).hexdigest()
        assert actual == expected, (name, actual)
        inputs.append({"file": name, "bytes": len(data), "sha256": actual})
    source_bindings = json.loads((base / "../REVIEW_SOURCE_BINDINGS.json").read_text())["sources"]
    for source in source_bindings:
        data = (base / ".." / source["file"]).read_bytes()
        assert len(data) == source["bytes"] and sha256(data).hexdigest() == source["sha256"]
        assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == source["git_blob_sha1"]
    c = json.loads((base / "LINK_WEDGE_REFINEMENT_CERTIFICATE.json").read_text())
    original = json.loads((base / "../ZERO_MARK_RELAXATION_CERTIFICATE.json").read_text())
    original_review = json.loads((base / "../SCALAR_INDEPENDENT_REVIEW.json").read_text())
    assert original_review["status"] == "PASS"
    for name, expected in c["parent_inputs_sha256"].items():
        assert EXPECTED["../" + name] == expected
    graphs = generated_checks(c["graph_checks"]["boundary_graphs"])
    equations = {}

    def add(name, lhs, rhs, relation="<="):
        lhs, rhs = Q(lhs), Q(rhs)
        assert lhs == rhs if relation == "=" else lhs <= rhs, (name, lhs, rhs)
        assert name not in equations
        equations[name] = (lhs, relation, rhs)

    for z in range(3):
        add(f"seven-block ports: {z} degree-five", 14, 15 - 5 * z + Q(9, 2) * z)
    for degree in range(35):
        u = (degree - 5) * (degree - 6) // 2
        charge = 2 * int(degree not in (5, 6)) + 2 * degree * (degree >= 7)
        add(f"exceptional degree {degree}", charge, 16 * u)
    # Exact polynomial coefficient identity for all d>=7, not merely sampled d.
    assert (8, -88 - 2, 240 - 2) == (8, -34 - 56, 238)
    add("sharp almost-complete block", graphs["boundary_examples"]["K7_minus_one_edge"]["second_doubled_slack"], 0, "=")
    alpha = Q(80, 161)
    beta = Q(81, 161)
    assert alpha + beta == 1 and alpha > 0 and beta > 0
    add("M3 convex coefficient", 7 * (alpha + beta / 3) + 3, Q(176, 23), "=")
    add("M4 convex coefficient", 7 * beta * Q(7, 9) + 3, Q(132, 23), "=")
    add("M2 convex coefficient", Q(3, 2), Q(132, 23))
    constant_Z = Q(27, 4) * 1332
    assert constant_Z == 8991
    threshold = (23310 - constant_Z) * Q(23, 220)
    ceiling = -((-threshold.numerator) // threshold.denominator)
    assert threshold == Q(329337, 220) and ceiling == 1497
    add("conditional H lower bound: floor excluded", Q(220, 23) * 1496, 23310 - constant_Z)
    assert Q(220, 23) * 1496 < 23310 - constant_Z <= Q(220, 23) * 1497
    replacement = c["replacement"]
    M = replacement["M0_through_M5"]
    assert M == [107748, 315951, 5, 1155, 990, 10048]
    H, N7, S = 1521, 1155, 8085
    V = 3 * M[2] + 4 * M[3] + 3 * M[4]
    T = sum(comb(j, 2) * (5 - j) * M[j] for j in range(6))
    assert replacement == {"M0_through_M5": M, "H": H, "N7": N7, "S": S, "V": V, "T": T}
    K, energy, A, d, phi, g, U, Z = 58, 305190, 22644, 11322, 21978, 1332, 0, 1332
    terms = [
        ("five-set total", sum(M), comb(37, 5), "="),
        ("five-set first moment", sum(j * M[j] for j in range(6)), 33 * d, "="),
        ("pair-shadow moment", sum(comb(j, 2) * M[j] for j in range(6)), 109890, "="),
        ("shadow H", H, M[0] + 25 * d - 389277, "="),
        ("shadow V", 5 * H, 2 * U + V, "="),
        ("induced paths", T, 3 * M[2] + 6 * M[3] + 6 * M[4], "="),
        ("S and K7 components", S, 7 * N7, "="),
        ("retained vertex budget", 2 * M[0] + 4 * A + phi, energy + 23310, "<="),
        ("retained budget before Phi elimination", 24642 + 2 * H + phi, 864 * K, "<="),
        ("retained conic budget", 46620 + 2 * H, 864 * K, "<="),
        ("arbitrary-family shadow", 9 * g, 1750 * H, "<="),
        ("K57 link cover", 23310, 7 * N7 + T + 3 * g, "<="),
        ("K57 K7 charge", 36 * N7, 12 * M[3] + 28 * M[4], "<="),
        ("K57 mixed bound", 23310, 3 * g + Q(85, 4) * H - Q(26, 3) * M[3], "<="),
        ("K58 link cover", 23310, 3 * g + T + S, "<="),
        ("K58 first block bound", S, Q(7, 36) * (28 * M[4] + 12 * M[3]), "<="),
        ("K58 second block bound", S, 7 * M[3], "<="),
        ("K58 combined bound", 23310, 3 * g + Q(44, 3) * H - Q(22, 21) * M[3], "<="),
        ("mixed conic upper", 0, Q(3, 8) * V, "<="),
        ("K57 conic upper", 0, Q(M[3], 5), "<="),
        ("K58 conic upper", 0, Q(M[3], 7), "<="),
        ("mixed-conic retained budget", 46620 + Q(V, 40), 864 * K, "<="),
        ("proper collision coverage", M[0], 129951, "<="),
    ]
    for name, lhs, rhs, relation in terms:
        add(name, lhs, rhs, relation)
    allocation = [2448] + [2673] * 15 + [3105] * 21
    add("clean-five allocation total", sum(allocation), M[0], "=")
    add("changed apex capacity", allocation[0], 2673)
    new_rhs = 7 * N7 + Q(T, 2) + Q(27, 4) * Z
    add("new exact link inequality", 23310, new_rhs)
    add("new relaxed link inequality", 23310, new_rhs + 24 * U)
    add("new conditional H bound", ceiling, H)
    t = 165
    family = {"H": (H, Q(46 * t + 15, 5)), "M3": (M[3], 7 * t),
              "M4": (M[4], 6 * t), "N7": (N7, 7 * t), "S": (S, 49 * t), "T": (T, 78 * t + 15)}
    for name, pair in family.items():
        add("family " + name, *pair, "=")
    assert len(equations) == c["exact_check_count"] == len(c["exact_checks"]) == 77
    assert len({v["name"] for v in c["exact_checks"]}) == 77
    for row in c["exact_checks"]:
        lhs, relation, rhs = equations[row["name"]]
        assert (Q(row["lhs"]), row["relation"], Q(row["rhs"]), Q(row["slack"])) == (lhs, relation, rhs, rhs - lhs)
    old_rhs = 7 * 1085 + Q(12105, 2) + Q(27, 4) * 1332
    assert 23310 - old_rhs == Q(c["original_point_new_inequality_violation"]) == Q(1343, 2)
    assert new_rhs - 23310 == Q(417, 2)
    # Reconcile every old row: recompute all rows involving changed variables;
    # carry untouched rows only from the hash-bound independent parent PASS.
    changed_map = {
        "five-set histogram size": "five-set total", "five-set containment mass": "five-set first moment",
        "exact pair-shadow identity": "pair-shadow moment", "shadow slack definition": "shadow H",
        "shadow slack identity": "shadow V", "link path count": "induced paths",
        "block orders are seven times components": "S and K7 components",
        "actual retained vertex budget": "retained vertex budget",
        "retained budget before eliminating Phi": "retained budget before Phi elimination",
        "retained conic budget": "retained conic budget", "arbitrary-family shadow refinement": "arbitrary-family shadow",
        "K57 link cover": "K57 link cover", "K57 K7 charge": "K57 K7 charge",
        "K57 mixed shadow bound": "K57 mixed bound", "K58 link cover": "K58 link cover",
        "K58 first block bound": "K58 first block bound", "K58 second block bound": "K58 second block bound",
        "K58 combined block bound": "K58 combined bound", "mixed conic bound": "mixed conic upper",
        "K57 conic bound": "K57 conic upper", "K58 conic bound": "K58 conic upper",
        "mixed-conic retained budget": "mixed-conic retained budget",
        "proper collisions cover clean five-sets": "proper collision coverage",
        "clean-five witness allocation": "clean-five allocation total", "apex 0: clean-pair budget": "changed apex capacity",
    }
    reconciled = []
    for row in original["checks"]:
        name = row["name"]
        changed = name in changed_map
        if changed:
            lhs, relation, rhs = equations[changed_map[name]]
            # Three symmetric moment equations swap their two equal sides.
        else:
            lhs, relation, rhs = Q(row["lhs"]), row["relation"], Q(row["rhs"])
        assert lhs == rhs if relation == "=" else lhs <= rhs
        reconciled.append({"name": name, "lhs": str(lhs), "relation": relation, "rhs": str(rhs),
                           "slack": str(rhs - lhs), "changed_variables_recomputed": changed})
    assert len(reconciled) == 95 and len(changed_map) == 25
    assert sum(v["changed_variables_recomputed"] for v in reconciled) == 25
    # All 37 apex inequalities follow from the unchanged independently checked capacities.
    capacities = [2673] * 16 + [3105] * 21
    assert len(allocation) == 37 and all(a <= b for a, b in zip(allocation, capacities))
    assert 2 * (sum(capacities) - sum(allocation)) == 450
    # Family integrality follows from exact histogram formulas, including M2=5.
    family_threshold = Q(28623, 176)
    assert Q(15, 2) + 8991 + 88 * family_threshold == 23310
    assert 155 < family_threshold <= 165
    assert t % 10 == 5
    for u in (155, 165):
        # Use the exact moments to solve the remaining entries afresh instead.
        m0 = Q(46 * u + 15, 5) + 389277 - 25 * d
        m5 = Q(109890 - 5 - 3 * 7 * u - 6 * 6 * u, 10)
        m1 = 373626 - 10 - 3 * 7 * u - 4 * 6 * u - 5 * m5
        solved = [m0, m1, Q(5), Q(7 * u), Q(6 * u), m5]
        assert all(v.denominator == 1 for v in solved)
        assert list(map(int, solved)) == (original["five_face_histogram_M0_through_M5"] if u == 155 else M)
    inputs += [{"file": "WEDGE_INDEPENDENT_REVIEW.md", "bytes": len((base / "WEDGE_INDEPENDENT_REVIEW.md").read_bytes()),
                "sha256": sha256((base / "WEDGE_INDEPENDENT_REVIEW.md").read_bytes()).hexdigest()},
               {"file": Path(__file__).name, "bytes": len(Path(__file__).read_bytes()),
                "sha256": sha256(Path(__file__).read_bytes()).hexdigest()}]
    return {
        "status": "PASS", "date": "2026-11-30", "reviewer": "independent workspace_audit agent",
        "scope": "Universal ordinary graph inequality, actual pair-link normalization, conditional H bound, and scalar replacement only.",
        "inputs": inputs, "source_snapshots_rechecked": len(source_bindings),
        "method": ["Manual proof of block construction, disjointness, and original-degree charging",
                   "Independent unordered-triple path enumeration; no author code executed",
                   "Targeted degree-six and high-degree boundary families instead of repeating six-vertex exhaustion",
                   "All 77 author relation values recomputed exactly",
                   "All 95 parent rows reconciled: 25 affected rows recomputed, 70 unchanged rows carried from frozen independent review"],
        "graph_checks": graphs,
        "normalizations": {"links": 666, "vertices_per_link": 35, "triple_multiplicity": 3,
                           "total_vertices": 23310, "Z5_coefficient": "27/4", "U_coefficient": 24,
                           "induced_paths": "3*M2+6*M3+6*M4"},
        "conditional_H": {"hypotheses": "U=x=delta=y=0 in the no-rainbow branch with the retained block bounds",
                          "weights": [str(alpha), str(beta)], "real_lower_bound": str(threshold), "integer_lower_bound": ceiling,
                          "K58_upper_bound_if_F=C=0": 1746},
        "original_point_excluded_by": "1343/2",
        "replacement": dict(replacement, new_inequality_slack="417/2", retained_budget_slack=450,
                            clean_apex_allocation=allocation, family_threshold=str(family_threshold), first_admissible_family_t=165),
        "parent_scalar_rows_at_replacement": reconciled,
        "proof_boundaries": ["Counts and degrees are those of the original graph; removal is an accounting partition, not recomputation of degrees.",
                             "Under U=0, maximum link degree is six; the pinned maximal-clique procedure selects exactly all whole K7 components.",
                             "The unbounded exceptional-degree estimate follows from (d-7)(8d-34), not finite tests.",
                             "The new bound excludes the old vector as actual links, without invalidating its feasibility for the old listed system.",
                             "The replacement does not construct actual links, a bad-four-set family, common triple coloring, or GP37 points.",
                             "The registered H3 and parent theorem remain unresolved; no Lean or official acceptance claim."],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    result = replay(base)
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    path = base / "WEDGE_INDEPENDENT_REVIEW.json"
    if args.write:
        path.write_text(encoded)
    else:
        assert path.read_text() == encoded, "wedge review receipt differs"
    print(f"PASS: 77 exact relations; {result['graph_checks']['graph_count']} targeted graphs; 95 parent rows reconciled.")
    print("H >= 1497 conditionally; old point excluded by 1343/2; replacement H=1521 survives with slack 417/2.")


if __name__ == "__main__":
    main()

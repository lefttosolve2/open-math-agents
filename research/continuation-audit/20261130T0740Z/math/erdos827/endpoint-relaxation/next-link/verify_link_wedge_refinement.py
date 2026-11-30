#!/usr/bin/env python3
"""Exact checks accompanying LINK_WEDGE_REFINEMENT.md; no geometry constructed."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import hashlib
import json


def inspect_graph(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    degrees = [s.bit_count() for s in adj]
    T = 0
    for v in range(n):
        neighbors = [i for i in range(n) if adj[v] >> i & 1]
        T += sum(not (adj[a] >> b & 1) for a, b in combinations(neighbors, 2))
    unseen = set(range(n))
    N7 = 0
    while unseen:
        seed = unseen.pop()
        component, stack = {seed}, [seed]
        while stack:
            v = stack.pop()
            for w in list(unseen):
                if adj[v] >> w & 1:
                    unseen.remove(w)
                    component.add(w)
                    stack.append(w)
        N7 += len(component) == 7 and all(degrees[v] == 6 for v in component)
    z5 = sum(d == 5 for d in degrees)
    bad = sum(d not in (5, 6) for d in degrees)
    high = sum(d for d in degrees if d >= 7)
    U = sum((d - 5) * (d - 6) // 2 for d in degrees)
    lhs = 4 * n
    rhs1 = 28 * N7 + 2 * T + 9 * z5 + 4 * bad + 4 * high
    rhs2 = 28 * N7 + 2 * T + 9 * z5 + 32 * U
    assert lhs <= rhs1 <= rhs2, (n, edges, degrees, lhs, rhs1, rhs2)
    return {"n": n, "degrees": degrees, "T": T, "N7": N7, "z5": z5,
            "bad": bad, "high": high, "U": U, "first_doubled_slack": rhs1 - lhs,
            "second_doubled_slack": rhs2 - lhs}


def main():
    inputs = {}
    parent = Path(__file__).resolve().parent.parent
    for name in ("ZERO_MARK_ENDPOINT_RELAXATION.md", "ZERO_MARK_RELAXATION_CERTIFICATE.json",
                 "verify_zero_mark_relaxation.py", "SOURCE_MANIFEST.json"):
        data = (parent / name).read_bytes()
        inputs[name] = hashlib.sha256(data).hexdigest()
    assert inputs["ZERO_MARK_RELAXATION_CERTIFICATE.json"] == "a4bb0024481728f1dfd520aca368319cb58fd082938f9a28297ff695d049e6e8"
    checks = []

    def check(name, lhs, rhs, relation="<="):
        assert lhs == rhs if relation == "=" else lhs <= rhs, (name, lhs, rhs)
        checks.append({"name": name, "lhs": str(lhs), "relation": relation, "rhs": str(rhs),
                       "slack": str(rhs - lhs)})

    for z in range(3):
        check(f"seven-block ports: {z} degree-five", 14, 15 - 5 * z + Q(9, 2) * z)
    for d in range(35):
        u = (d - 5) * (d - 6) // 2
        check(f"exceptional degree {d}", 2 * (int(d not in (5, 6)) + (d if d >= 7 else 0)), 16 * u)
    base_edges = list(combinations(range(6), 2))
    graph_count = 0
    for mask in range(1 << len(base_edges)):
        inspect_graph(6, [edge for i, edge in enumerate(base_edges) if mask >> i & 1])
        graph_count += 1
    full7 = list(combinations(range(7), 2))
    boundary = {
        "K7": inspect_graph(7, full7),
        "K7_minus_one_edge": inspect_graph(7, [e for e in full7 if e != (0, 1)]),
        "K7_minus_two_disjoint_edges": inspect_graph(7, [e for e in full7 if e not in [(0, 1), (2, 3)]]),
        "K7_with_one_external_port_edge": inspect_graph(8, full7 + [(0, 7)]),
        "K8_minus_matching": inspect_graph(8, [e for e in combinations(range(8), 2)
                                                if e not in [(0, 1), (2, 3), (4, 5), (6, 7)]]),
    }
    check("sharp almost-complete block", boundary["K7_minus_one_edge"]["second_doubled_slack"], 0, "=")
    alpha = Q(80, 161)
    check("M3 convex coefficient", 7 * (alpha + (1 - alpha) / 3) + 3, Q(176, 23), "=")
    check("M4 convex coefficient", 7 * (1 - alpha) * Q(7, 9) + 3, Q(132, 23), "=")
    check("M2 convex coefficient", Q(3, 2), Q(132, 23))
    check("conditional H lower bound: floor excluded", Q(220, 23) * 1496, 23310 - 8991)
    assert Q(220, 23) * 1496 < 23310 - 8991 <= Q(220, 23) * 1497

    # All unchanged inputs are exactly those of the frozen parent certificate.
    K, E1, A, d, Phi, g, U, Z = 58, 305190, 22644, 11322, 21978, 1332, 0, 1332
    M = [107748, 315951, 5, 1155, 990, 10048]
    H, N7, S = 1521, 1155, 8085
    V, T = 3 * M[2] + 4 * M[3] + 3 * M[4], 3 * M[2] + 6 * M[3] + 6 * M[4]
    check("five-set total", sum(M), comb(37, 5), "=")
    check("five-set first moment", sum(j * M[j] for j in range(6)), 33 * d, "=")
    check("pair-shadow moment", sum(comb(j, 2) * M[j] for j in range(6)), 109890, "=")
    check("shadow H", H, M[0] + 25 * d - 389277, "=")
    check("shadow V", 5 * H, V, "=")
    check("induced paths", T, sum(comb(j, 2) * (5 - j) * M[j] for j in range(6)), "=")
    check("S and K7 components", S, 7 * N7, "=")
    check("retained vertex budget", 2 * M[0] + 4 * A + Phi, E1 + 23310)
    check("retained budget before Phi elimination", 24642 + 2 * H + Phi, 864 * K)
    check("retained conic budget", 46620 + 2 * H, 864 * K)
    check("arbitrary-family shadow", 9 * g, 1750 * H)
    check("K57 link cover", 23310, 7 * N7 + T + 3 * g)
    check("K57 K7 charge", 36 * N7, 12 * M[3] + 28 * M[4])
    check("K57 mixed bound", 23310, 3 * g + Q(85, 4) * H - Q(26, 3) * M[3])
    check("K58 link cover", 23310, 3 * g + T + S)
    check("K58 first block bound", S, Q(7, 36) * (28 * M[4] + 12 * M[3]))
    check("K58 second block bound", S, 7 * M[3])
    check("K58 combined bound", 23310, 3 * g + Q(44, 3) * H - Q(22, 21) * M[3])
    check("mixed conic upper", 0, Q(3, 8) * V)
    check("K57 conic upper", 0, Q(1, 5) * M[3])
    check("K58 conic upper", 0, Q(1, 7) * M[3])
    check("mixed-conic retained budget", 46620 + Q(1, 40) * V, 864 * K)
    check("proper collision coverage", M[0], 129951)
    allocation = [2448] + [2673] * 15 + [3105] * 21
    check("clean-five allocation total", sum(allocation), M[0], "=")
    check("changed apex capacity", allocation[0], 2673)
    check("new exact link inequality", 23310, 7 * N7 + Q(1, 2) * T + Q(27, 4) * Z)
    check("new relaxed link inequality", 23310, 7 * N7 + Q(1, 2) * T + Q(27, 4) * Z + 24 * U)
    check("new conditional H bound", 1497, H)
    old_rhs = 7 * 1085 + Q(12105, 2) + Q(27, 4) * 1332
    assert old_rhs < 23310
    t = 165
    check("family H", H, Q(46 * t + 15, 5), "=")
    check("family M3", M[3], 7 * t, "=")
    check("family M4", M[4], 6 * t, "=")
    check("family N7", N7, 7 * t, "=")
    check("family S", S, 49 * t, "=")
    check("family T", T, 78 * t + 15, "=")
    return {
        "scope": "Universal graph lemma plus a replacement numerical relaxation point; no GP37 configuration",
        "parent_inputs_sha256": inputs,
        "graph_checks": {"all_labeled_graphs_on_six_vertices": graph_count, "boundary_graphs": boundary},
        "original_point_new_inequality_violation": str(23310 - old_rhs),
        "replacement": {"M0_through_M5": M, "H": H, "N7": N7, "S": S, "V": V, "T": T},
        "exact_checks": checks, "exact_check_count": len(checks), "all_passed": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    result = main()
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = Path(__file__).with_name("LINK_WEDGE_REFINEMENT_CERTIFICATE.json")
    if args.emit:
        target.write_text(text)
    elif target.exists():
        assert target.read_text() == text
    print(f"PASS: {result['exact_check_count']} exact checks; 32768 six-vertex graphs; five boundary graphs")
    print("Original scalar point excluded; replacement scalar point survives. H3 remains open.")

"""Exact finite checks for MULTIPLICITY_AND_FOUR_CYCLE_FOLLOWUP.md."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json


def partitions(total, cap):
    if total == 0:
        yield ()
    for first in range(min(total, cap), 0, -1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def four_cycle_marks(n, radii):
    marks = []
    cycle_count = 0
    for a in range(n):
        by_radius = defaultdict(list)
        for t, r in radii.items():
            if a in t:
                by_radius[r].append(tuple(i for i in t if i != a))
        for radius, edges in by_radius.items():
            graph = defaultdict(set)
            for u, v in edges:
                graph[u].add(v); graph[v].add(u)
            assert all(len(v) <= 2 for v in graph.values())
            seen = set(); rings = []
            for start in sorted(graph):
                if start in seen:
                    continue
                stack = [start]; component = set()
                while stack:
                    v = stack.pop()
                    if v in component:
                        continue
                    component.add(v); stack.extend(graph[v] - component)
                seen |= component
                if len(component) == 4 and all(len(graph[v]) == 2 for v in component):
                    rings.append(tuple(sorted(component)))
            cycle_count += len(rings)
            for u, v in combinations(rings, 2):
                counts = Counter(radii[tuple(sorted((a, i, j)))] for i in u for j in v)
                assert radius not in counts and sum(counts.values()) == 16
                marks.append({"apex": a, "rings": [list(u), list(v)],
                              "cross_class_sizes": sorted(counts.values()),
                              "ordered_cross_energy": sum(k * (k - 1) for k in counts.values())})
    return {"fan_four_cycles": cycle_count, "marks": marks,
            "total_marked_cross_energy": sum(m["ordered_cross_energy"] for m in marks)}


def main():
    base = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser()
    parser.add_argument("--gp10", type=Path, default=base / "next-core/GP10_ALL_BAD_CERTIFICATE.json")
    parser.add_argument("--gp7", type=Path, default=base / "hall-next/GP7_HALL_OBSTRUCTION_CERTIFICATE.json")
    args = parser.parse_args()
    p7, p10 = args.gp7, args.gp10
    d7, d10 = json.loads(p7.read_text()), json.loads(p10.read_text())
    r10 = {tuple(t["triangle"]): (Q(t["squared_radius"]["constant"]), Q(t["squared_radius"]["alpha_coefficient"]))
           for t in d10["triangle_radii"]}
    r7 = {t: ("unique", t) for t in combinations(range(7), 3)}
    for i, pair in enumerate(d7["prescribed_equal_pairs"]):
        for t in pair:
            r7[tuple(t)] = ("pair", i)
    result7 = four_cycle_marks(7, r7)
    result10 = four_cycle_marks(10, r10)
    assert result7 == {"fan_four_cycles": 0, "marks": [], "total_marked_cross_energy": 0}
    assert result10["fan_four_cycles"] == 60
    assert len(result10["marks"]) == 2 and result10["total_marked_cross_energy"] == 96
    assert [m["apex"] for m in result10["marks"]] == [2, 3]
    for m in result10["marks"]:
        assert m["cross_class_sizes"] == [4, 4, 4, 4]
        assert all(all((i ^ 1) in ring for i in ring) for ring in m["rings"])

    energies = {}
    for cap, bound in [(7, 86), (8, 112)]:
        vals = [(p, sum(k * (k - 1) for k in p)) for p in partitions(16, cap)]
        assert max(v for _, v in vals) == bound
        energies[str(cap)] = {"maximum": bound, "partitions_checked": len(vals),
                              "maximizers": [list(p) for p, v in vals if v == bound]}
    clusters = [(p, sum(comb(k, 2) for k in p), sum(comb(2 * k, 2) for k in p))
                for p in partitions(9, 6)]
    assert max(w for _, w, _ in clusters) == 18
    allowed = [(p, w, cost) for p, w, cost in clusters if cost <= 83]
    assert max(w for _, w, _ in allowed) == 18
    assert comb(14, 2) == 91 > 83
    assert 18 * 86 + 18 * 112 == 3564
    assert comb(9, 2) * 112 - 3564 == 468
    result = {"scope": "Exact finite checks supporting ordinary proofs; no claim that K58 or a sharp partition is geometrically realized.",
              "inputs": {p.name: {"sha256": sha256(p.read_bytes()).hexdigest()} for p in [p7, p10]},
              "cross_energy_partition_bounds": energies,
              "nine_ring_center_partitions": [{"parts": list(p), "same_center_pairs": w,
                                                "forced_parallelograms": cost} for p, w, cost in clusters],
              "K58_nine_four_cycle_branch": {"x_cap_reused": 83, "same_center_rings_at_most": 6,
                                             "different_center_ring_pairs_at_least": 18,
                                             "marked_cross_energy_at_most": 3564,
                                             "unrefined_bound": 4032, "improvement": 468},
              "GP7": result7, "GP10": result10}
    output = Path(__file__).with_name("FOUR_CYCLE_FOLLOWUP_CERTIFICATE.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "branch": result["K58_nine_four_cycle_branch"],
                      "GP7_marked_energy": result7["total_marked_cross_energy"],
                      "GP10_marked_energy": result10["total_marked_cross_energy"]}, indent=2))


if __name__ == "__main__":
    main()

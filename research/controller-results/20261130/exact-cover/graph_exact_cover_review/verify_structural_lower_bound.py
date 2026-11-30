#!/usr/bin/env python3
"""Check the fixed lower-bound certificate through the C5 structural cases.

This does not import the original checker, enumerate all colorings, search
for covers, use an optimizer, or run Lean. The completeness argument for
the 11 original-vertex patterns is in ORDINARY_LOWER_BOUND.md.
"""

from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def main():
    raw = (ROOT / "LOWER_BOUND_CERTIFICATE.json").read_bytes()
    certificate = json.loads(raw)
    edges = set()

    def put(u, v):
        assert u != v
        edges.add(tuple(sorted((u, v))))

    for i in range(5):
        put(i, (i + 1) % 5)
        put(5 + i, (i - 1) % 5)
        put(5 + i, (i + 1) % 5)
        put(10, 5 + i)
    put(11, 5)
    put(11, 7)
    assert len(edges) == 22
    assert sorted(edges) == [tuple(e) for e in certificate["graph"]["edges"]]
    assert certificate["graph"]["vertices"] == 12
    assert certificate["graph"]["palette_size"] == 4

    def adjacent(u, v):
        return tuple(sorted((u, v))) in edges

    def independent(vertices):
        return all(not adjacent(u, v) for u, v in combinations(vertices, 2))

    def addable(vertices):
        return [v for v in range(12) if v not in vertices and
                all(not adjacent(v, u) for u in vertices)]

    maxima = [frozenset(s) for s in certificate["maximal_independent_sets"]]
    assert len(maxima) == len(set(maxima)) == 18
    assert all(independent(s) and not addable(s) for s in maxima)

    pairs = [frozenset(pair) for pair in combinations(range(5), 2)
             if independent(pair)]
    assert len(pairs) == 5
    assert all(not independent(triple)
               for triple in combinations(range(5), 3))
    original_choices = ([frozenset()] +
                        [frozenset([v]) for v in range(5)] + pairs)
    assert len(original_choices) == 11

    derived = set()
    contains_ten = []
    for original in pairs:
        candidate = original | {10, 11}
        assert independent(candidate) and not addable(candidate)
        derived.add(candidate)
        contains_ten.append(maxima.index(candidate))
    assert contains_ten == [13, 14, 15, 16, 17]

    classification = []
    for original in original_choices:
        row = {"original_vertices": sorted(original)}
        for with_eleven in (False, True):
            allowed_shadows = {
                s for s in range(5, 10)
                if all(not adjacent(s, v) for v in original)
                and (not with_eleven or not adjacent(s, 11))
            }
            candidate = (original | allowed_shadows |
                         ({11} if with_eleven else set()))
            assert independent(candidate)
            additions = addable(candidate)
            key = "with_11" if with_eleven else "without_11"
            if additions:
                row[key] = {"can_add": additions[0]}
            else:
                assert candidate in maxima
                row[key] = {"maximal_set_index": maxima.index(candidate)}
                derived.add(candidate)
        classification.append(row)
    assert derived == set(maxima)

    requirements = certificate["requirements"]
    assert len(requirements) == 9
    families = []
    for requirement in requirements:
        colors = requirement["colors"]
        assert len(colors) == 12 and all(c in range(4) for c in colors)
        assert requirement["apex"] == 3
        assert all(colors[u] != colors[v] for u, v in edges)
        eligible = [i for i, vertices in enumerate(maxima)
                    if {0, 1, 2} <= {colors[v] for v in vertices}]
        assert eligible == requirement["eligible_maximal_set_indices"]
        assert eligible
        families.append(frozenset(eligible))
    assert all(not (left & right)
               for left, right in combinations(families, 2))
    assert [len(f) for f in families] == [1, 1, 1, 1, 1, 1, 2, 2, 2]

    result = {
        "status": "PASS",
        "claim": "tau(F,4) >= 9",
        "proof_kind": "ordinary structural finite certificate; not Lean",
        "certificate_sha256": sha256(raw).hexdigest(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "maximal_independent_sets": 18,
        "original_vertex_patterns": 11,
        "ten_present_maximal_indices": contains_ten,
        "ten_absent_classification": classification,
        "proper_coloring_rows_checked": 9,
        "pairwise_disjoint_eligible_families": [sorted(f) for f in families],
        "all_colorings_enumerated": False,
        "all_vertex_subsets_enumerated": False,
        "optimizer_used": False,
        "external_extremal_result_used": False,
        "upper_bound_rechecked": False,
        "kernel_checked": False,
    }
    (ROOT / "STRUCTURAL_CHECK.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

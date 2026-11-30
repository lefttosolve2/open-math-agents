#!/usr/bin/env python3
"""Verify tau(F,4)=9 by exact finite checks, without a solver or external bound.

The lower certificate uses only nine proper-coloring/apex requirements.
The checker independently enumerates every vertex subset and every
labelled proper four-coloring. It does not trust discovery counts or
the claimed maximal-independent-set list.

This is an ordinary computational certificate, not a Lean/kernel verdict.
"""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import time

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vertices(mask, n):
    return [v for v in range(n) if mask & (1 << v)]


def subset_mask(items, n):
    require(len(items) == len(set(items)), "Repeated vertex in a set")
    require(all(type(v) is int and 0 <= v < n for v in items),
            "Invalid vertex in a set")
    return sum(1 << v for v in items)


def displayed_colors(mask, coloring):
    answer = 0
    while mask:
        bit = mask & -mask
        answer |= 1 << coloring[bit.bit_length() - 1]
        mask -= bit
    return answer


def labelled_colorings(n, neighbors, palette):
    """Enumerate every proper coloring; prune only assigned-edge conflicts."""
    colors = [-1] * n

    def visit(v):
        if v == n:
            yield tuple(colors)
            return
        for color in range(palette):
            if any(colors[u] == color for u in neighbors[v] if u < v):
                continue
            colors[v] = color
            yield from visit(v + 1)
        colors[v] = -1

    yield from visit(0)


def is_canonical(coloring):
    """Restricted-growth labels; used only to report an orbit cross-check."""
    largest = -1
    for color in coloring:
        if color > largest + 1:
            return False
        largest = max(largest, color)
    return True


def verify():
    started = time.perf_counter()
    certificate_bytes = (HERE / "certificate.json").read_bytes()
    certificate = json.loads(certificate_bytes)
    graph = certificate["graph"]
    n, palette = graph["vertices"], graph["palette_size"]
    require(n == 12 and palette == 4, "This checker is for the specified F and palette 4")
    edges = [tuple(edge) for edge in graph["edges"]]
    require(all(len(edge) == 2 and 0 <= edge[0] < edge[1] < n for edge in edges),
            "Edges must be unordered simple pairs in increasing order")
    require(len(edges) == len(set(edges)), "Repeated graph edge")

    # Independently reconstruct the specified graph from its C5 construction.
    expected = {tuple(sorted((i, (i + 1) % 5))) for i in range(5)}
    for i in range(5):
        expected.add(tuple(sorted((5 + i, (i - 1) % 5))))
        expected.add(tuple(sorted((5 + i, (i + 1) % 5))))
        expected.add((5 + i, 10))
    expected.update({(5, 11), (7, 11)})
    require(set(edges) == expected and len(edges) == 22, "Graph identity mismatch")
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    require(neighbors[11] == {5, 7} < neighbors[1] == {0, 2, 5, 7},
            "The stated strict-domination relation is missing")
    triangles = [
        triple for triple in combinations(range(n), 3)
        if all(v in neighbors[u] for u, v in combinations(triple, 2))
    ]
    require(not triangles, "F must be triangle-free")

    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    independent = [
        mask for mask in range(1 << n)
        if all(mask & edge_mask != edge_mask for edge_mask in edge_masks)
    ]
    independent_lookup = set(independent)
    maximal = [
        mask for mask in independent
        if all((mask | (1 << v)) not in independent_lookup
               for v in range(n) if not mask & (1 << v))
    ]
    listed_maximal = [
        subset_mask(s, n) for s in certificate["maximal_independent_sets"]
    ]
    require(listed_maximal == maximal, "Claimed maximal sets are not the complete ordered list")
    require(len(maximal) == 18, "Unexpected maximal independent-set count")

    rows = certificate["lower_bound"]["requirements"]
    require(len(rows) == certificate["lower_bound"]["value"] == 9,
            "The certificate must contain nine lower requirements")
    supports, direct_requirements = [], []
    for row in rows:
        coloring, apex = row["colors"], row["apex"]
        require(len(coloring) == n and all(type(c) is int and 0 <= c < palette
                                          for c in coloring), "Invalid lower coloring")
        require(apex == 3, "The displayed certificate fixes apex color 3")
        require(all(coloring[u] != coloring[v] for u, v in edges),
                "A lower certificate row is not a proper coloring")
        needed = ((1 << palette) - 1) ^ (1 << apex)
        eligible = [
            index for index, mask in enumerate(maximal)
            if displayed_colors(mask, coloring) & needed == needed
        ]
        require(eligible == row["eligible_maximal_set_indices"],
                "Incorrect eligible-family list")
        require(eligible, "Empty eligible family")
        support = set(eligible)
        require(all(support.isdisjoint(previous) for previous in supports),
                "Two lower requirements share an eligible maximal set")
        supports.append(support)
        direct_requirements.append((coloring, needed))

    # Directly check all independent subsets as well, without relying on enlargement.
    maximum_requirements_hit = 0
    for mask in independent:
        hits = sum(displayed_colors(mask, c) & needed == needed
                   for c, needed in direct_requirements)
        maximum_requirements_hit = max(maximum_requirements_hit, hits)
        require(hits <= 1, "An independent set hits two selected lower requirements")

    upper = certificate["upper_bound"]
    cover = [subset_mask(s, n) for s in upper["cover_sets"]]
    require(len(cover) == upper["value"] == 9, "Upper family must have nine sets")
    require(all(mask in independent_lookup for mask in cover),
            "An upper-cover set is not independent")
    require([maximal.index(mask) for mask in cover] == upper["maximal_set_indices"],
            "Upper cover and maximal-set labels disagree")

    three_colorings = sum(1 for _ in labelled_colorings(n, neighbors, 3))
    require(three_colorings == 0, "F unexpectedly has a proper three-coloring")
    four_colorings, canonical, upper_requirements = 0, 0, 0
    for coloring in labelled_colorings(n, neighbors, palette):
        four_colorings += 1
        canonical += is_canonical(coloring)
        require(set(coloring) == set(range(palette)), "Unexpected unused palette color")
        images = [displayed_colors(mask, coloring) for mask in cover]
        for apex in range(palette):
            needed = ((1 << palette) - 1) ^ (1 << apex)
            require(any(image & needed == needed for image in images),
                    "Nine-set family misses a coloring/apex requirement")
            upper_requirements += 1
    require(four_colorings == 30096 and canonical == 1254,
            "Coloring totals disagree with the specified graph")
    require(four_colorings == 24 * canonical, "Color-permutation orbit cross-check failed")
    require(upper_requirements == 120384, "Incomplete upper-cover check")

    return {
        "status": "passed",
        "claim": "tau(F,4)=9",
        "lower_bound": 9,
        "upper_bound": 9,
        "proof_kind": "ordinary finite packing certificate and exhaustive upper verification",
        "kernel_checked": False,
        "external_minimum_order_result_used": False,
        "certificate_sha256": hashlib.sha256(certificate_bytes).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "graph": {"vertices": n, "edges": len(edges), "triangles": 0,
                  "chromatic_number": 4},
        "lower_check": {
            "vertex_subsets_enumerated": 1 << n,
            "independent_sets": len(independent),
            "maximal_independent_sets": len(maximal),
            "proper_coloring_apex_rows": len(rows),
            "eligible_family_sizes": [len(s) for s in supports],
            "eligible_families_pairwise_disjoint": True,
            "max_selected_requirements_hit_by_any_independent_set":
                maximum_requirements_hit,
        },
        "upper_check": {
            "independent_cover_sets": len(cover),
            "labelled_three_colorings": three_colorings,
            "labelled_four_colorings": four_colorings,
            "canonical_four_colorings_crosscheck": canonical,
            "coloring_apex_requirements_checked": upper_requirements,
            "canonical_symmetry_required_for_verdict": False,
        },
        "elapsed_seconds": round(time.perf_counter() - started, 6),
    }


if __name__ == "__main__":
    result = verify()
    (HERE / "verification_result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


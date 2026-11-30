"""Small independent ordinary audit; does not invoke or certify Lean."""
import itertools
import json
from pathlib import Path

G_EDGES = [
    (0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7),
    (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5),
    (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10),
]
F_EDGES = G_EDGES + [(5, 11), (7, 11)]
NINE = [
    {0, 2, 5, 7}, {0, 3, 5, 8}, {2, 4, 7, 9}, {5, 6, 7, 8, 9},
    {1, 3, 6, 8, 11}, {1, 4, 6, 9, 11}, {0, 2, 10, 11},
    {0, 3, 10, 11}, {2, 4, 10, 11},
]
ROWS = [
    ((0, 1, 2, 0, 1, 3, 1, 3, 0, 1, 2), 1),
    ((0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 3), 1),
    ((0, 1, 0, 1, 2, 0, 2, 0, 1, 2, 3), 3),
]

def adj(n, edges):
    out = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n
        assert y not in out[x]
        out[x].add(y)
        out[y].add(x)
    return out

def proper(c, edges):
    return all(c[x] != c[y] for x, y in edges)

def independent(s, neighbors):
    return all(not (neighbors[x] & s) for x in s)

def canonical_colorings(n, edges, k):
    # Restricted-growth labels give one representative of each color-name orbit.
    neighbors = adj(n, edges)
    c = [-1] * n
    def visit(v, max_used):
        if v == n:
            yield tuple(c)
            return
        for a in range(min(k, max_used + 2)):
            if any(c[x] == a for x in neighbors[v] if x < v):
                continue
            c[v] = a
            yield from visit(v + 1, max(max_used, a))
        c[v] = -1
    yield from visit(0, -1)

def eligible(c, a, sets, k=4):
    needed = set(range(k)) - {a}
    return [s for s in sets if needed <= {c[x] for x in s}]

def maximal_independent_sets(n, neighbors):
    found = []
    for mask in range(1 << n):
        s = {x for x in range(n) if mask & (1 << x)}
        if independent(s, neighbors) and all(
            neighbors[x] & s for x in range(n) if x not in s
        ):
            found.append(s)
    return found

def rotation(v, t):
    if v < 5:
        return (v + t) % 5
    if v < 10:
        return 5 + (v - 5 + t) % 5
    return 10

def rotate_coloring(c, t):
    out = [-1] * len(c)
    for v, color in enumerate(c):
        out[rotation(v, t)] = color
    return tuple(out)

def main():
    ng, nf = adj(11, G_EDGES), adj(12, F_EDGES)
    assert all(not (ng[x] & ng[y]) for x, y in G_EDGES)
    assert all(not (nf[x] & nf[y]) for x, y in F_EDGES)
    assert nf[11] == {5, 7} < nf[1] == {0, 2, 5, 7}
    g3 = list(canonical_colorings(11, G_EDGES, 3))
    assert not g3
    g4 = list(canonical_colorings(11, G_EDGES, 4))
    f4 = list(canonical_colorings(12, F_EDGES, 4))
    assert len(g4) == 520 and len(f4) == 1254
    assert all(set(c) == set(range(4)) for c in g4 + f4)
    assert all(independent(s, nf) for s in NINE)
    assert all(eligible(c, a, NINE) for c in f4 for a in range(4))
    maximal = maximal_independent_sets(11, ng)
    assert len(maximal) == 16
    expected = [
        [{0, 2, 5, 7}],
        [{0, 2, 10}],
        [{3, 5, 6, 8}, {5, 6, 7, 8, 9}],
    ]
    for (c, a), ex in zip(ROWS, expected):
        assert proper(c, G_EDGES)
        assert {frozenset(s) for s in eligible(c, a, maximal)} == {
            frozenset(s) for s in ex
        }
    forced = set()
    for c, a in ROWS[:2]:
        for t in range(5):
            rotated = rotate_coloring(c, t)
            assert proper(rotated, G_EDGES)
            options = eligible(rotated, a, maximal)
            assert len(options) == 1
            forced.add(frozenset(options[0]))
    assert len(forced) == 10
    assert all(frozenset(s) not in forced for s in eligible(*ROWS[2], maximal))
    # Thus every cover enlarged to maximal sets needs ten forced distinct sets
    # plus a further set for ROWS[2]. The eleven open neighborhoods suffice.
    assert all(independent(s, ng) for s in ng)
    assert all(eligible(c, a, ng) for c in g4 for a in range(4))
    result = {
        "status": "passed",
        "kind": "independent ordinary finite computation, not Lean",
        "G": {
            "vertices": 11, "edges": G_EDGES, "triangle_free": True,
            "canonical_3_colorings": 0, "canonical_4_colorings": len(g4),
            "chromatic_number": 4, "maximal_independent_sets": len(maximal),
            "forced_distinct_maximal_sets": len(forced),
            "additional_disjoint_requirement": True, "tau_exact": 11,
        },
        "F": {
            "vertices": 12, "edges": F_EDGES, "triangle_free": True,
            "canonical_4_colorings": len(f4), "chromatic_number": 4,
            "cover": [sorted(s) for s in NINE], "tau_upper_bound": 9,
            "tau_exact_not_established": True, "requirements_checked": 4 * len(f4),
        },
        "strict_domination": {"new_vertex": 11, "dominating_vertex": 1,
                              "new_neighborhood": sorted(nf[11]),
                              "dominating_neighborhood": sorted(nf[1])},
        "conclusion": "tau(F) <= 9 < 11 = tau(G)",
    }
    output = Path(__file__).with_name("W02_DOMINATION_CHECK.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items()
                      if key not in ("G", "F")}, indent=2))

if __name__ == "__main__":
    main()


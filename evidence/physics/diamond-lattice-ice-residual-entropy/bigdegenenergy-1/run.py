#!/usr/bin/env python3
"""Exact short-cycle certificate for cubic ice; no external inputs."""
import json
import sys
from collections import Counter
from fractions import Fraction
from time import perf_counter_ns


# Vertex = (sublattice, three coordinates in the primitive translation basis).
OFFSETS = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
LENGTHS = (6, 8, 10, 12)
ROOT = (0, 0, 0, 0)


def cycle_shapes():
    """One entry per undirected simple cycle modulo cell translations."""
    shapes = []
    path = [ROOT]
    visited = {ROOT}

    def dfs(v):
        s, x, y, z = v
        d = 1 - 2 * s
        for i, j, k in OFFSETS:
            u = (1 - s, x + d * i, y + d * j, z + d * k)
            if u == ROOT:
                # Reverse traversal interchanges these two distinct neighbors.
                if len(path) in LENGTHS and path[1] < path[-1]:
                    a = tuple(p[1:] for p in path[::2])
                    b = tuple(p[1:] for p in path[1::2])
                    shapes.append((len(path), a, b))
            elif len(path) < max_length and u not in visited and (u[0] or u > ROOT):
                # ROOT must be the lexicographically least A vertex.
                visited.add(u)
                path.append(u)
                dfs(u)
                path.pop()
                visited.remove(u)

    max_length = max(LENGTHS)
    dfs(ROOT)
    return shapes


def overlap_counts(shapes):
    """Counts of unordered pairs of distinct intersecting cycles per cell."""
    counts = Counter()
    # Iterate by shape index, not by footprint: distinct cycles can in
    # principle have the same vertex set.
    for i, (l, a, b) in enumerate(shapes):
        for j in range(i, len(shapes)):
            m, p, q = shapes[j]
            shifts = {(x-u, y-v, z-w) for x, y, z in a for u, v, w in p}
            shifts.update((x-u, y-v, z-w) for x, y, z in b for u, v, w in q)
            if i == j:
                # Drop the identical cycle; shifts t and -t represent the
                # same unordered pair modulo translation.
                shifts.remove((0, 0, 0))
                assert len(shifts) % 2 == 0
                multiplicity = len(shifts) // 2
            else:
                multiplicity = len(shifts)
            counts[min(l, m), max(l, m)] += multiplicity
    return counts


def main():
    start = perf_counter_ns()
    shapes = cycle_shapes()
    cycle_counts = Counter(s[0] for s in shapes)
    print('Cycle counts per cell:', sorted(cycle_counts.items()), file=sys.stderr)
    pair_counts = overlap_counts(shapes)
    print('Intersecting pair counts per cell:', sorted(pair_counts.items()), file=sys.stderr)

    weight = {l: Fraction(1, 3**l) for l in LENGTHS}
    prob = {l: x / (1 + x) for l, x in weight.items()}
    gain = sum((cycle_counts[l] * (x - x*x/2) for l, x in weight.items()), Fraction(0))
    loss = Fraction(0)
    for (l, m), count in pair_counts.items():
        y = prob[l] * prob[m]
        loss += count * y / (1 - y)

    # Each cell has two vertices. Harris and the log inequalities in the
    # README give log(w / (3/2)) >= r. Taylor's lower bound applies for r >= 0.
    r = (gain - loss) / 2
    assert r > 0
    cubic = Fraction(3, 2) * (1 + r + r*r/2 + r**3/6)
    scale = 10**12
    lo = Fraction((cubic * scale).__floor__(), scale)

    # The published general upper bound is (9/2)^(1/3).
    hi = Fraction(5, 3)
    assert hi**3 > Fraction(9, 2)
    assert Fraction('1.5053744189') < lo <= hi
    print('Runtime (ms):', (perf_counter_ns() - start) // 1_000_000, file=sys.stderr)
    print(json.dumps({'interval': [str(lo), str(hi)]}))


if __name__ == '__main__':
    main()

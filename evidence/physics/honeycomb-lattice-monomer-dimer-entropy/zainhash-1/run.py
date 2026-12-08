"""Exact matching counts in two alternating truncations of the sequential cavity."""
from fractions import Fraction
from math import ceil, floor
import json

import numpy as np


def neighbors(vertex, phase):
    i, j = vertex
    yield (i, j - 1)
    yield (i, j + 1)
    yield (i + (1 if (i + j + phase) % 2 == 0 else -1), j)


def future_ball(radius, phase):
    # Later columns survive, as does the part of column zero at and below the root.
    seen = {(0, 0)}
    layer = seen.copy()
    for _ in range(radius):
        layer = {v for u in layer for v in neighbors(u, phase)
                 if v[1] > 0 or (v[1] == 0 and v[0] >= 0)} - seen
        seen.update(layer)
    return seen


def matchings(vertices, phase):
    # A crossing edge has one bit indicating whether it belongs to the matching.
    frontier = []
    counts = np.array(1, dtype=object)
    for vertex in sorted(vertices):
        incident = [u for u in neighbors(vertex, phase) if u in vertices]
        incoming = [(u, vertex) for u in incident if u < vertex]
        outgoing = [(vertex, u) for u in incident if vertex < u]
        axes = [frontier.index(edge) for edge in incoming]
        take = [slice(None)] * len(frontier)
        for axis in axes:
            take[axis] = 0
        empty = counts[tuple(take)]
        no_outgoing = empty
        for axis in axes:
            take[axis] = 1
            no_outgoing = no_outgoing + counts[tuple(take)]
            take[axis] = 0

        frontier = [edge for edge in frontier if edge not in incoming] + outgoing
        counts = np.zeros((2,) * len(frontier), dtype=object)
        counts[(Ellipsis,) + (0,) * len(outgoing)] = no_outgoing
        for k in range(len(outgoing)):
            one = [0] * len(outgoing)
            one[k] = 1
            counts[(Ellipsis,) + tuple(one)] = empty
    return int(counts.item())


def log_interval(value):
    # Round y outwards before the series, to keep fraction arithmetic inexpensive.
    scale = 10 ** 32
    y = (value - 1) / (value + 1)
    assert 0 <= y < 1
    a = floor(y * scale)
    b = ceil(y * scale)
    low, high = Fraction(a, scale), Fraction(b, scale)
    n = 50

    def series(t):
        return 2 * sum(t ** (2*k + 1) / (2*k + 1) for k in range(n))

    tail = 2 * high ** (2*n + 1) / ((2*n + 1) * (1 - high*high))
    return series(low), series(high) + tail


def enclosure(radius):
    product_lower = product_upper = Fraction(1)
    for phase in (0, 1):
        factors = []
        for r in (radius - 1, radius):
            patch = future_ball(r, phase)
            factors.append(Fraction(matchings(patch, phase),
                                    matchings(patch - {(0, 0)}, phase)))
        product_lower *= min(factors)
        product_upper *= max(factors)
    scale = 10 ** 23
    lower = floor(scale * log_interval(product_lower)[0] / 2)
    upper = ceil(scale * log_interval(product_upper)[1] / 2)
    return [f"{n // scale}.{n % scale:023d}" for n in (lower, upper)]


if __name__ == "__main__":
    print(json.dumps({"interval": enclosure(38)}))

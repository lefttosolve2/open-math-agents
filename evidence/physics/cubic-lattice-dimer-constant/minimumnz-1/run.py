"""Exact reflected-cycle and transfer bounds on the cubic dimer entropy."""
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb, gcd

import numpy as np


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


ORIGIN = (0, 0, 0)
TERMINAL = (1, 0, 0)
STEPS = tuple(step for step in product((-1, 0, 1), repeat=3)
              if sum(map(abs, step)) == 1)


def neighbors(v):
    for dx, dy, dz in STEPS:
        yield v[0] + dx, v[1] + dy, v[2] + dz


def paths_to_neighbor(vertices, path=(ORIGIN,)):
    if len(path) == vertices:
        if TERMINAL in neighbors(path[-1]):
            yield frozenset((*path, TERMINAL))
        return
    for v in neighbors(path[-1]):
        if v != TERMINAL and v not in path:
            yield from paths_to_neighbor(vertices, (*path, v))


@lru_cache(None)
def reflected_blocks():
    blocks = set()
    for shape in set(permutations((2, 2, 2))) | set(permutations((4, 2, 1))):
        # Every candidate contains both endpoints of the marked edge.
        for origin in product(*(range(1 - size, 1) for size in shape)):
            block = frozenset(product(*(range(o, o + size)
                                        for o, size in zip(origin, shape))))
            if TERMINAL in block:
                blocks.add(block)
    return blocks


def count_cycles():
    # An alternate-edge matching on the cycle can be extended to one
    # of these blocks exactly when the complement is empty or an edge.
    full_blocks = reflected_blocks()
    six_sets = set()
    for block in full_blocks:
        for v in block:
            for w in neighbors(v):
                if w in block and v < w and v not in (ORIGIN, TERMINAL) and w not in (ORIGIN, TERMINAL):
                    six_sets.add(block - {v, w})
    counts = Counter()
    for size, valid in ((4, None), (6, six_sets), (8, full_blocks)):
        for vertices in paths_to_neighbor(size - 1):
            if valid is None or vertices in valid:
                counts[size] += 1
    require(counts[4] == 4, "four plaquettes through the marked edge")
    require((counts[6], counts[8]) == (36, 32), "qualifying longer-cycle counts")
    return counts


def h_lower(q):
    # h is the positive root of q^2 h^2 + (1-2q)h - 1.
    below, above = 0, 2 << 40
    scale = 1 << 40
    u, v = q.numerator, q.denominator
    while above - below > 1:
        middle = (above + below) // 2
        sign = u*u*middle*middle + (v - 2*u)*v*middle*scale - v*v*scale*scale
        if sign <= 0:
            below = middle
        else:
            above = middle
    return F(below, scale)


def integral(cycle_count, cells=16384):
    gap = F(0)
    left = F(0)
    for index in range(cells):
        right = F(index + 1, 6*cells)
        h = h_lower(left)
        a = 4*h*h/(1-left)
        b = cycle_count*h**4/((1-left)*(1-2*left+h*left*left)**2)
        # On this cell r/Q is at least a*q^3+b*q^7. Integrate the
        # first four positive terms of the -log(1-x) Taylor series.
        for order in range(1, 5):
            for j in range(order+1):
                power = 3*order + 4*j + 1
                term = F(3*comb(order, j), order*power)*a**(order-j)*b**j
                # Rounding each positive addend down on a common
                # rational grid keeps the accumulated denominator small.
                contribution = term*(right**power-left**power)
                gap += F(contribution*10**24 // 1, 10**24)
        left = right
    return gap


def lower_log(x):
    z = (x-1)/(x+1)
    require(0 < z < 1, "log series argument")
    return 2*sum((z**(2*j+1)/(2*j+1) for j in range(24)), F(0))


def cyclic_geometry(n, offset):
    stencil = (0, 1, offset)
    successors = tuple(tuple((i+d) % n for d in stencil) for i in range(n))
    operations = []
    for m in range(n):
        transformed = {(m*d) % n for d in stencil}
        if gcd(m, n) == 1 and any(transformed == {(b+d) % n for d in stencil} for b in range(n)):
            for dx in range(n):
                operations.append(tuple(1 << ((m*i+dx) % n) for i in range(n)))
    return successors, operations


def layer(successors, operations):
    n = len(successors)
    labels = np.full(1 << n, -1, dtype=np.int32)
    representatives = []
    for mask in range(1 << n):
        if labels[mask] != -1:
            continue
        active = tuple(i for i in range(n) if mask & (1 << i))
        index = len(representatives)
        representatives.append(mask)
        for operation in operations:
            target = sum(operation[i] for i in active)
            require(labels[target] in (-1, index), "orbits form a partition")
            labels[target] = index
    return labels, representatives


def transfer_matrix(geometry):
    successors, operations = geometry
    labels, reps = layer(successors, operations)
    n = len(successors)
    capacity = 1 << n
    sites = capacity - 1
    size = len(reps)
    sectors = tuple(tuple(i for i, rep in enumerate(reps) if rep.bit_count() == k)
                    for k in range(n+1))
    indexes = np.empty(size, dtype=np.int32)
    for sector in sectors:
        indexes[list(sector)] = np.arange(len(sector))
    column = indexes[labels[::-1]]
    matrices = tuple(np.zeros((len(sectors[k]), len(sectors[n-k])), dtype=np.int64)
                     for k in range(n+1))
    storage = np.zeros(capacity, dtype=np.int64)
    for rid, mask in enumerate(reps):
        active = np.array([0], dtype=np.int32)
        counts = np.array([1], dtype=np.int64)
        rest = mask
        while rest:
            bit = rest & -rest
            src = bit.bit_length() - 1
            rest ^= bit
            targets = []
            weights = []
            for dst in successors[src]:
                half = 1 << dst
                allowed = (active & half) == 0
                targets.append(active[allowed] | half)
                weights.append(counts[allowed])
            joined = np.concatenate(targets)
            np.add.at(storage, joined, np.concatenate(weights))
            active = np.unique(joined)
            counts = storage[active]
            storage[active] = 0

        k = mask.bit_count()
        row = matrices[k][indexes[rid]]
        np.add.at(row, column[active], counts)
        require(row.sum() <= 3**k, "transfer row-sum bound")
        require(row[indexes[labels[sites ^ mask]]] > 0, "identity matching")
    return matrices, size

def log_upper(x):
    scale = 0
    while x > 2:
        x /= 2
        scale += 1

    def small_log_upper(value):
        z = (value-1)/(value+1)
        terms = sum((z**(2*j+1)/(2*j+1) for j in range(18)), F(0))
        tail = z**37/(37*(1-z*z))
        return 2*(terms+tail)

    return scale*small_log_upper(F(2)) + small_log_upper(x)


def certify_upper(geometry):
    matrices, count = transfer_matrix(geometry)
    n = len(geometry[0])
    cap = 1 << 28
    require(3**n*cap < 1 << 63, "two transfer steps fit in int64")
    ratio = F(0)
    largest = None
    for k in range(n//2+1):
        left, right = matrices[k], matrices[n-k]
        candidate = np.ones(len(left), dtype=np.int64)
        for _ in range(22):
            applied = left @ (right @ candidate)
            maximum = int(applied.max())
            candidate = np.array([max(1, int(a)*cap//maximum) for a in applied], dtype=np.int64)
        applied = left @ (right @ candidate)
        test = max(F(int(a), int(v)) for a, v in zip(applied, candidate))
        if test > ratio:
            ratio, largest = test, k
    return log_upper(ratio)/(2*n), count, ratio, largest


def main():
    counts = count_cycles()
    gap = integral(counts[6]+counts[8])
    lower = lower_log(F(3125, 1296))/2 + gap
    upper, orbits, ratio, sector = certify_upper(cyclic_geometry(21, 5))
    require(orbits == 33464, "all layer orbits are present")
    scale = 10**9
    low = F(lower*scale // 1, scale)
    high = F(-(-upper*scale // 1), scale)
    print("paths", dict(sorted(counts.items())), "gap lower", str(gap))
    print("transfer orbits", orbits, "maximizing sector", sector,
          "squared radius upper", str(ratio))
    print(json.dumps({"interval": [str(low), str(high)]}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Integer-arithmetic variational certificate for the pyrochlore lattice."""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
import json
from random import Random
import sys

PERIOD = (6, 6, 3)
D = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
RING_EDGES = [(i, i + 1) for i in range(5)] + [(0, 5)]


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def label(site):
    p, t = site
    x, y, z = (a % l for a, l in zip(p, PERIOD))
    return 4 * ((x * PERIOD[1] + y) * PERIOD[2] + z) + t


def neighbors(site):
    p, t = site
    b = sub(p, D[t])
    for u in range(4):
        if u != t:
            yield p, u                 # same A endpoint
            yield add(b, D[u]), u      # same B endpoint


def induced_edges(sites):
    index = {site: i for i, site in enumerate(sites)}
    assert len(index) == len(sites)
    return sorted((i, index[q]) for i, p in enumerate(sites)
                  for q in neighbors(p) if q in index and i < index[q])


def ring_cover(cells, nsites):
    reps = {}
    for p in cells:
        for types in permutations(range(4), 3):
            q = p
            ring = []
            for step, t in enumerate(types + types):
                if step % 2 == 0:
                    ring.append((q, t))
                    q = sub(q, D[t])
                else:
                    q = add(q, D[t])
                    ring.append((q, t))
            key = tuple(sorted(map(label, ring)))
            assert q == p and len(set(key)) == 6
            reps.setdefault(key, ring)

    keys = sorted(reps)
    masks = []
    incident = [0] * nsites
    for i, key in enumerate(keys):
        masks.append(sum(1 << j for j in key))
        for j in key:
            incident[j] |= 1 << i
    conflicts = []
    for key in keys:
        conflict = 0
        for j in key:
            conflict |= incident[j]
        conflicts.append(conflict)

    rng = Random(42)  # only orders branches; the cover is checked exactly
    visits = 0

    def search(uncovered, live):
        nonlocal visits
        visits += 1
        if uncovered == 0:
            return []
        bits = uncovered
        best_count = len(keys) + 1
        while bits:
            b = bits & -bits
            bits ^= b
            choices = incident[b.bit_length() - 1] & live
            count = choices.bit_count()
            if count == 0:
                return None
            if count < best_count:
                best = choices
                best_count = count
                if count == 1:
                    break
        options = []
        while best:
            b = best & -best
            best ^= b
            options.append(b.bit_length() - 1)
        rng.shuffle(options)
        for i in options:
            tail = search(uncovered ^ masks[i], live & ~conflicts[i])
            if tail is not None:
                return [i] + tail
        return None

    cover = search((1 << nsites) - 1, (1 << len(keys)) - 1)
    assert cover is not None
    rings = [reps[keys[i]] for i in cover]
    assert sorted(label(s) for r in rings for s in r) == list(range(nsites))
    assert all(induced_edges(r) == sorted(RING_EDGES) for r in rings)
    print(f'{len(keys)} candidate rings; {len(rings)} in cover ({visits} search nodes)',
          file=sys.stderr)
    return rings


def make_pair(rings):
    loc = {label(s): (i, k) for i, r in enumerate(rings) for k, s in enumerate(r)}
    groups = defaultdict(list)
    for i, ring in enumerate(rings):
        for k, site in enumerate(ring):
            for p, t in neighbors(site):
                j, l = loc[label((p, t))]
                if j > i:
                    q, u = rings[j][l]
                    shift = sub(p, q)
                    assert u == t and all(a % b == 0 for a, b in zip(shift, PERIOD))
                    groups[i, j, shift].append((k, l + 6))

    i, j, shift = min(key for key, bonds in groups.items() if len(bonds) == 4)
    cluster = rings[i] + [(add(p, shift), t) for p, t in rings[j]]
    edges = induced_edges(cluster)
    expected = (RING_EDGES + [(a + 6, b + 6) for a, b in RING_EDGES]
                + groups[i, j, shift])
    assert edges == sorted(expected) and len(edges) == 16
    remaining = [r for k, r in enumerate(rings) if k not in (i, j)]
    print(f'Paired rings {i} and {j}, relative translation {shift}', file=sys.stderr)
    return remaining, cluster, edges


def apply_g(v, edges):
    # G = 4H = sum_edges (2 * swap - I), in the spin-z product basis.
    w = [-len(edges) * a for a in v]
    for i, j in edges:
        mask = (1 << i) | (1 << j)
        for x, a in enumerate(v):
            z = x & mask
            y = x ^ mask if z != 0 and z != mask else x
            w[y] += 2 * a
    return w


def polynomial_step(v, edges, c):
    return [c * a - b for a, b in zip(v, apply_g(v, edges))]


def energy(v, edges):
    norm_squared = sum(a * a for a in v)
    assert norm_squared > 0
    numerator = sum(a * b for a, b in zip(v, apply_g(v, edges)))
    return Fraction(numerator, 4 * norm_squared)


def main():
    cells = list(product(*(range(l) for l in PERIOD)))
    nsites = 4 * len(cells)
    rings = ring_cover(cells, nsites)
    remaining, cluster, pair_edges = make_pair(rings)
    assert sorted(label(s) for c in remaining + [cluster] for s in c) == list(range(nsites))

    # Product of three unnormalized two-spin singlets on consecutive pairs.
    v = [0] * (1 << 6)
    for bits in product((0, 1), repeat=3):
        x = sum(1 << (2 * i + b) for i, b in enumerate(bits))
        v[x] = (-1) ** sum(bits)
    for _ in range(60):
        v = polynomial_step(v, RING_EDGES, 16)
    e6 = energy(v, RING_EDGES)
    u = [a * b for b in v for a in v]  # low six bits = first ring
    w = polynomial_step(u, pair_edges, 32)
    e12 = energy(w, pair_edges)
    exact = (len(remaining) * e6 + e12) / nsites

    # Exact upward rounding to a decimal grid, then exact record comparison.
    grid = 10**8
    hi = Fraction(-((-exact.numerator * grid) // exact.denominator), grid)
    lo = Fraction(-3, 4)
    assert lo <= exact <= hi < Fraction('-0.46713')
    x = -12 * hi - 2
    assert x > 0 and x * x > 13  # hi < -(2+sqrt(13))/12
    print('Checked periods, all induced bonds, and exact energy comparison.', file=sys.stderr)
    print(json.dumps({'interval': [str(lo), str(hi)]}))


if __name__ == '__main__':
    main()

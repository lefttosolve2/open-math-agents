"""Periodic twelve-spin product state, checked by integer arithmetic."""

import json
from fractions import Fraction
from itertools import combinations, product


OFFSETS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
PERIOD = (4, 4, 6)


def add(p, q, sign=1):
    return tuple(x + sign*y for x, y in zip(p, q))


def ring(p, directions):
    sites = []
    for step, k in enumerate(directions * 2):
        if step % 2:
            p = add(p, OFFSETS[k], -1)
        sites.append((p, k))
        if step % 2 == 0:
            p = add(p, OFFSETS[k])
    return sites


def adjacent(a, b):
    p, i = a
    q, j = b
    return p == q or add(p, OFFSETS[i]) == add(q, OFFSETS[j])


def verify_tiling():
    seen = set()
    for t, z in product(range(4), (0, 2, 3, 5)):
        if z in (0, 3):
            anchor = (t, t + (z == 3), z)
            sites = ring(anchor, (0, 1, 2)) + ring(anchor, (1, 2, 3))
        else:
            anchor = (t, -t + 3*(z == 5), z)
            sites = ring(anchor, (0, 2, 3)) + ring(add(anchor, (0, 2, 0)), (0, 1, 3))
        for p, k in sites:
            key = (tuple(x % n for x, n in zip(p, PERIOD)), k)
            assert sum(p) % 2 == 0 and key not in seen
            seen.add(key)
        # Determine the induced graph on the lifted sites, before reduction mod periods.
        bonds = {(i, j) for i, j in combinations(range(12), 2) if adjacent(sites[i], sites[j])}
        internal = {(i, j) for i, j in bonds if i//6 == j//6}
        cycles = {(i, i+1) for i in range(11) if i % 6 != 5} | {(0,5), (6,11)}
        assert internal == cycles
        cross = bonds - cycles
        a = sorted({i for i, j in cross})
        b = sorted({j for i, j in cross})
        assert len(a) == len(b) == 2 and cross == set(product(a,b))
        assert tuple(a) in cycles and tuple(b) in cycles
    assert len(seen) == 4 * (4*4*6//2)


def cluster_energy():
    bonds = [(base+i, base+(i+1)%6) for base in (0,6) for i in range(6)]
    bonds.extend(product((0,1), (6,7)))
    masks = [s for s in range(1<<12) if s.bit_count() == 6]
    indices = {s:i for i,s in enumerate(masks)}
    diagonal, neighbors, vector = [], [], []
    for s in masks:
        flips = []
        for a,b in bonds:
            if ((s>>a) ^ (s>>b)) & 1:
                flips.append(indices[s ^ (1<<a) ^ (1<<b)])
        neighbors.append(flips)
        diagonal.append(len(bonds) - 2*len(flips))
        pairs = [(s >> (2*i)) & 3 for i in range(6)]
        vector.append((-1)**pairs.count(2) if all(p in (1,2) for p in pairs) else 0)

    def four_h(v):
        return [d*x + 2*sum(v[j] for j in js)
                for d,x,js in zip(diagonal,v,neighbors)]

    for _ in range(40):
        hv = four_h(vector)
        vector = [16*x - y for x,y in zip(vector,hv)]
    hv = four_h(vector)
    return Fraction(sum(x*y for x,y in zip(vector,hv)), 4*sum(x*x for x in vector))


if __name__ == "__main__":
    verify_tiling()
    energy = cluster_energy() / 12
    scale = 10**12
    upper = -((-energy * scale) // 1)
    print(json.dumps({"interval":["-3/4", f"{upper}/{scale}"]}))

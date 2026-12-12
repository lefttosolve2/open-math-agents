"""Exact checks for revised witnesses on the cell construction in LTS PR #226297."""

import json
from collections import defaultdict
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
from math import comb

HEX = ((0,0,0),(0,0,1),(1,0,0),(1,-1,1),(1,-1,0),(0,-1,1))
NEXT_HEX = ((0,0,1),(0,1,0),(0,1,1),(1,1,0),(1,0,1),(1,0,0))
DOMINO = tuple(dict.fromkeys(HEX + NEXT_HEX))
DECIMAL_SCALE = 10**9
MARTINI_SCALE = 10**12
# tile, index of its translation sublattice, p numerator, s numerator,
# t numerator, direction of Kagome minus martini, expected count of tests.
WITNESSES = (
    (HEX, 3, 523685695, 807980097581, 524303879906, -1, 630),
    (DOMINO, 5, 525482830, 807082899527, 525492397371, 1, 12012),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def embed(v):
    x, y, side = v
    return 2*x + y + side, 3*y + side


def neighbours(v):
    x, y, side = v
    step = 1 if side else -1
    return ((x,y,1-side), (x+step,y,1-side), (x,y+step,1-side))


def make_cell(vertices, index):
    # One representative for each honeycomb site modulo the kernel of
    # (x,y) -> x+2y in Z/indexZ, in each of the two vertex classes.
    labels = {v:i for i,v in enumerate(vertices)}
    cosets = {(c, (x+2*y) % index) for x,y,c in vertices}
    require(len(vertices) == len(labels) == len(cosets) == 2*index, "not a fundamental cell")
    center_x = sum(embed(v)[0] for v in vertices)
    center_y = sum(embed(v)[1] for v in vertices)
    count = len(vertices)
    edges, edge_ids, incident = [], {}, []
    for i, v in enumerate(vertices):
        ports = []
        for u in neighbours(v):
            key = tuple(sorted((u,v)))
            if key not in edge_ids:
                edge_ids[key] = len(edges)
                a,b = embed(v)
                c,d = embed(u)
                edges.append((i, labels.get(u), ((a+c)*count - 2*center_x, (b+d)*count - 2*center_y)))
            ports.append(edge_ids[key])
        incident.append(ports)

    def half(x, y):
        return int(y < 0 or (y == 0 and x < 0))

    def cyclic_less(a, b):
        x,y = edges[a][2]
        u,v = edges[b][2]
        sides = half(x,y) - half(u,v)
        if sides:
            return sides
        det = x*v-y*u
        require(det != 0, "tied boundary rays")
        return -1 if det > 0 else 1

    border = tuple(sorted((k for k,e in enumerate(edges) if e[1] is None),
                          key=cmp_to_key(cyclic_less)))
    inner = [(a,b) for a,b,_ in edges if b is not None]
    degrees = [sum(i in e for e in inner) for i in range(count)]
    perimeter = [[] for _ in vertices]
    for a,b in inner:
        if degrees[a] != 3 or degrees[b] != 3:
            perimeter[a].append(b)
            perimeter[b].append(a)
    require(all(len(v) == 2 for v in perimeter), "boundary is not a cycle")
    walk, here, before = [], 0, -1
    while not walk or here != 0:
        require(here not in walk, "premature perimeter repeat")
        walk.append(here)
        dest = next(v for v in perimeter[here] if v != before)
        before, here = here, dest
    require(len(walk) == len(vertices), "disjoint perimeter")
    port_cycle = tuple(e for v in walk for e in border if edges[e][0] == v)
    require(any(border == cyc[k:]+cyc[:k] for cyc in (port_cycle, port_cycle[::-1])
                for k in range(len(cyc))), "incorrect cyclic port order")

    # Choose a small frontier order; affects speed, not the events counted.
    last = (1 << count) - 1
    widths = [sum(((mask >> a) ^ (mask >> b)) & 1 for a,b in inner)
              for mask in range(last+1)]
    cost = [0] + [None]*last
    order_end = [None]*(last+1)
    for mask in range(last):
        for i in range(count):
            if (mask >> i) & 1:
                continue
            extended = mask | (1 << i)
            proposal = cost[mask] + (1 << widths[extended])
            if cost[extended] is None or proposal < cost[extended]:
                cost[extended] = proposal
                order_end[extended] = i
    rev_order, mask = [], last
    while mask:
        tail = order_end[mask]
        rev_order.append(tail)
        mask ^= 1 << tail
    return edges, incident, border, rev_order[::-1]


def canonical(seq):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in seq)


def states(p, denominator, is_triangle):
    q = denominator - p
    require(0 < p < denominator, "invalid bond probability")
    if is_triangle:
        empty, pair, all_join = q**3, p*q*q, 3*p*p*q + p**3
    else:
        empty, pair, all_join = q**3 + 3*p*q*q, p*p*q, p**3
    require(empty+3*pair+all_join == denominator**3, "incorrect local mass")
    return (((), empty), ((0,1), pair), ((0,2), pair), ((1,2), pair), ((0,1,2), all_join))


def distribution(cell, vertices, kagome_p, star_s, triangle_t):
    edges, incident, border, order = cell
    live = border
    counts = {tuple(range(len(border))): 1}
    done = set()
    denominator = 1
    for v in order:
        ports = incident[v]
        now = live + tuple(e for e in ports if e not in live)
        shifted = tuple(now.index(e) for e in ports)
        done.add(v)
        keep = tuple(i for i,e in enumerate(now) if edges[e][1] is None or
                     edges[e][0] not in done or edges[e][1] not in done)
        triangle = kagome_p is not None or vertices[v][2] == 0
        p,d = kagome_p if kagome_p is not None else (triangle_t if triangle else star_s)
        local = [(tuple(shifted[k] for k in joined), weight)
                 for joined,weight in states(p,d,triangle)]
        updated = defaultdict(int)
        for partition, weight in counts.items():
            base = partition + tuple(range(len(live),len(now)))
            for joined, factor in local:
                if joined:
                    names = {base[i] for i in joined}
                    label = base[joined[0]]
                    key = canonical(label if base[i] in names else base[i] for i in keep)
                else:
                    key = canonical(base[i] for i in keep)
                updated[key] += weight*factor
        counts = updated
        live = tuple(now[i] for i in keep)
        denominator *= d**3
        require(sum(counts.values()) == denominator, "incorrect total mass")
    require(live == border, "lost or reordered a boundary port")
    return counts, denominator


def noncrossing(n):
    interleavings = tuple(combinations(range(n), 4))
    def visit(w, blocks):
        if len(w) == n:
            yield w
        else:
            for j in range(blocks+1):
                k = len(w)
                if not any(d == k and w[a] == w[c] and w[b] == j != w[a]
                           for a,b,c,d in interleavings):
                    yield from visit(w + (j,), max(blocks,j+1))
    out = tuple(visit((0,),1))
    require(len(out) == len(set(out)) == comb(2*n,n)//(n+1), "incorrect noncrossing enumeration")
    return out


def generating_edges(w):
    first = {}
    return tuple((first[k], i) for i,k in enumerate(w) if first.setdefault(k,i) != i)


def find(parent, k):
    while parent[k] != k:
        k = parent[k]
    return k


def least_advantage(kagome, martini, n, direction):
    a, da = kagome
    b, db = martini
    exterior = noncrossing(n)
    require(set(a) <= set(exterior) and set(b) <= set(exterior), "crossing partition in cell")
    weighted = [(generating_edges(w), direction*(a.get(w,0)*db - b.get(w,0)*da))
                for w in sorted(a.keys() | b.keys())]
    require(sum(weight for _,weight in weighted) == 0, "signed difference has nonzero mass")
    tests = 0
    minimum = None
    for outside in exterior:
        blocks = max(outside) + 1
        pairs = tuple(combinations(range(blocks),2))
        if not pairs:
            continue
        margins = [0]*len(pairs)
        for generating, weight in weighted:
            parent = list(range(blocks))
            for i,j in generating:
                parent[find(parent,outside[i])] = find(parent,outside[j])
            final = tuple(find(parent,k) for k in range(blocks))
            for k,(i,j) in enumerate(pairs):
                if final[i] == final[j]:
                    margins[k] += weight
        require(all(v > 0 for v in margins), f"bad domination for exterior {outside}")
        least_here = min(margins)
        minimum = least_here if minimum is None else min(minimum, least_here)
        tests += len(margins)
    require(minimum is not None, "nothing compared")
    return tests, minimum, da*db


def martini_sign(s, t):
    # Numerator of P(all terminal connections) - P(no terminal connection).
    # Both probabilities use denominator MARTINI_SCALE**6.
    d = MARTINI_SCALE
    off_s, off_t = d-s, d-t
    p_all = s**3 * (3*t*t*d - 2*t**3)
    p_none = (off_s**3*d**3 + 3*s*off_s**2*d**3
              + 3*s*s*off_s*off_t*(d*d-t*t) + s**3*off_t**3)
    return p_all - p_none


def run_witness(spec):
    vertices,index,p,s,t,direction,expected = spec
    cell = make_cell(vertices,index)
    star,triangle = (s,MARTINI_SCALE),(t,MARTINI_SCALE)
    kagome = distribution(cell,vertices,(p,DECIMAL_SCALE),star,triangle)
    martini = distribution(cell,vertices,None,star,triangle)
    boundary = len(cell[2])
    require(boundary == index+3, "unexpected boundary count")
    tests,numerator,denominator = least_advantage(kagome,martini,boundary,direction)
    require(tests == expected, "wrong number of boundary tests")
    offset = martini_sign(s,t)
    require(offset*direction > 0, "martini parameter on wrong side of critical curve")
    print(json.dumps({"ports": boundary, "checks": tests,
                      "min_numerator": str(numerator), "min_denominator": str(denominator),
                      "martini_numerator": str(offset),
                      "martini_denominator": str(MARTINI_SCALE**6)}, sort_keys=True))
    return Fraction(p,DECIMAL_SCALE)


def main():
    bounds = [run_witness(w) for w in WITNESSES]
    require(Fraction("0.523685") < bounds[0] < bounds[1] < Fraction("0.525484"),
            "not a strict tightening at both endpoints")
    print(json.dumps({"interval": [str(v) for v in bounds]}))


if __name__ == "__main__":
    main()

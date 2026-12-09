from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial
import json

import numpy as np


LOWER = Fraction("1.50675765")
UPPER = Fraction("1.511148")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Three queues, read oldest bit first. The first bit of the first queue
# is omitted from the stored state by simultaneous bit complementation.
@lru_cache(None)
def ice_gate():
    gate = []
    for outgoing in product(range(2), repeat=3):
        entries = []
        for incoming in product(range(2), repeat=3):
            internal = 1 + incoming[0] - outgoing[1] - outgoing[2]
            if sum(incoming) == sum(outgoing) and internal in (0, 1):
                source_index = (0, slice(None), incoming[1], slice(None),
                                incoming[2], slice(None))
                entries.append((incoming[0], source_index))
        require(1 <= len(entries) <= 3, "ice tensor")
        output_index = tuple(axis for bit in outgoing for axis in (slice(None), bit))
        gate.append((output_index, entries))
    return gate


def transfer_views(vector, lengths):
    a, b, c = lengths
    p, q, r = 1 << (a-2), 1 << (b-1), 1 << (c-1)
    # Leading source bit is either zero or one. For the latter, complement
    # all remaining bits. The destination's leading bit is always zero.
    sources = [v.reshape(2, p, 2, q, 2, r) for v in (vector, vector[::-1])]
    return sources, (p, 2, q, 2, r, 2)


def transfer(vector, lengths):
    sources, shape = transfer_views(vector, lengths)
    result = np.empty_like(vector)
    destination = result.reshape(shape)
    for output_index, entries in ice_gate():
        target = destination[output_index]
        high, index = entries[0]
        target[:] = sources[high][index]
        for high, index in entries[1:]:
            target += sources[high][index]
    return result


class FluxSectors:
    def __init__(self, width):
        self.width = width
        low_bits = (width-1)//2
        self.low = np.array([i.bit_count() for i in range(1 << low_bits)], dtype=np.uint8)
        self.high = np.array([i.bit_count() for i in range(1 << (width-1-low_bits))],
                             dtype=np.uint8)
        self.rows = [np.flatnonzero(self.high == i) for i in range(int(self.high.max())+1)]
        self.columns = [np.flatnonzero(self.low == i) for i in range(low_bits+1)]

    def normalize(self, vector):
        matrix = vector.reshape(self.high.size, self.low.size)
        peaks = [0] * (self.width//2 + 1)
        for high, rows in enumerate(self.rows):
            maxima = np.max(matrix[rows], axis=0)
            for low, columns in enumerate(self.columns):
                weight = high + low
                sector = min(weight, self.width - weight)
                peaks[sector] = max(peaks[sector], int(maxima[columns].max()))
        shift = np.array([max(0, x.bit_length()-40) for x in peaks], dtype=np.uint8)
        for high, rows in enumerate(self.rows):
            weight = self.low + high
            shifts = shift[np.minimum(weight, self.width-weight)]
            for start in range(0, rows.size, 64):
                block = rows[start:start+64]
                matrix[block] = np.maximum(matrix[block] >> shifts, 1)


def certify_upper():
    lengths = (4, 1, 22)
    width = sum(lengths)
    sectors = FluxSectors(width)
    witness = np.full(1 << (width-1), 1 << 39, dtype=np.uint64)
    require((1 << 40)*3**8 < (1 << 64), "power iteration word size")
    for _ in range(32):
        for _ in range(8):
            witness = transfer(witness, lengths)
        sectors.normalize(witness)
        require(0 < int(witness.min()) <= int(witness.max()) < 1 << 40, "witness range")

    # Verify the resulting column-vector inequality over every word.
    # Work on slices to avoid holding another full uint64 vector.
    sources, shape = transfer_views(witness, lengths)
    destination = witness.reshape(shape)
    scale = 10**6
    require((3*scale+1)*(1 << 40) < (1 << 64), "certificate word size")
    ceiling = 0
    for output_index, entries in ice_gate():
        denominator = destination[output_index]
        for i in range(denominator.shape[0]):
            for j in range(denominator.shape[1]):
                for k in range(0, denominator.shape[2], 1 << 17):
                    block = (i, j, slice(k, k+(1 << 17)))
                    divisor = denominator[block]
                    total = np.zeros_like(divisor)
                    for high, index in entries:
                        total += sources[high][index][block]
                    ratios = (scale*total + divisor - 1)//divisor
                    ceiling = max(ceiling, int(ratios.max()))
    require(Fraction(ceiling, scale) <= UPPER**2, "upper endpoint")
    return ceiling


class DiamondBall:
    shifts = ((0,0,0), (1,0,0), (0,1,0), (0,0,1))

    @classmethod
    def neighbors(cls, vertex):
        x, y, z, side = vertex
        step = 1 - 2*side
        return [(x+step*i, y+step*j, z+step*k, 1-side) for i,j,k in cls.shifts]

    def __init__(self, radius):
        vertices = [(0,0,0,0)]
        index = {vertices[0]: 0}
        layer = vertices[:]
        for _ in range(radius):
            new = []
            for vertex in layer:
                for neighbor in self.neighbors(vertex):
                    if neighbor not in index:
                        index[neighbor] = len(vertices)
                        vertices.append(neighbor)
                        new.append(neighbor)
            layer = new
        self.adj = [[] for _ in vertices]
        edges = {}
        for i, vertex in enumerate(vertices):
            for neighbor in self.neighbors(vertex):
                if neighbor in index:
                    j = index[neighbor]
                    edge = edges.setdefault((min(i,j), max(i,j)), len(edges))
                    self.adj[i].append((j, edge))
        self.edge_count = len(edges)

    def distances(self, start, omit_root=False):
        dist = [10**6]*len(self.adj)
        dist[start] = 0
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w, _ in self.adj[v]:
                if (not omit_root or w != 0) and dist[w] > dist[v]+1:
                    dist[w] = dist[v]+1
                    queue.append(w)
        return dist


def layer_intersections(groups, mask):
    """Add one to the score of each object in mask."""
    carry = 0
    for k, group in enumerate(groups):
        common = group & mask
        groups[k] = (group ^ common) | carry
        carry = common
    if carry:
        groups.append(carry)


def trail_census(graph, limit):
    (first, edge1), (last, edge2) = graph.adj[0][:2]
    distance1, distance2 = graph.distances(first), graph.distances(last)
    used = bytearray(graph.edge_count)
    used[edge1] = used[edge2] = 1

    def halves(mid, steps, distance):
        path, bonds = [mid], []
        def walk(v, remaining):
            if remaining == 0:
                if distance[v] == 0:
                    yield tuple(path), tuple(bonds)
                return
            for w, e in graph.adj[v]:
                if used[e] or distance[w] >= remaining:
                    continue
                used[e] = 1
                path.append(w)
                bonds.append(e)
                yield from walk(w, remaining-1)
                used[e] = 0
                path.pop()
                bonds.pop()
        yield from walk(mid, steps)

    census = Counter()
    for half in range(2, limit//2):
        length = 2*half + 2
        for mid in range(len(graph.adj)):
            if max(distance1[mid], distance2[mid]) > half or distance1[mid]%2 != half%2:
                continue
            vertex_masks, edge_masks, repeats = {}, {}, {}
            for i, (path, bonds) in enumerate(halves(mid, half, distance2)):
                bit = 1 << i
                vertices = set(path)
                score = len(path) - len(vertices)
                repeats[score] = repeats.get(score, 0) | bit
                for v in vertices:
                    vertex_masks[v] = vertex_masks.get(v, 0) | bit
                for e in bonds:
                    edge_masks[e] = edge_masks.get(e, 0) | bit
            if not repeats:
                continue
            for path, bonds in halves(mid, half, distance1):
                blocked = 0
                for e in bonds:
                    blocked |= edge_masks.get(e, 0)
                groups = [repeats.get(k, 0) & ~blocked for k in range(max(repeats)+1)]
                if not any(groups):
                    continue
                vertices = set(path) | {0}
                base = len(vertices) + half
                for v in vertices - {mid}:
                    mask = vertex_masks.get(v, 0)
                    if mask:
                        layer_intersections(groups, mask)
                for k, group in enumerate(groups):
                    if group:
                        census[length, base-k] += 3*group.bit_count()
    return census


def rooted_polygons(graph, limit, first, last):
    start, end = graph.adj[0][first][0], graph.adj[0][last][0]
    distance = graph.distances(end, omit_root=True)
    used = {0, start}
    vertices, edges = [start], []
    def walk(v):
        if v == end:
            yield tuple(vertices), tuple(edges)
            return
        for w, e in graph.adj[v]:
            if w in used or len(edges)+1+distance[w] > limit-2:
                continue
            used.add(w)
            vertices.append(w)
            edges.append(e)
            yield from walk(w)
            edges.pop()
            vertices.pop()
            used.remove(w)
    yield from walk(start)


def contact_pairs(graph):
    short = defaultdict(list)
    for vertices, edges in rooted_polygons(graph, 16, 0, 1):
        short[len(vertices)+1].append((vertices, edges))
    index = {}
    for length, polygons in short.items():
        vertex_masks, edge_masks = defaultdict(int), defaultdict(int)
        for i, (vertices, edges) in enumerate(polygons):
            bit = 1 << i
            for v in vertices:
                vertex_masks[v] |= bit
            for e in edges:
                edge_masks[e] |= bit
        index[length] = len(polygons), vertex_masks, edge_masks

    pairs = Counter()
    for vertices, edges in rooted_polygons(graph, 18, 2, 3):
        right = len(vertices)+1
        for left, (count, vertex_masks, edge_masks) in index.items():
            if left > right:
                continue
            bad_vertex = bad_edge = 0
            for v in vertices:
                bad_vertex |= vertex_masks.get(v, 0)
            for e in edges:
                bad_edge |= edge_masks.get(e, 0)
            ways = 3 if left == right else 6
            pairs[left+right, "unique contact"] += ways*(count-bad_vertex.bit_count())
            pairs[left+right, "marked contact"] += ways*(count-bad_edge.bit_count())
    return pairs


def short_conflicts(graph, census):
    limit = 16
    start, anchor = graph.adj[0][0]
    distance = graph.distances(0)
    used, vertices = {anchor}, {0, start}
    trails = defaultdict(list)
    def walk(v, length):
        if v == 0:
            trails[length, length-len(vertices)].append(tuple(used))
        for w, e in graph.adj[v]:
            if e in used or length+1+distance[w] > limit:
                continue
            used.add(e)
            fresh = w not in vertices
            vertices.add(w)
            walk(w, length+1)
            if fresh:
                vertices.remove(w)
            used.remove(e)
    walk(start, 1)
    classes = sorted(trails)
    require({(l,l-j): len(items) for (l,j),items in trails.items()} ==
            {key: n for key,n in census.items() if key[0] <= limit}, "short census")
    mean = defaultdict(Fraction)
    for index, (m,k) in enumerate(classes):
        partners = trails[m,k]
        masks = defaultdict(int)
        for i, edges in enumerate(partners):
            bit = 1 << i
            for e in edges:
                if e != anchor:
                    masks[e] |= bit
        all_partners = (1 << len(partners))-1
        for l,j in classes[index:]:
            histogram = Counter()
            for edges in trails[l,j]:
                groups = [all_partners]
                for e in edges:
                    mask = masks.get(e, 0)
                    if mask:
                        layer_intersections(groups, mask)
                for h, group in enumerate(groups):
                    histogram[h+1] += group.bit_count()
            weighted = sum(Fraction(n,h) for h,n in histogram.items())
            mean[l,j] += l*weighted/(len(trails[l,j])*3**(m-k))
            if (l,j) != (m,k):
                mean[m,k] += m*weighted/(len(partners)*3**(l-j))
    return mean


# Per-vertex simple polygons. Table 12, Guttmann and Jensen (Clisby's census).
POLYGONS = dict(zip(range(6,35,2), (
    2, 3, 24, 94, 582, 3126, 19402, 118110, 759846, 4930656,
    32852424, 221672022, 1519813822, 10538532360, 73902970188)))


def certify_lower():
    limit = 28
    graph = DiamondBall(limit//2)
    census = trail_census(graph, limit)
    for length in range(6, limit+1, 2):
        require(2*census[length,length] == length*POLYGONS[length], "polygon census")
    pairs = contact_pairs(graph)
    exact = short_conflicts(graph, census)

    # Activity per lattice vertex, classed by edge count, branching vertices
    # (a lower bound of one for marked pairs), and whether this is a marked pair.
    mass = defaultdict(Fraction)
    for (length, vertices), count in census.items():
        mass[length, length-vertices, False] += Fraction(2*count, length*3**vertices)
    for length, count in POLYGONS.items():
        if length > limit:
            mass[length, 0, False] += Fraction(count, 3**length)
    for (length, kind), count in pairs.items():
        if kind == "unique contact" and length > limit:
            mass[length, 1, False] += Fraction(6*count, 3**length)
        if kind == "marked contact":
            mass[length, 1, True] += Fraction(2*count, 3**length)

    pressure = Fraction(0)
    for (length, branches, marked), activity in mass.items():
        use_exact = not marked and (length, branches) in exact
        short_part = exact[length, branches] if use_exact else 0
        edge_mass = pair_mass = Fraction(0)
        cover = Fraction(1, 3**length) if branches == 0 and not use_exact else Fraction(0)
        for (k, j, pair), weight in mass.items():
            if use_exact and not pair and (k,j) in exact:
                continue
            edge_mass += k*weight/2
            pair_mass += (k+4*j)*weight/6
            if k >= length and j:
                cover += k*weight/2 if pair else (k+4*j)*weight/6
        # Two bounds on the expected total activity of the closed neighborhood.
        conflict = short_part + length*(edge_mass-pair_mass) + min(cover, pair_mass)
        require(conflict > 0, "conflict estimate")
        integral = (1-(1+conflict/length)**(1-length))*length/(conflict*(length-1))
        pressure += activity*integral
    require(pressure > 0, "pressure sign")
    lower = Fraction(3,2)*sum(pressure**k/factorial(k) for k in range(6))
    require(lower >= LOWER, "lower endpoint")
    return lower*10**12//1


if __name__ == "__main__":
    floor_lower = certify_lower()
    upper_square = certify_upper()
    print("Lower certificate, rounded down in trillionths:", floor_lower)
    print("Upper squared bound, rounded up in millionths:", upper_square)
    print(json.dumps({"interval": ["1.50675765", "1.511148"]}))

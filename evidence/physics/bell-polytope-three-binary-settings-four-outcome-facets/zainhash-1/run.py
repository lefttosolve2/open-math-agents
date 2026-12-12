"""Exact facet enumeration and ridge certificate for the (3,3,4,2) Bell polytope."""

import argparse
import base64
import json
import zlib
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, gcd, lcm, prod
from operator import or_


def primitive(vector):
    vector = tuple(vector)
    divisor = reduce(gcd, vector, 0)
    return tuple(x // divisor for x in vector) if divisor > 1 else vector


def positive_pivot(vector):
    vector = primitive(vector)
    if next((x for x in vector if x), 0) < 0:
        return tuple(-x for x in vector)
    return vector


def row_basis(rows):
    """Reduced row echelon basis over Q, stored as primitive integer rows."""
    basis = []
    for row in rows:
        for pivot, known in basis:
            if row[pivot]:
                row = primitive(
                    known[pivot] * x - row[pivot] * y for x, y in zip(row, known)
                )
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is None:
            continue
        row = positive_pivot(row)
        for j, (old_pivot, known) in enumerate(basis):
            if known[pivot]:
                updated = (
                    row[pivot] * x - known[pivot] * y for x, y in zip(known, row)
                )
                basis[j] = old_pivot, positive_pivot(updated)
        basis.append((pivot, row))
        basis.sort()
    return tuple(row for _, row in basis)


def kernel(basis, n):
    """Kernel columns of a row_basis matrix with n columns, over Q."""
    pivots = [next(i for i, x in enumerate(row) if x) for row in basis]
    denominator = lcm(*(row[p] for p, row in zip(pivots, basis)))
    result = []
    for t in sorted(set(range(n)) - set(pivots)):
        v = [0] * n
        v[t] = denominator
        for p, row in zip(pivots, basis):
            v[p] = -row[t] * (denominator // row[p])
        result.append(primitive(v))
    return tuple(result)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** j * x * determinant([r[:j] + r[j + 1 :] for r in rows[1:]])
        for j, x in enumerate(rows[0])
        if x
    )


def mask(indices):
    return sum(1 << i for i in indices)


POINTS = [tuple(i for i in range(8) if m & (1 << i)) for m in range(256)]
B = [(1,) + tuple((i >> k) & 1 for k in range(3)) for i in range(8)]
GROUP = [
    tuple(sum((((i >> p[k]) & 1) ^ flip[k]) << k for k in range(3)) for i in range(8))
    for p in permutations(range(3))
    for flip in product(range(2), repeat=3)
]
MOVE = [tuple(mask(p[g] for g in points) for points in POINTS) for p in GROUP]
FULL = 255
POSITIVITY = ((15, 255, 255, 255), (255,) * 4, (255,) * 4)


@cache
def canonical(cells):
    """Twelve tight-contact masks, modulo outcome and setting permutations."""
    return min(
        tuple(sorted(tuple(sorted(perm[m] for m in row)) for row in cells))
        for perm in MOVE
    )


class HeightProblem:
    def __init__(self, active):
        self.active = active
        self.points = POINTS[active]
        self.outside = POINTS[FULL ^ active]
        self.bases = {}
        for base in combinations(self.points, 4):
            rows = [B[g] for g in base]
            det = determinant(rows)
            if not det:
                continue
            # Each of the eight rows gives barycentric coordinates / abs(det).
            sign = 1 if det > 0 else -1
            coords = [
                tuple(
                    sign * determinant(rows[:j] + [point] + rows[j + 1 :])
                    for j in range(4)
                )
                for point in B
            ]
            self.bases[base] = abs(det), coords
        if not self.bases:
            return
        self.origin = next(iter(self.bases))
        self.free = tuple(g for g in self.points if g not in self.origin)
        self.dim = len(self.free)
        self.symmetry = [p for p, move in zip(GROUP, MOVE) if move[active] == active]
        self.relations = {}
        for base, (den, coords) in self.bases.items():
            self.relations[base] = {
                g: tuple(
                    den * (i == g) - (coords[g][base.index(i)] if i in base else 0)
                    for i in self.free
                )
                for g in self.points
            }
        # Adding one normal either leaves a span alone or adjoins that normal.
        normals = sorted(
            {
                positive_pivot(r)
                for rows in self.relations.values()
                for r in rows.values()
                if any(r)
            }
        )
        spans = {()}
        for normal in normals:
            spans.update(row_basis(old + (normal,)) for old in tuple(spans))
        self.flats = sorted({row_basis(kernel(span, self.dim)) for span in spans})

    @cache
    def upper_planes(self, h):
        """All majorizing affine planes with a full-dimensional contact set."""
        height = dict(zip(self.free, h))
        planes = {}
        for base, (den, coords) in self.bases.items():
            base_mask = mask(base)
            if any((base_mask & m) == base_mask for m in planes):
                continue
            values = tuple(
                sum(c * height.get(b, 0) for c, b in zip(weights, base))
                for weights in coords
            )
            if all(values[g] >= den * height.get(g, 0) for g in self.points):
                contact = mask(
                    g for g in self.points if values[g] == den * height.get(g, 0)
                )
                planes[contact] = den, values
        return planes

    @cache
    def equations(self, contacts):
        rows = []
        for contact in contacts:
            base = next(b for b in self.bases if (mask(b) & contact) == mask(b))
            rows.extend(self.relations[base][g] for g in POINTS[contact])
        return row_basis(rows)

    @cache
    def intrinsic_flat(self, h):
        if not any(h):
            return ()
        contacts = tuple(sorted(self.upper_planes(h)))
        return row_basis(kernel(self.equations(contacts), self.dim))

    @cache
    def transform(self, p, h):
        height = dict(zip(self.free, h))
        raw = [height.get(p.index(g), 0) for g in range(8)]
        den, coords = self.bases[self.origin]
        return tuple(
            den * raw[g] - sum(c * raw[b] for c, b in zip(coords[g], self.origin))
            for g in self.free
        )

    def canonical_heights(self, heights):
        def image(p):
            values = primitive(v for h in heights for v in self.transform(p, h))
            return tuple(
                sorted(
                    values[i : i + self.dim] for i in range(0, len(values), self.dim)
                )
            )

        return min(image(p) for p in self.symmetry)

    def height_triples(self):
        by_dim = [[u for u in self.flats if len(u) == k] for k in range(self.dim + 1)]
        # A line has just two orientations. Test them before combining flats.
        by_dim[1] = [
            u
            for u in by_dim[1]
            if any(
                self.intrinsic_flat(tuple(s * x for x in u[0])) == u for s in (1, -1)
            )
        ]
        found = set()
        for dims in combinations_with_replacement(range(self.dim + 1), 3):
            if sum(dims) == 0 or sum(dims) > self.dim + 1:
                continue
            for spaces in product(*(by_dim[k] for k in dims)):
                if any(
                    dims[i] == dims[i + 1] and spaces[i] > spaces[i + 1] for i in (0, 1)
                ):
                    continue
                columns = sum(spaces, ())
                null = kernel(row_basis(zip(*columns)), len(columns))
                if len(null) != 1:
                    continue
                coefficients = iter(null[0])
                heights = []
                for space in spaces:
                    coeff = [next(coefficients) for _ in space]
                    heights.append(
                        tuple(
                            sum(c * v[t] for c, v in zip(coeff, space))
                            for t in range(self.dim)
                        )
                    )
                if any(dim and not any(h) for dim, h in zip(dims, heights)):
                    continue
                for s in (1, -1):
                    signed = tuple(tuple(s * x for x in h) for h in heights)
                    if all(
                        self.intrinsic_flat(primitive(h)) == u
                        for h, u in zip(signed, spaces)
                    ):
                        found.add(self.canonical_heights(signed))
        return sorted(found)

    @cache
    def row_choices(self, h):
        planes = self.upper_planes(h)
        choices = []
        for cells in combinations_with_replacement(sorted(planes), 4):
            if reduce(or_, cells) != self.active:
                continue
            eq = self.equations(tuple(sorted(set(cells))))
            den = lcm(*(planes[m][0] for m in cells))
            # Least value over the four outcomes at each inactive Bob vertex.
            minima = tuple(
                min(planes[m][1][g] * (den // planes[m][0]) for m in cells)
                for g in self.outside
            )
            choices.append((cells, eq, den, minima))
        return choices

    @cache
    def one_dimensional(self, spaces):
        return constraint_rank(spaces, self.dim) == 2 * self.dim - 1

    def facets(self):
        for heights in self.height_triples():
            for selected in product(*(self.row_choices(h) for h in heights)):
                cells, equations, dens, minima = zip(*selected)
                if not self.one_dimensional(tuple(sorted(equations))):
                    continue
                den = lcm(*dens)
                if all(
                    sum(row[g] * (den // d) for row, d in zip(minima, dens)) > 0
                    for g in range(len(self.outside))
                ):
                    yield canonical(cells)


@cache
def constraint_rank(spaces, n):
    """Height equations on (h0,h1) after substituting h2=-h0-h1."""
    zero = (0,) * n
    e, f, g = spaces
    return len(
        row_basis([v + zero for v in e] + [zero + v for v in f] + [v + v for v in g])
    )


def enumerate_facets():
    found = {canonical(POSITIVITY)}
    for active in range(256):
        if active.bit_count() <= 4 or any(move[active] < active for move in MOVE):
            continue
        case = HeightProblem(active)
        if case.bases:
            found.update(case.facets())
    return found


# Ten blocks of four homogeneous coordinates: Bob alone, then the
# indicators [Alice(x)=a] for x=0,1,2 and a=0,1,2, each times (1,g).
VERTICES = []
for bob in range(8):
    for alice in product(range(4), repeat=3):
        blocks = (1,) + tuple(int(alice[x] == a) for x in range(3) for a in range(3))
        vector = tuple(flag * value for flag in blocks for value in B[bob])
        VERTICES.append((bob, alice, vector))


def is_tight(cells, bob, alice):
    return all(cells[x][a] & (1 << bob) for x, a in enumerate(alice))


def representative_equation(cells):
    rows = [v for b, a, v in VERTICES if is_tight(cells, b, a)]
    normals = kernel(row_basis(rows), 40)
    assert len(normals) == 1
    v = normals[0]
    if any(sum(i * j for i, j in zip(v, w)) < 0 for _, _, w in VERTICES):
        v = tuple(-i for i in v)
    return v


def check_equation(cells, normal):
    tight = []
    for bob, alice, v in VERTICES:
        slack = sum(i * j for i, j in zip(normal, v))
        assert slack >= 0 and (slack == 0) == is_tight(cells, bob, alice)
        if slack == 0:
            tight.append(v)
    assert len(row_basis(tight)) == 39


def oriented_classes(classes):
    # A row is sorted here, so the second stage only has to order its outcomes.
    owners = {}
    for j, cells in enumerate(classes):
        for move in MOVE:
            rows = tuple(tuple(sorted(move[m] for m in row)) for row in cells)
            for triple in set(permutations(rows)):
                assert owners.setdefault(triple, j) == j
    return owners


def row_multiplicity(row):
    return factorial(4) // prod(factorial(n) for n in Counter(row).values())


def incidence_index(classes):
    tree = defaultdict(lambda: defaultdict(list))
    row_types = set()
    orbit_sizes = [0] * len(classes)
    for (a, b, c), j in sorted(oriented_classes(classes).items()):
        row_types.update((a, b, c))
        tree[a][b].append((c, j))
        orbit_sizes[j] += prod(row_multiplicity(row) for row in (a, b, c))
    return sorted(row_types), tree, orbit_sizes


RANK = tuple(len(row_basis(B[g] for g in points)) for points in POINTS)


def cell_relations(points):
    # Pad a dependence of the restricted cube to all eight sites by zero.
    # Its four coordinates on sites 3,5,6,7 determine it uniquely.
    relations = kernel(row_basis(zip(*(B[g] for g in points))), len(points))
    return row_basis(
        tuple(v[points.index(i)] if i in points else 0 for i in (3, 5, 6, 7))
        for v in relations
    )


RELATIONS = tuple(cell_relations(points) for points in POINTS)


@cache
def match_rows(first, second):
    matches = []
    for arranged in set(permutations(second)):
        # Quotient the permutations preserving the labelled first facet row.
        if any(
            first[i] == first[i + 1] and arranged[i] > arranged[i + 1] for i in range(3)
        ):
            continue
        cells = tuple(a & b for a, b in zip(first, arranged))
        deficit = sum(4 - RANK[m] for m in cells)
        if deficit <= 2:
            matches.append((deficit, cells, arranged))
    return sorted(matches)


@cache
def restricted_row(active, cells):
    masks = tuple(m & active for m in cells)
    deficit = sum(4 - RANK[m] for m in masks)
    relations = (
        row_basis(row for m in masks for row in RELATIONS[m]) if deficit <= 2 else ()
    )
    return deficit, relations


def is_ridge(cells):
    active = reduce(or_, cells[0]) & reduce(or_, cells[1]) & reduce(or_, cells[2])
    if RANK[active] != 4:
        return False
    deficits, spaces = zip(*(restricted_row(active, row) for row in cells))
    deficit = sum(deficits)
    if deficit > 2:
        return False
    dimension = (
        2 * (active.bit_count() - 4)
        + deficit
        - constraint_rank(tuple(sorted(spaces)), 4)
    )
    return dimension == 2


def ridge_candidates(first, row_types, tree):
    choices = [
        {r: match_rows(f, r) for r in row_types if match_rows(f, r)} for f in first
    ]
    for a, ma in choices[0].items():
        for b, branches in tree[a].items():
            mb = choices[1].get(b)
            if not mb:
                continue
            for c, j in branches:
                mc = choices[2].get(c)
                if not mc:
                    continue
                for da, ca, qa in ma:
                    for db, cb, qb in mb:
                        if da + db > 2:
                            break
                        for dc, cc, qc in mc:
                            if da + db + dc > 2:
                                break
                            yield j, (qa, qb, qc), (ca, cb, cc)


@cache
def equal_label_multiplicity(first, second):
    numerator = prod(factorial(n) for n in Counter(first).values())
    denominator = prod(factorial(n) for n in Counter(zip(first, second)).values())
    return numerator // denominator


@cache
def vertex_filter(x, row):
    return sum(1 << i for i, (g, a, v) in enumerate(VERTICES) if row[a[x]] & (1 << g))


VERTEX_BITS = [sum(x << i for i, x in enumerate(v)) for _, _, v in VERTICES]


def has_38_independent_vertices(vertices):
    """A nonzero 38-minor modulo two is also nonzero over the rationals."""
    basis = [0] * 40
    rank = 0
    while vertices:
        bit = vertices & -vertices
        vertices ^= bit
        v = VERTEX_BITS[bit.bit_length() - 1]
        while v:
            pivot = v.bit_length() - 1
            if not basis[pivot]:
                basis[pivot] = v
                rank += 1
                if rank == 38:
                    return True
                break
            v ^= basis[pivot]
    return False


def adjacency(classes, listing=None):
    row_types, tree, sizes = incidence_index(classes)
    assert sum(sizes) == 23973264
    counts = []
    data = []
    for i, first in enumerate(classes):
        bits = bytearray()
        counts.append(Counter())
        for k, (j, second, intersection) in enumerate(
            ridge_candidates(first, row_types, tree)
        ):
            if k % 8 == 0:
                bits.append(0)
            if is_ridge(intersection):
                selected = (
                    vertex_filter(0, intersection[0])
                    & vertex_filter(1, intersection[1])
                    & vertex_filter(2, intersection[2])
                )
                assert has_38_independent_vertices(selected)
                bits[-1] |= 1 << (k % 8)
                multiplicity = prod(
                    equal_label_multiplicity(f, h) for f, h in zip(first, second)
                )
                counts[i][j] += multiplicity
                if i == listing:
                    print(
                        json.dumps(
                            dict(target=j, masks=second, multiplicity=multiplicity)
                        )
                    )
        data.append(bytes(bits))
    for i, neighbors in enumerate(counts):
        for j, n in neighbors.items():
            assert sizes[i] * n == sizes[j] * counts[j][i]
    incidences = sum(n * sum(row.values()) for n, row in zip(sizes, counts))
    assert incidences == 2 * 2877374232
    return data


def unpack_facets(text):
    classes, normals = [], []
    for line in text.strip().splitlines():
        masks, normal = line.split("|")
        cells = [int(m, 16) for m in masks.split()]
        coeff = tuple(map(int, normal.split()))
        assert len(cells) == 12 and len(coeff) == 40
        classes.append(tuple(tuple(cells[k : k + 4]) for k in (0, 4, 8)))
        normals.append(coeff)
    return classes, normals


def verify(listing=None):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    classes, normals = unpack_facets(FACET_DATA)
    assert len(row_basis(v for _, _, v in VERTICES)) == 40
    for cells, normal in zip(classes, normals):
        check_equation(cells, normal)
    assert len(set(classes)) == len(classes)
    enumerated = enumerate_facets()
    assert set(classes) == enumerated
    # A byte-aligned bit string per representative, with a length prefix.
    parts = adjacency(classes, listing)
    packed = b"".join(len(p).to_bytes(4, "big") + p for p in parts)
    assert packed == zlib.decompress(base64.b64decode(RIDGE_DATA))
    print(json.dumps({"interval": [str(len(enumerated))] * 2}))


# One line per facet class, in the order used by the ridge map.
FACET_DATA = """
0f ff ff ff ff ff ff ff ff ff ff ff | 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
17 17 17 ee 2b 2b 4d f9 8f 8f b3 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 -2 2 2 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 17 ee 2b 2b 4d f9 8f b3 b3 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 -2 2 2 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 0 -1 0 1 0 -1 1 0 0 -1 1 0
17 17 17 ee 2b 2b 4d f9 8f b3 d5 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 -2 2 2 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 0 -1 0 1 0 -1 1 0 0 0 0 0
17 17 17 ee 2b 4d f9 f9 8f 8f b3 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 -2 2 2 1 0 -1 1 1 0 1 -1 1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 17 ee 2b 4d f9 f9 8f b3 b3 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 -2 2 2 1 0 -1 1 1 0 1 -1 1 0 0 0 0 0 -1 0 1 0 -1 1 0 0 -1 1 0
17 17 17 fe 2b 2b 2b fd cf cf cf f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 -1 1
17 17 17 fe 2b 2b 2b fd cf cf f3 f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 0 0
17 17 17 fe 2b 2b 4d f9 8e 8e 8e f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 1 -1 -1 1 1 -1 -1 1 1 -1 -1 1
17 17 17 fe 2b 2b 4d f9 8e 8e f7 f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 1 -1 -1 1 1 -1 -1 1 0 0 0 0
17 17 17 fe 2b 2b 4d f9 8e f7 f7 f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 1 -1 -1 1 0 0 0 0 0 0 0 0
17 17 17 fe 2b 2b fd fd cf cf cf f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
17 17 17 fe 2b 2b fd fd cf cf f3 f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0
17 17 17 fe 2b 4d 71 e9 8f 8f b3 d5 | 2 0 -1 -1 -2 2 2 2 -2 2 2 2 -2 2 2 2 0 -1 1 1 0 1 -1 1 0 1 1 -1 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 17 fe 2b 4d f9 f9 8e 8e 8e f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 1 -1 1 0 0 0 0 1 -1 -1 1 1 -1 -1 1 1 -1 -1 1
17 17 17 fe 2b 4d f9 f9 8e 8e f7 f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 1 -1 1 0 0 0 0 1 -1 -1 1 1 -1 -1 1 0 0 0 0
17 17 17 fe 2b 4d f9 f9 8e f7 f7 f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 1 -1 1 0 0 0 0 1 -1 -1 1 0 0 0 0 0 0 0 0
17 17 17 fe 2b fd fd fd cf cf cf f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
17 17 17 fe 2b fd fd fd cf cf f3 f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0
17 17 17 fe 2f 2f 75 ec 8b 8b b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 -1 2 -1
17 17 17 fe 2f 2f 75 ec 8b b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 2 -1
17 17 17 fe 2f 2f 75 ec 8b b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 2 -1 0 0 0 0
17 17 17 fe 2f 2f 75 ec 8b b3 cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 0 1 0 -1 1 0 0 0 -1 1
17 17 17 fe 2f 2f 75 ec b3 b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 2 -1
17 17 17 fe 2f 2f 75 ec b3 b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 -1 2 -1 0 0 0 0
17 17 17 fe 2f 2f 75 ec b3 b3 cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 0 -1 1
17 17 17 fe 2f 2f 75 ec b3 cd cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 0 0 0 0 0 0 0
17 17 17 fe 2f 2f 75 ec b3 cd cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 0 -1 1 0 0 -1 1
17 17 17 fe 2f 2f 75 ec b3 cd d1 d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 0 -1 1 0 0 0 0
17 17 17 fe 2f 75 ec ec 8b 8b b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 2 -1
17 17 17 fe 2f 75 ec ec 8b b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 2 -1 0 -1 2 -1
17 17 17 fe 2f 75 ec ec 8b b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 2 -1 0 0 0 0
17 17 17 fe 2f 75 ec ec 8b b3 cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 0 1 0 -1 1 0 0 0 -1 1
17 17 17 fe 2f 75 ec ec b3 b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 -1 2 -1 0 -1 2 -1
17 17 17 fe 2f 75 ec ec b3 b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 -1 2 -1 0 0 0 0
17 17 17 fe 2f 75 ec ec b3 cd cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 -1 1 1 1 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 0 0 0 0 0 0 0
17 17 17 fe ab ab cd f1 ff ff ff ff | 1 0 0 -1 -1 1 1 1 -1 1 1 1 -1 1 1 1 0 -1 0 1 0 -1 0 1 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0
17 17 3e fc 4d 4d 71 eb 8f 8f b3 d5 | 2 0 -1 -1 -2 1 2 2 -2 1 2 2 -1 0 1 1 0 1 -1 1 0 1 -1 1 0 1 1 -1 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 3e fc 4d 4d 71 eb 8f b3 b3 d5 | 2 0 -1 -1 -2 1 2 2 -2 1 2 2 -1 0 1 1 0 1 -1 1 0 1 -1 1 0 1 1 -1 0 -1 0 1 0 -1 1 0 0 -1 1 0
17 17 3e fc 4d 4d 71 eb 8f b3 d5 d5 | 2 0 -1 -1 -2 1 2 2 -2 1 2 2 -1 0 1 1 0 1 -1 1 0 1 -1 1 0 1 1 -1 0 -1 0 1 0 -1 1 0 0 0 0 0
17 17 3e fc 4d 71 eb eb 8f 8f b3 d5 | 2 0 -1 -1 -2 1 2 2 -2 1 2 2 -1 0 1 1 0 1 -1 1 0 1 1 -1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 3e fc 4d 71 eb eb 8f b3 d5 d5 | 2 0 -1 -1 -2 1 2 2 -2 1 2 2 -1 0 1 1 0 1 -1 1 0 1 1 -1 0 0 0 0 0 -1 0 1 0 -1 1 0 0 0 0 0
17 17 7e e8 8b 8b b3 cd af af af f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 17 7e e8 8b 8b b3 cd af af f5 f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 0 0 0
17 17 7e e8 8b 8b b3 cd af f5 f5 f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 0 1 0 0 0 0 0 0 0 0
17 17 7e e8 8b b3 b3 cd af af af f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 17 7e e8 8b b3 b3 cd af af f5 f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 0 0 0
17 17 7e e8 8b b3 b3 cd af f5 f5 f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 0 1 0 0 0 0 0 0 0 0
17 17 7e e8 8b b3 cd cd af af af f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 17 7e e8 8b b3 cd cd af af f5 f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 0 0 0
17 17 7e e8 8b b3 cd cd af f5 f5 f5 | 3 0 -2 -1 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 0 0 0 0 -1 0 1 0 0 0 0 0 0 0 0
17 17 7e e8 8b b3 cd d1 af af af f5 | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 0 1 0 -1 1 0 0 0 -1 1 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 17 7e e8 8b b3 cd d1 af af f5 f5 | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 0 1 0 -1 1 0 0 0 -1 1 0 -1 0 1 0 -1 0 1 0 0 0 0
17 17 7e e8 8f 8f 8f f1 bb bb bb dd | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 -1 -1 2 0 -1 1 0 0 -1 1 0 0 -1 1 0
17 17 7e e8 8f 8f 8f f1 bb bb dd dd | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 -1 -1 2 0 -1 1 0 0 -1 1 0 0 0 0 0
17 17 7e e8 8f 8f f1 f1 bb bb bb dd | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1 0
17 17 7e e8 8f 8f f1 f1 bb bb dd dd | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0 0
17 17 7e e8 8f f1 f1 f1 bb bb bb dd | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 -1 2 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1 0
17 17 7e e8 8f f1 f1 f1 bb bb dd dd | 3 0 -1 -2 -3 2 2 2 -3 2 2 2 -2 1 1 1 0 -1 -1 2 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0 0
17 17 8e f6 2b 2b 4d f9 ff ff ff ff | 1 0 0 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -1 1 1 0 -1 1 1 0 1 -1 1 0 0 0 0 0 0 0 0 0 0 0 0
17 17 8e f6 2b 2b dd dd 4f 4f 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -2 2 1 0 0 0 0 -1 1 0 1 -1 1 0 1 -1 1 1 0
17 17 8e f6 2b 2b dd dd 4f 73 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -2 2 1 0 0 0 0 -1 1 0 1 -1 1 1 0 -1 1 1 0
17 17 8e f6 2b 2b dd dd 4f 73 ea ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -2 2 1 0 0 0 0 -1 1 0 1 -1 1 1 0 0 0 0 0
17 17 8e f6 2b 2b fd fd 4d 4d fb fb | 1 0 0 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -1 1 1 0 -1 1 1 0 0 0 0 0 1 -1 1 0 1 -1 1 0 0 0 0
17 17 8e f6 2b 2b fd fd 4d fb fb fb | 1 0 0 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -1 1 1 0 -1 1 1 0 0 0 0 0 1 -1 1 0 0 0 0 0 0 0 0
17 17 8e f6 2b 4d f9 f9 ff ff ff ff | 1 0 0 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -1 1 1 0 1 -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
17 17 8e f6 2b b9 b9 dd 4f 4f 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -1 1 0 0 -1 1 0 -1 1 0 1 -1 1 0 1 -1 1 1 0
17 17 8e f6 2b b9 b9 dd 4f 73 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -1 1 0 0 -1 1 0 -1 1 0 1 -1 1 1 0 -1 1 1 0
17 17 8e f6 2b b9 b9 dd 4f 73 ea ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -1 1 0 0 -1 1 0 -1 1 0 1 -1 1 1 0 0 0 0 0
17 17 8e f6 2b b9 dd dd 4f 4f 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -1 1 0 0 0 0 0 -1 1 0 1 -1 1 0 1 -1 1 1 0
17 17 8e f6 2b b9 dd dd 4f 73 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -1 1 0 0 0 0 0 -1 1 0 1 -1 1 1 0 -1 1 1 0
17 17 8e f6 2b b9 dd dd 4f 73 ea ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 -1 1 0 0 0 0 0 -1 1 0 1 -1 1 1 0 0 0 0 0
17 17 8e f6 2b dd dd dd 4f 4f 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 0 0 0 0 0 0 0 -1 1 0 1 -1 1 0 1 -1 1 1 0
17 17 8e f6 2b dd dd dd 4f 73 73 ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 0 0 0 0 0 0 0 -1 1 0 1 -1 1 1 0 -1 1 1 0
17 17 8e f6 2b dd dd dd 4f 73 ea ea | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -2 2 1 0 0 0 0 0 0 0 0 -1 1 0 1 -1 1 1 0 0 0 0 0
17 17 8e f6 2b fd fd fd 4d fb fb fb | 1 0 0 -1 -1 1 1 1 -1 1 1 1 1 -1 -1 1 0 -1 1 1 0 0 0 0 0 0 0 0 0 1 -1 1 0 0 0 0 0 0 0 0
17 17 ee ee 2b 4d f9 f9 8f 8f b3 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 0 0 0 0 0 -1 1 1 0 1 -1 1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 ee ee 2b 4d f9 f9 8f b3 b3 d5 | 2 0 -1 -1 -2 2 2 1 -2 2 2 1 0 0 0 0 0 -1 1 1 0 1 -1 1 0 0 0 0 0 -1 0 1 0 -1 1 0 0 -1 1 0
17 17 fe fe 2b 2b fd fd cf cf cf f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 1 1 0 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
17 17 fe fe 2b 2b fd fd cf cf f3 f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 1 1 0 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0
17 17 fe fe 2b 4d 71 e9 8f 8f b3 d5 | 2 0 -1 -1 -2 2 2 2 -2 2 2 2 0 0 0 0 0 -1 1 1 0 1 -1 1 0 1 1 -1 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 17 fe fe 2b 4d f9 f9 8e 8e f7 f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 1 1 0 1 -1 1 0 0 0 0 1 -1 -1 1 1 -1 -1 1 0 0 0 0
17 17 fe fe 2b 4d f9 f9 8e f7 f7 f7 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 1 1 0 1 -1 1 0 0 0 0 1 -1 -1 1 0 0 0 0 0 0 0 0
17 17 fe fe 2b fd fd fd cf cf cf f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
17 17 fe fe 2b fd fd fd cf cf f3 f3 | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0
17 17 fe fe 2f 2f 75 ec 8b 8b b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 -1 2 -1
17 17 fe fe 2f 2f 75 ec 8b b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 2 -1
17 17 fe fe 2f 2f 75 ec 8b b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 2 -1 0 0 0 0
17 17 fe fe 2f 2f 75 ec 8b b3 cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 0 1 0 -1 1 0 0 0 -1 1
17 17 fe fe 2f 2f 75 ec b3 b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 2 -1
17 17 fe fe 2f 2f 75 ec b3 b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 -1 2 -1 0 0 0 0
17 17 fe fe 2f 2f 75 ec b3 b3 cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 0 -1 1
17 17 fe fe 2f 2f 75 ec b3 cd cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 0 0 0 0 0 0 0
17 17 fe fe 2f 2f 75 ec b3 cd cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 0 -1 1 0 0 -1 1
17 17 fe fe 2f 2f 75 ec b3 cd d1 d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 0 -1 1 0 0 0 0
17 17 fe fe 2f 75 ec ec 8b 8b b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 2 -1
17 17 fe fe 2f 75 ec ec 8b b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 2 -1 0 -1 2 -1
17 17 fe fe 2f 75 ec ec 8b b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 2 -1 0 0 0 0
17 17 fe fe 2f 75 ec ec 8b b3 cd d1 | 2 0 -1 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 0 1 0 -1 1 0 0 0 -1 1
17 17 fe fe 2f 75 ec ec b3 b3 b3 cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 -1 2 -1 0 -1 2 -1
17 17 fe fe 2f 75 ec ec b3 b3 cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 -1 2 -1 0 0 0 0
17 17 fe fe 2f 75 ec ec b3 cd cd cd | 2 0 -2 0 -1 1 1 1 -1 1 1 1 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 0 0 0 0 0 0 0
17 17 fe fe ab ab cd f1 ff ff ff ff | 1 0 0 -1 -1 1 1 1 -1 1 1 1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0
17 3e 3e fc 4d 71 eb eb 8f 8f b3 d5 | 2 0 -1 -1 -2 1 2 2 -1 0 1 1 -1 0 1 1 0 1 -1 1 0 1 1 -1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 3e 3e fc 4d 71 eb eb 8f b3 d5 d5 | 2 0 -1 -1 -2 1 2 2 -1 0 1 1 -1 0 1 1 0 1 -1 1 0 1 1 -1 0 0 0 0 0 -1 0 1 0 -1 1 0 0 0 0 0
17 3e fc fc 4d 71 eb eb 8f 8f b3 d5 | 2 0 -1 -1 -2 1 2 2 -1 0 1 1 0 0 0 0 0 1 -1 1 0 1 1 -1 0 0 0 0 0 -1 0 1 0 -1 0 1 0 -1 1 0
17 3e fc fc 4d 71 eb eb 8f b3 d5 d5 | 2 0 -1 -1 -2 1 2 2 -1 0 1 1 0 0 0 0 0 1 -1 1 0 1 1 -1 0 0 0 0 0 -1 0 1 0 -1 1 0 0 0 0 0
17 7e 7e e8 8b 8b b3 cd af af af f5 | 3 0 -2 -1 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 7e 7e e8 8b 8b b3 cd af af f5 f5 | 3 0 -2 -1 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 0 0 0
17 7e 7e e8 8b 8b b3 cd af f5 f5 f5 | 3 0 -2 -1 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 0 1 0 0 0 0 0 0 0 0
17 7e 7e e8 8b b3 b3 cd af af af f5 | 3 0 -2 -1 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 7e 7e e8 8b b3 b3 cd af af f5 f5 | 3 0 -2 -1 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 0 1 0 -1 0 1 0 0 0 0
17 7e 7e e8 8b b3 b3 cd af f5 f5 f5 | 3 0 -2 -1 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 0 1 0 0 0 0 0 0 0 0
17 7e 7e e8 8b b3 cd d1 af af af f5 | 3 0 -1 -2 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 0 1 0 -1 1 0 0 0 -1 1 0 -1 0 1 0 -1 0 1 0 -1 0 1
17 7e 7e e8 8b b3 cd d1 af af f5 f5 | 3 0 -1 -2 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 0 1 0 -1 1 0 0 0 -1 1 0 -1 0 1 0 -1 0 1 0 0 0 0
17 7e 7e e8 8f 8f 8f f1 bb bb bb dd | 3 0 -1 -2 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 -1 -1 2 0 -1 1 0 0 -1 1 0 0 -1 1 0
17 7e 7e e8 8f 8f 8f f1 bb bb dd dd | 3 0 -1 -2 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 -1 -1 2 0 -1 1 0 0 -1 1 0 0 0 0 0
17 7e 7e e8 8f 8f f1 f1 bb bb bb dd | 3 0 -1 -2 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1 0
17 7e 7e e8 8f 8f f1 f1 bb bb dd dd | 3 0 -1 -2 -3 2 2 2 -2 1 1 1 -2 1 1 1 0 -1 -1 2 0 -1 -1 2 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0 0
17 8e b2 d6 2b fd fd fd 4f 4f 73 ea | 2 0 -1 -1 -1 1 1 1 1 -1 -1 1 1 -1 1 -1 0 -2 2 2 0 0 0 0 0 0 0 0 -1 1 0 1 -1 1 0 1 -1 1 1 0
17 8e f6 f6 2b 4d f9 f9 ff ff ff ff | 1 0 0 -1 -1 1 1 1 1 -1 -1 1 0 0 0 0 0 -1 1 1 0 1 -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
17 8e f6 f6 2b dd dd dd 4f 4f 73 ea | 2 0 -1 -1 -1 1 1 1 1 -1 -1 1 0 0 0 0 0 -2 2 1 0 0 0 0 0 0 0 0 -1 1 0 1 -1 1 0 1 -1 1 1 0
17 8e f6 f6 2b dd dd dd 4f 73 73 ea | 2 0 -1 -1 -1 1 1 1 1 -1 -1 1 0 0 0 0 0 -2 2 1 0 0 0 0 0 0 0 0 -1 1 0 1 -1 1 1 0 -1 1 1 0
17 8e f6 f6 2b fd fd fd 4d fb fb fb | 1 0 0 -1 -1 1 1 1 1 -1 -1 1 0 0 0 0 0 -1 1 1 0 0 0 0 0 0 0 0 0 1 -1 1 0 0 0 0 0 0 0 0
17 fe fe fe 2b fd fd fd cf cf cf f3 | 1 0 0 -1 -1 1 1 1 0 0 0 0 0 0 0 0 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
17 fe fe fe 2b fd fd fd cf cf f3 f3 | 1 0 0 -1 -1 1 1 1 0 0 0 0 0 0 0 0 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0
17 fe fe fe 2f 2f 75 ec 8b 8b b3 cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 -1 2 -1
17 fe fe fe 2f 2f 75 ec 8b b3 b3 cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 2 -1 0 -1 2 -1
17 fe fe fe 2f 2f 75 ec 8b b3 cd cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 2 -1 0 0 0 0
17 fe fe fe 2f 2f 75 ec 8b b3 cd d1 | 2 0 -1 -1 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 0 1 0 -1 1 0 0 0 -1 1
17 fe fe fe 2f 2f 75 ec b3 b3 b3 cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 -1 2 -1 0 -1 2 -1
17 fe fe fe 2f 2f 75 ec b3 b3 cd cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 -1 2 -1 0 0 0 0
17 fe fe fe 2f 2f 75 ec b3 b3 cd d1 | 2 0 -1 -1 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 -1 1 0 0 0 -1 1
17 fe fe fe 2f 2f 75 ec b3 cd cd cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 2 -1 0 0 0 0 0 0 0 0
17 fe fe fe 2f 2f 75 ec b3 cd cd d1 | 2 0 -1 -1 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 0 -1 1 0 0 -1 1
17 fe fe fe 2f 2f 75 ec b3 cd d1 d1 | 2 0 -1 -1 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 -1 1 0 0 0 -1 1 0 0 0 0
17 fe fe fe 2f 75 ec ec 8b 8b b3 cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 2 -1
17 fe fe fe 2f 75 ec ec 8b b3 b3 cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 2 -1 0 -1 2 -1
17 fe fe fe 2f 75 ec ec 8b b3 cd cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 1 0 0 -1 2 -1 0 0 0 0
17 fe fe fe 2f 75 ec ec 8b b3 cd d1 | 2 0 -1 -1 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 0 1 0 -1 1 0 0 0 -1 1
17 fe fe fe 2f 75 ec ec b3 b3 b3 cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 -1 2 -1 0 -1 2 -1
17 fe fe fe 2f 75 ec ec b3 b3 cd cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 -1 2 -1 0 0 0 0
17 fe fe fe 2f 75 ec ec b3 cd cd cd | 2 0 -2 0 -1 1 1 1 0 0 0 0 0 0 0 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 -1 2 -1 0 0 0 0 0 0 0 0
17 fe fe fe ab ab cd f1 ff ff ff ff | 1 0 0 -1 -1 1 1 1 0 0 0 0 0 0 0 0 0 -1 0 1 0 -1 0 1 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0
1f 1f ba dc 2f 2f 75 ec cf cf cf f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
1f 1f ba dc 2f 2f 75 ec cf cf f3 f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 0 -1 1 0 0 -1 1 0 0 0 0
1f 1f ba dc 2f 2f 75 ec cf f3 f3 f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 0 1 1 -1 1 1 0 0 0 -1 1 0 0 0 0 0 0 0 0
1f 1f ba dc 2f 75 75 ec cf cf cf f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 1 1 0 -1 1 1 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
1f 1f ba dc 2f 75 75 ec cf cf f3 f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 1 1 0 -1 1 1 0 0 0 -1 1 0 0 -1 1 0 0 0 0
1f 1f ba dc 2f 75 75 ec cf f3 f3 f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 1 1 0 -1 1 1 0 0 0 -1 1 0 0 0 0 0 0 0 0
1f 1f ba dc 2f 75 ec ec cf cf cf f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 -1 1
1f 1f ba dc 2f 75 ec ec cf cf f3 f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0
1f 1f ba dc 2f 75 ec ec cf f3 f3 f3 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 0 1 1 -1 1 1 0 0 0 0 0 0 0 -1 1 0 0 0 0 0 0 0 0
1f 1f ba dc 77 77 77 ee ab cd f1 f1 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 1 1 0 -1 1 1 0 -1 1 1 0 0 -1 0 1 0 0 -1 1 0 0 0 0
1f 1f ba dc 77 77 ee ee ab cd f1 f1 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 1 1 0 -1 1 1 0 0 0 0 0 0 -1 0 1 0 0 -1 1 0 0 0 0
1f 1f ba dc 77 ee ee ee ab cd f1 f1 | 2 0 -1 -1 -1 0 1 1 -1 0 1 1 0 -1 1 0 -1 1 1 0 0 0 0 0 0 0 0 0 0 -1 0 1 0 0 -1 1 0 0 0 0
3f 3f 3f fc cf cf cf f3 ff ff ff ff | 1 0 0 -1 -1 0 1 1 -1 0 1 1 -1 0 1 1 0 0 -1 1 0 0 -1 1 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0
3f 3f 3f fc cf cf f3 f3 ff ff ff ff | 1 0 0 -1 -1 0 1 1 -1 0 1 1 -1 0 1 1 0 0 -1 1 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
3f 3f fc fc cf cf f3 f3 ff ff ff ff | 1 0 0 -1 -1 0 1 1 -1 0 1 1 0 0 0 0 0 0 -1 1 0 0 -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
"""

# One bit per candidate neighbouring facet, partitioned by first class.
RIDGE_DATA = """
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
"""

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--neighbors",
        type=int,
        choices=range(len(FACET_DATA.strip().splitlines())),
        metavar="CLASS",
        help="also emit this class's ridge map as JSON lines",
    )
    verify(parser.parse_args().neighbors)

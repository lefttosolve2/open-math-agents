"""Verified majorant for fixed polyiamonds. Run with Python 3.12 and NumPy."""
import json
import os
import sys
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import prod

for setting in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "GOTO_NUM_THREADS"):
    os.environ[setting] = "1"

import numpy as np

RADIUS = 10
ANCHOR_RADIUS = 0
GROUP_SIZE = 4
DIAMETER = 5
FIRST_BUDGET = 315000
MIN_DEPTH = 7
DIMENSIONS = (1212785, 3674290)
UPPER = Fraction("3.143")
LOWER = "2.85"
KNOWN = (2, 3, 6, 14, 36, 94, 250, 675, 1838, 5053, 14016, 39169)
STRIDE = 129
PERMUTATIONS = tuple(permutations(range(3)))


# Generator coordinates. A signed horizontal digit and a row form one integer.
def unpack(point):
    row, column = divmod(point + 64, STRIDE)
    return column - 64, row


def triples(point):
    x, y = unpack(point)
    t = (x + y) & 1
    return ((y + x + t) // 2, (y - x + t) // 2, -y)


@cache
def orientations(point):
    a = triples(point)
    return tuple(a[i] - a[j] - STRIDE*a[k] for i, j, k in PERMUTATIONS)


@cache
def neighbors(point):
    return (point + 1, point - 1, point + (STRIDE if point & 1 else -STRIDE))


@cache
def distance(p, q):
    return sum(abs(a-b) for a, b in zip(triples(p), triples(q), strict=True))


def relative(p, q):
    # Anchor at p and, for an odd p, turn through 180 degrees.
    return (q-p) * (-1 if p & 1 else 1)


def generate(radius, budget, group_size, diameter, min_depth, anchor_radius):
    if not (1 <= min_depth <= radius and min(budget, group_size, diameter) >= 1
            and 0 <= anchor_radius <= radius):
        raise ValueError("invalid exploration parameters")
    if 2*(radius + diameter + 2) > 64:
        raise ValueError("packed displacement exceeds signed horizontal digit")

    # Bit-set breadth-first search inside a padded square of brick coordinates.
    # Odd width makes the bit-index parity equal the site's parity.
    padding = radius + diameter + 3
    width = 2*padding + 1
    even = sum(1 << i for i in range(0, width*width, 2))
    points = tuple(x + STRIDE*y for y in range(-padding, padding+1)
                   for x in range(-padding, padding+1))

    @cache
    def bit(p):
        x, y = unpack(p)
        if max(abs(x), abs(y)) > padding:
            raise ValueError("site outside bit-set window")
        return 1 << (x + padding + width*(y + padding))

    def members(bits):
        while bits:
            low = bits & -bits
            yield points[low.bit_length()-1]
            bits -= low

    class Table(dict):
        # Lazily tabulated action of one point-group element on displacements.
        def __init__(self, k):
            super().__init__()
            self.k = k

        def __missing__(self, point):
            value = self[point] = orientations(point)[self.k]
            return value

    tables = [Table(k).__getitem__ for k in range(6)]

    @cache
    def frames(marks):
        choices = []
        for p in marks:
            for k in range(6):
                shape = tuple(sorted(orientations(relative(p, q))[k] for q in marks))
                choices.append((shape, p, k))
        best = min(shape for shape, _, _ in choices)
        return best, [(p, -1 if p & 1 else 1, tables[k])
                      for shape, p, k in choices if shape == best]

    def normalize(group, obstacles):
        shape, actions = frames(group)
        best = None
        for p, sign, table in actions:
            moved = sorted(map(table, [sign*(q-p) for q in obstacles]))
            if best is None or moved < best:
                best = moved
        return shape, tuple(best)

    states, index, rows = [], {}, []
    profiles = set()
    box = {x + STRIDE*y for y in range(-diameter-radius, diameter+radius+1)
           for x in range(-diameter-radius, diameter+radius+1)}

    def intern(key):
        i = index.get(key)
        if i is None:
            if not box.issuperset(key[0]) or not box.issuperset(key[1]):
                raise ValueError("stored state outside local coordinate box")
            i = len(states)
            index[key] = i
            states.append(key)
        return i

    def profile(group, counts):
        # Isometry-invariant summary: mark shape and obstacle counts by layer,
        # cut after the last layer that adds an obstacle.
        while counts and counts[-1] == (counts[-2] if len(counts) > 1 else 0):
            counts = counts[:-1]
        return frames(group)[0], counts

    anchors = []
    for a in (0, 1):
        ball = {a}
        layers = []
        for _ in range(anchor_radius):
            ball.update(q for t in tuple(ball) for q in neighbors(t))
            layers.append(sum(1 for p in ball if unpack(p)[1] < 0 or
                              (unpack(p)[1] == 0 and p < a)))
        obstacles = {p for p in ball if unpack(p)[1] < 0 or
                     (unpack(p)[1] == 0 and p < a)}
        profiles.add(profile((a,), tuple(layers)))
        anchors.append(intern(normalize((a,), obstacles)))

    for seeds, exclusions in states:
        marks, forbidden = set(seeds), set(exclusions)

        def free(p):
            return set(neighbors(p)) - marks - forbidden

        pivot = min(seeds, key=lambda v: (len(free(v)), v))
        choices = free(pivot)
        row = []
        for mask in range(8):
            present = {q for bit, q in enumerate(neighbors(pivot)) if mask & (1 << bit)}
            if not present <= choices:
                continue
            front = (marks - {pivot}) | present
            dead = forbidden | {pivot} | (choices - present)
            waiting = front.copy()
            groups = []
            while waiting:
                group = [min(waiting)]
                waiting.remove(group[0])
                while waiting and len(group) < group_size:
                    span, q = min((max(distance(v, t) for t in group), v) for v in waiting)
                    if span > diameter:
                        break
                    group.append(q)
                    waiting.remove(q)
                groups.append(tuple(sorted(group)))

            owner = {}
            for j, group in enumerate(groups):
                for p in group:
                    for q in neighbors(p):
                        owner.setdefault(q, j)
            children = []
            for j, group in enumerate(groups):
                blocked = (dead | (front - set(group)) |
                           {q for q, h in owner.items() if h != j}) - set(group)
                wall = sum(map(bit, blocked))
                shell = sum(map(bit, group))
                seen = shell
                visible = 0
                levels = []
                counts = []
                for _ in range(radius):
                    adjacent_bits = ((shell << 1) | (shell >> 1) |
                                     ((shell & even) >> width) | ((shell & ~even) << width))
                    step = adjacent_bits & ~seen
                    visible |= wall & step
                    levels.append(visible)
                    counts.append(visible.bit_count())
                    seen |= step
                    shell = step & ~wall
                # A pattern can already be stored only if its summary is known,
                # so the costly normal form is skipped when a lookup must fail.
                for depth in range(radius, min_depth-1, -1):
                    fresh = (depth == min_depth or
                             100*len(states) < budget*(100+18*(radius-depth)))
                    summary = profile(group, tuple(counts[:depth]))
                    if not fresh and summary not in profiles:
                        continue
                    key = normalize(group, tuple(members(levels[depth-1])))
                    if key in index or fresh:
                        break
                profiles.add(summary)
                children.append(intern(key))
            row.append((mask, tuple(children)))
        rows.append(row)
    return states, rows, anchors


# Independent verifier. Its only interface with packed sites is this decoder.
@cache
def pair(code):
    x = (code + 64) % 129 - 64
    return x, (code-x)//129


@cache
def adjacent(p):
    x, y = p
    if x % 2 == y % 2:
        return ((x+1, y), (x-1, y), (x, y-1))
    return ((x+1, y), (x-1, y), (x, y+1))


@cache
def images(p):
    # Dihedral table about a hexagon centre, in Euclidean units (sqrt(3)u,v).
    x, y = p
    u, v = x, 3*y + ((x+y) % 2) - 2
    result = []
    for _ in range(6):
        for h in (u, -u):
            row, t = divmod(v+2, 3)
            if t != (h+row) % 2:
                raise ValueError("point symmetry missed the site set")
            result.append((h, row))
        if (u-v) % 2 or (3*u+v) % 2:
            raise ValueError("nonintegral rotation")
        u, v = (u-v)//2, (3*u+v)//2
    if (u, v) != (x, 3*y + ((x+y) % 2) - 2):
        raise ValueError("rotation order failed")
    return tuple(result)


def check_isometries():
    window = [(x,y) for x in range(-4,5) for y in range(-4,5)]
    permutations_seen = set()
    for k in range(12):
        image = tuple(images(p)[k] for p in window)
        if len(set(image)) != len(window):
            raise ValueError("symmetry is not injective on window")
        permutations_seen.add(image)
        for p, q in zip(window, image, strict=True):
            if {images(n)[k] for n in adjacent(p)} != set(adjacent(q)):
                raise ValueError("symmetry fails neighbor test")
    if len(permutations_seen) != 12:
        raise ValueError("dihedral table has duplicates")


def order(p):
    return p[1], p[0]


@cache
def pair_distance(p, q):
    # Search the brick graph directly, independently of the generator's triples.
    seen = {p}
    shell = {p}
    steps = 0
    while q not in shell:
        shell = {v for t in shell for v in adjacent(t)} - seen
        if not shell:
            raise ValueError("no path between mark sites")
        seen.update(shell)
        steps += 1
    return steps


@cache
def alignments(group, marks):
    # The least points on both sides determine the translation for each orientation.
    gx, gy = min(group)
    choices = []
    for k in range(12):
        moved = [images(p)[k] for p in marks]
        x, y = min(moved)
        dx, dy = gx-x, gy-y
        if (dx+dy) % 2 == 0 and tuple(sorted((a+dx,b+dy) for a,b in moved)) == group:
            choices.append((k, dx, dy))
    return choices


def covered(group, barriers, state, exact=False):
    marks, exclusions = state
    if exact and len(barriers) != len(exclusions):
        return False
    for k, dx, dy in alignments(tuple(sorted(group)), marks):
        for p in exclusions:
            x, y = images(p)[k]
            if (x+dx, y+dy) not in barriers:
                break
        else:
            return True
    return False


def audit(states, rows, anchors, anchor_radius, group_size, diameter):
    if len(states) != len(rows) or len(anchors) != 2:
        raise ValueError("incorrect geometry dimensions")
    def geometry(i):
        # Decoded on demand: a full decoded copy would double the memory.
        s, f = states[i]
        return tuple(map(pair, s)), tuple(map(pair, f))
    for x, i in enumerate(anchors):
        a = (x, 0)
        ball = {a}
        shell = {a}
        for _ in range(anchor_radius):
            shell = {p for q in shell for p in adjacent(q)} - ball
            ball |= shell
        barriers = {p for p in ball if order(p) < order(a)}
        if (type(i) is not int or not 0 <= i < len(states)
                or not covered({a}, barriers, geometry(i), exact=True)):
            raise ValueError("incorrect physical anchor")

    for i, row in enumerate(rows):
        s, f = geometry(i)
        marks, avoid = set(s), set(f)
        if not s or len(marks) != len(s) or len(avoid) != len(f) or marks & avoid:
            raise ValueError("malformed state")
        def unknown(p):
            return set(adjacent(p)) - marks - avoid
        pivot = min(s, key=lambda p: (len(unknown(p)), order(p)))
        undecided = unknown(pivot)
        remaining = {0: frozenset()}
        for bit, q in zip((1, 2, 4), adjacent(pivot), strict=True):
            if q in undecided:
                remaining.update({m+bit: subset | {q} for m, subset in remaining.items()})
        for mask, children in row:
            if mask not in remaining:
                raise ValueError(f"duplicate or impossible mask in row {i}")
            present = remaining.pop(mask)
            front = (marks - {pivot}) | present
            waiting, groups = set(front), []
            while waiting:
                group = {min(waiting, key=order)}
                while waiting-group and len(group) < group_size:
                    def span(q):
                        return max(pair_distance(p, q) for p in group)
                    q = min(waiting-group, key=lambda p: (span(p), order(p)))
                    if span(q) > diameter:
                        break
                    group.add(q)
                groups.append(group)
                waiting -= group
            if (len(children) != len(groups) or set().union(*groups) != front or
                    sum(map(len, groups)) != len(front)):
                raise ValueError(f"partition failed in row {i}")
            used, owned = set(), []
            for group in groups:
                boundary = {q for p in group for q in adjacent(p)} - front
                owned.append(boundary-used)
                used.update(boundary)
            base = avoid | {pivot} | (undecided-present)
            for j, (group, child) in enumerate(zip(groups, children, strict=True)):
                barriers = (base | (front-group) | (used-owned[j])) - group
                if (type(child) is not int or not 0 <= child < len(states)
                        or not covered(group, barriers, geometry(child))):
                    raise ValueError(f"invalid child at row {i}, mask {mask}, group {j}")
        if remaining:
            raise ValueError(f"missing mask in row {i}")


# Formal-series and enumeration tests. The empty product has coefficient 1 at 0.
def product_coefficient(children, degree, coefficient):
    if not children:
        return int(degree == 0)
    if degree < len(children):
        return 0
    if len(children) == 1:
        return coefficient(children[0], degree)
    return sum(coefficient(children[0], n) *
               product_coefficient(children[1:], degree-n, coefficient)
               for n in range(1, degree-len(children)+2))


def initial_series(rows, anchors):
    @cache
    def coefficient(i, n):
        if n == 0:
            return 0
        return sum(product_coefficient(children, n-1, coefficient) for _, children in rows[i])
    initial = [sum(coefficient(i, n) for i in anchors) for n in range(1, len(KNOWN)+1)]
    coefficient.cache_clear()
    if any(a < b for a, b in zip(initial, KNOWN, strict=True)):
        raise ValueError(f"anchor majorant undercounts fixed animals: {initial}")
    return initial


def translation_class(animal):
    x, y = min(animal, key=order)
    t = (x+y) % 2
    return frozenset((a-x+t, b-y) for a, b in animal)


def enumerate_fixed(degree):
    level = {frozenset({(0,0)}), frozenset({(1,0)})}
    for n in range(1, degree+1):
        if len(level) != KNOWN[n-1]:
            raise ValueError(f"fixed-animal enumeration failed at size {n}: {len(level)}")
        if n < degree:
            level = {translation_class(animal | {q}) for animal in level
                     for q in {v for p in animal for v in adjacent(p)} - animal}


def direct_counts(state, degree):
    seeds, forbidden = state
    level = {frozenset(map(pair, seeds))}
    avoid = set(map(pair, forbidden))
    counts = [0]*(degree+1)
    for n in range(len(seeds), degree+1):
        counts[n] = len(level)
        if n < degree:
            level = {animal | {q} for animal in level
                     for q in {v for p in animal for v in adjacent(p)} - animal - avoid}
    return counts


def small_test(anchor_radius):
    states, rows, anchors = generate(3, 20, 2, 3, 1, anchor_radius)
    audit(states, rows, anchors, anchor_radius, 2, 3)
    initial_series(rows, anchors)
    degree = 7
    counts = [direct_counts(state, degree) for state in states]
    def actual(i, n):
        return counts[i][n]
    for i, row in enumerate(rows):
        for n in range(1, degree+1):
            rhs = sum(product_coefficient(c, n-1, actual) for _, c in row)
            if counts[i][n] > rhs:
                raise ValueError(f"direct class inequality failed at state {i}, size {n}")


def propose(rows, x, scale):
    # Evaluate at a slightly larger argument for slack before rounding to a grid.
    probe = float(x)*(1+1e-6)
    n = len(rows)
    start = np.cumsum([0] + [len(row) for row in rows[:-1]], dtype=np.int64)
    width = max(len(children) for row in rows for _, children in row)
    indices = np.asarray([children + (n,)*(width-len(children))
                          for row in rows for _, children in row], dtype=np.int32).T.copy()
    y = np.zeros(n+1)
    y[-1] = 1.0
    for step in range(1, 12001):
        value = y[indices[0]]
        for column in indices[1:]:
            value *= y[column]
        z = probe*np.add.reduceat(value, start)
        if step % 10 == 0:
            if not np.isfinite(z).all() or z.max() > 1e8:
                raise ValueError("proposal iteration diverged")
            if np.max(np.abs(z-y[:-1])) < 1e-10:
                return [int(round(float(t)*scale)) for t in z], step
        y[:-1] = z
    raise ValueError("proposal iteration exhausted")


def verify(rows, anchors, x, scale, q):
    if (not isinstance(x, Fraction) or x <= 0 or type(scale) is not int or scale <= 0
            or len(q) != len(rows) or any(type(v) is not int or v < 0 for v in q)):
        raise ValueError("invalid rational candidate")
    for i, row in enumerate(rows):
        k = max(1, max(len(c) for _, c in row))
        rhs = sum(scale**(k-len(c))*prod(q[j] for j in c) for _, c in row)
        if x.denominator*q[i]*scale**(k-1) < x.numerator*rhs:
            raise ValueError(f"exact supersolution failed at state {i}")
    if any(Fraction(q[i], scale) < x for i in anchors):
        raise ValueError("witness fails singleton lower check")
    return 1/x


def main():
    check_isometries()
    enumerate_fixed(len(KNOWN))
    for anchor_radius in (3, ANCHOR_RADIUS):
        small_test(anchor_radius)
    states, rows, anchors = generate(RADIUS, FIRST_BUDGET, GROUP_SIZE, DIAMETER, MIN_DEPTH,
                                     ANCHOR_RADIUS)
    size, branches = len(states), sum(map(len, rows))
    if (size, branches) != DIMENSIONS:
        raise ValueError(f"unexpected full system dimensions {size}, {branches}")
    audit(states, rows, anchors, ANCHOR_RADIUS, GROUP_SIZE, DIAMETER)
    del states
    coefficients = initial_series(rows, anchors)
    x, scale = 1/UPPER, 10**12
    q, steps = propose(rows, x, scale)
    upper = verify(rows, anchors, x, scale, q)
    whole, remainder = divmod(10000*upper.numerator, upper.denominator)
    if remainder or upper != UPPER or not Fraction(LOWER) <= upper:
        raise ValueError("invalid result interval")
    endpoint = f"{whole//10000}.{whole%10000:04d}".rstrip("0").rstrip(".")
    print(f"{size} states, {branches} branches, anchor indices {anchors}, "
          f"{steps} proposal iterations, initial coefficients {coefficients}", file=sys.stderr)
    print(json.dumps({"interval": [LOWER, endpoint]}))


if __name__ == "__main__":
    main()

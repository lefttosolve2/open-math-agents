"""A certified enclosure for the growth constant of fixed polyhexes.

Axial (x,y) denotes x*(1,0) + y*(1/2,sqrt(3)/2). The unit vectors
(1,0), (-1,0), (0,1), (0,-1), (-1,1), (1,-1) connect centers of
edge-adjacent cells of the hexagonal tiling. All calculations use integers.
"""
import json
import os
import sys
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations
from math import prod

for thread_setting in (
    "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "GOTO_NUM_THREADS",
):
    os.environ[thread_setting] = "1"

import numpy as np


RADIUS = 6
FIRST_BUDGET = 230000
GROUP_SIZE = 4
DIAMETER = 3
SCALE = 10**7
X = Fraction(20, 109)
PUBLISHED_LOWER = "4.8049"
FIXED_COUNTS = (1, 3, 11, 44, 186, 814, 3652, 16689, 77359, 362671)


# 1. Generate the finite polynomial system. A row contains (compass mask,
# ordered child indices) pairs. Every term has one common factor z.
DELTAS = (1, -1, 256, -256, 255, -255)
DIRECTION_BIT = {1: 1, -1: 2, 256: 4, -256: 8, 255: 16, -255: 32}


@cache
def unpack(code):
    y, shifted_x = divmod(code + 128, 256)
    return shifted_x - 128, y


@cache
def hex_distance(code):
    x, y = unpack(code)
    return max(abs(x), abs(y), abs(x+y))


@cache
def symmetry(code, k):
    x, y = unpack(code)
    if k >= 6:
        x, y = y, x
    for _ in range(k % 6):
        x, y = -y, x+y
    return x + 256*y


def generate(radius, first_budget, group_size, diameter):
    # Each canonical mark is within diameter (coordinatewise) of the origin;
    # each retained obstacle is within radius of a mark. At most two local
    # neighbor steps and a recentering are needed before the next projection.
    # Even the difference of two points in this padded box fits a signed digit.
    if min(radius, first_budget, group_size, diameter) < 1:
        raise ValueError("invalid exploration parameters")
    box = radius + diameter + 2
    if 2 * box >= 128:
        raise ValueError("packed horizontal displacement can alias another row")

    @cache
    def inside(code, bound):
        x, y = unpack(code)
        return max(abs(x), abs(y), abs(x+y)) <= bound

    # Finite axial-coordinate bitboard for the obstacle search. Its sides
    # leave a blank column around every reachable window, preventing wrap.
    half = radius + diameter + 2
    stride = 2 * half + 1

    def bit_index(site):
        x, y = unpack(site)
        if max(abs(x), abs(y)) >= half:
            raise ValueError("site outside padded bitboard")
        return x + half + stride*(y + half)

    @cache
    def frame(shape):
        choices = []
        for k in range(12):
            image = [symmetry(p, k) for p in shape]
            shift = min(image)
            choices.append((tuple(sorted(p - shift for p in image)), k, shift))
        best = min(s for s, k, shift in choices)
        actions = [(k, shift) for s, k, shift in choices if s == best]
        window = {p + dx + 256*dy for p in shape
                  for dx in range(-radius, radius + 1)
                  for dy in range(-radius, radius + 1) if max(abs(dx), abs(dy), abs(dx+dy)) <= radius}
        sites = window - set(shape)
        bits = {p: 1 << bit_index(p) for p in sites}
        marks = sum(1 << bit_index(p) for p in shape)
        charts = []
        for k, shift in actions:
            chart = [0] * (stride * stride)
            for p in sites:
                chart[bit_index(p)] = symmetry(p, k) - shift
            charts.append(chart)
        return best, bits, marks, marks + sum(bits.values()), charts

    def normalize(seeds, barriers, depth):
        origin = min(seeds)
        shape = tuple(sorted(p - origin for p in seeds))
        bits = frame(shape)[1]
        blocked = sum(bits.get(p-origin, 0) for p in barriers)
        return project(shape, blocked, depth)

    @lru_cache(maxsize=24000)
    def project(shape, blocked, depth):
        best, _, reached, window, charts = frame(shape)
        allowed = window ^ blocked
        for step in range(depth):
            adjacent = ((reached<<1) | (reached>>1) | (reached<<stride) |
                        (reached>>stride) | (reached<<(stride-1)) | (reached>>(stride-1)))
            if step+1 < depth:
                reached |= adjacent & allowed
        visible = adjacent & blocked
        indices = []
        while visible:
            bit = visible & -visible
            indices.append(bit.bit_length()-1)
            visible ^= bit
        excluded = min(tuple(sorted(chart[i] for i in indices)) for chart in charts)
        return best, excluded

    @cache
    def remoteness(shape, p):
        return min(hex_distance(p-v) for v in shape)

    def near_match(key, index):
        shape, exclusions = key
        if not exclusions:
            return None
        distances = [remoteness(shape, p) for p in exclusions]
        outer = sorted(range(len(exclusions)), key=distances.__getitem__, reverse=True)[:6]
        for i in outer:
            if distances[i] < 3:
                continue
            candidate = (shape, exclusions[:i] + exclusions[i+1:])
            if candidate in index:
                return candidate
        for a, b in combinations(outer, 2):
            i, j = sorted((a, b))
            if min(distances[i], distances[j]) < 3:
                continue
            candidate = (shape, exclusions[:i] + exclusions[i+1:j] + exclusions[j+1:])
            if candidate in index:
                return candidate
        return None

    @cache
    def branch_plans(seeds, pivot, choices):
        """Geometry of each branch except for the inherited forbidden sites."""
        roots = set(seeds)
        row = []
        for count in range(len(choices) + 1):
            for occupied in combinations(choices, count):
                present = set(occupied)
                front = (roots - {pivot}) | present
                dead = {pivot} | (set(choices) - present)
                groups = []
                waiting = set(front)
                while waiting:
                    group = {min(waiting)}
                    waiting -= group
                    while waiting and len(group) < group_size:
                        span, cell = min((max(hex_distance(v-p) for p in group), v)
                                         for v in waiting)
                        if span > diameter:
                            break
                        group.add(cell)
                        waiting.remove(cell)
                    groups.append(group)

                owner = {}
                for j, group in enumerate(groups):
                    for p in group:
                        for d in DELTAS:
                            owner.setdefault(p + d, j)
                groups_and_barriers = []
                for j, group in enumerate(groups):
                    barriers = dead | (front - group) | {p for p, h in owner.items() if h != j}
                    barriers -= group
                    groups_and_barriers.append((frozenset(group), frozenset(barriers)))
                mask = sum(DIRECTION_BIT[p-pivot] for p in present)
                row.append((mask, groups_and_barriers))
        return row

    # Bottom row least y, then least x: all sites below and all sites to
    # the left in this row are vacant. Retain west and BOTH lower neighbors.
    anchor = (-1, -256, -255)
    initial = ((0,), min(tuple(sorted(symmetry(p, k) for p in anchor)) for k in range(12)))
    states = [initial]
    index = {initial: 0}
    rows = []
    for seeds, exclusions in states:
        if (any(not inside(p, diameter) for p in seeds)
                or any(not inside(p, radius + diameter) for p in exclusions)):
            raise ValueError("state outside the coordinate box")
        roots, forbidden = set(seeds), set(exclusions)

        def undecided(p):
            return {p + d for d in DELTAS} - roots - forbidden

        def priority(p):
            choices = undecided(p)
            others = roots - {p}
            shared = sum(any(q+d in others for d in DELTAS) for q in choices)
            return len(choices), -shared, p

        pivot = min(seeds, key=priority)
        choices = sorted(undecided(pivot))
        row = []
        for mask, plan in branch_plans(seeds, pivot, tuple(choices)):
            children = []
            for group, base_barriers in plan:
                barriers = forbidden | base_barriers
                key = normalize(group, barriers, radius)
                if key not in index and len(states) >= first_budget:
                    for depth in range(radius - 1, 0, -1):
                        relaxed = near_match(key, index)
                        if relaxed is not None:
                            key = relaxed
                            break
                        key = normalize(group, barriers, depth)
                        threshold = first_budget * (100 + 18*(radius-depth))
                        if key in index or 100*len(states) < threshold:
                            break
                if key not in index:
                    index[key] = len(states)
                    states.append(key)
                children.append(index[key])
            row.append((mask, tuple(children)))
        rows.append(row)
    branch_plans.cache_clear()
    project.cache_clear()
    frame.cache_clear()
    return rows, states


# 2. Search only. No claim is accepted on the strength of the NumPy iteration.
def propose(rows, x, scale):
    limit = int(np.iinfo(np.int64).max)
    size = len(rows)
    width = max(len(children) for row in rows for _, children in row)
    starts = np.cumsum([0] + [len(row) for row in rows[:-1]], dtype=np.int64)
    factors = np.array([children + (size,)*(width-len(children))
                        for row in rows for _, children in row], dtype=np.int32)
    # The first factor is an exact lookup (including padding = 1). Most
    # terms have at most one child. Multiply only the remaining real factors.
    first = factors[:, 0].copy()
    positions = np.array(range(len(factors)), dtype=np.int32)
    extra = []
    for column in factors.T[1:]:
        active = column != size
        extra.append((positions[active], column[active]))
    del factors
    max_terms = max(map(len, rows))
    a, b = x.numerator, x.denominator
    y = np.zeros(size+1, dtype=np.int64)
    y[size] = scale  # Padding factor represents 1.
    for step in range(1, 14_001):
        largest = int(y.max())
        terms = y[first]
        upper = largest
        for slots, indices in extra:
            bound = upper * largest + scale - 1
            if bound > limit:
                raise OverflowError("search product")
            terms[slots] = (terms[slots]*y[indices] + (scale-1)) // scale
            upper = bound // scale
        if max_terms*upper*a + b-1 > limit:
            raise OverflowError("search row sum")
        updated = (np.add.reduceat(terms, starts)*a + (b-1)) // b
        if np.array_equal(updated, y[:-1]):
            return updated.tolist(), step
        y[:-1] = updated
    raise ValueError("witness search exhausted")


# 3. Certificate verification. All quantities below are Python integers.
def verify(rows, x, scale, q, initial_index):
    if x <= 0 or type(scale) is not int or scale <= 0:
        raise ValueError("invalid rational evaluation point or grid")
    if len(rows) != len(q) or any(type(v) is not int or v < 0 for v in q):
        raise ValueError("invalid witness vector")
    a, b = x.numerator, x.denominator
    for i, row in enumerate(rows):
        k = max(1, max(len(children) for _, children in row))
        powers = [scale**d for d in range(k+1)]
        rhs = sum(powers[k-len(children)] * prod(q[j] for j in children)
                  for _, children in row)
        if b*q[i]*powers[k-1] < a*rhs:
            raise ValueError(f"supersolution inequality failed at state {i}")
    if initial_index != 0 or Fraction(q[initial_index], scale) < x:
        raise ValueError("invalid witness for the geometrically verified initial state")
    return 1 / x


# 4. Independent geometry verifier. Decode at the interface; from here all
# sites, differences, moves, and symmetries are ordinary (x, y) pairs.
@cache
def audit_point(code):
    x = (code + 128) % 256 - 128
    y = (code - x) // 256
    return x, y


def reading_order(p):
    return p[1], p[0]


@cache
def audit_neighbors(p):
    x, y = p
    return ((x+1, y), (x-1, y), (x, y+1), (x, y-1), (x-1, y+1), (x+1, y-1))


# Independent axial-coordinate matrices, listed by their rows (a,b,c,d).
AUDIT_MATRICES = (
    (1,0,0,1), (0,-1,1,1), (-1,-1,1,0), (-1,0,0,-1), (0,1,-1,-1), (1,1,-1,0),
    (0,1,1,0), (-1,0,1,1), (-1,-1,0,1), (0,-1,-1,0), (1,0,-1,-1), (1,1,0,-1),
)


def audit_symmetries():
    directions = set(audit_neighbors((0,0)))
    if directions != {(1,0), (-1,0), (0,1), (0,-1), (-1,1), (1,-1)}:
        raise ValueError("incorrect unit displacements for the triangular lattice")
    if len(set(AUDIT_MATRICES)) != 12 or len(AUDIT_MATRICES) != 12:
        raise ValueError("expected twelve distinct matrices")
    for matrix in AUDIT_MATRICES:
        a, b, c, d = matrix
        if any(type(v) is not int for v in matrix) or abs(a*d-b*c) != 1:
            raise ValueError("matrix is not an integer lattice isomorphism")
        if {(a*x+b*y,c*x+d*y) for x,y in directions} != directions:
            raise ValueError("matrix fails to permute the six directions")


@cache
def images(p):
    x, y = p
    return tuple((a*x+b*y,c*x+d*y) for a,b,c,d in AUDIT_MATRICES)


@cache
def alignments(source, target):
    # source has its lexicographically least (x,y) point translated to zero.
    choices = []
    for k in range(12):
        image = [images(p)[k] for p in target]
        dx, dy = min(image)
        if tuple(sorted((x-dx, y-dy) for x, y in image)) == source:
            choices.append((k, -dx, -dy))
    return choices


def covered(group, barriers, target):
    marks, excluded = target
    ax, ay = min(group)
    normalized = tuple(sorted((x-ax, y-ay) for x, y in group))
    for k, dx, dy in alignments(normalized, marks):
        tx, ty = ax+dx, ay+dy
        for p in excluded:
            x, y = images(p)[k]
            if (x+tx, y+ty) not in barriers:
                break
        else:
            return True
    return False


def audit(rows, states, group_size, diameter):
    if len(rows) != len(states) or not states:
        raise ValueError("wrong number of geometry rows")
    geometry = [(tuple(map(audit_point, s)), tuple(map(audit_point, f))) for s, f in states]
    for s, f in geometry:
        if (not s or len(set(s)) != len(s) or len(set(f)) != len(f)
                or set(s).intersection(f)):
            raise ValueError("inconsistent state geometry")
    bottom_anchor = {(-1,0), (0,-1), (1,-1)}
    if len(geometry[0][1]) != 3 or not covered({(0,0)}, bottom_anchor, geometry[0]):
        raise ValueError("state zero must be exactly the bottom-row anchor up to isometry")

    for i, (s, f) in enumerate(geometry):
        roots, avoid = set(s), set(f)

        def unknown(p):
            return set(audit_neighbors(p)) - roots - avoid

        def priority(p):
            free = unknown(p)
            interfaces = {q for z in roots-{p} for q in audit_neighbors(z)}
            return len(free), -len(free & interfaces), reading_order(p)

        pivot = min(roots, key=priority)
        undecided = unknown(pivot)
        # Build the power set independently of the generator's combinations.
        patterns = {0: frozenset()}
        for bit, p in zip((1, 2, 4, 8, 16, 32), audit_neighbors(pivot), strict=True):
            if p in undecided:
                patterns.update({m | bit: present | {p} for m, present in patterns.items()})

        for mask, children in rows[i]:
            if mask not in patterns:
                raise ValueError(f"repeated or impossible neighbor mask at row {i}")
            present = patterns.pop(mask)
            new = (roots - {pivot}) | present
            waiting, groups = set(new), []
            while waiting:
                group = {min(waiting, key=reading_order)}
                while len(group) < group_size and waiting - group:
                    def span(q):
                        return max((abs(q[0]-p[0]) + abs(q[1]-p[1]) + abs(sum(q)-sum(p))) // 2 for p in group)
                    next_mark = min(waiting-group, key=lambda q: (span(q), reading_order(q)))
                    if span(next_mark) > diameter:
                        break
                    group.add(next_mark)
                groups.append(group)
                waiting -= group
            if (set().union(*groups) != new or sum(map(len, groups)) != len(new)
                    or len(groups) != len(children)):
                raise ValueError(f"invalid partition or number of children at row {i}")

            assigned, used = [], set()
            for group in groups:
                boundary = {q for p in group for q in audit_neighbors(p)} - new
                assigned.append(boundary - used)
                used |= boundary
            dead = avoid | {pivot} | (undecided - present)
            for j, (group, child) in enumerate(zip(groups, children, strict=True)):
                barriers = (dead | (new-group) | (used-assigned[j])) - group
                if (type(child) is not int or not 0 <= child < len(states)
                        or not covered(group, barriers, geometry[child])):
                    raise ValueError(f"unjustified child {child} at row {i}, mask {mask}")
        if patterns:
            raise ValueError(f"omitted neighbor masks at row {i}")
    return 0


# 5. Finite sanity tests. The all-sizes proof uses the audit and supersolution.
def product_coefficient(children, degree, coefficient):
    """Every child has zero constant term. The empty product is 1."""
    if not children:
        return int(degree == 0)
    if degree < len(children):
        return 0
    if len(children) == 1:
        return coefficient(children[0], degree)
    return sum(coefficient(children[0], k) *
               product_coefficient(children[1:], degree-k, coefficient)
               for k in range(1, degree - len(children) + 2))


def check_initial_series(rows):
    @cache
    def coefficient(i, n):
        if n == 0:
            return 0
        return sum(product_coefficient(children, n-1, coefficient)
                   for _, children in rows[i])

    initial = [coefficient(0, n) for n in range(1, len(FIXED_COUNTS)+1)]
    coefficient.cache_clear()
    if any(count < known for count, known in zip(initial, FIXED_COUNTS, strict=True)):
        raise ValueError(f"initial majorant undercounts fixed polyhexes: {initial}")
    return initial


def direct_counts(state, degree):
    s, f = state
    marks = frozenset(map(audit_point, s))
    forbidden = set(map(audit_point, f))
    level = {marks}
    counts = [0] * (degree+1)
    for n in range(len(marks), degree+1):
        counts[n] = len(level)
        if n < degree:
            level = {animal | {q} for animal in level
                     for q in {v for p in animal for v in audit_neighbors(p)} - animal - forbidden}
    return counts


def grow_fixed(degree):
    # Translation representatives only. Bottom row is compared before x.
    level = {((0, 0),)}
    counts = []
    barred = {(-1,0),(0,-1),(1,-1)}
    edges = ((1,0),(-1,0),(0,1),(0,-1),(-1,1),(1,-1))
    for n in range(1, degree+1):
        counts.append(len(level))
        next_level = set()
        for cells in level:
            if (cells[0] != (0,0) or not barred.isdisjoint(cells)
                    or any(y < 0 or (y == 0 and x < 0) for x, y in cells)):
                raise ValueError("incorrect bottom-row anchor")
            if n == degree:
                continue
            boundary = {(x+dx,y+dy) for x,y in cells for dx,dy in edges} - set(cells)
            for q in boundary:
                enlarged = cells + (q,)
                ax, ay = min(enlarged, key=lambda p: (p[1],p[0]))
                next_level.add(tuple(sorted(((x-ax,y-ay) for x,y in enlarged),
                                            key=lambda p:(p[1],p[0]))))
        level = next_level
    return counts


def small_sanity_test():
    if tuple(grow_fixed(8)) != FIXED_COUNTS[:8]:
        raise ValueError("fixed polyhex enumeration failed")
    rows, states = generate(2, 12, 2, 2)
    audit(rows, states, 2, 2)
    check_initial_series(rows)
    degree = 7
    counts = [direct_counts(state, degree) for state in states]

    def actual(i, n):
        return counts[i][n]

    for i, row in enumerate(rows):
        for n in range(1, degree+1):
            rhs = sum(product_coefficient(children, n-1, actual) for _, children in row)
            if actual(i, n) > rhs:
                raise ValueError(f"direct class inequality failed at state {i}, size {n}")


def main():
    audit_symmetries()
    small_sanity_test()
    rows, states = generate(RADIUS, FIRST_BUDGET, GROUP_SIZE, DIAMETER)
    state_count = len(states)
    branch_count = sum(map(len, rows))
    if (state_count, branch_count) != (378864, 1642586):
        raise ValueError("unexpected full system dimensions")
    initial = audit(rows, states, GROUP_SIZE, DIAMETER)
    del states
    coefficients = check_initial_series(rows)
    q, steps = propose(rows, X, SCALE)
    upper = verify(rows, X, SCALE, q, initial)
    # Format the reciprocal of the verified evaluation point exactly in thousandths.
    whole, remainder = divmod(1000 * upper.numerator, upper.denominator)
    if remainder or Fraction(PUBLISHED_LOWER) > upper:
        raise ValueError("invalid output interval")
    decimal_upper = f"{whole // 1000}.{whole % 1000:03d}".rstrip("0").rstrip(".")
    print(f"{state_count} states, {branch_count} branches, {steps} witness iterations; "
          f"initial coefficients {coefficients}", file=sys.stderr)
    print(json.dumps({"interval": [PUBLISHED_LOWER, decimal_upper]}))


if __name__ == "__main__":
    main()

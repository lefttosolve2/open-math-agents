"""Exact upper and lower bounds on the growth constant of fixed polyominoes."""

from array import array
from fractions import Fraction
from functools import cache
import json
from math import gcd
import sys
import time

import numpy as np


LOWER = "3.947"
UPPER = "4.255"
MAX_I64 = (1 << 63) - 1
MOVES = (1, -1, 256, -256)


@cache
def neighbors(p):
    return frozenset(p+d for d in MOVES)


@cache
def coords(p):
    x = (p + 128) % 256 - 128
    return x, (p - x) // 256


@cache
def distance(p):
    x, y = coords(p)
    return abs(x) + abs(y)


@cache
def transform(p, symmetry):
    x, y = coords(p)
    if symmetry & 1:
        x, y = y, x
    x = x if symmetry & 2 else -x
    y = y if symmetry & 4 else -y
    return x + 256*y


@cache
def bit(p):
    x, y = coords(p)
    if max(abs(x), abs(y)) > 14:
        raise ValueError("obstacle outside bitboard")
    return 1 << (32*(y+15) + x+15)


@cache
def frame(shape):
    variants = []
    for symmetry in range(8):
        points = sorted(transform(p, symmetry) for p in shape)
        origin = points[0]
        variants.append((tuple(p-origin for p in points), symmetry, origin))
    canonical = min(s for s, _, _ in variants)
    maps = tuple((k, o) for s, k, o in variants if s == canonical)
    shape_bits = sum(bit(p) for p in shape)
    return canonical, maps, shape_bits


def projections(group, barriers, radius, depth_options):
    # The frontier starts within 4 of the origin and takes at most 8 steps.
    # Thus horizontal shifts cannot wrap across a bitboard row.
    origin = min(group)
    shape = tuple(sorted(p-origin for p in group))
    canonical, maps, shell = frame(shape)
    obstacles = tuple((p-origin, bit(p-origin)) for p in barriers
                      if distance(p-origin) <= radius+4)
    walls = sum(b for _, b in obstacles)
    seen = shell
    visible = 0
    history = []
    for _ in range(radius):
        next_shell = ((shell << 1) | (shell >> 1) | (shell << 32) | (shell >> 32))
        next_shell &= ~seen
        visible |= next_shell & walls
        seen |= next_shell
        shell = next_shell & ~walls
        if depth_options:
            history.append(visible)
    depth = radius
    while depth >= (1 if depth_options else radius):
        sites = tuple(p for p, b in obstacles if b & visible)
        normalized = min(tuple(sorted(transform(p, k)-o for p in sites))
                         for k, o in maps)
        yield depth, (canonical, normalized)
        depth -= 1
        if depth_options and depth:
            visible = history[depth-1]


def partition(front, size, diameter):
    if len(front) <= size and all(distance(p-q) <= diameter for p in front for q in front if p < q):
        return [front] if front else []
    remaining = set(front)
    groups = []
    while remaining:
        first = min(remaining)
        group = {first}
        remaining.remove(first)
        while remaining and len(group) < size:
            span, p = min((max(distance(q-v) for v in group), q) for q in remaining)
            if span > diameter:
                break
            group.add(p)
            remaining.remove(p)
        groups.append(group)
    return groups


def generate_upper():
    radius, budget, size, diameter = 8, 420_000, 5, 4
    anchor = {-1, -257, -256, -255}
    _, root = next(projections({0}, anchor, radius, False))
    states = [root]
    index = {root: 0}
    starts = array("i")
    powers = array("B")
    columns = [array("i") for _ in range(8)]

    def intern(group, barriers):
        for depth, key in projections(group, barriers, radius, len(states) >= budget):
            if key in index:
                return index[key]
            if depth == 1 or 100*len(states) < budget*(100+18*(radius-depth)):
                j = len(states)
                index[key] = j
                states.append(key)
                return j
        raise RuntimeError("no projection selected")

    max_arity = 0
    for marks, obstacles in states:
        marks = set(marks)
        obstacles = set(obstacles)
        choices = {p: sorted(neighbors(p) - marks - obstacles) for p in marks}
        pivot = min(marks, key=lambda p: (
            len(choices[p]), -sum(distance(p-q) for q in marks), p))
        unknown = set(choices[pivot])
        residual_marks = marks - {pivot}
        known = marks | obstacles | unknown
        closed = {p for p in residual_marks | unknown if neighbors(p) <= known}
        fixed_dead = obstacles | {pivot}
        starts.append(len(powers))
        for count in range(len(unknown)+1):
            # Match the order of the increasing bit masks used in the search.
            for mask in range(1 << len(unknown)):
                if mask.bit_count() != count:
                    continue
                occupied = {p for j, p in enumerate(choices[pivot]) if mask & (1 << j)}
                new_marks = residual_marks | occupied
                forced = new_marks & closed
                dead = fixed_dead | (unknown-occupied) | forced
                new_marks -= forced
                groups = partition(new_marks, size, diameter)
                if len(groups) > 1:
                    owned, used = [], set()
                    for group in groups:
                        boundary = set().union(*(neighbors(p) for p in group)) - new_marks
                        owned.append(boundary-used)
                        used |= boundary
                    children = tuple(intern(g, dead | (new_marks-g) | (used-owned[j]))
                                     for j, g in enumerate(groups))
                else:
                    children = (intern(new_marks, dead),) if new_marks else ()
                powers.append(1+len(forced))
                max_arity = max(max_arity, len(children))
                for j, column in enumerate(columns):
                    column.append(children[j] if j < len(children) else -1)

    n = len(states)
    return (np.frombuffer(starts, dtype=np.int32),
            np.frombuffer(powers, dtype=np.uint8),
            np.stack([np.frombuffer(c, dtype=np.int32) for c in columns[:max_arity]]),
            n)


def upper_witness():
    start = time.monotonic()
    starts, powers, factors, n = generate_upper()
    print(f"generated upper: {n} states, {len(powers)} terms in {time.monotonic()-start:.3f}s",
          file=sys.stderr)
    reciprocal = 1/Fraction(UPPER)
    a, b = reciprocal.numerator, reciprocal.denominator
    scale = 10**8
    # Round up z^power on the same integer grid.
    coefficients = np.array([(scale*a**j+b**j-1)//b**j for j in range(1+int(powers.max()))],
                            dtype=np.int64)[powers]
    y = np.zeros(n+1, dtype=np.int64)
    y[-1] = scale  # Missing factors are the multiplicative identity.
    previous = y.copy()
    max_branches = int(np.diff(starts, append=len(powers)).max())
    coefficient_max = int(coefficients.max())

    def rounded_rows(vector):
        largest = int(vector.max())
        row_bound = coefficient_max
        terms = coefficients.copy()
        for indices in factors:
            raw_bound = row_bound*largest + scale-1
            if raw_bound > MAX_I64:
                raise ArithmeticError("product bound exceeds signed int64")
            row_bound = raw_bound//scale
            terms = (terms*vector[indices] + scale-1)//scale
        if max_branches*row_bound > MAX_I64:
            raise ArithmeticError("row sum bound exceeds signed int64")
        return np.add.reduceat(terms, starts)

    for iteration in range(1, 3001):
        rounded = rounded_rows(y)
        if np.all(rounded <= y[:-1]):
            print(f"upper: {n} states, {len(powers)} terms, {iteration} iterations",
                  file=sys.stderr)
            return
        y[:-1] = rounded
        if iteration % 32 == 0:
            increment = y-previous
            if iteration >= 128 and int(y.max())+32*int(increment.max()) <= MAX_I64:
                for multiplier in (2, 4, 8, 12, 16, 24, 32):
                    candidate = y + multiplier*increment
                    try:
                        trial = rounded_rows(candidate)
                    except ArithmeticError:
                        continue
                    if np.all(trial <= candidate[:-1]):
                        print(f"upper: {n} states, {len(powers)} terms, {iteration} iterations + extrapolation",
                              file=sys.stderr)
                        return
            previous[:] = y
    raise RuntimeError("upper witness search exhausted")


def renumber(word):
    # Relabel components in order of their first occupied frontier slot.
    result, labels, next_label, shift = 0, 0, 0, 0
    while word:
        label = word & 15
        if label:
            offset = 4*label
            canonical = (labels >> offset) & 15
            if not canonical:
                next_label += 1
                canonical = next_label
                labels |= canonical << offset
            result |= canonical << shift
        shift += 4
        word >>= 4
    return result


def lower_graph(a, b):
    if not (1 <= a < b < 15 and gcd(a, b) == 1):
        raise ValueError("invalid jumps for the nibble representation")
    root = 1 << (4*(b-1))
    frontier = array("Q", [0, root])
    s0 = array("i", [0])
    s1 = array("i", [0])
    depths = array("B", [0, b])
    index = {0: 0, root: 1}

    def intern(word):
        j = index.get(word)
        if j is not None:
            return j
        j = len(frontier)
        index[word] = j
        frontier.append(word)
        depths.append((word.bit_length()+3)//4)
        return j

    # Process all states reached by words starting with the forced first one.
    for i, word in enumerate(frontier):
        if i == 0:
            continue
        oldest = word & 15
        other = (word >> (4*(b-a))) & 15
        tail = word >> 4
        if oldest:
            remainder = tail
            while remainder and (remainder & 15) != oldest:
                remainder >>= 4
            zero = renumber(tail) if remainder else 0
        else:
            zero = tail  # Removing an empty symbol cannot change numbering.
        s0.append(intern(zero))

        label = oldest or other or 15  # 15 is a new label since b < 15.
        if oldest and other and oldest != other:
            remainder, tail, shift = tail, 0, 0
            while remainder:
                digit = remainder & 15
                tail |= (label if digit == other else digit) << shift
                remainder >>= 4
                shift += 4
        one = renumber(tail | (label << (4*(b-1))))
        s1.append(intern(one))

    del index, frontier
    depth = np.frombuffer(depths, dtype=np.uint8)
    zero = np.frombuffer(s0, dtype=np.int32)
    one = np.frombuffer(s1, dtype=np.int32)
    # A legal zero successor has a strictly smaller highest occupied index.
    live = zero != 0
    if np.any(depth[zero[live]] >= depth[live]):
        raise RuntimeError("zero chain is not acyclic")
    groups = []
    for k in range(1, b+1):
        ix = np.flatnonzero(depth == k).astype(np.int32)
        groups.append((ix, zero[ix], one[ix]))
    return len(depth), groups


def lower_witness():
    a, b = 12, 13
    n, groups = lower_graph(a, b)
    guess = Fraction(LOWER)
    p, q = guess.numerator, guess.denominator
    y = np.full(n, 1 << 36, dtype=np.int64)
    z = np.zeros_like(y)
    y[0] = 0
    for iteration in range(1, 241):
        # z equals the integer matrix times y. Each zero chain yields
        # at most b summands. Invalid states contribute zero.
        largest = int(y.max())
        if largest*max(b*q, p) > MAX_I64:
            raise ArithmeticError("lower witness multiplication might overflow")
        for indices, zero, one in groups:
            z[indices] = z[zero] + y[one]
        if y[1] > 0 and np.all(q*z >= p*y):
            print(f"lower: {n-1} states, {iteration} iterations", file=sys.stderr)
            return
        y, z = z, y
        y //= 4
    raise RuntimeError("lower witness search exhausted")


def main():
    start = time.monotonic()
    lower_witness()
    upper_witness()
    print(json.dumps({"interval": [LOWER, UPPER]}))
    print(f"elapsed {time.monotonic()-start:.3f}s", file=sys.stderr)


if __name__ == "__main__":
    main()

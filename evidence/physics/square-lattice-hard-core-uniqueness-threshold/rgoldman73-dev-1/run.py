"""Exact hard-core coexistence bound from connected contour histories.

Adapted from rough93 PR #242122, pinned commit
 e30c6fcc6e0b10c8bf1a381e5d58d95437818e53 (Apache-2.0), which credits
Matarener PR #234942 for contour geometry and integer supervectors.
New: exclude closed components with at most 12 label-1 centers (at most
60 physical sites), and enumerate 35-step histories before verifying
all weighted growth inequalities in exact overflow-guarded integers.
"""

from array import array
from fractions import Fraction
import json
import sys
import time
import resource
from os import environ

environ["OPENBLAS_NUM_THREADS"] = "1"
environ["OMP_NUM_THREADS"] = "1"
environ["VECLIB_MAXIMUM_THREADS"] = "1"
environ["MKL_NUM_THREADS"] = "1"

import numpy as np

WINDOW = 35
TILT = Fraction(64, 65)
RATE = Fraction(158051, 100000)
UPPER = Fraction(52401, 10000)
EXPECTED_STATES = 17_684_202
COMPONENT_LIMIT = 12
MAX_STEPS = 300


def histories(length):
    """Enumerate feasible words in sorted order at lengths length - 1 and length."""
    component_limit = COMPONENT_LIMIT
    if not 3 <= length <= 62:
        raise ValueError("Packed words require a length from 3 to 62")
    width = 256
    center = 128 * width + 128
    step = (width, 1, -width, -1)
    neighbors = (2 * width, 2, -2 * width, -2)
    ring = (4*width, -4*width, 4, -4, 2*width+2, 2*width-2, -2*width+2, -2*width-2)
    unknown = 255
    labels = bytearray([unknown]) * (width * width)
    visited = bytearray(width * width)
    first = center + width
    labels[center] = labels[center + 2 * width] = 0
    visited[first] = 1
    changes = []
    levels = (array("q"), array("q"))
    if levels[0].itemsize != np.dtype(np.int64).itemsize:
        raise ArithmeticError("Native signed long long is not 64 bits")

    def sealed_component(seed):
        """A closed center component of size <=12 would isolate at most 60 sites.

        Unknown neighbors and larger components are retained conservatively.
        """
        seen = {seed}
        todo = [seed]
        while todo:
            c = todo.pop()
            for offset in ring:
                neighbor = c + offset
                value = labels[neighbor]
                if value == unknown:
                    return False
                if value == 1 and neighbor not in seen:
                    seen.add(neighbor)
                    if len(seen) > component_limit:
                        return False
                    todo.append(neighbor)
        return True

    def propagate(pending):
        while pending:
            vertex, label = pending.pop()
            known = labels[vertex]
            if known != unknown:
                if known != label:
                    return False
                continue
            labels[vertex] = label
            changes.append(vertex)
            candidates = (vertex,) if label else (vertex + offset for offset in ring)
            for c in candidates:
                if labels[c] == 1 and sealed_component(c):
                    return False
            if label == 1:
                for offset in neighbors:
                    pending.append((vertex + offset, 0))
                continue

            # Any assigned zero needs a same-side neighbor of the other
            # parity, whose label is 1. A new zero affects five such checks.
            for site in (vertex, vertex + neighbors[0], vertex + neighbors[1],
                         vertex + neighbors[2], vertex + neighbors[3]):
                if labels[site] != 0:
                    continue
                free = 0
                for offset in neighbors:
                    neighbor = site + offset
                    value = labels[neighbor]
                    if value == 1:
                        break
                    if value == unknown:
                        free += 1
                        if free == 2:
                            break
                        sole = neighbor
                else:
                    if free == 0:
                        return False
                    pending.append((sole, 1))
        return True

    def extend(midpoint, direction, word, depth):
        if depth >= length - 1:
            levels[depth - length + 1].append(word)
        if depth == length:
            return

        left = (direction + 1) & 3
        d, t = step[direction], step[left]
        corner = midpoint + d + 2 * t
        suffix = word & 3
        for bit in (0, 1):
            if depth >= 2 and suffix == 3 * bit:
                continue
            adjacent = midpoint + t + (d if bit else -d)
            if visited[adjacent]:
                continue
            if bit:
                pending = [(corner, 0)]
            else:
                pending = [(corner, 1), (midpoint - d + 2 * t, 0)]
            saved = len(changes)
            if propagate(pending):
                visited[adjacent] = 1
                extend(adjacent, (left + 2 * bit) & 3, 2 * word + bit, depth + 1)
                visited[adjacent] = 0
            while len(changes) > saved:
                labels[changes.pop()] = unknown

    extend(first, 0, 0, 0)
    return tuple(np.frombuffer(level, dtype=np.int64) for level in levels)


def transition_table(window):
    states, extensions = histories(window + 1)
    count = len(states)
    if count == 0 or count >= np.iinfo(np.uint32).max:
        raise ArithmeticError("State index does not fit the transition table")

    prefix = extensions >> 1
    source = np.searchsorted(states, prefix)
    if np.any(source >= count) or np.any(states[source] != prefix):
        raise ArithmeticError("Missing prefix in the history table")
    del prefix
    suffix = extensions & ((1 << window) - 1)
    destination = np.searchsorted(states, suffix)
    if np.any(destination >= count) or np.any(states[destination] != suffix):
        raise ArithmeticError("Missing suffix in the history table")
    del suffix

    # Missing transitions point to sentinel state 0, whose weight is zero.
    edges = np.zeros((count + 1, 2), dtype=np.uint32)
    edges[source + 1, extensions & 1] = destination + 1
    return edges


def verify_growth(edges, rate, tilt, max_steps):
    """Find positive integer v and check the weighted inequality A v <= rate*v."""
    p, q = tilt.numerator, tilt.denominator
    common = p * q
    threshold = rate.numerator * common
    multiplier = rate.denominator
    largest_factor = multiplier * max(p * p, q * q, common)
    # At the start of each iteration v_i < limit. This lower limit is
    # chosen so all signed int64 operations (including ceiling) are safe.
    maximum = (1 << 63) - 1
    limit = min(1 << 40, (maximum - threshold) // (threshold + 2 * largest_factor))
    if limit < 32:
        raise ArithmeticError("The rational rate/tilt exhausts the int64 budget")
    weights = np.full(len(edges), min(1 << 28, limit // 4), dtype=np.int64)
    weights[0] = 0

    # Cyclic words satisfy #01 == #10, so #00 - #11 == #0 - #1.
    # Per-bit weights give the same cycle products using scalar coefficients.
    factor0, factor1 = p * p * multiplier, q * q * multiplier
    left = np.ascontiguousarray(edges[:, 0], dtype=np.intp)
    right = np.ascontiguousarray(edges[:, 1], dtype=np.intp)
    if max(int(left.max()), int(right.max())) >= len(weights):
        raise ArithmeticError("Transition index is outside the verified table")
    for iteration in range(max_steps):
        if tilt == 1:
            scaled = (weights[left] + weights[right]) * multiplier
        else:
            scaled = weights[left] * factor0
            scaled += weights[right] * factor1
        if np.all(scaled <= threshold * weights):
            if weights[0] != 0 or not np.all(weights[1:] > 0):
                raise ArithmeticError("The supervector must be positive on every real state")
            return iteration
        weights = (scaled + threshold - 1) // threshold
        np.maximum(weights, 1, out=weights)
        weights[0] = 0
        if np.any(weights >= limit):
            return None
    return None


def verify_tail(window, count, rate, tilt, upper):
    """Certify the entire Peierls incoming flow using the cyclic trace bound."""
    ratio = rate**4 / (1 + upper)
    if not 0 < ratio < 1:
        raise ArithmeticError("The Peierls series does not have a geometric tail")
    gap = 1 - ratio
    block = (gap.denominator + gap.numerator - 1) // gap.numerator
    # The weighted trace gives N*r^(4*l); each contour has weight tilt^4.
    # At most (8*l+1)^2 possible starts and four preimages per contour.
    coefficient = Fraction(4 * 81 * count) / tilt**4
    for blocks in range(1, 512):
        first = blocks * block
        if 4 * first <= window + 1 or first <= 5 * COMPONENT_LIMIT:
            continue
        polynomial = first**2 / gap + 2 * first * ratio / gap**2 + ratio * (1 + ratio) / gap**3
        if coefficient * polynomial < Fraction(1 << blocks, 3):
            return first
    raise ArithmeticError("Could not prove the Peierls tail is below 1/3")


def main():
    start = time.monotonic()
    edges = transition_table(WINDOW)
    count = len(edges) - 1
    if count != EXPECTED_STATES:
        raise ArithmeticError("Unexpected number of contour-history states")
    print(f"Built {count} states in {time.monotonic()-start:.2f} seconds", file=sys.stderr, flush=True)
    iterations = verify_growth(edges, RATE, TILT, MAX_STEPS)
    if iterations is None:
        raise ArithmeticError("Exact growth inequalities failed")
    first = verify_tail(WINDOW, count, RATE, TILT, UPPER)
    print(f"{count} states; exact growth <= {RATE} at tilt {TILT} after {iterations} steps.")
    print(f"The Peierls tail starts at {first}.")
    usage = resource.getrusage(resource.RUSAGE_SELF)
    rss_bytes = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
    print(f"Elapsed {time.monotonic()-start:.2f} s; CPU {usage.ru_utime+usage.ru_stime:.2f} s; peak RSS {rss_bytes} bytes", file=sys.stderr, flush=True)
    print(json.dumps({"interval": ["2.538", str(UPPER)]}))


if __name__ == "__main__":
    main()

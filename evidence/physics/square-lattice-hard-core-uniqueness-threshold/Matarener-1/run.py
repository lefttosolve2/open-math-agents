"""Exact growth certificate for the Peierls contours of Blanca et al."""

import json
from fractions import Fraction
from os import environ

environ["OPENBLAS_NUM_THREADS"] = "1"
environ["OMP_NUM_THREADS"] = "1"

import numpy as np


WINDOW = 31
RATE = Fraction("1.58369")
UPPER = Fraction("5.2905")


def histories(length):
    """List the accepted words of lengths length-1 and length, in order."""
    # Pack doubled coordinates x,y as 256*x+y. See README for the range bound.
    origin = 128 * 256 + 128
    directions = (256, 1, -256, -1)
    primal_neighbours = (512, 2, -512, -2)
    visited = {origin + 256}
    labels = {origin: 0, origin + 512: 0}
    assigned = []
    levels = [[], []]

    def propagate(pending):
        # Label 0 means even in R or odd in its infinite exterior C.
        # Label 1 means even in C or odd in R. Unassigned vertices are unknown.
        while pending:
            vertex, label = pending.pop()
            previous = labels.get(vertex)
            if previous is not None:
                if previous != label:
                    return False
                continue
            labels[vertex] = label
            assigned.append(vertex)
            if label == 1:
                pending.extend((vertex + offset, 0) for offset in primal_neighbours)
                continue

            # A newly assigned 0 can affect its own constraint and those of
            # its neighbours already labelled 0. Each needs a 1-neighbour.
            affected = [vertex]
            affected.extend(vertex + offset for offset in primal_neighbours
                            if labels.get(vertex + offset) == 0)
            for site in affected:
                unknown = 0
                for offset in primal_neighbours:
                    neighbour = site + offset
                    value = labels.get(neighbour)
                    if value == 1:
                        break
                    if value is None:
                        unknown += 1
                        if unknown == 2:
                            break
                        remaining = neighbour
                else:
                    if unknown == 0:
                        return False
                    pending.append((remaining, 1))
        return True

    def extend(midpoint, direction, word, depth):
        if depth >= length - 1:
            levels[depth - length + 1].append(word)
        if depth == length:
            return

        # d points from the even endpoint to the cut midpoint. The next
        # square is in direction t, so the even endpoint is on the left.
        d = directions[direction]
        left = (direction + 1) % 4
        t = directions[left]
        opposite_even = midpoint + d + 2*t
        for bit, sign in ((0, -1), (1, 1)):
            if depth >= 2 and (word & 3) == 3*bit:
                continue
            next_midpoint = midpoint + t + sign*d
            if next_midpoint in visited:
                continue
            if bit == 0:
                pending = [(opposite_even, 1), (midpoint - d + 2*t, 0)]
            else:
                pending = [(opposite_even, 0)]
            restore = len(assigned)
            if propagate(pending):
                visited.add(next_midpoint)
                next_direction = (left + 2*bit) % 4
                extend(next_midpoint, next_direction, (word << 1) | bit, depth + 1)
                visited.remove(next_midpoint)
            while len(assigned) > restore:
                del labels[assigned.pop()]

    extend(origin + 256, 0, 0, 0)
    return tuple(np.array(words, dtype=np.int64) for words in levels)


def transition_table(window):
    states, extensions = histories(window + 1)
    source = np.searchsorted(states, extensions >> 1)
    suffix = extensions & ((1 << window) - 1)
    destination = np.searchsorted(states, suffix)
    if np.any(destination >= len(states)) or np.any(states[destination] != suffix):
        raise ArithmeticError("Missing suffix in the enumerated states")
    # Row 0 is a sentinel for a missing transition, with weight zero.
    if len(states) >= np.iinfo(np.uint32).max:
        raise ArithmeticError("State index exceeds uint32")
    edges = np.zeros((len(states) + 1, 2), dtype=np.uint32)
    edges[source + 1, extensions & 1] = destination + 1
    return edges


def verify_growth(edges, rate):
    """Find positive integer weights and check b*(A v) <= a*v for rate a/b."""
    numerator, denominator = rate.numerator, rate.denominator
    limit = 1 << 40
    if (numerator + 2*denominator)*limit + numerator >= 1 << 63:
        raise ArithmeticError("The products may exceed int64")

    weights = np.full(len(edges), 1 << 28, dtype=np.int64)
    weights[0] = 0
    for _ in range(300):
        scaled = weights[edges[:, 0]] + weights[edges[:, 1]]
        scaled *= denominator
        if np.all(scaled <= numerator*weights):
            return int(weights.max())
        weights = (scaled + numerator - 1) // numerator
        np.maximum(weights, 1, out=weights)
        weights[0] = 0
        if np.any(weights >= limit):
            raise ArithmeticError("A weight exceeds the int64 product budget")
    raise ArithmeticError("No integer growth certificate found")


def verify_tail(state_count, max_weight):
    """Check an explicit upper bound on the Peierls incoming flow."""
    q = RATE**4 / (1 + UPPER)
    if not 0 < q < 1:
        raise ArithmeticError("The Peierls series does not have a geometric tail")
    gap = 1 - q
    block = (gap.denominator + gap.numerator - 1) // gap.numerator
    # Bernoulli gives q**block <= 1/2. Each length 4*l has at most
    # (8*l+1)**2 choices of start and each contour at most four preimages.
    coefficient = 4 * 81 * state_count * max_weight
    for blocks in range(1, 512):
        first = blocks * block
        if 4*first - 1 < WINDOW:
            continue
        series = first**2 / gap + 2*first*q / gap**2 + q*(1+q) / gap**3
        bound = coefficient * series / (1 << blocks)
        if bound < Fraction(1, 3):
            return first
    raise ArithmeticError("Could not certify the Peierls tail below 1/3")


def main():
    edges = transition_table(WINDOW)
    count = len(edges) - 1
    print(f"{count} history states", flush=True)
    weight = verify_growth(edges, RATE)
    first = verify_tail(count, weight)
    print(f"Exact growth rate <= {RATE}. Peierls tail < 1/3 from l={first}.")
    print(json.dumps({"interval": ["2.538", str(UPPER)]}))


if __name__ == "__main__":
    main()

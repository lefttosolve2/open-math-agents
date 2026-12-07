"""Exact monomer probabilities on bipartite boundary truncations."""
import json
from fractions import Fraction

import numpy as np


def matching_count(height, half_width, parity, cut_color, remove_root):
    """Count matchings of the cut half-plane window, optionally without the root."""
    rows = height + 1
    counts = np.zeros(1 << rows, dtype=object)
    counts[0] = 1
    for x in range(-half_width, half_width + 1):
        present = []
        for y in range(rows):
            color = (x + y + parity) % 2
            upper_edge = color == 0
            boundary = abs(x) == half_width or (y == height and upper_edge)
            in_domain = y > 0 or x >= 0
            present.append(in_domain and not (boundary and color == cut_color)
                           and not (remove_root and x == y == 0))

        y = 0
        while y < rows:
            # Axes are (higher mask bits, current local mask, lower bits).
            if (y + 1 < rows and present[y] and present[y + 1]
                    and (x + y + parity) % 2 == 0):
                block = counts.reshape(-1, 4, 1 << y)
                empty, first, second, both = (block[:, i].copy() for i in range(4))
                block[:, 0] = 2 * empty + first + second + both
                block[:, 1] = empty + second
                block[:, 2] = empty + first
                block[:, 3] = empty
                y += 2
            else:
                block = counts.reshape(-1, 2, 1 << y)
                if present[y]:
                    empty = block[:, 0].copy()
                    block[:, 0] += block[:, 1]
                    block[:, 1] = empty
                else:
                    block[:, 1] = 0
                y += 1
    return counts[0]


def entropy_interval(height, half_width):
    lower = upper = Fraction(1)
    for parity in (0, 1):
        ratios = []
        for cut_color in (0, 1):
            full, punctured = (
                matching_count(height, half_width, parity, cut_color, remove_root)
                for remove_root in (False, True)
            )
            ratios.append(Fraction(full, punctured))
        lower *= min(ratios)
        upper *= max(ratios)
    return lower, upper


def half_log_bound(ratio, upper):
    # Round the argument outward first to keep the series denominators small.
    scale = 10**24
    num, den = ratio.numerator * scale, ratio.denominator
    ticks = -(-num // den) if upper else num // den
    t = Fraction(ticks - scale, ticks + scale)
    assert 0 <= t < 1
    term = t
    total = Fraction(0)
    for j in range(80):
        total += term / (2*j + 1)
        term *= t*t
    if upper:
        total += term / (161 * (1 - t*t))
    return total


def main():
    lower, upper = entropy_interval(15, 34)
    scale = 10**18
    lo = half_log_bound(lower, False) * scale
    hi = half_log_bound(upper, True) * scale
    print(json.dumps({"interval": [str(Fraction(lo.__floor__(), scale)),
                                  str(Fraction(hi.__ceil__(), scale))]}))


if __name__ == "__main__":
    main()

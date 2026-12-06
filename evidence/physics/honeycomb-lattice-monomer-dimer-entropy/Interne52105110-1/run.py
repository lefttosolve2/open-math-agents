"""Exact matching-measure moments and a uniform Chebyshev enclosure."""

import json
from fractions import Fraction
from functools import lru_cache


def even_moments(order):
    # Store past vertices relative to the tip in a centered square bit map.
    # Every state is cropped to its remaining Manhattan radius.
    width = 2 * order + 3
    center = (width * width) // 2
    origin = 1 << center
    masks = []
    for radius in range(order + 1):
        mask = 0
        for y in range(-radius, radius + 1):
            span = radius - abs(y)
            mask |= ((1 << (2 * span + 1)) - 1) << (center + y * width - span)
        masks.append(mask)

    def series(depth, parity, blocked):
        if depth == 0:
            return (1,)
        total = [0] * depth
        vertical = width if parity == 0 else -width
        visited = blocked | origin
        for step in (1, -1, vertical):
            if blocked & (1 << (center + step)):
                continue
            shifted = visited >> step if step > 0 else visited << -step
            child = cached(depth - 1, 1 - parity, shifted & masks[depth - 1])
            for k, count in enumerate(child):
                total[k] += count
        # A first return consists of a child excursion, bracketed by two steps.
        coeff = [1]
        for k in range(1, depth + 1):
            coeff.append(sum(total[j] * coeff[k - 1 - j] for j in range(k)))
        return tuple(coeff)

    cached = lru_cache(maxsize=24000)(series)
    return cached(order, 0, 0)


def entropy_bounds(moments):
    order = len(moments) - 1
    # T_k(y/4 - 1), with y the square of a matching root.
    previous = [Fraction(1)]
    current = [Fraction(-1), Fraction(1, 4)]
    correction = Fraction(0)
    for k in range(1, order + 1):
        mean = sum(c * m for c, m in zip(current, moments))
        correction += (-1)**(k + 1) * mean / (k * 2**k)
        following = [Fraction(0)] * (k + 2)
        for j, c in enumerate(current):
            following[j] -= 2 * c
            following[j + 1] += c / 2
        for j, c in enumerate(previous):
            following[j] -= c
        previous, current = current, following

    # log 2 = 2 atanh(1/3). Bound both omitted tails by geometric series.
    terms = 30
    log_lower = sum(Fraction(2, (2*j + 1) * 3**(2*j + 1)) for j in range(terms))
    log_tail = Fraction(2, (2*terms + 1) * 3**(2*terms + 1)) * Fraction(9, 8)
    chebyshev_tail = Fraction(1, (order + 1) * 2**order)
    return (log_lower + correction - chebyshev_tail,
            log_lower + log_tail + correction + chebyshev_tail)


def main():
    moments = even_moments(28)
    assert moments[:6] == (1, 3, 15, 87, 543, 3543)
    lo, hi = entropy_bounds(moments)
    scale = 10**15
    endpoints = [lo * scale // 1, -((-hi * scale) // 1)]
    print(json.dumps({"interval": [f"{n}/{scale}" for n in endpoints]}))


if __name__ == "__main__":
    main()

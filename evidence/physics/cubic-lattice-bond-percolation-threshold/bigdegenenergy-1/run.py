#!/usr/bin/env python3
"""Exact finite-memory certificate for a lower bound on cubic bond p_c."""

import json
import sys
from fractions import Fraction
from time import perf_counter

MEMORY = 7
DIRECTIONS = (1, -1, 2, -2, 3, -3)
ORIGIN = (0, 0, 0)


def move(point, direction):
    point = list(point)
    point[abs(direction) - 1] += 1 if direction > 0 else -1
    return tuple(point)


def canonical(word):
    # Number axes in order of first appearance; orient each first use +.
    rename = {}
    result = []
    for step in word:
        if step not in rename:
            axis = len(rename) // 2 + 1
            rename[step] = axis
            rename[-step] = -axis
        result.append(rename[step])
    return tuple(result)


def representatives():
    states = {(): (ORIGIN,)}
    for _ in range(MEMORY):
        next_states = {}
        for word, points in states.items():
            for step in DIRECTIONS:
                z = move(points[-1], step)
                new_word = word + (step,)
                if z not in points and canonical(new_word) == new_word:
                    next_states[new_word] = points + (z,)
        states = next_states
    return states


def transfer_rows(a, b):
    states = representatives()
    index = {word: i for i, word in enumerate(states)}
    # Numerators of p(1-p)^t over the common denominator b^4.
    weights = [a * (b - a)**t * b**(3 - t) for t in range(4)]
    rows = []
    for word, points in states.items():
        row = {}
        for step in DIRECTIONS:
            z = move(points[-1], step)
            if z in points:
                continue
            t = sum(sum(abs(u - v) for u, v in zip(z, y)) == 1
                    for y in points[:-1])
            if not 0 <= t <= 3:
                raise ArithmeticError('Unexpected chord count')
            j = index[canonical(word[1:] + (step,))]
            row[j] = row.get(j, 0) + weights[t]
        rows.append(tuple(row.items()))
    if not rows:
        raise ArithmeticError('Empty state space')
    return rows


def matvec(rows, x):
    return [sum(weight * x[j] for j, weight in row) for row in rows]


def certify_lower(candidate):
    a, b = candidate.numerator, candidate.denominator
    rows = transfer_rows(a, b)
    x = [1] * len(rows)
    for _ in range(5):
        x = matvec(rows, x)
    if min(x) <= 0:
        raise ArithmeticError('The test vector is not positive')
    y = matvec(rows, x)
    alpha = max(Fraction(yi, b**4 * xi) for xi, yi in zip(x, y))
    if not 0 <= alpha < 1:
        raise ArithmeticError('The transfer bound does not contract')
    print(f'{len(rows)} states; exact contraction factor {alpha}', file=sys.stderr)
    return candidate


def certify_upper():
    # The published comparison gives p_c <= r = 2 sin(pi/18).
    # r is the unique solution to 3r-r^3=1 in (0,1).
    # Find the least multiple of 1/10000 in [0,1] above that root.
    scale = 10_000
    lo, hi = 0, scale
    target = scale**3
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 3 * mid * scale**2 - mid**3 >= target:
            hi = mid
        else:
            lo = mid
    if not (3 * lo * scale**2 - lo**3 < target
            <= 3 * hi * scale**2 - hi**3):
        raise ArithmeticError('The root bracket failed')
    return Fraction(hi, scale)


def main():
    start = perf_counter()
    # This input is a trial probability; it is returned only after certification.
    lower = certify_lower(Fraction(27, 125))
    upper = certify_upper()
    if not Fraction('0.2113') < lower <= upper:
        raise ArithmeticError('The enclosure does not meet the record criterion')
    print(f'Certificate computed in {perf_counter() - start:.3f} s', file=sys.stderr)
    print(json.dumps({'interval': [str(lower), str(upper)]}))


if __name__ == '__main__':
    main()

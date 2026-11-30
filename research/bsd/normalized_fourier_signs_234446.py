#!/usr/bin/env python3
"""Certify both sign changes of the normalized Fourier series of 234446.a1."""

from fractions import Fraction
import json
from math import isqrt


CONDUCTOR = 234446
TERMS = 900
SCALE = 10**10
MAX_Q = Fraction(79, 80)
TAIL_CUT = Fraction(97, 100)
FIRST = (Fraction(423, 1000), Fraction(425, 1000))
SECOND = (Fraction(942, 1000), Fraction(944, 1000))
VALUE_TAIL = Fraction(1, 10**7)
DERIVATIVE_TAIL = Fraction(1, 10**4)
FRICKE_TAIL = Fraction(2)


def prime_coefficient(p):
    if p == 2:
        affine = sum(
            (y*y + x*y - x**3 + x*x + 79*x - 289) % p == 0
            for x in range(p) for y in range(p)
        )
        return p - affine
    squares = {x*x % p for x in range(1, p)}
    coefficient = 0
    for x in range(p):
        discriminant = (4*x**3 - 3*x*x - 316*x + 1156) % p
        if discriminant:
            coefficient += -1 if discriminant in squares else 1
    return coefficient


def coefficients(count):
    smallest_factor = list(range(count + 1))
    for p in range(2, isqrt(count) + 1):
        if smallest_factor[p] == p:
            for multiple in range(p*p, count + 1, p):
                if smallest_factor[multiple] == multiple:
                    smallest_factor[multiple] = p

    values = [0, 1]
    for n in range(2, count + 1):
        p = smallest_factor[n]
        if p == n:
            values.append(prime_coefficient(p))
            continue
        remainder = n // p
        while remainder % p == 0:
            remainder //= p
        if remainder > 1:
            values.append(values[n // remainder] * values[remainder])
        elif CONDUCTOR % p:
            values.append(values[p]*values[n // p] - p*values[n // (p*p)])
        else:
            values.append(values[p] * values[n // p])
    return values[1:]


def scaled(bound):
    value = SCALE * bound
    if value.denominator != 1:
        raise ValueError("The endpoint must be exact at the fixed scale.")
    return value.numerator


def horner_bounds(polynomial, lower, upper):
    low = high = 0
    for coefficient in reversed(polynomial):
        product_low = low * (lower if low >= 0 else upper)
        product_high = high * (upper if high >= 0 else lower)
        low = coefficient + product_low // SCALE
        high = coefficient - (-product_high // SCALE)
    return low, high


def certify(polynomial, interval, sign, tail):
    lower, upper = map(scaled, interval)
    allowance = scaled(tail)
    pending = [(lower, upper)]
    cells = 0
    margin = None
    while pending:
        lower, upper = pending.pop()
        low, high = horner_bounds(polynomial, lower, upper)
        proven = low - allowance if sign > 0 else -high - allowance
        if proven > 0:
            cells += 1
            margin = proven if margin is None else min(margin, proven)
            continue
        midpoint = (lower + upper) // 2
        if not lower < midpoint < upper:
            raise ArithmeticError("An interval could not be certified.")
        pending.extend(((lower, midpoint), (midpoint, upper)))
    return {"cells": cells, "margin_at_scale": margin}


def value_envelope(q):
    remaining = 1 - q
    return 2*q**TERMS * ((TERMS + 1)/remaining + q/remaining**2)


def derivative_envelope(q):
    remaining = 1 - q
    return 2*q**(TERMS - 1) * (
        TERMS*(TERMS + 1)/remaining
        + (2*TERMS + 1)*q/remaining**2
        + q*(1 + q)/remaining**3
    )


def main():
    if not (value_envelope(TAIL_CUT) < VALUE_TAIL
            and value_envelope(MAX_Q) < FRICKE_TAIL
            and derivative_envelope(SECOND[1]) < DERIVATIVE_TAIL):
        raise ArithmeticError("The stated uniform Fourier tails are too small.")

    values = coefficients(TERMS)
    polynomial = [SCALE * value for value in values]
    derivative = [index * value for index, value in enumerate(polynomial) if index]
    counts = {
        "positive_near_zero": certify(polynomial, (0, FIRST[0]), 1, VALUE_TAIL),
        "first_decrease": certify(derivative, FIRST, -1, DERIVATIVE_TAIL),
        "negative_middle": certify(polynomial, (FIRST[1], SECOND[0]), -1, VALUE_TAIL),
        "second_increase": certify(derivative, SECOND, 1, DERIVATIVE_TAIL),
        "positive_after_second_root": certify(polynomial, (SECOND[1], TAIL_CUT), 1, VALUE_TAIL),
        "positive_near_fricke_point": certify(polynomial, (TAIL_CUT, MAX_Q), 1, FRICKE_TAIL),
    }
    print(json.dumps({"coefficients": TERMS, "scale": SCALE, "certificates": counts}, indent=2))


if __name__ == "__main__":
    main()

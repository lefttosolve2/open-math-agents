"""Exact rational audit of a lower bound from plaquette probabilities."""
from fractions import Fraction
import json
from math import isqrt


def baseline_lower_bound():
    # Half of log(3125/1296), using positive terms of the atanh series.
    y = Fraction(1829, 4421)
    return sum(y ** (2 * k + 1) / (2 * k + 1) for k in range(20))


def entropy_gap_lower_bound():
    cells = 16384
    denominator = 6 * cells
    scale = 100_000_000
    powers = [0] * 6
    for i in range(cells):
        # At q=i/denominator, round the radical up and both factors down.
        radicand = ((denominator - 2 * i) ** 2 + 4 * i**2) * scale**2
        root = isqrt(radicand)
        root_upper = root + int(root * root < radicand)
        h_lower = (2 * denominator * scale**2) // (root_upper + scale * (denominator - 2 * i))
        reciprocal_lower = (scale * denominator) // (denominator - i)
        coefficient = 4 * h_lower**2 * reciprocal_lower
        # Over this cell, x(q) = coefficient*q^3/scale^3 is a lower bound.
        if coefficient * (i + 1) ** 3 >= (scale * denominator) ** 3:
            raise ValueError("The logarithm approximation left its domain")
        for k in range(1, 7):
            exponent = 3 * k + 1
            powers[k - 1] += coefficient**k * ((i + 1) ** exponent - i**exponent)
    # Integrate x(q)^k/k exactly and multiply by 3 from the change of density.
    return sum(Fraction(3 * n, k * (3 * k + 1) * denominator ** (3 * k + 1) * scale ** (3 * k))
               for k, n in enumerate(powers, 1))


def main():
    lower = Fraction(4448448, 10000000)
    if baseline_lower_bound() + entropy_gap_lower_bound() <= lower:
        raise ValueError("The computed bound does not exceed the claim")
    print(json.dumps({"interval": ["0.4448448", "0.4576"]}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Certify a lower bound on C_LO using the BCC jellium trial family."""
import json
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt


UNIT = 1 << 512  # All interval endpoints are integers divided by UNIT.


def ceildiv(a, b):
    return -((-a) // b)


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        p = (self.lo * other.lo, self.lo * other.hi,
             self.hi * other.lo, self.hi * other.hi)
        return Interval(min(p) // UNIT, ceildiv(max(p), UNIT))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Interval(UNIT**2 // other.hi,
                               ceildiv(UNIT**2, other.lo))

    def sqrt(self):
        assert self.lo >= 0
        a, b = isqrt(self.lo * UNIT), isqrt(self.hi * UNIT)
        return Interval(a, b + (b*b < self.hi * UNIT))


def box(lo, hi=None):
    a, b = Fraction(lo), Fraction(lo if hi is None else hi)
    assert a <= b
    return Interval(a.numerator * UNIT // a.denominator,
                    ceildiv(b.numerator * UNIT, b.denominator))


def atan_inv(q):
    # 128 terms, ending in a negative term; the next term is positive.
    lo = sum(Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(128))
    return box(lo, lo + Fraction(1, 257*q**257))


def exp_minus(t):
    # First enclose exp(-t/1024) with the adjacent Taylor polynomials.
    x = t / box(1024)
    assert 0 <= x.lo <= x.hi <= UNIT
    term = total = box(1)
    for j in range(1, 101):
        term = term*x / box(j)
        total = total - term if j % 2 else total + term
    lower_poly = total - term*x / box(101)
    out = Interval(lower_poly.lo, total.hi)
    assert out.lo > 0
    for _ in range(10):
        out = out*out
    return out


def erfc_sqrt(d, root, sqrt_pi):
    # erf(sqrt(d)) = 2*sqrt(d)/sqrt(pi) times the series below.
    # The two partial sums bound the series: the terms decrease in
    # magnitude after the cutoff, even if early terms increased.
    assert 1 <= d <= 128
    term = total = Fraction(1)
    for j in range(1, 513):
        term *= Fraction(-d, j)
        total += term / (2*j+1)
    lower_poly = total + term*Fraction(-d, 513*1027)
    return box(1) - (box(2)*root/sqrt_pi)*box(lower_poly, total)


def cbrt_two():
    a, b = UNIT, 2*UNIT
    target = 2*UNIT**3
    while b-a > 1:
        c = (a+b)//2
        if c**3 <= target:
            a = c
        else:
            b = c
    return Interval(a, b)


def cube_norm_counts():
    real = Counter()
    for parity in (0, 1):
        for a in product(range(-10+parity, 11, 2), repeat=3):
            if any(a):
                real[sum(x*x for x in a)] += 1
    reciprocal = Counter(sum(x*x for x in a)
                         for a in product(range(-7, 8), repeat=3)
                         if any(a) and sum(a) % 2 == 0)
    return real, reciprocal


def gaussian_tail(exponent, cutoff):
    # Majorant for sum of 2^(-exponent*|n|^2) over |n|_infinity >= cutoff.
    return box(0, Fraction(108, 1 << (exponent*cutoff**2)))


def main():
    pi = box(16)*atan_inv(5) - box(4)*atan_inv(239)
    assert 3*UNIT < pi.lo <= pi.hi < 4*UNIT
    sqrt_pi = pi.sqrt()
    real_counts, reciprocal_counts = cube_norm_counts()

    print('Enclosing the real-space Ewald sum.', file=sys.stderr)
    real = gaussian_tail(1, 11)
    for d, count in sorted(real_counts.items()):
        if d <= 128:
            root = box(d).sqrt()
            entry = box(2)*erfc_sqrt(d, root, sqrt_pi)/root
        else:
            entry = box(0, Fraction(1, 1 << d))
        real = real + box(count)*entry

    print('Enclosing the reciprocal-space Ewald sum.', file=sys.stderr)
    reciprocal = gaussian_tail(2, 8)
    rate = pi*pi / box(4)
    for d, count in sorted(reciprocal_counts.items()):
        reciprocal = reciprocal + box(Fraction(count, d))*exp_minus(rate*box(d))

    minus_e = box(2)/sqrt_pi + pi/box(4) - real/box(2) - reciprocal/pi
    trial = minus_e / cbrt_two()
    decimals = 30
    den = 10**decimals
    low_int = trial.lo*den // UNIT
    low_text = f'{low_int//den}.{low_int%den:0{decimals}d}'
    # External premise: the audited upper bound allowed by the problem.
    upper_text = '1.5338543774'
    assert Fraction('1.4442') < Fraction(low_text) <= Fraction(upper_text)
    print(json.dumps({'interval': [low_text, upper_text]}))


if __name__ == '__main__':
    main()

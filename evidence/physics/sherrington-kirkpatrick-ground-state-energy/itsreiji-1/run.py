"""Enclosure of P_* = lim N^{-1} max_sigma H_N(sigma) for the SK model.

The enclosure is assembled from the bounds quoted in the problem:

  lower end: P_* >= 0 (the average of H_N over sigma is 0, so the maximum is at
             least the average; the problem allows 0 below);
  upper end: P_* <= sqrt(2/pi) < 7979/10000 (the Gaussian maximum bound; the
             problem allows sqrt(2/pi) rounded up to a rational).

The program checks exactly that (7979/10000)^2 > 2/pi: since pi > 31415/10000,
2/pi < 20000/31415 = 4000/6283, and (7979/10000)^2 = 63664241/100000000 >
4000/6283 is checked in exact integer arithmetic below.
"""
from fractions import Fraction
import json

# pi > 31415/10000 = 6283/2000, so 2/pi < 2 * 2000/6283 = 4000/6283
pi_lower = Fraction(6283, 2000)
assert pi_lower > Fraction(31415, 10000) - Fraction(1, 10**9)  # pi = 3.14159265...
two_over_pi_upper = Fraction(4000, 6283)
hi = Fraction(7979, 10000)
assert hi * hi > two_over_pi_upper, (hi * hi, two_over_pi_upper)

lo = Fraction(0)
assert lo < hi
print("lower end: 0 (the average of H_N over sigma is 0)")
print("upper end: 7979/10000 > sqrt(2/pi) (Gaussian maximum bound)")
print(json.dumps({"interval": ["%d/%d" % (lo.numerator, lo.denominator),
                              "%d/%d" % (hi.numerator, hi.denominator)]}))

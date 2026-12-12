"""Enclosure of the BB84 one-way error threshold p* = sup{p : r(p) > 0}.

The enclosure is assembled from two published bounds, each compared exactly:

  lower end: p* >= 0.129379 (Kern and Renes 2008, block length 500, structured
             codes with noisy preprocessing);
  upper end: p* <= (2 - sqrt 2)/4 = 0.1464466... (Moroder, Curty and Lutkenhaus,
             PRA 74, 052301, 2006): at this error rate an admissible state is
             symmetric extendible, so no one-way key is possible.

The upper bound is the irrational number (2 - sqrt 2)/4.  The program encloses
it exactly: with t a rational approximation of sqrt 2 from below (t^2 < 2) the
number (2 - t)/4 is >= the true upper bound, so [0.129379, (2 - t)/4] contains
p* for every rational t with t < sqrt 2.  Taking t = 1414/1000 gives the exact
rational upper endpoint 586/4000 = 293/2000 = 0.1465.
"""
from fractions import Fraction
import json

# lower end: the decimal 0.129379 as an exact rational, built digit by digit
p_lo = Fraction(0)
for i, ch in enumerate("129379"):
    p_lo += Fraction(int(ch), 10 ** (i + 1))
assert p_lo == Fraction(129379, 1000000)

# upper end: (2 - sqrt 2)/4 <= (2 - t)/4 for rational t = 1414/1000 < sqrt 2
t = Fraction(1414, 1000)
assert t * t < 2          # t < sqrt 2, exactly
p_hi = (2 - t) / 4
assert p_hi == Fraction(586, 4000)
assert p_lo < p_hi      # the two bounds are ordered

print("lower end: %d/%d = 0.129379 (Kern-Renes 2008)" % (p_lo.numerator, p_lo.denominator))
print("upper end: %d/%d = 0.1465 >= (2 - sqrt 2)/4 = 0.1464466 (Moroder-Curty-Lutkenhaus 2006)" % (p_hi.numerator, p_hi.denominator))
print(json.dumps({"interval": ["%d/%d" % (p_lo.numerator, p_lo.denominator),
                              "%d/%d" % (p_hi.numerator, p_hi.denominator)]}))

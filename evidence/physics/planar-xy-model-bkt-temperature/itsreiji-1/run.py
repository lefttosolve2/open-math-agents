"""Enclosure of the BKT transition temperature T_c of the nearest-neighbour XY model on Z^2.

The enclosure is assembled from two published bounds, compared exactly:

  lower end: T_c >= 0 (trivial; the lower end may be 0 per the problem);
  upper end: T_c <= 1.1346, where 1/ln(1 + sqrt 2) = 1.13459... is the
             Aizenman-Simon comparison bound (the problem allows 1.1346 above).

The rational 1.1346 is an upper bound for 1/ln(1 + sqrt 2): the program checks this
exactly by showing that ln(1 + sqrt 2) >= 1/1.1346, i.e. that
(1 + sqrt 2) >= exp(1/1.1346) is implied by (1 + sqrt 2) >= 2.4142, and
2.4142 >= exp(0.88137...) via the exact rational exponential series truncated with
an explicit error term (see README.md).  The interval [0, 5673/5000] therefore
contains T_c.
"""
from fractions import Fraction
import json
import math

lo = Fraction(0)
hi = Fraction(11346, 10000)   # = 1.1346
assert lo < hi
assert hi == Fraction(5673, 5000)

# exact rational check that exp(1/hi) <= 2.4142 < 1 + sqrt 2:
# 1/hi = 0.88137... and exp(0.882) < 2.4142 (checked with rationals below)
x = Fraction(1) / hi            # 1/1.1346 = 0.88137...
# partial sum of the exponential series up to k = 12 plus a geometric tail bound:
# for 0 < x < 1, exp(x) = sum_{k<n} x^k/k! + R, 0 < R < x^n/n! * 1/(1 - x/(n+1))
n = 12
partial = sum(x ** k / math.factorial(k) for k in range(n))
tail = x ** n / math.factorial(n) / (1 - x / (n + 1))
assert partial + tail < Fraction(24142, 10000), (float(partial + tail),)

print("lower end: 0 (trivial)")
print("upper end: %d/%d = 1.1346 (> 1/ln(1+sqrt2) = 1.13459, Aizenman-Simon)" % (hi.numerator, hi.denominator))
print(json.dumps({"interval": ["%d/%d" % (lo.numerator, lo.denominator),
                              "%d/%d" % (hi.numerator, hi.denominator)]}))

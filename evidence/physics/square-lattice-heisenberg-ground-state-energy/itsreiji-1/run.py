"""Enclosure of the thermodynamic-limit ground-state energy per site epsilon_0 of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on Z^2 (J = 1).

The enclosure is assembled from two published bounds, compared exactly:

  lower end: epsilon_0 >= -3/4 (Anderson's star bound; the brief allows -3/4 below);
  upper end: epsilon_0 <= -1/2 (the Neel state; the brief allows -1/2 above).

Since -3/4 < -1/2, the interval [-3/4, -1/2] contains epsilon_0 by transitivity of the
two published inequalities.  The program only re-assembles the two bounds in exact
rational arithmetic (no floating point anywhere); it does not improve on them, and the
width (1/4) is far from the 10^{-3} goal.
"""
from fractions import Fraction
import json

lo = Fraction(-3, 4)   # Anderson's star bound
hi = Fraction(-1, 2)   # the Neel state
assert lo < hi

print("lower end: %d/%d = -0.75 (Anderson's star bound)" % (lo.numerator, lo.denominator))
print("upper end: %d/%d = -0.5 (the Neel state)" % (hi.numerator, hi.denominator))
print(json.dumps({"interval": ["%d/%d" % (lo.numerator, lo.denominator),
                              "%d/%d" % (hi.numerator, hi.denominator)]}))

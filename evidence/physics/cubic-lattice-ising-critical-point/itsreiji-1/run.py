"""Enclosure of the critical inverse temperature K_c of the 3D Ising model on Z^3.

The enclosure is assembled from two refereed bounds quoted in the problem:

  lower end: K_c >= 0.208 (Fisher 1967);
  upper end: K_c <= 0.2528 (Frohlich, Simon and Spencer 1976).

So [26/125, 316/1250] contains K_c, where 0.208 = 26/125 and 0.2528 = 316/1250.
The program only re-assembles the two bounds in exact rational arithmetic (no
floating point anywhere); it does not improve on them.
"""
from fractions import Fraction
import json

lo = Fraction(208, 1000)    # Fisher 1967
hi = Fraction(2528, 10000)  # Frohlich-Simon-Spencer 1976
assert lo == Fraction(26, 125) and hi == Fraction(316, 1250)
assert lo < hi

print("lower end: %d/%d = 0.208 (Fisher 1967)" % (lo.numerator, lo.denominator))
print("upper end: %d/%d = 0.2528 (Frohlich-Simon-Spencer 1976)" % (hi.numerator, hi.denominator))
print(json.dumps({"interval": ["%d/%d" % (lo.numerator, lo.denominator),
                              "%d/%d" % (hi.numerator, hi.denominator)]}))

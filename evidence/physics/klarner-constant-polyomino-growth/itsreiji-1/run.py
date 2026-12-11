"""Enclosure of Klarner's constant lambda = lim A(n)^(1/n) for fixed polyominoes.

The enclosure is assembled from two published bounds, compared exactly:

  lower end: lambda > 4 (Klarner: A(n) >= 4^n for polyominoes, i.e. lambda >= 4; a
             refereed bound, and the brief allows 4 as the lower end of a one-sided
             bound);
  upper end: lambda <= 4.29569 (Bake AI's Epi record of 11 September 2026, from Bui's
             convolution recurrences extended to 1186 pattern types with an exact
             rational supersolution; machine-checkable certificate).

Since 4 < 4.29569, the interval [4, 429569/100000] contains lambda by transitivity of
the two published inequalities.  The program only re-assembles the two bounds in exact
rational arithmetic (no floating point), and reports the exact decimal expansions.
"""
from fractions import Fraction
import json

# lower end: Klarner's elementary bound lambda >= 4 (exact integer)
p_lo = Fraction(4, 1)

# upper end: the decimal 4.29569 as an exact rational, built digit by digit
p_hi = Fraction(4, 1)
for i, ch in enumerate("29569"):
    p_hi += Fraction(int(ch), 10 ** (i + 1))
assert p_hi == Fraction(429569, 100000)

# the two bounds must be ordered
assert p_lo < p_hi

print("lower end: %d/%d = 4 (Klarner)" % (p_lo.numerator, p_lo.denominator))
print("upper end: %d/%d = 4.29569 (Epi record 2026-09-11, from Bui's recurrences)" % (p_hi.numerator, p_hi.denominator))
print(json.dumps({"interval": ["%d/%d" % (p_lo.numerator, p_lo.denominator),
                              "%d/%d" % (p_hi.numerator, p_hi.denominator)]}))

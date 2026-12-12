"""Enclosure of p_c for oriented bond percolation on the square lattice.

The enclosure is assembled from two published bounds, each compared exactly
in rational arithmetic:

  lower end: p_c >= p_lo, where p_lo = d0 + d1/10 + d2/100 + d3/1000 + d4/10000
             + d5/100000 + d6/1000000 is the decimal 0.636893 (Couronne 2023,
             arXiv:2308.11259) written as an exact rational;
  upper end: p_c <= 2/3 (Liggett 1995, Ann. Appl. Probab. 5, 613-636), as cited
             by Garet-Marchand (arXiv:1807.05736) and Gomes-Pereira-Sanchis
             (arXiv:2106.10388).

The known bounds are 0.636893 <= p_c <= 2/3, so the interval [0.636893, 2/3]
encloses p_c.  The program only re-assembles the two
published bounds exactly and checks that the lower one is below the upper one;
it does not compute anything numerically (no floating point is used).
"""
from fractions import Fraction

# lower end: the decimal 0.636893 as an exact rational, built digit by digit
digits = "636893"
p_lo = Fraction(0)
for i, ch in enumerate(digits):
    p_lo += Fraction(int(ch), 10 ** (i + 1))
assert p_lo == Fraction(636893, 1000000)

# upper end: Liggett's proved bound 2/3
p_hi = Fraction(2, 3)

# the two published bounds must be ordered, and both lie in [0, 1]
assert Fraction(0) <= p_lo < p_hi <= Fraction(1)

# exact decimal expansions, to show the endpoints are exact
lo_num, lo_den = p_lo.numerator, p_lo.denominator
hi_num, hi_den = p_hi.numerator, p_hi.denominator
print("lower end: %d/%d = 0.636893 (Couronne 2023, arXiv:2308.11259)" % (lo_num, lo_den))
print("upper end: %d/%d = 0.666... (Liggett 1995, cited by arXiv:1807.05736)" % (hi_num, hi_den))

import json
print(json.dumps({"interval": ["%d/%d" % (lo_num, lo_den), "%d/%d" % (hi_num, hi_den)]}))

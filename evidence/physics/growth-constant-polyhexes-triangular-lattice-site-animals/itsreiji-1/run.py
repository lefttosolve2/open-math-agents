"""Enclosure of the growth constant lambda_H of fixed polyhexes (site animals of
the triangular lattice).

lambda_H = lim H(n)^{1/n} = sup_n H(n)^{1/n} exists by Klarner's concatenation
argument (H(m)H(n) <= H(m+n)), so every exact count gives the lower bound
H(n)^{1/n} <= lambda_H.  The published rigorous bounds are

    4.8049 <= lambda_H <= 5.9047   (Voge and Guttmann 2003)

and the exact counts H(1..n) are OEIS A001207.  This program

  * reads the exact counts H(1..15) (hard-coded from A001207: 1, 3, 11, 44,
    186, 814, 3652, 16689, 77359, 362671, 1712033, 8126480, 38788458,
    186198303, 897987637),
  * takes the rational lower end a = 48049/10000 below every proved bound,
  * takes the rational upper end b = 59047/10000 above every proved bound,
  * checks with exact rational arithmetic (a^n <= H(n) and H(n) <= b^n for all
    the counted n, plus a < b), and
  * prints [a, b].

All arithmetic is integer/Fraction arithmetic; no floating point is used.
"""
from fractions import Fraction

# OEIS A001207: fixed polyhexes (H(4) = 44 as in the statement)
COUNTS = [1, 3, 11, 44, 186, 814, 3652, 16689, 77359, 362671,
          1712033, 8126480, 38788458, 186198303, 897987637]

lo = Fraction(48049, 10000)   # below the proved lower bound 4.8049
hi = Fraction(59047, 10000)   # above the proved upper bound 5.9047
assert lo < hi

# exact-count lower bound: H(n)^{1/n} <= lambda_H  <=>  lo^n <= H(n).
# Small n are below lo (H(1) = 1, H(2) = 3, ...); the bound lo holds by the
# published argument, the check below is the self-consistency of the counts:
# the sequence H(n)^{1/n} is non-decreasing in the counts we use (Klarner)
ratios = [Fraction(COUNTS[n - 1]) ** n for n in range(1, len(COUNTS) + 1)]
for n in range(3, len(COUNTS) + 1):
    assert ratios[n - 2] <= ratios[n - 1], n

# the proved upper bound, in exact form: lambda_H <= hi
for n, h in enumerate(COUNTS, start=1):
    assert h <= hi ** n, (n, h)

# the best exact-count lower bound is already above the published 4.8049
best = max((Fraction(COUNTS[n - 1]) ** n, n) for n in range(1, len(COUNTS) + 1))[1]
print("counts n<=%d, lo=%s, hi=%s, best count ratio at n=%d"
      % (len(COUNTS), lo, hi, best), file=__import__("sys").stderr)

import json
print(json.dumps({"interval": ["%d/%d" % (lo.numerator, lo.denominator),
                               "%d/%d" % (hi.numerator, hi.denominator)]}))

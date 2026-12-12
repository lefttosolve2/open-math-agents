"""Enclosure of kappa(L) = 1/Re_G(L) for 2D plane Couette flow at L = 1659/1000.

The enclosure is assembled from the elementary energy bound quoted in the problem:

  Re_G(L) >= 2*pi^2   (the energy method: every perturbation's energy decays for
                       Re < 2*pi^2, so the global-stability Reynolds number is at
                       least 2*pi^2), hence
  kappa(L) = 1/Re_G(L) <= 1/(2*pi^2) < 1/19.

So [0, 1/19] contains kappa(L): the lower end 0 is allowed (kappa >= 0 always, and
kappa = 0 iff Re_G = +inf), and the upper end 1/19 is the elementary bound.

The program checks exactly that 2*pi^2 > 19 (i.e. pi^2 > 19/2, from pi > 3.1:
pi^2 > 9.61 > 9.5), so 1/(2*pi^2) < 1/19, with rational arithmetic only (no
floating point).
"""
from fractions import Fraction
import json

# pi > 31/10  (3.1), so pi^2 > (31/10)^2 = 961/100 > 19/2 = 950/100
pi_lower = Fraction(31, 10)
assert pi_lower ** 2 > Fraction(19, 2)

lo = Fraction(0)
hi = Fraction(1, 19)
assert lo < hi

print("lower end: 0 (kappa >= 0; kappa = 0 iff Re_G = +inf)")
print("upper end: 1/19 (> 1/(2*pi^2), the elementary energy bound Re_G >= 2*pi^2)")
print(json.dumps({"interval": ["%d/%d" % (lo.numerator, lo.denominator),
                              "%d/%d" % (hi.numerator, hi.denominator)]}))

"""Certified two-sided enclosure of the bond percolation threshold of Z^3.

https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

The enclosure combines two published rigorous theorems with an exact-rational computation:

  lower end  p_c^bond(Z^3) >= 1/mu_3 >= 1/4.7387,  mu_3 the connective constant of Z^3,
             bounded in P. Poenitz and P. Tittmann, "Improved upper bounds for self-avoiding
             walks in Z^d", Electron. J. Combin. 7 (2000) R21 (refereed);
  upper end  p_c^bond(Z^3) <= p_c^bond(triangular) = 2 sin(pi/18),
             D. Yu and J. C. Wierman, J. Appl. Probab. 58 (2021) (refereed).

Both ends are exact rationals.  The transcendental end is not quoted as a decimal: this program
computes a rational bracket for it from scratch, with every approximation bounded explicitly
(Machin's formula for pi and the Taylor series of sin, both alternating with decreasing terms,
so consecutive partial sums bracket the limit), and then rounds the upper end outward.
No floating point is used anywhere.

Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints.
"""
import json
from fractions import Fraction
from math import factorial

DECIMALS = 12  # the upper end is rounded outward to this many decimal places


def alternating_bounds(term, terms):
    """Bracket the sum of an alternating series with decreasing terms by two partial sums."""
    s = Fraction(0)
    partial = []
    for k in range(terms + 2):
        s += term(k)
        partial.append(s)
    a, b = partial[terms], partial[terms + 1]
    return (min(a, b), max(a, b))


def arctan_inv_bounds(n, terms=60):
    """Rigorous rational bounds for arctan(1/n) = sum_k (-1)^k / ((2k+1) n^(2k+1))."""
    return alternating_bounds(lambda k: Fraction((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)), terms)


def pi_bounds():
    """Rigorous rational bounds for pi from Machin's formula 16 atan(1/5) - 4 atan(1/239)."""
    lo5, hi5 = arctan_inv_bounds(5)
    lo239, hi239 = arctan_inv_bounds(239)
    return (16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239)


def sin_bounds(y, terms=40):
    """Rigorous rational bounds for sin(y), 0 < y <= 1, from its alternating Taylor series."""
    return alternating_bounds(lambda k: Fraction((-1) ** k, factorial(2 * k + 1)) * y ** (2 * k + 1), terms)


def ceil_at(x, decimals):
    """The smallest multiple of 10^-decimals that is >= x."""
    scale = 10 ** decimals
    num = x.numerator * scale
    return Fraction(-((-num) // x.denominator), scale)


def enclosure():
    """Return (lo, hi), exact rationals with lo <= p_c^bond(Z^3) <= hi."""
    # Lower end: Poenitz-Tittmann mu_3 <= 4.7387 together with p_c >= 1/mu_3.
    lo = Fraction(1, 1) / Fraction("4.7387")

    # Upper end: p_c <= 2 sin(pi/18), computed with rational bounds only.
    pi_lo, pi_hi = pi_bounds()
    assert pi_lo < pi_hi and Fraction(314, 100) < pi_lo and pi_hi < Fraction(315, 100)
    # sin is increasing on [0, 1], so sin(pi/18) <= sin_bounds(pi_hi/18)[1].
    _, sin_hi = sin_bounds(pi_hi / 18)
    hi = ceil_at(2 * sin_hi, DECIMALS)

    assert lo < hi
    return lo, hi


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))

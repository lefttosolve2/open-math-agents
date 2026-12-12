#!/usr/bin/env python3
"""Exact arithmetic search using the site-animal criterion proved in README.md."""
import json
import sys
from fractions import Fraction


def main():
    # Published upper bound on the exponential growth constant of polycubes.
    lambda_upper = Fraction(18767, 2000)
    # Campanino--Russo: the threshold is strictly below this endpoint.
    upper = Fraction(1, 2)
    grid = 50000
    grid_power = pow(grid, grid)

    def certified_subcritical(k):
        # For p = k/grid and q = (grid-k)/grid, raise
        # lambda_upper * p * q**(q/p) < 1 to the integer power k
        # and clear denominators. This is called only for 0 < k < grid.
        j = grid - k
        lhs = pow(k * lambda_upper.numerator, k) * pow(j, j)
        rhs = grid_power * pow(lambda_upper.denominator, k)
        return lhs < rhs

    print('Searching the rational grid by exact integer comparisons.', file=sys.stderr)
    # The criterion's left side is strictly increasing in p (see README.md).
    # Use 0 and 1 as the true and false sentinels, respectively.
    lo, hi = 0, grid
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if certified_subcritical(mid):
            lo = mid
        else:
            hi = mid

    if not (0 < lo < grid and certified_subcritical(lo)):
        raise ArithmeticError('No positive lower endpoint certified')
    lower = Fraction(lo, grid)
    if not Fraction('0.2522') < lower < upper:
        raise ArithmeticError('The enclosure did not improve the stated record')
    print('Lower endpoint and strict improvement verified.', file=sys.stderr)
    print(json.dumps({'interval': [str(lower), str(upper)]}))


if __name__ == '__main__':
    main()

"""Square XY temperature via blocks on the trivalent dual.

New exact verifier. The zero-exit exploration and rank-one splitting
are from jaykobdetar, Left to Solve PR 262656.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import json

X, Y = Q(115985, 100000), Q(194762, 100000)
SCALE = 10**18


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def bessel(n, x):
    """Rational interval for I_n(x) by the first omitted term and a tail ratio."""
    t = x / 2
    term = t**n / factorial(n)
    partial = term
    for j in range(1, 19):
        term *= t*t / (j*(j+n))
        partial += term
    term *= t*t / (19*(19+n))
    ratio = t*t / (20*(20+n))
    check(0 < ratio < 1, "tail ratio")
    return partial, partial + term/(1-ratio)


def normalized(t, power):
    base_lo, base_hi = bessel(0, t)
    w = [(Q(1), Q(1))]
    for n in range(1, 6):
        lo, hi = bessel(n, t)
        w.append(((lo/base_hi)**power, (hi/base_lo)**power))
    check(all(0 < w[i+1][0] <= w[i+1][1] < w[i][0]
              for i in range(5)), "initial weights")
    r = w[1][1]
    check(Q(47, 100) < w[1][0] and r < Q(51, 100), "ratio range")
    check((1+r)*r*r < 1 and r*r < (1-r)*(1-r**3), "rank-one remainders")
    return w


W = normalized(X, 1)
U = normalized(Y, 2)


def factor(w, kind, t):
    """Return nonnegative magnitude interval. The sign is handled separately."""
    m = max(t-1, -t)
    if kind == 'c':
        if t < 0:
            return Q(0), Q(0)
        if t == 0:
            return Q(1, 2), Q(1, 2)
        return w[t]
    if kind == 's':
        return w[abs(t-1)]
    if m == 0:
        return Q(1), Q(1)
    a, b = w[m]
    c, d = w[m+1]
    r, R = w[1]
    if kind == '+':
        return (a+c)/(1+R), (b+d)/(1+r)
    check(kind == '-' and a > d and R < 1, "minus factor")
    return (a-d)/(1-r), (b-c)/(1-R)


def check_fixed_neighbour():
    check(W[1][0] > Q(1, 2), "strong W")
    check((1-W[3][1])/(W[1][1]+W[2][1]) > Q(3, 2), "adjacent ratio")
    # The only potentially negative differences at zero have U cut
    # from a zero and no positive outer W neighbour.
    check(U[1][0] > W[1][1]/2, "U cut next to a positive W")
    for kind in ('c', '+', '-'):
        deficit = factor(W, kind, 0)[1]/2 - U[1][0]*factor(W, kind, 1)[0]
        bonus = Q(3, 2)*U[2][0]*factor(W, kind, 2)[0]
        check(bonus > deficit, ("fixed neighbour", kind))


def scaled(pair):
    lo, hi = pair
    check(0 <= lo <= hi, "nonnegative factor")
    return lo*SCALE//1, -((-hi*SCALE)//1)


# For amplitudes 0, 1, 2 both signs have heights in this range.
HEIGHTS = tuple(range(-2, 4))
TYPES = 'cs+-'
TABLE = {(e, z, t): scaled(factor(w, z, t))
         for e, w in [('W', W), ('U', U)] for z in TYPES for t in HEIGHTS}
INTERIOR = [scaled(v) for v in W]


def block_lower(u, left, right):
    n = len(u)
    # Each term has n U factors, two exterior W factors and n-1
    # interior W factors, all rounded out with denominator SCALE.
    total = 0
    for h in product(HEIGHTS, repeat=n):
        sign = ((left == '-' and h[0] <= 0)
                + (right == '-' and h[-1] <= 0)
                + sum(z == '-' and t <= 0 for z, t in zip(u, h))) % 2
        term = TABLE['W', left, h[0]][sign]*TABLE['W', right, h[-1]][sign]
        for z, t in zip(u, h):
            term *= TABLE['U', z, t][sign]
        for a, b in zip(h, h[1:]):
            term *= INTERIOR[abs(a-b)][sign]
        total += -term if sign else term
    return Q(total, SCALE**(2*n+1))


def blocks():
    margins = []
    for middle in ('', '+', '-'):
        for left, right, ul, ur in product(TYPES, repeat=4):
            # With no boundary factors, positivity follows by summing signs.
            if all(z in '+-' for z in [left, right, ul, ur]):
                continue
            u = ul + middle + ur
            lower = block_lower(u, left, right)
            check(lower > Q(1, 10**6), ("block", left, u, right))
            margins.append(lower)
    check(len(margins) == 720, "block count")
    print("block tests", len(margins), "minimum lower margin in billionths",
          min(margins)*10**9//1, "(rounded down)")


def upper():
    # Aizenman--Simon: beta_c >= log(1+sqrt(2)).
    # For z=sqrt(2)-1, log(1+sqrt(2))=2 atanh(z).
    z = Q(41421356, 10**8)
    check(0 < z < 1 and (1+z)**2 < 2, "sqrt lower bound")
    ell = 2*sum(z**(2*j+1)/(2*j+1) for j in range(12))
    cap = Q(5673, 5000)
    check(ell*cap > 1, "upper temperature comparison")
    return cap


if __name__ == "__main__":
    check_fixed_neighbour()
    blocks()
    lower = 1/(X+Y)
    check(lower > Q(400000, 1251501), "previous lower bound")
    print(json.dumps({"interval": [str(lower), str(upper())]}))

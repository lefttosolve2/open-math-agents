"""Two-sided bounds for the 3D Lieb-Oxford constant, in atomic units.

The lower calculation encloses a crystal energy with integer intervals.
The upper calculation checks the constants in the analytic argument in
README.md, which uses Palsson, arXiv:2612.12980v1, as an input.
"""

import json
from fractions import Fraction as Q
from math import isqrt


def lower():
    """Enclose the BCC trial on both sides and return its 100-place floor.

    The floating crystal was also used in Left to Solve #264041.
    Here the cell volume is four and both Ewald sums use one exponential.
    """
    scale = 1 << 1000
    limit = 400

    def up(n, d):
        return -(-n // d)

    # pi = 6 arcsin(1/2). The ratio between terms is below 1/4.
    term = Q(1, 2)
    partial = Q(0)
    for j in range(250):
        partial += term
        term *= Q((2*j + 1)**2, 8*(j + 1)*(2*j + 3))
    p = (6 * scale * partial) // 1
    P = up(6 * scale * (partial + 4*term/3), 1)
    assert 3 * scale < p < P < 4 * scale

    # The exponentials are bounded by two binomial limits, with
    # outward rounding at each of the 420 squarings.
    n = 1 << 420
    a = scale - up(P, 4*n)
    b = up(4*n*scale**2, 4*n*scale + p)
    for _ in range(420):
        a = a*a // scale
        b = up(b*b, scale)
    assert 0 < a <= b < scale // 2

    direct = [0] * (limit + 1)
    dual = [0] * (limit + 1)
    side = isqrt(limit)
    for i in range(-side, side + 1):
        for j in range(-side, side + 1):
            for k in range(-side, side + 1):
                d = i*i + j*j + k*k
                if 0 < d <= limit and i % 2 == j % 2 == k % 2:
                    direct[d] += 1
                if 0 < 4*d <= limit and (i + j + k) % 2 == 0:
                    dual[4*d] += 1
    assert direct[3] == 8 and direct[4] == 6 and dual[8] == 12

    # Enclose the sum of the direct and reciprocal terms in 2e.
    lo = hi = 0
    e = E = scale
    for q in range(1, limit + 1):
        e, E = e*a // scale, up(E*b, scale)
        if direct[q]:
            # The integral of exp(-x t^2) from 0 to 1, x = pi q / 4,
            # equals exp(-x) times a positive series.
            t = T = g = G = scale
            for j in range(1, 1201):
                den = 2 * (2*j + 1) * scale
                t = t*q*p // den
                T = up(T*q*P, den)
                g += t
                G += T
            G += up(T, 2)  # all subsequent term ratios are < 1/3
            inv = isqrt(scale**2 // q)
            lo += direct[q] * (inv - up(E*G, scale))
            hi += direct[q] * (inv + 1 - e*g // scale)
        if dual[q]:
            d = q // 4
            lo += dual[q] * (e*scale // (d*P))
            hi += dual[q] * up(E*scale, d*p)
    hi += up(54 * (limit**2 + 4*limit + 6) * scale, 1 << limit)
    assert 0 < lo < hi < 2*scale

    # The BCC value is 4**(1/3) times the energy magnitude.
    # Compare cubed rational endpoints exactly at the decimal cutoff.
    digits = 10**100
    left, right = 0, 2 * digits
    while right - left > 1:
        mid = (left + right) // 2
        if (2*scale*mid)**3 <= 4 * (digits * (2*scale - hi))**3:
            left = mid
        else:
            right = mid
    assert (2*scale*left)**3 <= 4 * (digits * (2*scale - hi))**3
    assert (2*scale*right)**3 > 4 * (digits * (2*scale - lo))**3
    return Q(left, digits)


def _lo_pi_upper():
    """Alternating sums in Machin's identity with the indicated parities."""
    def partial(d, n):
        return sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))
    return 16*partial(5, 61) - 4*partial(239, 60)


def _lo_gap():
    # Site-dependent radii and a zero-mean radial transport.
    e, a = Q(23, 1000), Q(9768, 10000)
    lo, hi = 1-e, 1+e
    z = Q(993, 1000)
    u = z**3
    assert Q(39, 40)**3 <= u <= Q(993, 1000)**3
    D2 = 2*a*a
    D = Q(1382, 1000)                       # upper bound on sqrt(D2)
    k0, k1 = Q(105444, 100000), Q(105445, 100000)
    assert 1 < D2 < D**2 and 1 + D + Q(3, 2) < 4
    assert 1 < k0 and k0*k0 < Q(4, 25)*D2**3 < k1*k1
    assert (k1-1)/3 + 1/(5*D2) < Q(1, 8)
    transport = (1 + D*hi/lo**2)**3 / (2*lo*k0)

    # Pair deficits. Short pairs use a ball, longer pairs the true lens.
    cut, ball = Q(9, 10), Q(3, 40)
    assert 0 < cut < a < lo and ball+cut < lo
    assert D + ball < Q(3, 2)
    assert D2-cut**2 < Q(105, 100)**2
    assert lo**2-cut**2 < Q(40, 100)**2
    assert Q(105, 100)+Q(40, 100) < Q(3, 2)
    ratio = max(1/ball**3, 1/(2*a*lo*(lo-a)))
    g = (1-z)**2*(2+z)/2
    overlap = 6*Q(3, 2)**3*(hi/lo)**7*ratio/(g*g*k0*u)

    # Clamp, disjoint endpoint balls and path multiplicity.
    long, short = Q(286, 100), Q(326, 100)
    assert long > 2 and (long-2)**2 >= 32*e
    assert Q(283, 100)**2 > 8
    assert short > Q(283, 100) and (short-Q(283, 100))**2 >= 8*e
    remaining = Q(499, 500)/hi - 1/(3*lo**2)
    assert remaining > 0
    variation = ((hi/lo)**3 * (Q(9, 2)**3*long**2 + Q(3, 2)**3*short**2)
                 / (remaining**2 * e**3))

    # Single-charge comparison from S4--S6 and a second difference of B.
    M = Q(9, 20)*(Q(8, 6)*z**6 - Q(15, 7)*z**7 +
                  Q(10, 9)*z**9 - Q(3, 11)*z**11)
    assert M > 0
    grad = 6*z*z/M
    h = Q(1, 400)
    s = u+h
    assert u > 0 and s+h < 1
    curvature = 1+Q(4, 3)*(1-s)
    penalty = 36/(h*h*(1-s)**2)
    tau = Q(1, 20000)
    p = 1-1/(k0*u)-tau
    assert p > 0
    j_cost = (variation + transport**2/(4*tau))*grad + p*penalty
    delta = p*curvature / max(200*j_cost, overlap)
    assert Q(17, 10**16) < delta < Q(9, 10)
    return delta


def upper():
    """Return an exact rational upper endpoint in atomic units."""
    value = (Q(9, 10)-_lo_gap())**3 * 4 * _lo_pi_upper()/3
    scale = 10**40
    low, high = 0, 2*scale
    assert 0 < value < 8
    while high-low > 1:
        mid = (low+high)//2
        if Q(mid, scale)**3 >= value:
            high = mid
        else:
            low = mid
    result = Q(high, scale)
    assert result**3 >= value
    assert result < Q('1.4507927586148226734825734871064764000620')
    return result


def decimal(q, places):
    value, remainder = divmod(q * 10**places, 1)
    assert remainder == 0 and value >= 0
    integer, digits = divmod(value, 10**places)
    return f"{integer}.{digits:0{places}d}"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    lo, hi = lower(), upper()
    assert Q("1.444230751526970063601369256780") < lo < hi
    print(json.dumps({"interval": [decimal(lo, 100), decimal(hi, 40)]}))

"""Certified lower bound for the optimal Lieb-Oxford constant C_LO.

Theorem used (README.md, sections 2-4):   C_LO >= -M/2,   where

    M = -3 + S1 + S2,
    S1 = sum over lam in Lambda\\{0}  of  erfc(sqrt(pi)*|lam|) / |lam|,
    S2 = sum over kap in Lambda*\\{0} of  exp(-pi*|kap|^2) / (pi*|kap|^2),

Lambda  = (a/2) * {(p,q,r) in Z^3 : p = q = r mod 2}   (BCC lattice, a^3 = 2, one point
                                                        per unit volume),
Lambda* = (1/a) * {(p,q,r) in Z^3 : p + q + r even}    (its dual lattice).

M is the Madelung constant of the density-one BCC lattice (Ewald form with
splitting parameter sqrt(pi)).  All terms of S1 and S2 are positive, so a lower
bound on C_LO = an UPPER bound on S1 + S2:

  * lattice points with n = p^2+q^2+r^2 <= N0 are enumerated exactly (integers)
    and their terms are enclosed with mpmath interval arithmetic (outward
    rounding, 400 bits); erfc is enclosed by our own series with explicit
    remainder (function erf_series_enclosure), not by a library erfc;
  * the points with n > N0 are bounded by explicit geometric tails (README 5).

The upper end 1.58 is not computed here: it is the refereed bound of Lewin, Lieb
and Seiringer (Lett. Math. Phys. 112 (2022) 92), which the problem statement
allows as the other end.

Python 3.12, standard library + mpmath.  No input, no files, no network.
Every failed check raises (no assert).
"""
import json
from fractions import Fraction

from mpmath import iv, libmp

PREC = 400          # bits of working precision of the interval arithmetic
N0 = 80             # shells p^2+q^2+r^2 <= N0 are summed, the rest is a tail
CLAIM_LO = "1.44423075152697"  # claimed lower end (decimal string, exact)
CLAIM_HI = "1.58"             # cited upper end (Lewin-Lieb-Seiringer 2022)

iv.prec = PREC


class CertificateError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CertificateError(msg)


def frac_lo(x):
    """Exact rational value of the lower endpoint of the mpmath interval x."""
    p, q = libmp.to_rational(x._mpi_[0])
    return Fraction(p, q)


def frac_hi(x):
    """Exact rational value of the upper endpoint of the mpmath interval x."""
    p, q = libmp.to_rational(x._mpi_[1])
    return Fraction(p, q)


def ivq(lo, hi):
    """Interval containing the rational segment [lo, hi] (outward rounded)."""
    lo, hi = Fraction(lo), Fraction(hi)
    require(lo <= hi, "ivq: empty interval")
    left = iv.mpf(lo.numerator) / iv.mpf(lo.denominator)
    right = iv.mpf(hi.numerator) / iv.mpf(hi.denominator)
    x = iv.mpf([left.a, right.b])
    require(frac_lo(x) <= lo and hi <= frac_hi(x), "ivq: enclosure lost")
    return x


def enclose_a_squared():
    """Rational enclosure of a^2 = 4^(1/3), checked by exact integer cubes."""
    k = 60
    target = 4 * 10 ** (3 * k)
    lo, hi = 0, 2 * 10 ** k                     # 0^3 <= target < (2*10^k)^3
    while hi - lo > 1:                          # integer bisection
        mid = (lo + hi) // 2
        if mid ** 3 <= target:
            lo = mid
        else:
            hi = mid
    require(lo ** 3 <= target < (lo + 1) ** 3, "cube root of 4 not enclosed")
    return Fraction(lo, 10 ** k), Fraction(lo + 1, 10 ** k)


def erf_series_enclosure(x):
    """Enclosure of erf(x) for an interval x with 0 < x.

    erf(x) = (2/sqrt(pi)) * exp(-x^2) * sum_{n>=0} t_n,
    t_0 = x,  t_{n+1} = t_n * 2x^2/(2n+3)      (README section 5).
    All t_n > 0.  Once 2x^2/(2K+3) <= 1/2 the remainder after t_K is at most
    t_K * (1/2 + 1/4 + ...) = t_K, because the ratios decrease with n.
    """
    require(frac_lo(x) > 0, "erf: argument must be positive")
    x2 = x * x
    two_x2_hi = 2 * frac_hi(x2)
    t = x
    s = x
    n = 0
    eps = Fraction(1, 2 ** (PREC + 20))
    while True:
        ratio_hi = two_x2_hi / (2 * n + 3)          # exact rational
        if ratio_hi <= Fraction(1, 2) and frac_hi(t) <= eps:
            break
        t = t * 2 * x2 / (2 * n + 3)
        s = s + t
        n += 1
        require(n < 100000, "erf: series did not converge")
    # here: remainder sum_{m>n} t_m lies in [0, t_n]
    s = s + iv.mpf([0, t.b])
    return 2 / iv.sqrt(iv.pi) * iv.exp(-x2) * s


def shell_multiplicities(nmax):
    """Exact counts, for 1 <= n <= nmax, of integer (p,q,r) with p^2+q^2+r^2 = n
    that are (1) all of the same parity, (2) of even coordinate sum."""
    bound = 0
    while (bound + 1) ** 2 <= nmax:
        bound += 1
    require(bound ** 2 <= nmax < (bound + 1) ** 2, "isqrt failed")
    same = [0] * (nmax + 1)
    even = [0] * (nmax + 1)
    total = 0
    for p in range(-bound, bound + 1):
        for q in range(-bound, bound + 1):
            for r in range(-bound, bound + 1):
                n = p * p + q * q + r * r
                if n == 0 or n > nmax:
                    continue
                total += 1
                if (p - q) % 2 == 0 and (q - r) % 2 == 0:
                    same[n] += 1
                if (p + q + r) % 2 == 0:
                    even[n] += 1
    return same, even, total


def geometric_tail(q, m):
    """Exact value of sum_{n>=m} n q^n = q^m (m(1-q)+q)/(1-q)^2 for 0<q<1."""
    require(0 < q < 1, "tail ratio out of range")
    return q ** m * (m * (1 - q) + q) / (1 - q) ** 2


def enclosure():
    a2_lo, a2_hi = enclose_a_squared()
    a2 = ivq(a2_lo, a2_hi)                    # a^2 = 4^(1/3)
    pi = iv.pi
    same, even, _total = shell_multiplicities(N0)

    # --- finite parts -----------------------------------------------------
    s1 = iv.mpf(0)
    s2 = iv.mpf(0)
    for n in range(1, N0 + 1):
        if same[n]:
            d2 = a2 * n / 4                   # |lam|^2 = a^2 n / 4
            d = iv.sqrt(d2)
            x = iv.sqrt(pi * d2)              # sqrt(pi) |lam|
            erfc = 1 - erf_series_enclosure(x)
            require(frac_lo(erfc) > 0, "erfc enclosure not positive")
            s1 = s1 + same[n] * erfc / d
        if even[n]:
            k2 = n / a2                       # |kap|^2 = n / a^2
            s2 = s2 + even[n] * iv.exp(-pi * k2) / (pi * k2)

    # --- tails (README section 5) ------------------------------------------
    # #{(p,q,r) in Z^3 : p^2+q^2+r^2 = n} <= 2 (2 sqrt(n) + 1)^2 <= 18 n.
    # S1 term <= exp(-pi a^2 n/4) / (a sqrt(n)/2) <= 2 q1^n,  q1 = exp(-pi a^2/4)
    # S2 term <= exp(-pi n/a^2) / (pi n/a^2)      <=   q2^n,  q2 = exp(-pi/a^2)
    require(a2_lo > 1, "need a > 1")
    require(a2_hi < 3 and frac_lo(pi) > 3, "need a^2 < pi")
    q1 = frac_hi(iv.exp(-pi * a2 / 4))
    q2 = frac_hi(iv.exp(-pi / a2))
    tail1 = 36 * geometric_tail(q1, N0 + 1)
    tail2 = 18 * geometric_tail(q2, N0 + 1)

    s_upper = frac_hi(s1) + frac_hi(s2) + tail1 + tail2     # >= S1 + S2
    s_lower = frac_lo(s1) + frac_lo(s2)                     # <= S1 + S2
    require(s_lower > 0, "sums must be positive")

    # -M/2 = 3/2 - (S1+S2)/2
    c_lower = Fraction(3, 2) - s_upper / 2     # proved: C_LO >= -M/2 >= c_lower
    c_upper = Fraction(3, 2) - s_lower / 2     # -M/2 <= c_upper (diagnostic only)
    require(c_upper - c_lower < Fraction(1, 10 ** 20), "enclosure of -M/2 too wide")

    lo = Fraction(CLAIM_LO)
    hi = Fraction(CLAIM_HI)
    require(lo <= c_lower, "claimed lower end is not proved")
    require(c_upper < hi, "BCC value is not below the cited upper bound")
    require(lo > Fraction("1.4442"), "no improvement over the published 1.4442")
    return lo, hi, c_lower, c_upper


def main():
    lo, hi, c_lower, c_upper = enclosure()
    print("proved: %.25f <= -M_BCC/2 <= %.25f (floats for display only)"
          % (float(c_lower), float(c_upper)))
    print("width of the enclosure of -M_BCC/2: %.3e" % float(c_upper - c_lower))
    print(json.dumps({"interval": [CLAIM_LO, CLAIM_HI]}))


main()

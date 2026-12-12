#!/usr/bin/env python3
"""Certified upper bound for the SK ground-state energy density P_*.

Pure rational interval arithmetic (fractions.Fraction); no floats enter the
answer.  The last line is {"interval": ["lo", "hi"]} with exact rationals.

Mathematics -- everything used is on the *upper* bound side (Guerra):

  Auffinger-Chen (Parisi formula for the ground state energy, Theorem 1):
      P_* = inf over gamma in U of P(gamma),
      P(gamma) = Phi_gamma(0, h) - (1/2) * int_0^1 t * xi''(t) * gamma(t) dt,
  Phi_gamma solving the zero-temperature Parisi PDE, U = nonnegative
  nondecreasing right-continuous gamma on [0,1) with int gamma < infinity.
  For the SK model xi(t) = t^2/2 (so xi'' = 1) and there is no field (h = 0).

  Take the constant gamma(t) = g.  Psi = exp(g * Phi) linearises the PDE to a
  backward heat equation with terminal condition exp(g |x|), so
      Phi_gamma(0,0) = (1/g) * log E[exp(g |Z|)],   Z ~ N(0,1),
  and since E[exp(g|Z|)] = 2 exp(g^2/2) Phi(g) (Phi = normal CDF),
      P(g) = ( log 2 + g^2/2 + log Phi(g) ) / g - g/4.
  Sanity check at g -> 0: P(g) -> E|Z| = sqrt(2/pi) = 0.79788456..., the
  replica-symmetric value quoted in the brief, so the convention matches.

  Constant gamma is admissible, so P_* <= P(g): evaluating P at a rational g
  with rigorous error bounds gives a certified upper bound.  Optimising over g
  gives about 0.7688280 (classical replica-symmetric Guerra bound, here
  certified at its optimal g instead of the g -> 0 value 0.7978846).

  Lower end 0: for every N, max_sigma H_N(sigma) >= 2^{-N} sum_sigma H_N(sigma)
  = 0 because the cube average of H_N is 0, hence P_* >= 0.

Rigour: pi by Machin's formula (alternating rational series), sqrt by rational
bisection, exp/log/atanh by rational Taylor series with explicit geometric
remainder bounds, normal CDF by the alternating series for int_0^x exp(-z^2/2).
Every enclosure carries a proved remainder term, so the printed interval is a
statement about exact rationals, not about floating point.
"""

from fractions import Fraction as F

PREC = F(1, 10 ** 30)          # working absolute accuracy


# ------------------------------------------------------------------ pi, sqrt
def arctan_inv_bounds(m, prec):
    """Rational bounds for arctan(1/m), m >= 1 integer (alternating series)."""
    s, k = F(0), 0
    while True:
        s += F(1, (2 * k + 1) * m ** (2 * k + 1)) * (-1 if k % 2 else 1)
        nxt = F(1, (2 * (k + 1) + 1) * m ** (2 * (k + 1) + 1))
        if nxt < prec:
            # for a decreasing alternating series the partial sums bracket the sum
            if k % 2 == 0:            # last term was positive: over-estimate
                return s - nxt - prec, s
            return s, s + nxt + prec   # under-estimate
        k += 1


def pi_bounds(prec=PREC):
    """Machin: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a_lo, a_hi = arctan_inv_bounds(5, prec / 32)
    b_lo, b_hi = arctan_inv_bounds(239, prec / 8)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def sqrt_bounds(x, prec=PREC):
    """Rational lo <= sqrt(x) <= hi, for rational x >= 0."""
    assert x >= 0
    if x == 0:
        return F(0), prec
    lo, hi = F(0), max(F(1), x)
    while hi - lo > prec:
        mid = (lo + hi) / 2
        if mid * mid >= x:
            hi = mid
        else:
            lo = mid
    return lo, hi


# ---------------------------------------------------------------------- log
def log_bounds(x, prec=PREC):
    """Rational bounds for log x, x > 0 rational, via 2*atanh((x-1)/(x+1))."""
    assert x > 0
    u = (x - 1) / (x + 1)
    s, k = F(0), 0
    while True:
        s += u ** (2 * k + 1) / (2 * k + 1)
        rem = abs(u) ** (2 * k + 3) / (2 * k + 3) / (1 - u * u)
        if rem < prec:
            return 2 * (s - rem), 2 * (s + rem)
        k += 1


def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


# --------------------------------------------------------------- normal CDF
def phi_cdf_bounds(x, prec=PREC):
    """Rational bounds for Phi(x) = P(Z <= x) for rational x >= 0."""
    assert x >= 0
    pi_lo, pi_hi = pi_bounds(prec / 8)
    c_lo = 1 / sqrt_bounds(2 * pi_hi, prec / 8)[1]      # <= 1/sqrt(2 pi)
    c_hi = 1 / sqrt_bounds(2 * pi_lo, prec / 8)[0]      # >= 1/sqrt(2 pi)
    # I(x) = int_0^x exp(-z^2/2) dz = sum_k (-1)^k x^(2k+1) / (2^k k! (2k+1))
    part, k = F(0), 0
    while True:
        t = x ** (2 * k + 1) / (F(2) ** k * fact(k) * (2 * k + 1))
        part += -t if k % 2 else t
        ratio = x * x / (2 * (k + 1)) * F(2 * k + 1, 2 * k + 3)
        if abs(t) * ratio < prec and ratio < F(1, 2):
            rem = abs(t) * ratio / (1 - ratio)
            break
        k += 1
    i_lo, i_hi = part - rem, part + rem
    assert i_lo > 0
    return F(1, 2) + c_lo * i_lo, F(1, 2) + c_hi * i_hi


# ------------------------------------------------------ the Parisi functional
def parisi_rs_bounds(g, prec=PREC):
    """Rational bounds for P(g) with constant gamma(t) = g, g > 0 rational."""
    l2_lo, l2_hi = log_bounds(F(2), prec / 8)
    lo_p, hi_p = phi_cdf_bounds(g, prec / 8)
    lp_lo = log_bounds(lo_p, prec / 8)[0]
    lp_hi = log_bounds(hi_p, prec / 8)[1]
    num_lo = l2_lo + g * g / 2 + lp_lo
    num_hi = l2_hi + g * g / 2 + lp_hi
    assert num_lo > 0
    return num_lo / g - g / 4, num_hi / g - g / 4


def search_best(prec):
    """Rational g minimising the certified upper bound (coarse grid)."""
    best = None
    g = F(1, 100)
    while g < 4:
        _, hi = parisi_rs_bounds(g, prec)
        if best is None or hi < best[0]:
            best = (hi, g)
        g += F(1, 100)
    return best            # (upper bound, g)


def round_up(x, digits=15):
    """Smallest multiple of 10^-digits that is >= x (x > 0), as an exact decimal."""
    scale = 10 ** digits
    q = x * scale
    n = -((-q.numerator) // q.denominator)        # ceil
    return n, scale


def main():
    _, g = search_best(F(1, 10 ** 15))          # cheap pass to locate g
    lo, hi = parisi_rs_bounds(g, PREC)          # then a tight enclosure there
    assert 0 < lo <= hi < F(769, 1000)
    n, scale = round_up(hi)                     # still a rigorous upper bound
    assert F(n, scale) >= hi
    lo_s = "0.0"
    hi_s = "%d.%0*d" % (n // scale, len(str(scale)) - 1, n % scale)
    print("constant gamma g = %s  (~%.10f)" % (g, float(g)))
    print("P(g) enclosed in [%.18f, %.18f]" % (float(lo), float(hi)))
    print("P_* <= P(g);  lower end 0 since max_sigma H_N >= cube average = 0")
    print("certified enclosure of P_*: [%s, %s]" % (lo_s, hi_s))
    print('{"interval": ["%s", "%s"]}' % (lo_s, hi_s))


if __name__ == "__main__":
    main()

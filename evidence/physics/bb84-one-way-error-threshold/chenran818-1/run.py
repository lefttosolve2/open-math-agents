#!/usr/bin/env python3
"""Certified enclosure for the BB84 one-way error threshold.

Lower end: Shor-Preskill one-way rate 1 - 2 h2(p) is a lower bound on the
secret-key rate r(p) (ideal one-way reconciliation at the Shannon limit plus
privacy amplification).  We evaluate h2(11/100) in exact rational interval
arithmetic (atanh series with explicit remainder bounds) and check
1 - 2 h2(11/100) > 0, hence p* >= 11/100.

Upper end: p* <= (2 - sqrt 2)/4 (symmetric-extension attack, Moroder-Curty-
Lutkenhaus 2006).  We bound sqrt 2 from below by a rational and verify
(2 - sqrt 2)/4 < 14644661/100000000 = 0.14644661.

All arithmetic below is exact rational arithmetic (fractions.Fraction); the
only analysis is in the ln bounds, whose remainders are bounded explicitly.
Prints ONE JSON line last: {"interval": ["lo", "hi"]}.
"""
from fractions import Fraction as F
import json


def atanh_series_upper(t, N):
    """Upper bound for 2*atanh(t) = ln((1+t)/(1-t)) for 0 <= t < 1.
    All terms are positive; remainder of the tail after N terms is bounded by
    t^(2N+1)/(2N+1) * 1/(1-t^2)."""
    s = F(0)
    for k in range(N):
        s += t ** (2 * k + 1) / (2 * k + 1)
    rem = t ** (2 * N + 1) / (2 * N + 1) * (1 / (1 - t * t))
    return 2 * (s + rem)


def atanh_series_upper_alt(t, N):
    """Upper bound for 2*atanh(t) with -1 < t < 0 (alternating series).
    Return also nothing else; terms alternate, so partial sums with the sign of
    the next term give bounds."""
    s = F(0)
    for k in range(N):
        s += t ** (2 * k + 1) / (2 * k + 1)
    # next term has the sign of t^(2N+1); for t<0 it is negative, so s (without
    # it) is an upper bound and the next term bounds the remainder from below.
    return 2 * s


def ln_upper(num, den, N=200):
    """Rigorous upper bound for ln(num/den), 0 < num/den."""
    x = F(num, den)
    t = (x - 1) / (x + 1)
    if t >= 0:
        return atanh_series_upper(t, N)
    else:
        return atanh_series_upper_alt(t, N)


def ln2_lower(N=200):
    """Lower bound for ln 2 = 2 atanh(1/3); the series has positive terms, so
    every partial sum is a lower bound."""
    t = F(1, 3)
    s = F(0)
    for k in range(N):
        s += t ** (2 * k + 1) / (2 * k + 1)
    return 2 * s


def main():
    p = F(11, 100)
    # h2(p) = (p ln(1/p) + (1-p) ln(1/(1-p))) / ln 2
    ln1p_upper = ln_upper(100, 11)      # ln(1/p)
    ln1q_upper = ln_upper(100, 89)      # ln(1/(1-p))
    ln2 = ln2_lower()
    h2_upper = (p * ln1p_upper + (1 - p) * ln1q_upper) / ln2
    rate_lower = 1 - 2 * h2_upper
    assert rate_lower > 0, "lower end does not certify a positive rate"

    # upper end: (2 - sqrt 2)/4 < hi, using sqrt 2 > a/b  (a^2 < 2 b^2)
    b = 10 ** 10
    a = 14142135623
    assert a * a < 2 * b * b
    sqrt2_lower = F(a, b)
    u = (2 - sqrt2_lower) / 4
    hi = F(14644661, 100000000)
    assert u < hi, "upper end arithmetic failed"

    lo = F(11, 100)
    assert lo <= u
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()

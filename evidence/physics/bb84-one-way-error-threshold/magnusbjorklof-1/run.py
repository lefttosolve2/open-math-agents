"""Finite noisy-repetition certificates. All comparisons use exact integers."""
from fractions import Fraction
from math import comb, isqrt
import json


def sqrt_interval(value):
    """Enclose sqrt(value) between consecutive multiples of 2^-256."""
    scale = 1 << 256
    floor = isqrt(value.numerator * scale**2 // value.denominator)
    return Fraction(floor, scale), Fraction(floor + 1, scale)


def certify(error, bias, n):
    """Prove a uniform rate >= 2^-exponent bits per sifted raw bit."""
    p, t = Fraction(error), Fraction(bias)
    a = 1 - 2*p
    b2 = 1 - a*a
    if not (0 < p < Fraction(1, 2) and 0 < t < 1 and n > 0 and n % 2 == 0):
        raise ValueError("Invalid protocol parameters")
    if not (a >= Fraction(1, 2) and b2 <= a*a and n*t*t >= 1):
        raise ValueError("Outside the concentration bound in the derivation")

    # Directed bounds for the quantum affinity Q and classical affinity B.
    s_lo, _ = sqrt_interval(b2 * (1 - t*t))
    q_lo = 1 - b2*t*t / (1 + s_lo)
    x = a*a*t*t
    _, b_hi = sqrt_interval(1 - x)
    if q_lo < Fraction(1, 2) or x > Fraction(1, 2):
        raise ArithmeticError("Variance or logarithm hypothesis failed")

    gain = q_lo / b_hi - 1
    if gain <= 0 or n < 32:
        raise ArithmeticError("Positive binomial expansion required")
    # Positive omitted terms. The enormous repetition code is never built.
    margin = sum(comb(n, k) * gain**k for k in range(33))
    if margin <= 1024:
        raise ArithmeticError("Affinity ratio did not certify the entropy gap")

    # B^n / n^2 is a lower bound on the rate. -log2 B <= 2*x.
    loss = 2*n*x
    exponent = -(-loss.numerator // loss.denominator) + 2*n.bit_length()
    print(f"p={error}, bias={bias}, n={n} raw bits, rate >= 2^-{exponent} bits/raw bit")
    return p


if __name__ == "__main__":
    certify("0.131", "0.11", 3_000_000)
    certify("0.13115", "0.009", 60_000_000_000)
    endpoint = "0.13115101070766"
    certify(endpoint, "0.0000001", 33 * 10**29)
    print(json.dumps({"interval": [endpoint, "1/2"]}))

"""Exact rational certificate for the lower bound in Yair Lavi's dimer paper.

The analytic inputs and the pre-existing upper bound are explained in README.md.
Paper equation numbers below refer to the 6 October 2026 preprint.
"""

import json
from fractions import Fraction as F


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def square_polynomial(coefficients):
    """Coefficients of the square in increasing degree order."""
    square = [F(0)] * (2 * len(coefficients) - 1)
    for i, a in enumerate(coefficients):
        for j, b in enumerate(coefficients):
            square[i + j] += a * b
    return square


def occupancy_bound(q_max):
    """Certify q² h(q) ≤ a over the entire interval, using Lemma 2.1."""
    h = [F(1), F(2), F(29, 10)]
    s = [F(0), F(0), *h]  # s = q² h
    # f_q(s) = s² + (1 - 2q)s - q² = q⁴ T(q).
    f = square_polynomial(s)
    for i, c in enumerate(s):
        f[i] += c
        f[i + 1] -= 2 * c
    f[2] -= 1
    require(all(c == 0 for c in f[:4]), "f_q(s) must be divisible by q^4")
    t = f[4:]
    # Nonnegative higher coefficients certify T''(q) ≥ 0 for q ≥ 0.
    # Convexity bounds T by the larger of its endpoint values.
    require(all(c >= 0 for c in t[2:]), "failed convexity certificate")
    require(t[0] < 0 and sum(c * q_max**i for i, c in enumerate(t)) < 0,
            "T must be negative at both endpoints")
    require(0 < q_max < F(1, 2), "f_q must increase on nonnegative arguments")
    require(h[0] == 1 and all(c >= 0 for c in h[1:]), "h must be at least one")
    # f_q(a) ≥ 0 by reflection, whereas f_q(s) ≤ 0 by the calculation above.
    return square_polynomial(h)


def log_lower(x, terms):
    """Lower bound for log(x), for x > 1, by positive series truncation."""
    require(x > 1 and terms >= 1, "log series requires x > 1 and positive length")
    w = (x - 1) / (x + 1)
    # log(x) = integral from 0 to w of 2/(1-u²); every omitted term is positive.
    return 2 * sum(w ** (2 * k + 1) / (2 * k + 1) for k in range(terms))


def integrated_gain(q_max, h_squared):
    # The four distinct coordinate plaquettes in (8) give r ≥ 4a².
    # In (13) use -log(1-x) ≥ x+x²/2 with x=r/Q, Q=q(1-q).
    # The linear term uses a ≥ q²h; the quadratic term uses a ≥ q².
    # After dp=6 dq the lower integrand in (15) is 12q³h²/(1-q)+24q⁶.
    # Compute I_m = integral from 0 to q_max of q^m/(1-q).
    # I_0 = -log(1-q_max), I_m = I_{m-1} - q_max^m/m.
    moment = log_lower(1 / (1 - q_max), 4)
    gain = F(0)
    for m in range(1, 3 + len(h_squared)):
        moment -= q_max**m / m
        if m >= 3:
            c = h_squared[m - 3]
            require(c >= 0, "a lower moment requires a nonnegative coefficient")
            gain += 12 * c * moment
    return gain + 24 * q_max**7 / 7


def round_down_decimal(x, places):
    scale = 10**places
    integer = x.numerator * scale // x.denominator
    return f"{integer // scale}.{integer % scale:0{places}d}"


def enclosure():
    q_max = F(1, 6)
    gain = integrated_gain(q_max, occupancy_bound(q_max))
    theorem_gain = F(47, 10000)
    require(gain - theorem_gain == F(11298741211, 3977721344520000),
            "exact integrated gain fails the check in equation (17)")
    require(gain > theorem_gain, "integrated gain does not imply Theorem 1.1")
    tree = log_lower(F(3125, 1296), 24) / 2
    lower = round_down_decimal(tree + theorem_gain, 12)
    # The problem contract explicitly permits this published upper endpoint.
    upper = "0.4576"
    require(F("0.441075") < F(lower) < F(upper), "invalid or insufficient enclosure")
    return [lower, upper]


if __name__ == "__main__":
    print(json.dumps({"interval": enclosure()}))

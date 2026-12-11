"""Finite correlated BB84 protocol certified by interval arithmetic."""
from math import factorial
from fractions import Fraction
import json
from mpmath import iv


def estimates(ctx, q_text, v_power, cutoff_multiplier, m_power):
    x = ctx.mpf
    q = x(q_text)
    one = x(1)
    a = 1 - 2 * q
    b = 2 * ctx.sqrt(q * (1 - q))
    v = x(2) ** v_power
    mu = ctx.sqrt(v)
    # T is integral. The displacement priors are conditioned and snapped to a 1/m grid.
    T = cutoff_multiplier * 2 ** ((v_power + 1) // 2)
    m_integer = 1 << m_power
    m = x(m_integer)
    tau = 2 * ctx.exp(-((T - mu) ** 2) / (2 * v))
    u = a * mu / (1 + a * a * v)
    classical_ideal = ctx.exp(-v / (2 * (v + 1 / a**2)))
    offset = (one - a * a / (2 * (1 + ctx.sqrt(1 - a * a / (1 + b * b * v))))) / b**2
    quantum_ideal = ctx.exp(-v / (2 * (v + offset)))

    # Rounded truncated Normal(mu,v) moments. Its even full moments are
    # v^(j/2) times the corresponding moments of Normal(1,1).
    moments = {
        k: coef * v ** (k // 2) * (1 + 1 / m) ** k / (1 - tau)
        for k, coef in [(2, 2), (4, 10), (6, 76), (8, 764)]
    }
    r = q / (1 - q)
    thermal = q / a
    displacement = b / (2 * ctx.sqrt(a))
    H = {
        j: 2 ** (2 * j - 1)
        * (
            factorial(j) * thermal**j * moments[2]
            + displacement ** (2 * j) * moments[2 + 2 * j]
        )
        for j in (1, 2, 3)
    }
    weighted_first = moments[2] + H[1]
    weighted_third = moments[2] + 7 * H[1] + 6 * H[2] + H[3]
    spectrum = b * b * ctx.sqrt(moments[4]) / (4 * a * ctx.sqrt(m * q * (1 - q)))
    angle = b**3 * ctx.sqrt(moments[6]) / (6 * a**3 * m)
    # b^m <= 1/(m(1-b)) suffices for the central-spin population tail.
    cutoff = ctx.sqrt(2 * r / ((1 - r) * m * (1 - b)))
    rotation = (
        b
        / (a * ctx.sqrt(a))
        * (
            2 * ctx.sqrt(q * (1 - q) * weighted_first / (m * (1 - r)))
            + ctx.sqrt(weighted_third) / m
        )
    )
    preparation = ctx.sqrt(2 * tau) + displacement / m + ctx.sqrt(2) / m
    e_lower = quantum_ideal - 2 * ctx.sqrt(2) * (
        spectrum + angle + cutoff + rotation + preparation
    )
    b_upper = (
        ctx.exp(u * a / m) * classical_ideal / (1 - tau) + ctx.exp(u * u / 2) / m**2
    )
    return e_lower, b_upper, mu, v, T, m, u, tau


def verify(ctx, q_text, v_power, cutoff_multiplier, m_power, n_power):
    # The certificate uses even square powers of two for m and even n.
    if m_power % 2 or min(v_power, m_power, n_power) < 1:
        raise ArithmeticError("invalid finite block sizes")
    e, b, mu, v, T, m, u, tau = estimates(
        ctx, q_text, v_power, cutoff_multiplier, m_power
    )
    q = ctx.mpf(q_text)
    a = 1 - 2 * q
    n = ctx.mpf(1 << n_power)
    # Conditions in the tilted-law anti-concentration and transfer arguments.
    checks = (
        q > 0,
        q < ctx.mpf("0.5"),
        v >= 1,
        m >= 16,
        T >= 3 * mu,
        T < ctx.sqrt(m) / 2,
        tau < ctx.mpf("0.5"),
        u <= ctx.mpf(1) / 16,
        u * a / m <= ctx.mpf(1) / 32,
        a * mu * u >= ctx.mpf(15) / 16,
        1 / m**2 < ctx.mpf(1) / 128,
        e > ctx.mpf("0.5"),
        b < 1,
        e > b,
        n * (e - b) > 16,
    )
    if not all(checks):
        raise ArithmeticError("the block does not certify a positive rate")
    grid_size = 2 * T * (1 << m_power) + 1
    random_bits = (grid_size * (1 << (2 * m_power))).bit_length()
    if grid_size * (1 << (2 * m_power)) > (1 << random_bits):
        raise ArithmeticError("insufficient dyadic precision")
    return e, b


def main():
    iv.dps = 180
    lo = "0.13397459621556135323627682924706381652"
    hi = "0.14644660940672623779957781894757548036"
    # The analytic upper threshold is the smaller root of 2(1-2p)^2=1.
    h = Fraction(hi)
    if not (0 < h < Fraction(1, 2) and 2 * (1 - 2 * h) ** 2 < 1):
        raise ArithmeticError("invalid rational upper bound")
    mass = iv.exp(-2) / (2 * iv.sqrt(2 * iv.pi))
    concentration = iv.mpf(1) / 8192
    if not (
        mass > iv.mpf(1) / 64
        and iv.exp(3) < 32
        and iv.exp(16) > 2 * 12 * 320 * iv.exp(1) / (9 * iv.sqrt(concentration))
        and 9 / (640 * iv.exp(1) * iv.log(2)) > iv.mpf(1) / 256
    ):
        raise ArithmeticError("outer entropy constants failed")
    for q, variance, inner, outer in [("0.13397459", 20, 140, 52), (lo, 119, 734, 251)]:
        eve, bob = verify(iv, q, variance, 48, inner, outer)
        print(
            "q =",
            q,
            "raw bits = 2^" + str(inner + outer),
            "n times affinity margin =",
            iv.nstr((1 << outer) * (eve - bob), 12),
        )
    print(json.dumps({"interval": [lo, hi]}))


if __name__ == "__main__":
    main()

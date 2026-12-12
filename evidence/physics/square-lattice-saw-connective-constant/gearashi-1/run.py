"""Refine the integer-weight ratio in Tomar (2026), section 7."""
import json
from fractions import Fraction


def improved_upper():
    """Improve the certified ratio of Tomar's order-30 bridge automaton.

    Section 7 of https://hexagonmath.org/pdf/2611.00474v2 supplies
    A V <= lam V, for nonnegative integral A and integral 1 <= V <= M.
    The calculation applies uniformly to every such matrix and vector.
    """
    lam = Fraction(105432502045487, 39656386815908)
    M = 1 << 60

    # Descending powers of t. The intermediate Horner values, excluding
    # the last one, are the coefficients of D(t) in descending order,
    # where C(lam) - C(t) = (lam - t) D(t).
    C = (4, -4, -13, 119, -336, 963, -2117, -415, -2688)
    value = Fraction(C[0])
    derivative = Fraction(0)
    for c in C[1:]:
        if value <= 0:
            raise ArithmeticError("nonpositive divided-difference coefficient")
        derivative = lam * derivative + value
        value = lam * value + c
    if not (0 < M * value < 1):
        raise ArithmeticError("integer rounding argument failed")

    # C(A)V <= C(lam)V < 1 entrywise, hence C(A)V <= 0.
    # W = D(A)V is positive and W <= derivative * V.
    # (lam I - A)W >= C(lam) V >= (value / derivative) W.
    bound = lam - value / derivative
    if not (0 < bound < lam):
        raise ArithmeticError("no strict improvement")
    return bound


if __name__ == "__main__":
    print(json.dumps({"interval": ["2.6273856", str(improved_upper())]}))

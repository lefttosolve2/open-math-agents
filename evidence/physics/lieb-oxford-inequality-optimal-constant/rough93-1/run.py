"""Rational certificate for the fixed-charge and lens bound in README.md."""

import json
from fractions import Fraction as Q


def arctan_bounds(inverse):
    """Alternating bounds on atan(1/inverse)."""
    terms = 40
    lower = sum(
        Q((-1) ** k, (2 * k + 1) * inverse ** (2 * k + 1))
        for k in range(terms)
    )
    return lower, lower + Q(1, (2 * terms + 1) * inverse ** (2 * terms + 1))


def normalized_decrement():
    epsilon = Q(1, 500)
    beta = 2 * epsilon / (1 - epsilon)
    a = Q(199, 200)
    b = 1 - beta
    assert b > a > 0
    assert Q(71, 50) ** 2 > 2
    assert b**2 - a**2 < Q(1, 20) ** 2
    assert Q(71, 50) * a + Q(1, 20) < Q(3, 2)
    lens_volume = (2 * b + a) * (b - a) ** 2 / 2

    z = Q(993, 1000)
    charge = z**3
    assert Q(39, 40) ** 3 <= charge <= Q(993, 1000) ** 3
    packing = 1 - Q(25, 27) / charge
    assert packing > 0
    g = (1 - z) ** 2 * (2 + z) / 2
    overlap_coefficient = (
        6 * Q(3, 2) ** 3 * (1 + beta) ** 7
        / (lens_volume * (1 - beta) ** 3 * g**2)
    )

    # Integral of W(t) t^(2/3), substituting t = x^3 from 0 to z.
    prefix_weight = Q(9, 20) * (
        Q(8, 6) * z**6 - Q(15, 7) * z**7 + Q(10, 9) * z**9 - Q(3, 11) * z**11
    )
    assert prefix_weight > 0
    variation_coefficient = 312500000000  # Pálsson's Lemma S13
    gradient_per_averaging = 6 * z**2 / prefix_weight

    h = Q(35953, 100000000)
    s = charge + h
    assert 0 < charge == s - h < s < s + h < 1
    gap = 1 - s
    curvature = (1 + Q(4, 3) * gap + Q(14, 9) * gap**2
                 + Q(140, 81) * gap**3 + Q(455, 243) * gap**4
                 + Q(7, 27) * h**2)
    integrated_weight = (gap**2 / 4 + Q(7, 36) * gap**3
                         + Q(35, 216) * gap**4 + Q(91, 648) * gap**5)
    averaging_penalty = 9 / (h**2 * integrated_weight)
    averaging_coefficient = 200 * (
        variation_coefficient * gradient_per_averaging + packing * averaging_penalty
    )
    return packing * curvature / max(averaging_coefficient, overlap_coefficient)


def upper_cube_root_decimal(value, digits):
    """Least nonnegative multiple of 10^-digits whose cube is >= value."""
    scale = 10**digits
    lower, upper = 0, 2 * scale
    assert 0 < value <= Q(upper, scale) ** 3
    while upper - lower > 1:
        midpoint = (lower + upper) // 2
        if Q(midpoint, scale) ** 3 >= value:
            upper = midpoint
        else:
            lower = midpoint
    return f"{upper // scale}.{upper % scale:0{digits}d}"


def main():
    delta = normalized_decrement()
    previous_delta = Q(3, 10**23)
    assert delta > Q(19619, 10**22)
    atan5_lo, atan5_hi = arctan_bounds(5)
    atan239_lo, atan239_hi = arctan_bounds(239)
    pi_lo = 16 * atan5_lo - 4 * atan239_hi
    pi_hi = 16 * atan5_hi - 4 * atan239_lo
    coefficient = Q(9, 10) - delta
    assert 0 < coefficient and 0 < pi_lo < pi_hi
    upper = upper_cube_root_decimal(coefficient**3 * 4 * pi_hi / 3, 40)
    assert Q(upper) ** 3 < (Q(9, 10) - previous_delta) ** 3 * 4 * pi_lo / 3
    previous_upper = Q("1.4507927586148226734839827109241405306946")
    assert Q(upper) < previous_upper
    print(json.dumps({"interval": ["1.4442", upper]}))


if __name__ == "__main__":
    main()

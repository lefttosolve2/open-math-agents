"""Exact modular symbols and the supersingular cyclotomic calculation at 3.

Input is the JSON vector from PARI/GP: print(ellan(ellinit([1,-1,0,-79,289]),10497600)).
The companion Lean file explains why the finite computations certify the limit.
"""

from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys

from modular_symbols_234446 import (CONDUCTOR, SCALE, add, ceiling_div, divide_positive,
    enclose_cos, integer_interval, multiply, pi_interval, real_period, residue_sums,
    short_decimal, square_root, symbol_integers)

MAX_LEVEL = 7
GOAL_MODULUS = 27


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def complex_multiply(left, right):
    a, b = left
    c, d = right
    return subtract(multiply(a, c), multiply(b, d)), add(multiply(a, d), multiply(b, c))


def complex_add(left, right):
    return add(left[0], right[0]), add(left[1], right[1])


def interval_fourier_transform(groups, pi):
    modulus = len(groups)
    roots = [(enclose_cos(k, modulus, pi),
              enclose_cos((modulus - 4*k) % (4*modulus), 4*modulus, pi))
             for k in range(modulus)]

    def transform(values):
        size = len(values)
        if size == 1:
            return [(values[0], (0, 0))]
        assert size % 3 == 0
        third = size//3
        step = modulus//size
        first, second, third_part = (transform(values[j::3]) for j in range(3))
        result = []
        for k in range(size):
            slot = k % third
            u = complex_multiply(roots[step*k], second[slot])
            v = complex_multiply(roots[(2*step*k) % modulus], third_part[slot])
            result.append(complex_add(first[slot], complex_add(u, v)))
        return result

    return [real for real, _ in transform(groups)]


def fast_symbol_integers(modulus, coefficients, alpha, pi, period):
    groups, tail = residue_sums(coefficients, modulus, alpha)
    integrals = interval_fourier_transform(groups, pi)
    numerators = {}
    maximum_width = 0
    for a in range(1, modulus):
        if a % 3 == 0:
            continue
        partner = pow(-a*CONDUCTOR, -1, modulus)
        lower, upper = add(integrals[a], integrals[partner])
        lo, hi = divide_positive((2*(lower-2*tail), 2*(upper+2*tail)), period)
        numerator = ceiling_div(lo, SCALE)
        if numerator != hi//SCALE:
            raise ArithmeticError(f"Integer isolation failed at {a}/{modulus}")
        numerators[a] = numerator
        maximum_width = max(maximum_width, hi-lo)
    return numerators, maximum_width


def shifted_cyclotomic_multiply(coefficients, stride):
    assert len(coefficients) <= stride
    padded = coefficients + [0]*(stride-len(coefficients))
    return padded + padded + padded


def divide_by_cyclotomic(coefficients, stride):
    """Exact division in Y; the divisor is Y^(2*stride) + Y^stride + 1."""
    remainder = coefficients.copy()
    quotient = [0]*max(0, len(coefficients)-2*stride)
    for i in range(len(quotient)-1, -1, -1):
        value = remainder[i+2*stride]
        quotient[i] = value
        remainder[i] -= value
        remainder[i+stride] -= value
    assert remainder[:2*stride] == [0]*min(len(coefficients), 2*stride)
    return quotient


def reduced_pair(theta, level):
    x = theta[level].copy()
    y = shifted_cyclotomic_multiply(theta[level-1], 3**(level-1))
    for i in range(level, 0, -1):
        q = divide_by_cyclotomic(y, 3**(i-1))
        size = max(len(x), len(q))
        x += [0]*(size-len(x))
        y = [-t for t in x]
        for j, coefficient in enumerate(q):
            y[j] -= 3*coefficient
        x = q
    return x, y


def jet(coefficients, order=4, modulus=None):
    values = [sum(a*comb(j, k) for j, a in enumerate(coefficients) if j >= k)
              for k in range(order+1)]
    return values if modulus is None else [a % modulus for a in values]


def cyclotomic_projection(coefficients, size):
    return [sum(coefficients[j::size]) for j in range(size)]


def check_queue(theta):
    for level in range(2, len(theta)):
        current = theta[level]
        previous = theta[level-1]
        lower_transfer = shifted_cyclotomic_multiply(theta[level-2], len(previous)//3)
        projected = cyclotomic_projection(current, len(previous))
        assert projected == [-3*a-b for a, b in zip(previous, lower_transfer)]


def lambda_invariant(coefficients, through):
    return next(i for i,a in enumerate(jet(coefficients, through, 3)) if a)


def derivative_remainder(coefficients, layer, order):
    """Taylor coefficient after translation, reduced in Z[Y]/Phi_(3^layer)(Y)."""
    d = 3**(layer-1)
    folded = [0]*(3*d)
    for j, coefficient in enumerate(coefficients):
        if j >= order:
            folded[(j-order) % (3*d)] += comb(j,order)*coefficient
    return [folded[j+group*d]-folded[j+2*d] for group in range(2) for j in range(d)]


def derivative_certificate(theta, layer, order):
    n = MAX_LEVEL
    a = derivative_remainder(theta[n], layer, order)
    b = derivative_remainder(theta[n-1], layer, order)
    modulus = 3**(n-(n-layer+2)//2)
    components = [[], []]
    for a_coefficient, b_coefficient in zip(a,b):
        # Basis (omega, F omega), F=3*phi. Apply phi^(n-layer).
        x, y = Fraction(a_coefficient), Fraction(-b_coefficient)
        for _ in range(n-layer):
            x, y = -y, x/3-y
        for component, coordinate in zip(components,(x,y)):
            assert coordinate.denominator % 3
            component.append(coordinate.numerator*pow(coordinate.denominator,-1,modulus)%modulus)
    if not any(components[1]):
        raise ArithmeticError(f"Derivative projection not detected at layer {layer}")
    return {'modulus': modulus, 'order': order, 'components': components}


def main():
    coefficients = json.loads(Path(sys.argv[1]).read_text())
    assert len(coefficients) >= 1600*3**(MAX_LEVEL+1)
    assert coefficients[0] == 1 and coefficients[2] == -3
    pi = pi_interval()
    alpha = divide_positive(add(pi,pi), square_root(integer_interval(CONDUCTOR)))
    period = real_period(pi)
    winding, _ = symbol_integers(1, coefficients, alpha, pi, period)
    assert winding == {0:0}

    theta = []
    for level in range(MAX_LEVEL+1):
        denominator = 3**(level+1)
        numbers, width = fast_symbol_integers(denominator, coefficients, alpha, pi, period)
        if level <= 4:
            direct, _ = symbol_integers(denominator, coefficients, alpha, pi, period)
            assert direct == numbers
        coordinates = [pow(4,j,denominator) for j in range(3**level)]
        assert set(coordinates) | {(-a)%denominator for a in coordinates} == set(numbers)
        assert all(numbers[a] == numbers[-a%denominator] for a in coordinates)
        theta.append([numbers[a] for a in coordinates])
        print(f"Symbol denominator {denominator}, maximum enclosure width {short_decimal(width)}", flush=True)

    check_queue(theta)
    assert theta[:3] == [[0], [0]*3, [0]*9]
    lambdas = [lambda_invariant(theta[3], 18), lambda_invariant(theta[4], 54)]
    assert lambdas == [14,32]
    print(f"Exact zero group-ring elements in layers 0, 1, 2; lambda invariants in layers 3, 4: {lambdas}")
    jets = {}
    for level in (MAX_LEVEL-1, MAX_LEVEL):
        z = reduced_pair(theta, level)
        jets[level] = [jet(entry, 4, GOAL_MODULUS) for entry in z]
        print(f"Normalized integral pair, layer {level}, modulo (27,T^5): {jets[level]}")
    assert jets[MAX_LEVEL] == [[0,0,0,0,0],[0,0,0,0,18]]
    assert jets[MAX_LEVEL-1] == jets[MAX_LEVEL]
    derivatives = {2:derivative_certificate(theta,2,1)}
    print(f"Transverse derivative for characters of conductor 27: {derivatives[2]}")
    Path(sys.argv[2]).write_text(json.dumps({
        'theta': theta, 'lambdas': lambdas, 'integer_pairs_mod27': jets,
        'derivatives': derivatives
    }, indent=2)+'\n')


if __name__ == '__main__':
    main()

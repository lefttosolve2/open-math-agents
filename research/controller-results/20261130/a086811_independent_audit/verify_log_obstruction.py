#!/usr/bin/env python3
"""Exact degree-seven route obstruction; not a scan or a proof of A086811.

Uses the original divisor formula and a separate squarefree/cosh expansion.
The constant e_0=1 below is an explicit generating-series normalization, not
the degree-zero application of the n-dependent divisor formula.
"""
from fractions import Fraction as Q
from math import prod
import json

N = 7


def primes_upto(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, int(p**0.5) + 1))]


def factor(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


def divisors(n):
    ds = [1]
    for p, e in factor(n):
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return sorted(ds)


def mobius(n):
    fs = factor(n)
    return 0 if any(e > 1 for _, e in fs) else (-1)**len(fs)


def radical(n):
    return prod(p for p, _ in factor(n))


def multiply(a, b, cap=N):
    out = [Q(0)] * (cap + 1)
    for i in range(min(len(a), cap + 1)):
        for j in range(min(len(b), cap + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out


def euler_series(d, sign, cap):
    """C_d**sign from product (1-X**j)**(sign*mu(d/j))."""
    c = [1] + [0] * cap
    for j in divisors(d):
        if j > cap:
            continue
        exponent = sign * mobius(d // j)
        if exponent == 1:
            for k in range(cap, j - 1, -1):
                c[k] -= c[k - j]
        elif exponent == -1:
            for k in range(j, cap + 1):
                c[k] += c[k - j]
    return c


def original_divisor_value(n):
    ps = primes_upto(n)
    modulus = n * prod(ps)
    normalization = prod((Q(p + 1, p) for p in ps), start=Q(1))
    numerator = sum((Q(euler_series(d, 1, n)[n]
                       + euler_series(d, -1, n)[n], d)
                     for d in divisors(modulus)), Q(0))
    return numerator / (2 * normalization)


def squarefree_cosh_values():
    """Independent radical decomposition and even-logarithmic expansion."""
    ps = primes_upto(N)
    normalization = prod((Q(p + 1, p) for p in ps), start=Q(1))
    total = [Q(0)] * (N + 1)
    squarefree = [Q(0)] * (N + 1)
    corrections = {}
    for s in divisors(prod(ps)):
        selected = [p for p in ps if s % p == 0]
        # For squarefree s, r_s(k)=mu(s)*f_k(s). cosh removes mu(s).
        log_unsigned = [Q(0)] + [
            Q(prod(1 - p for p in selected if k % p == 0), k)
            for k in range(1, N + 1)
        ]
        power = [Q(1)] + [Q(0)] * N
        b = power.copy()
        factorial = 1
        for order in range(1, N + 1):
            power = multiply(power, log_unsigned)
            factorial *= order
            if order % 2 == 0:
                b = [old + new / factorial for old, new in zip(b, power)]
        weight = 1 / (s * normalization)
        for n in range(1, N + 1):
            squarefree[n] += weight * b[n]
            for a in divisors(n):
                if s % radical(a) == 0:
                    value = weight * b[n // a] / a
                    total[n] += value
                    if a > 1 and value:
                        key = (a, n // a)
                        corrections[key] = corrections.get(key, Q(0)) + value
    return total, squarefree, corrections


def main():
    direct = [Q(1)] + [original_divisor_value(n) for n in range(1, N + 1)]
    independent, squarefree, corrections = squarefree_cosh_values()
    assert direct[1:] == independent[1:]
    hand_values = [Q(1), Q(0), Q(1, 2), Q(1, 6), Q(1, 3),
                   Q(1, 8), Q(7, 24), Q(1, 18)]
    assert direct == hand_values
    u = direct.copy()
    u[0] = Q(0)
    square = multiply(u, u)
    cube = multiply(square, u)
    log7 = u[7] - square[7] / 2 + cube[7] / 3
    assert log7 == Q(-1, 48)
    h = [Q(0)] * (N + 1)
    for n in range(1, N + 1):
        h[n] = n * direct[n] - sum((h[j] * direct[n-j]
                                   for j in range(1, n)), Q(0))
    assert h[7] == 7 * log7 == Q(-7, 48)
    assert corrections[(2, 3)] == Q(-1, 12)
    # Convex quadratic numerator is negative throughout [3/2,5/3].
    numerator = lambda c: 8*c*c - 17*c + 6
    endpoints = [Q(3, 2), Q(5, 3)]
    assert all(numerator(c) < 0 for c in endpoints)
    zeta_lower = sum((Q(1, k*k) for k in range(1, 8)), Q(0))
    zeta_upper = sum((Q(1, k*k) for k in range(1, 6)), Q(0)) + Q(1, 5)
    assert Q(3, 2) < zeta_lower < zeta_upper < Q(5, 3)
    result = {
        'scope': 'degree-seven logarithmic-positivity obstruction only',
        'range': {'required_positive_degrees': [1, 2, 3, 4, 5, 6, 7],
                  'expanded_scan': False},
        'e0_is_explicit_series_normalization': '1',
        'original_divisor_values_e0_to_e7': [str(v) for v in direct],
        'independent_radical_cosh_values_agree_for_degrees_1_to_7': True,
        'squarefree_average_coefficients_degrees_2_to_7':
            [str(v) for v in squarefree[2:]],
        'squareful_corrections': [
            {'radical_lift_a': a, 'coefficient_degree_m': m,
             'full_degree': a*m, 'value_including_1_over_a': str(v)}
            for (a, m), v in sorted(corrections.items())
        ],
        'coefficient_x7_log_G': str(log7),
        'coefficient_x7_x_Gprime_over_G': str(h[7]),
        'general_constant_formula': '(8*c^2-17*c+6)/(144*c^3)',
        'zeta2_rational_lower_bound': str(zeta_lower),
        'zeta2_rational_upper_bound': str(zeta_upper),
        'full_mean_at_degree_7': str(direct[7]),
        'full_nonnegativity_proved': False,
        'full_nonnegativity_refuted': False,
        'lean_checked': False,
        'novelty_claimed': False
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()

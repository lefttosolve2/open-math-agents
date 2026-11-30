"""Exact finite-divisor computation for total-series sign mechanisms.

No floating point arithmetic, external package, or unproved positivity assumption.
The finite cutoff supports obstructions, not a new range of the conjecture.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt
from pathlib import Path
import json


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % j for j in range(2, isqrt(p) + 1))]


def vp(k, p):
    a = 0
    while k % p == 0:
        k //= p
        a += 1
    return a


def ramanujan_local(p, a, k):
    if a == 0:
        return 1
    v = vp(k, p)
    if a <= v:
        return p ** (a - 1) * (p - 1)
    if a == v + 1:
        return -(p ** (a - 1))
    return 0


def coefficient_pair_newton(primes, exponents, n):
    c = [0] + [prod(ramanujan_local(p, a, k) for p, a in zip(primes, exponents))
               for k in range(1, n + 1)]
    a, b = [1], [1]
    for k in range(1, n + 1):
        aa = -sum(c[j] * a[k - j] for j in range(1, k + 1))
        bb = sum(c[j] * b[k - j] for j in range(1, k + 1))
        assert aa % k == bb % k == 0
        a.append(aa // k)
        b.append(bb // k)
    return a[n], b[n]


def mobius_from_primes(k, primes):
    out = 1
    for p in primes:
        a = 0
        while k % p == 0:
            k //= p
            a += 1
        if a > 1:
            return 0
        if a:
            out = -out
    assert k == 1
    return out


def coefficient_pair_product(primes, d, n):
    arrays = [[1] + [0] * n, [1] + [0] * n]
    for j in range(1, n + 1):
        if d % j:
            continue
        mu = mobius_from_primes(d // j, primes)
        if not mu:
            continue
        for sign, arr in zip([mu, -mu], arrays):
            if sign == 1:
                for k in range(n, j - 1, -1):
                    arr[k] -= arr[k - j]
            else:
                for k in range(j, n + 1):
                    arr[k] += arr[k - j]
    return arrays[0][n], arrays[1][n]


def exact_total(n):
    if n == 0:
        return Q(1), 0
    if n == 1:
        return Q(0), 0
    primes = primes_upto(n)
    bounds = [vp(n, p) + 1 for p in primes]
    numerator = Q(0)
    count = 0
    for aa in product(*(range(a + 1) for a in bounds)):
        d = prod(p ** a for p, a in zip(primes, aa))
        pair = coefficient_pair_newton(primes, aa, n)
        assert pair == coefficient_pair_product(primes, d, n)
        numerator += Q(sum(pair), d)
        count += 1
    normalizer = prod(Q(p + 1, p) for p in primes)
    return numerator / (2 * normalizer), count


def power(g, alpha):
    h = [Q(1)]
    for n in range(1, len(g)):
        h.append(sum(((alpha + 1) * k - n) * g[k] * h[n - k]
                     for k in range(1, n + 1)) / n)
    return h


def logarithm(g):
    h = [Q(0)]
    for n in range(1, len(g)):
        h.append(g[n] - sum((k * h[k] * g[n - k] for k in range(1, n)), Q(0)) / n)
    return h


def multiply(a, b):
    return [sum((a[j] * b[n-j] for j in range(n + 1)), Q(0))
            for n in range(len(a))]


def binomial_power(g, alpha):
    """Independent finite binomial expansion; g-1 starts in degree two."""
    tail = g.copy()
    tail[0] = Q(0)
    monomial = [Q(1)] + [Q(0)] * (len(g) - 1)
    out = monomial.copy()
    choose = Q(1)
    for k in range(1, (len(g)-1) // 2 + 1):
        monomial = multiply(monomial, tail)
        choose *= (alpha - k + 1) / k
        out = [a + choose * b for a, b in zip(out, monomial)]
    return out


def main():
    cutoff = 22
    values = [exact_total(n) for n in range(cutoff + 1)]
    g = [v[0] for v in values]
    published = ['0', '1/2', '1/6', '1/3', '1/8', '7/24', '1/18', '7/24',
                 '19/144', '31/160', '1/16', '55/192', '13/288', '61/288',
                 '2287/20160', '733/4032', '667/8064', '79/336', '55/1344', '221/960']
    assert g[1:21] == list(map(Q, published))
    log = logarithm(g)
    assert log[7] == Q(-1, 48)
    fractional = {}
    for a in map(Q, ['1/2', '1/3', '1/4', '1/5', '1/10', '1']):
        h = power(g, a)
        assert h == binomial_power(g, a)
        assert h[7] == a * (3 * a - 1) * (a + 3) / 144
        fractional[str(a)] = {"coefficient_7": str(h[7]),
                              "negative_indices": [n for n in range(1, len(h)) if h[n] < 0],
                              "coefficients": [str(v) for v in h]}
    square = power(g, Q(1, 2))
    cube = power(g, Q(1, 3))
    assert square[22] == Q(-213925486319, 215258392166400)
    assert all(h >= 0 for h in square[:22])
    assert cube[11] == Q(-181, 104976)
    assert all(h >= 0 for h in cube[:11])
    square_cross = sum((square[i] * square[22-i] for i in range(1,22)), Q(0))
    assert square_cross == g[22] - 2 * square[22]
    total_divisors = sum(v[1] for v in values)
    c_lower, alpha = Q(147, 242), Q(1, 100)
    bracket = 8 + 17*c_lower*(alpha-1) + 3*c_lower*c_lower*(alpha-1)*(alpha-2)
    mean_root_bound = alpha*c_lower*bracket/144
    assert mean_root_bound == Q(-110595107, 61843584000000)
    result = {
        "definition": "G=1+sum_(n>=2)e_n x^n; e_n=(2D_n)^-1 sum_(d|n*primorial(n))(a_d(n)+b_d(n))/d",
        "cutoff": cutoff,
        "method": "exact integer Newton recurrence from prime-power Ramanujan sums",
        "independent_method": "direct finite Euler products checked for every divisor at n=2..22",
        "independently_matched_divisor_coefficients": total_divisors,
        "fractional_power_verification": "differential recurrence agrees with independent finite binomial expansion",
        "published_table_cross_check": "Gallot-Moree-Hommersom arXiv:0803.2483, Table2, e1 through e20",
        "e": [str(v) for v in g],
        "divisor_counts": [v[1] for v in values],
        "logarithm": [str(v) for v in log],
        "fractional_powers": fractional,
        "degree_7_formula": "alpha*(3*alpha-1)*(alpha+3)/144",
        "square_root_degree_22": str(square[22]),
        "square_root_lower_coefficient_cross_sum": str(square_cross),
        "cube_root_degree_11": str(cube[11]),
        "mean_normalization_log_degree_7_formula": "c*(6*c*c-17*c+8)/144",
        "mean_normalization_100th_root_degree_7_strict_upper_bound": str(mean_root_bound),
        "conjecture_solved": False,
        "lean_checked": False
    }
    path = Path(__file__).with_name("EXACT_CERTIFICATE.json")
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({"e_2_to_7": result["e"][2:8], "log_g_7": str(log[7]),
                      "fractional_powers": {a: {k: v for k, v in r.items() if k != 'coefficients'}
                                            for a, r in fractional.items()}}, indent=2))


if __name__ == '__main__':
    main()

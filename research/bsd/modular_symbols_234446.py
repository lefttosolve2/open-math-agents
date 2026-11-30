"""Certified real modular symbols and cyclotomic 7- and 11-adic coefficients for 234446.a1.

Input is a JSON array [a_1, ..., a_548800] from PARI/GP's ellan.
Proof arithmetic uses Python integers and Fraction. Decimal formatting is for display.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, factorial, gcd, isqrt
from pathlib import Path
import json
import sys

CONDUCTOR = 234446
SCALE = 10**32
PADIC_CASES = ((7, -5, 3, 49), (11, -6, 2, 11))
TERMS_PER_DENOMINATOR = 1600


def ceiling_div(numerator, denominator):
    return -((-numerator) // denominator)


def enclosing(lower, upper):
    return (lower.numerator * SCALE // lower.denominator,
            ceiling_div(upper.numerator * SCALE, upper.denominator))


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def divide_positive(interval, divisor):
    assert 0 < divisor[0] <= divisor[1]
    ratios = [Fraction(x, y) for x in interval for y in divisor]
    return enclosing(min(ratios), max(ratios))


def multiply(left, right):
    products = [x*y for x in left for y in right]
    return min(products)//SCALE, ceiling_div(max(products), SCALE)


def square_root(interval):
    assert 0 <= interval[0] <= interval[1]
    low = isqrt(interval[0]*SCALE)
    hi = isqrt(interval[1]*SCALE)
    return low, hi + (hi*hi < interval[1]*SCALE)


def integer_interval(n):
    return n*SCALE, n*SCALE


def pi_interval():
    # These decimal bounds are Real.pi_gt_d20 and Real.pi_lt_d20 in Mathlib.
    return enclosing(Fraction('3.14159265358979323846'), Fraction('3.14159265358979323847'))


def polynomial(x):
    return x**3 - 3*x**2 - 1264*x + 18496


def root_brackets():
    # X = 4*x, Y = 8*y + 4*x gives Y^2 = polynomial(X).
    for a, b in [(-41, -40), (20, 21), (22, 23)]:
        low, high = Fraction(a), Fraction(b)
        assert polynomial(low)*polynomial(high) < 0
        for _ in range(112):
            mid = (low + high)/2
            if polynomial(mid) == 0:
                low = high = mid
                break
            if polynomial(low)*polynomial(mid) > 0:
                low = mid
            else:
                high = mid
        yield low/4, high/4


def real_period(pi):
    e3, e2, e1 = root_brackets()
    a = square_root(enclosing(e1[0]-e3[1], e1[1]-e3[0]))
    b = square_root(enclosing(e1[0]-e2[1], e1[1]-e2[0]))
    for _ in range(8):
        a, b = (add(a,b)[0]//2, ceiling_div(add(a,b)[1], 2)), square_root(multiply(a,b))
    return divide_positive(pi, (b[0], a[1]))


def exp_neg_small(interval):
    # Alternating Taylor series at the two endpoints, with 0 <= u <= 1.
    def partial(u, degree):
        term = total = Fraction(1)
        for j in range(1, degree+1):
            term *= -u/j
            total += term
        return total
    low, high = (Fraction(n, SCALE) for n in interval)
    assert 0 <= low <= high <= 1
    return enclosing(partial(high, 23), partial(low, 24))


def enclose_cos(k, modulus, pi):
    # Reduce to [0, pi], apply Taylor at the midpoint, and use |cos'| <= 1.
    k = min(k, modulus-k)
    low, high = (Fraction(2*k*n, modulus*SCALE) for n in pi)
    x = (low+high)/2
    power = value = Fraction(1)
    for j in range(1,21):
        power *= -x*x/((2*j-1)*(2*j))
        value += power
    error = (high-low)/2 + x**42/factorial(42)
    return enclosing(value-error, value+error)


def residue_sums(coefficients, modulus, alpha):
    u = (alpha[0]//modulus, ceiling_div(alpha[1], modulus))
    qlo, qhi = exp_neg_small(u)
    assert 0 < qlo <= qhi < SCALE
    lower = [0]*modulus
    upper = [0]*modulus
    qnlo = qnhi = SCALE
    cutoff = TERMS_PER_DENOMINATOR*modulus
    assert cutoff <= len(coefficients)
    for j in range(1, cutoff+1):
        qnlo = qnlo*qlo//SCALE
        qnhi = ceiling_div(qnhi*qhi, SCALE)
        a = coefficients[j-1]
        low, high = (qnlo, qnhi) if a >= 0 else (qnhi, qnlo)
        lower[j % modulus] += a*low//j
        upper[j % modulus] += ceiling_div(a*high,j)
    # |a_n| <= 2n bounds the omitted terms, including their phases.
    qnext_hi = ceiling_div(qnhi*qhi,SCALE)
    tail = ceiling_div(2*qnext_hi*SCALE, SCALE-qhi)
    return list(zip(lower,upper)), tail


def symbol_integers(denominator, coefficients, alpha, pi, period):
    # Return 2*[a/denominator]^+; the known period lattice makes it integral.
    grouped, tail = residue_sums(coefficients, denominator, alpha)
    cosines = [enclose_cos(k, denominator, pi) for k in range(denominator)]
    integrals = []
    for a in range(denominator):
        series = [multiply(group,cosines[(k*a) % denominator]) for k,group in enumerate(grouped)]
        integrals.append((sum(v[0] for v in series)-tail, sum(v[1] for v in series)+tail))
    numerators = {}
    max_width = 0
    for a in range(denominator):
        if gcd(a,denominator) != 1:
            continue
        # The weight-two Fricke eigenvalue is -1. The second series is added.
        partner = pow(-a*CONDUCTOR, -1, denominator) if denominator > 1 else 0
        lower, upper = add(integrals[a],integrals[partner])
        lo, hi = divide_positive((2*lower,2*upper),period)
        n = ceiling_div(lo,SCALE)
        if n != hi//SCALE:
            raise ArithmeticError(f'Integer isolation failed at {a}/{denominator}')
        numerators[a] = n
        max_width = max(max_width,hi-lo)
    return numerators, max_width


def finite_measure(symbols, p, a_p, level, residue_modulus):
    m = p**level
    roots = [u for u in range(residue_modulus)
             if u % p and (u*u-a_p*u+p) % residue_modulus == 0]
    (unit_root,) = roots
    unit_inverse = pow(unit_root, -1, residue_modulus)
    inv_two = pow(2,-1,residue_modulus)
    gamma = p+1
    order = p**(level-1)
    exponents = {pow(gamma, (p-1)*j, m): j for j in range(order)}
    assert len(exponents) == order
    values = [0]*order
    for a,n in symbols[m].items():
        j = exponents[pow(a,p-1,m)]
        lower = symbols[m//p][a % (m//p)]
        mass = pow(unit_inverse,level,residue_modulus)*inv_two*(n-unit_inverse*lower)
        values[j] = (values[j]+mass) % residue_modulus
    return unit_root, values


def short_decimal(n):
    with localcontext() as ctx:
        ctx.prec = 9
        return str(Decimal(n)/Decimal(SCALE))


def main():
    a = json.loads(Path(sys.argv[1]).read_text())
    assert a[0] == 1 and all(isinstance(n, int) for n in a)
    pi = pi_interval()
    alpha = divide_positive(add(pi,pi),square_root(integer_interval(CONDUCTOR)))
    period = real_period(pi)
    symbols = {}
    print('Neron real period about', short_decimal(period[0]))
    denominators = {p**k for p,_,level,_ in PADIC_CASES for k in range(level+1)}
    for m in sorted(denominators):
        symbols[m], width = symbol_integers(m,a,alpha,pi,period)
        print('Denominator', m, 'symbols', len(symbols[m]), 'maximum enclosure width', short_decimal(width))
    print('Exact winding symbol =', Fraction(symbols[1][0],2))
    assert symbols[1][0] == 0
    output = {'symbols_twice':symbols, 'padic':{}}
    for p, a_p, level, mod in PADIC_CASES:
        assert a[p-1] == a_p
        unit, lower = finite_measure(symbols, p, a_p, level-1, mod)
        _, values = finite_measure(symbols, p, a_p, level, mod)
        assert lower == [sum(values[j::len(lower)]) % mod for j in range(len(lower))]
        window = 7 if p == 7 else 5
        taylor = [sum(v*comb(j,k) for j,v in enumerate(values)) % mod for k in range(window)]
        assert all(comb(p**(level-1), k) % mod == 0 for k in range(1,window))
        assert taylor == {7: [0, 0, 0, 0, 42, 14, 29], 11: [0, 0, 0, 0, 4]}[p]
        print(f'p={p}: unit root {unit} modulo {mod}, Taylor coefficients {taylor}')
        output['padic'][p] = {'level':level, 'unit_root':unit, 'coefficient_modulus':mod,
                               'cyclotomic_mass':values,'low_degree_taylor':taylor}
    Path(sys.argv[2]).write_text(json.dumps(output,indent=2)+'\n')


if __name__ == '__main__':
    main()

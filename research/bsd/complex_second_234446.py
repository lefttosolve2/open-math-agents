"""Directed rational enclosure of the untwisted complex L''(E,1), E = 234446.a1.

Usage: python3 complex_second_234446.py FOURIER_JSON OUTPUT_JSON
Input: the coefficients a_1 through a_41000 from PARI/GP ellan, or a longer prefix.
The analytic proof of the strip and truncation estimates is in ShaPrimary234446.lean.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial, isqrt
import json
from pathlib import Path
import sys

SCALE = 10**240
STEP_DENOM = 80
LAST_SAMPLE = 11*STEP_DENOM
FOURIER_SIZE = 41000


def ceil_div(a, b):
    return -((-a)//b)


def enclosing(lower, upper):
    return lower.numerator*SCALE//lower.denominator, ceil_div(upper.numerator*SCALE,upper.denominator)


def multiply(left, right):
    products = [u*v for u in left for v in right]
    return min(products)//SCALE, ceil_div(max(products),SCALE)


def divide_positive(left, right):
    assert 0 < right[0] <= right[1]
    ratios = [Fraction(u,v) for u in left for v in right]
    return enclosing(min(ratios),max(ratios))


def exp_bounds(interval):
    # The positive Taylor tail at 0 <= x <= 1 is at most 2/146!.
    lo, hi = interval
    assert 0 <= lo <= hi <= SCALE
    tlo = thi = lower = upper = SCALE
    for j in range(1,146):
        tlo = tlo*lo//(j*SCALE)
        thi = ceil_div(thi*hi,j*SCALE)
        lower += tlo
        upper += thi
    return lower, upper+ceil_div(2*SCALE,factorial(146))


def exp_negative_bounds(interval):
    # Reduce the exponent to [0,1], invert, and square ten times.
    positive = exp_bounds((interval[0]//1024,ceil_div(interval[1],1024)))
    low,high = divide_positive((SCALE,SCALE),positive)
    for _ in range(10):
        low,high = low*low//SCALE,ceil_div(high*high,SCALE)
    return low,high


def pi_bounds():
    def arctan_bounds(n, terms):
        # Even length means the last term is negative, giving a lower sum.
        assert terms % 2 == 0
        x = Fraction(1,n)
        low = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(terms))
        return low,low+x**(2*terms+1)/(2*terms+1)
    a,b = arctan_bounds(5,180)
    c,d = arctan_bounds(239,56)
    return enclosing(16*a-4*d,16*b-4*c)


def power_upper(q, n):
    value = SCALE
    while n:
        if n & 1:
            value = ceil_div(value*q,SCALE)
        q = ceil_div(q*q,SCALE)
        n >>= 1
    return value


def fourier(coefficients, q, terms):
    qlo,qhi = q
    assert 0 <= qlo <= qhi < SCALE and 0 < terms <= len(coefficients)
    lo = hi = 0
    for a in reversed(coefficients[:terms]):
        lo = a*SCALE + min(qlo*lo,qhi*lo)//SCALE
        hi = a*SCALE + ceil_div(max(qlo*hi,qhi*hi),SCALE)
    lo,hi = multiply((lo,hi),q)
    remaining = SCALE-qhi
    # 2 sum_{n>terms} n q^n, using |a_n| <= 2n.
    factor = ceil_div((terms+1)*SCALE,remaining) + ceil_div(qhi*SCALE,remaining**2)
    tail = 2*power_upper(qhi,terms+1)*factor
    return lo-tail,hi+tail


def analytic_errors():
    # All auxiliary exponential comparisons use positive rational Taylor sums.
    def partial(x,n):
        return sum(x**j/factorial(j) for j in range(n+1))
    assert partial(Fraction(2303,1000),22) > 10
    assert 218*Fraction(2303,1000) < 2*Fraction(314,100)*STEP_DENOM
    strip_mass = 16*161**2*160**3
    discretization = Fraction(2*strip_mass,10**218-1)
    assert partial(Fraction(11),24) > 50000
    assert 270*Fraction(2303,1000) < Fraction(50000,78)
    grid_tail = Fraction(4*79**2*(78*50000**2+2*78**2*50000+2*78**3),10**270)
    assert grid_tail < Fraction(1,10**250)
    return discretization, grid_tail


def main():
    coeff = json.loads(Path(sys.argv[1]).read_text())[:FOURIER_SIZE]
    assert len(coeff)==FOURIER_SIZE and coeff[0]==1 and all(isinstance(n,int) for n in coeff)
    pi = pi_bounds()
    assert Fraction(pi[0],SCALE) > Fraction(314,100)
    root = isqrt(234446*SCALE*SCALE)
    alpha = divide_positive((2*pi[0],2*pi[1]),(root,root+1))
    assert Fraction(1,78) < Fraction(alpha[0],SCALE) <= Fraction(alpha[1],SCALE) < Fraction(1,75)
    step_exp = exp_bounds((SCALE//STEP_DENOM,ceil_div(SCALE,STEP_DENOM)))
    t = (SCALE,SCALE)
    grid_lo = grid_hi = 0
    for k in range(1,LAST_SAMPLE+1):
        t = multiply(t,step_exp)
        cutoff = ceil_div(FOURIER_SIZE*SCALE,t[0])
        q = exp_negative_bounds(multiply(alpha,t))
        lo,hi = multiply(t,fourier(coeff,q,cutoff))
        grid_lo += lo*k*k//STEP_DENOM**2
        grid_hi += ceil_div(hi*k*k,STEP_DENOM**2)
    # Even integrand, and its value at zero is zero.
    discretization,grid_tail = analytic_errors()
    lower = Fraction(2*grid_lo,STEP_DENOM*SCALE) - discretization-grid_tail
    upper = Fraction(2*grid_hi,STEP_DENOM*SCALE) + discretization+grid_tail
    enclosure = multiply(enclosing(lower,upper),alpha)
    bound = 5*SCALE//10**208
    assert -bound < enclosure[0] <= enclosure[1] < bound
    radius = Fraction(1,10**103)
    cauchy_bound = 4*79**2*78**2
    assert (Fraction(39*5,10**208) + cauchy_bound*radius**4/(1-radius**2)
            < Fraction(1300,24)*radius**2)
    with localcontext() as ctx:
        ctx.prec=8
        print('Complex L\'\'(1) lies in', *(str(Decimal(v)/Decimal(SCALE)) for v in enclosure))
    print('Exact check: |L\'\'(1)| < 5*10^-208 and the Rouche comparison holds at 10^-103')
    Path(sys.argv[2]).write_text(json.dumps({'decimal_scale':240,'grid_denominator':STEP_DENOM,
        'sites_per_side':LAST_SAMPLE,'enclosure_scaled':list(map(str,enclosure))},indent=2)+'\n')


if __name__ == '__main__':
    main()

"""Interval Mellin integrals for complex twists of 234446.a1 by conductors 9 and 27."""

from decimal import Decimal, localcontext
from fractions import Fraction
import json
from math import factorial, isqrt
from pathlib import Path
import sys

from complex_second_234446 import (SCALE, ceil_div, divide_positive, enclosing,
    exp_bounds, exp_negative_bounds, multiply, pi_bounds, power_upper)
from modular_symbols_234446 import CONDUCTOR, SCALE as PHASE_SCALE, enclose_cos
from supersingular_234446 import complex_add, subtract

STEP_DENOM = 16
LIMIT = 13
FOURIER_SIZE = 160000
ZERO = (0, 0), (0, 0)


def times(left, right):
    a, b = left
    c, d = right
    ac, bd = multiply(a,c), multiply(b,d)
    ad, bc = multiply(a,d), multiply(b,c)
    return subtract(ac,bd), (ad[0]+bc[0],ad[1]+bc[1])


def negate(interval):
    lo,hi = interval
    return -hi,-lo


def conjugate(value):
    return value[0],negate(value[1])


def phase(k, modulus, pi):
    # The trigonometric enclosure uses its own, smaller integer scale.
    scale = SCALE//PHASE_SCALE
    bounds = (pi[0]//scale, ceil_div(pi[1],scale))
    cos = enclose_cos(k%modulus,modulus,bounds)
    sin = enclose_cos((modulus-4*k)%(4*modulus),4*modulus,bounds)
    return tuple(tuple(x*scale for x in entry) for entry in (cos,sin))


def parameters(modulus, pi):
    order = modulus//3
    index = {}
    for j in range(order):
        a = pow(4,j,modulus)
        index[a] = index[-a%modulus] = j
    assert len(index) == 2*order
    roots = [phase(j,order,pi) for j in range(order)]
    fourier_chars = {}
    for j in range(1,(order+1)//2):
        if j%3 == 0:
            continue
        powers = [roots[j*i%order] for i in range(order)]
        gauss = ZERO
        for a,i in index.items():
            gauss = complex_add(gauss,times(powers[i],phase(a,modulus,pi)))
        numerator = times(times(gauss,gauss),powers[index[CONDUCTOR%modulus]])
        epsilon = tuple((lo//modulus,ceil_div(hi,modulus)) for lo,hi in numerator)
        fourier_chars[j] = powers,epsilon
    return [index.get(a,-1) for a in range(modulus)], fourier_chars


def grouped_fourier(coefficients, q, terms, classes):
    qlo,qhi = q
    assert 0 <= qlo <= qhi < SCALE
    count = len(classes)//3
    low = [0]*count
    high = [0]*count
    qnlo = qnhi = SCALE
    for n,a in enumerate(coefficients[:terms],1):
        qnlo = qnlo*qlo//SCALE
        qnhi = ceil_div(qnhi*qhi,SCALE)
        k = classes[n%len(classes)]
        if k >= 0:
            x,y = (qnlo,qnhi) if a >= 0 else (qnhi,qnlo)
            low[k] += a*x
            high[k] += a*y
    rem = SCALE-qhi
    factor = ceil_div((terms+1)*SCALE,rem) + ceil_div(qhi*SCALE,rem**2)
    return list(zip(low,high)),2*power_upper(qhi,terms+1)*factor


def analytic_error():
    # Hasse and the strip |Im z| <= 1 give the integral bound below.
    m = 16*4301**2*4300**3
    step_error = Fraction(2*m,10**43-1)
    def lower_exp(x,n):
        return sum(x**j/factorial(j) for j in range(n+1))
    assert lower_exp(Fraction(2303,1000),22) > 10
    assert 43*Fraction(2303,1000) < Fraction(314,100)*2*STEP_DENOM
    a, b = 400000, 2106
    assert lower_exp(Fraction(LIMIT),25) > a
    assert 82*Fraction(2303,1000) < Fraction(a,b)
    cutoff_error = Fraction(4*(b+1)**2*(b*a**2+2*b*b*a+2*b**3),10**82)
    return enclosing(step_error+cutoff_error,step_error+cutoff_error)[1]


def compute(coefficients,modulus,orders,pi):
    root = isqrt(CONDUCTOR*SCALE*SCALE)
    alpha = divide_positive((2*pi[0],2*pi[1]),(modulus*root,modulus*(root+1)))
    assert Fraction(alpha[0],SCALE) > Fraction(1,78*modulus)
    classes, data = parameters(modulus,pi)
    totals = {(j,r):ZERO for j in data for r in orders}
    step_exp = exp_bounds((SCALE//STEP_DENOM,ceil_div(SCALE,STEP_DENOM)))
    t = (SCALE,SCALE)
    for k in range(1, LIMIT*STEP_DENOM+1):
        t = multiply(t,step_exp)
        q = exp_negative_bounds(multiply(t,alpha))
        terms = ceil_div(FOURIER_SIZE*SCALE,t[0])
        sums,tail = grouped_fourier(coefficients,q,terms,classes)
        for j,(phases,epsilon) in data.items():
            f = ZERO
            for ab,power in zip(sums,phases):
                f = complex_add(f,tuple(multiply(ab,c) for c in power))
            f = tuple((lo-tail,hi+tail) for lo,hi in f)
            reflected = times(epsilon,conjugate(f))
            for r in orders:
                v = tuple((subtract(a,b) if r%2 else (a[0]+b[0],a[1]+b[1]))
                          for a,b in zip(f,reflected))
                for_x = tuple(multiply(c,t) for c in v)
                numerator,denominator = k**r,STEP_DENOM**(r+1)
                weight = tuple((lo*numerator//denominator,ceil_div(hi*numerator,denominator))
                               for lo,hi in for_x)
                totals[j,r] = complex_add(totals[j,r],weight)
    error = analytic_error()
    return {f'{j},{r}':tuple((lo-error,hi+error) for lo,hi in entry)
            for (j,r),entry in totals.items()}


def main():
    coefficients = json.loads(Path(sys.argv[1]).read_text())[:FOURIER_SIZE]
    assert len(coefficients) == FOURIER_SIZE and coefficients[0] == 1
    pi = pi_bounds()
    assert Fraction(pi[0],SCALE) > Fraction(314,100)
    data = {9:compute(coefficients,9,(1,2),pi), 27:compute(coefficients,27,(1,),pi)}
    first = data[9]['1,1']
    assert all(max(abs(lo),abs(hi))*2 < SCALE//10**23 for lo,hi in first)
    def excludes_zero(box):
        return any(lo>0 or hi<0 for lo,hi in box)
    assert excludes_zero(data[9]['1,2'])
    assert set(data[27]) == {'1,1','2,1','4,1'}
    assert all(excludes_zero(box) for box in data[27].values())
    with localcontext() as ctx:
        ctx.prec = 12
        for modulus,results in data.items():
            for case,box in results.items():
                print(modulus,case, [[str(Decimal(s)/Decimal(SCALE)) for s in xy] for xy in box])
    Path(sys.argv[2]).write_text(json.dumps({
        'scale':str(SCALE),
        'completed_derivatives': {str(m):{k:[list(map(str,xy)) for xy in v] for k,v in d.items()}
                                  for m,d in data.items()}
    },indent=2)+'\n')


if __name__ == '__main__':
    main()

"""Certify the quadratic 3-adic coefficient at the order-three characters.

Run with the Fourier JSON from ellan(E,31492800), a certificate produced by
supersingular_234446.py using the same Fourier data, and the output JSON path.
"""

from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys

from modular_symbols_234446 import (CONDUCTOR, add, divide_positive, integer_interval,
    pi_interval, real_period, short_decimal, square_root)
from supersingular_234446 import check_queue, fast_symbol_integers

LEVEL = 8
MODULUS = 81


def cubic_second_remainder(coefficients):
    # Translate the polynomial about a cubic root zeta and take degree two.
    folded = [0,0,0]
    for i,a in enumerate(coefficients[2:],2):
        folded[(i-2)%3] += a*comb(i,2)
    return [folded[k]-folded[2] for k in (0,1)]


def quadratic_certificate(theta):
    a = cubic_second_remainder(theta[LEVEL])
    b = cubic_second_remainder(theta[LEVEL-1])
    components = [[],[]]
    for aa,bb in zip(a,b):
        x,y = Fraction(aa),Fraction(-bb)
        for _ in range(LEVEL-1):
            x,y = -y,x/3-y
        for w,c in zip(components,(x,y)):
            assert c.denominator%3
            w.append(c.numerator*pow(c.denominator,-1,MODULUS)%MODULUS)
    assert components == [[27,27],[0,0]]
    return {'modulus':MODULUS,'theta8_quadratic':a,'theta7_quadratic':b,
            'components':components}


def main():
    coefficients = json.loads(Path(sys.argv[1]).read_text())
    assert len(coefficients) >= 1600*3**(LEVEL+1)
    assert (coefficients[0],coefficients[2],coefficients[4]) == (1,-3,-4)
    prior = json.loads(Path(sys.argv[2]).read_text())
    theta = prior['theta']
    assert len(theta)==LEVEL and theta[:3]==[[0],[0]*3,[0]*9]
    pi = pi_interval()
    alpha = divide_positive(add(pi,pi),square_root(integer_interval(CONDUCTOR)))
    period = real_period(pi)
    denominator = 3**(LEVEL+1)
    symbols,width = fast_symbol_integers(denominator,coefficients,alpha,pi,period)
    representatives = [pow(4,j,denominator) for j in range(3**LEVEL)]
    assert set(representatives) | {(-a)%denominator for a in representatives} == set(symbols)
    assert all(symbols[a]==symbols[-a%denominator] for a in representatives)
    theta.append([symbols[a] for a in representatives])
    check_queue(theta)
    certificate = quadratic_certificate(theta)
    print(f"Denominator {denominator}, maximum symbol enclosure width {short_decimal(width)}")
    print(f"Euler-untwisted quadratic coefficient at a primitive cubic root: {certificate}")
    Path(sys.argv[3]).write_text(json.dumps({'theta':theta,'quadratic':certificate},indent=2)+'\n')


if __name__ == '__main__':
    main()

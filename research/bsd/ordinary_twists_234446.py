"""Finite 5-adic modular-symbol moments for the twists of conductors 9 and 27."""

import json
from math import comb
from pathlib import Path
import sys

from modular_symbols_234446 import (CONDUCTOR, add, divide_positive, integer_interval,
    pi_interval, real_period, short_decimal, square_root, symbol_integers)

P = 5


def reduce_cyclotomic(polynomial):
    third = len(polynomial)//3
    return [(polynomial[j+group*third]-polynomial[j+2*third])%P
            for group in range(2) for j in range(third)]


def twisted_masses(symbols, conductor, level, unit_root):
    order = conductor//3
    exponents = {}
    for j in range(order):
        residue = pow(4,j,conductor)
        exponents[residue] = exponents[-residue%conductor] = j
    j_p = exponents[P]
    m = P**level
    cyclotomic_order = P**(level-1)
    classes = {pow(1+P,(P-1)*j,m):j for j in range(cyclotomic_order)}
    q_inv = pow(unit_root,-1,P)
    masses = [[0]*order for _ in range(cyclotomic_order)]
    for a in range(1,m):
        if a%P == 0:
            continue
        mass = masses[classes[pow(a,P-1,m)]]
        lower_m = m//P
        for b,j in exponents.items():
            high = symbols[conductor*m][(a*conductor+b*m)%(conductor*m)]
            low = symbols[conductor*lower_m][(a*conductor+b*lower_m)%(conductor*lower_m)]
            high_exp = (-j-level*j_p)%order
            low_exp = (high_exp+j_p)%order
            mass[high_exp] = (mass[high_exp]+pow(q_inv,level,P)*high)%P
            mass[low_exp] = (mass[low_exp]-pow(q_inv,level+1,P)*low)%P
    return masses


def main():
    coefficients = json.loads(Path(sys.argv[1]).read_text())
    assert len(coefficients) >= 1600*27*25 and coefficients[0] == 1 and coefficients[4] == -4
    pi = pi_interval()
    alpha = divide_positive(add(pi,pi),square_root(integer_interval(CONDUCTOR)))
    period = real_period(pi)
    unit_root = coefficients[4]%P
    out = {}
    for conductor in (9,27):
        symbols = {}
        for level in range(3):
            m = conductor*P**level
            symbols[m],width = symbol_integers(m,coefficients,alpha,pi,period)
            print(f'Denominator {m}, maximum symbol enclosure width {short_decimal(width)}',flush=True)
        low = twisted_masses(symbols,conductor,1,unit_root)[0]
        high = twisted_masses(symbols,conductor,2,unit_root)
        assert low == [sum(row[j] for row in high)%P for j in range(len(low))]
        assert all(comb(P,r)%P==0 for r in range(1,3))
        residues = []
        for k in range(3):
            coefficient = [sum(row[j]*comb(i,k) for i,row in enumerate(high))%P for j in range(len(low))]
            residues.append(reduce_cyclotomic(coefficient))
        expected = {9: [[0,0],[0,0],[3,3]], 27: [[0,0,0,0,0,0],[3,3,0,4,4,0],[2,1,0,2,4,0]]}
        assert residues == expected[conductor]
        print(f'Conductor {conductor}: first three coefficients modulo 5 {residues}',flush=True)
        out[conductor] = {'group_ring': high, 'residues': residues}
    Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')


if __name__ == '__main__':
    main()

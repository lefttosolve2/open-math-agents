"""Cyclotomic coefficient windows for seven ordinary primes of 234446.a1.

Usage: python3 ordinary_windows_234446.py FOURIER_JSON OUTPUT_JSON
The Fourier input contains a_1 through a_846400. This program reuses the
certified modular-symbol arithmetic from modular_symbols_234446.py.
"""

from math import comb
import json
from pathlib import Path
import sys

from modular_symbols_234446 import (add, divide_positive, finite_measure,
    integer_interval, pi_interval, real_period, short_decimal, square_root, symbol_integers)

CASES = ((5,-4,2), (7,-5,3), (11,-6,2), (13,-6,2), (17,-6,2), (19,-8,2), (23,-6,2))
CONDUCTOR = 234446


def main():
    a = json.loads(Path(sys.argv[1]).read_text())
    assert len(a) >= 846400 and a[0]==1 and all(isinstance(n,int) for n in a)
    pi = pi_interval()
    alpha = divide_positive(add(pi,pi),square_root(integer_interval(CONDUCTOR)))
    period = real_period(pi)
    symbols = {}
    for m in sorted({p**n for p,_,level in CASES for n in range(level+1)}):
        symbols[m],width = symbol_integers(m,a,alpha,pi,period)
        print(f'm={m}: {len(symbols[m])} exact symbols, maximum interval width {short_decimal(width)}')
    assert symbols[1][0]==0
    out = {}
    for p, ap, level in CASES:
        assert a[p-1] == ap
        modulus = 49 if p == 7 else p
        window = 7 if p == 7 else 5
        root, low = finite_measure(symbols,p,ap,level-1,modulus)
        _, high = finite_measure(symbols,p,ap,level,modulus)
        assert low == [sum(high[j::len(low)]) % modulus for j in range(len(low))]
        assert all(comb(len(high),k) % modulus == 0 for k in range(1,window))
        coefficients = [sum(weight*comb(j,k) for j,weight in enumerate(high)) % modulus
                        for k in range(window)]
        assert coefficients[:4] == [0]*4 and coefficients[4]
        print(f'p={p}: {coefficients} mod {modulus}')
        out[p] = {'ap':ap,'level':level,'modulus':modulus,'root':root,'group_ring':high,
                  'coefficients':coefficients}
    Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')


if __name__ == '__main__':
    main()

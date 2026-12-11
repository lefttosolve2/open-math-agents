"""Exact 2-descent data for the elliptic curve 234446.a1.

The accompanying Lean module describes how the principal-ideal relations
and residue characters give the two Mordell–Weil rank bounds.
"""

from math import isqrt
from pathlib import Path
from itertools import product
import json
import sys
DISC = 468892
B = isqrt(4 * DISC) // 9
assert B == 152

def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))

primes = [p for p in range(2, B + 1) if prime(p)]

def divide_root(poly, root, p):
    # Coefficients are in ascending order; the divisor is X - root.
    quotient = [0] * (len(poly) - 1)
    quotient[-1] = poly[-1]
    for j in range(len(poly) - 2, 0, -1):
        quotient[j - 1] = (poly[j] + root * quotient[j]) % p
    return quotient, (poly[0] + root * quotient[0]) % p

def factors(p):
    rem = [170 % p, -64 % p, -1 % p, 1]
    records = []
    for root in range(p):
        multiplicity = 0
        while len(rem) > 1:
            quotient, residue = divide_root(rem, root, p)
            if residue:
                break
            rem = quotient
            multiplicity += 1
        if multiplicity:
            records.append(((-root % p, 1), multiplicity))
    if len(rem) > 1:
        assert len(rem) in (3, 4)
        records.append((tuple(rem), 1))
    return records

by_prime = {p: factors(p) for p in primes}
ideals = [(p, poly, e) for p in primes for poly, e in by_prime[p] if p**(len(poly)-1) <= B]
index = {(p, poly): i for i, (p, poly, _) in enumerate(ideals)}

def annihilates(coefficients, poly, p):
    rem = list(coefficients)
    for j in range(len(rem)-1, len(poly)-2, -1):
        shift = j - len(poly) + 1
        factor = rem[j]
        for k, c in enumerate(poly):
            rem[k + shift] -= factor * c
    return all(c % p == 0 for c in rem)

def nm(a,b,c):
    # Columns represent beta, beta*alpha, beta*alpha^2.
    x,y,z = a,-170*c,-170*(b+c)
    t,u,v = b,a+64*c,64*b-106*c
    w,r,s = c,b+c,a+b+65*c
    return x*(u*s-v*r)-y*(t*s-v*w)+z*(t*r-u*w)

def factor_over_bound(n):
    vals = []
    for p in primes:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            vals.append((p,e))
        if n <= 1:
            return vals
    return vals if n == 1 else None

def parity_row(beta):
    val = nm(*beta)
    if not val:
        return None
    fact = factor_over_bound(abs(val))
    if fact is None:
        return None
    row = 0
    factorization = []
    for p, e in fact:
        active = [poly for poly, _ in by_prime[p] if annihilates(beta, poly, p)]
        if len(active) != 1:
            return None
        poly = active[0]
        idx = index.get((p,poly))
        f = len(poly) - 1
        if idx is None or e % f:
            return None
        v = e // f
        factorization.append([idx,v])
        row ^= (v & 1) << idx
    return row, val, factorization

class Basis:
    def __init__(self):
        self.pivots = {}
    def add(self,row):
        while row:
            i = row.bit_length()-1
            old = self.pivots.get(i)
            if old is None:
                self.pivots[i] = row
                return True
            row ^= old
        return False

def main():
    basis = Basis()
    relations = []
    for p in primes:
        fact = by_prime[p]
        if all((p,h) in index for h,_ in fact):
            row = sum((e & 1) << index[p,h] for h,e in fact)
            if basis.add(row):
                relations.append({'prime':p,'row':row})

    for shell in range(1,31):
        for a,b,c in product(range(-shell,shell+1),repeat=3):
            if max(abs(a),abs(b),abs(c)) != shell or (a,b,c) <= (0,0,0):
                continue
            data = parity_row((a,b,c))
            if data is None:
                continue
            row,norm,fac = data
            if basis.add(row):
                relations.append({'beta':[a,b,c],'norm':norm,'ideal_factors':fac,'row':row})
        if len(basis.pivots) >= len(ideals)-2:
            break
    assert len(basis.pivots) == len(ideals)-2

    points = [(-10,7),(-9,19),(-8,23),(0,17)]
    assert all(y*y+x*y == x**3-x*x-79*x+289 for x,y in points)
    rows = []
    point_basis = Basis()
    for p in primes:
        if p == 2:
            continue
        for h,_ in by_prime[p]:
            if len(h) != 2:
                continue
            root = -h[0] % p
            values = [(4*x+root**2+6*root-46)%p for x,_ in points]
            if not all(values):
                continue
            bits = [int(pow(v,(p-1)//2,p) != 1) for v in values]
            row = sum(bit<<i for i,bit in enumerate(bits))
            if point_basis.add(row):
                rows.append({'p':p,'root':root,'residues':values,'bits':bits,'row':row})
        if len(point_basis.pivots) == 4:
            break
    assert len(point_basis.pivots) == 4
    certificate = {'bound':B,'ideals':ideals,'relations':relations,'points':points,'rows':rows}
    Path(sys.argv[1]).write_text(json.dumps(certificate, indent=2) + '\n')
    print('Ideals',len(ideals),'relations',len(relations),'last shell',shell)
    print('Witnesses', [r.get('beta', r.get('prime')) for r in relations])
    print('Point characters',rows)


if __name__ == '__main__':
    main()

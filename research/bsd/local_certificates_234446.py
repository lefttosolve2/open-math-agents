"""Exact finite-field witnesses for 234446.a1 at the ordinary primes 5 through 23."""

import json
from math import isqrt
from pathlib import Path
import sys

PRIMES = (5, 7, 11, 13, 17, 19, 23)
POINTS = ((6, -5), (4, 3), (5, -2), (8, -15))
CONDUCTOR = 234446


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def on_curve(point, modulus):
    if point is None:
        return True
    x, y = point
    return (y*y + x*y - x*x*x + x*x + 79*x - 289) % modulus == 0


def point_count(q):
    # q is odd. At q=117223 this counts the full reduced cubic.
    squares = {x*x % q for x in range(1, q)}
    trace = 0
    for x in range(q):
        discriminant = (4*x*x*x - 3*x*x - 316*x + 1156) % q
        if discriminant:
            trace += -1 if discriminant in squares else 1
    return q+1-trace


def add(P, Q, q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    z, w = Q
    if x == z:
        if (y+w+x) % q == 0:
            return None
        assert y == w
        slope = (3*x*x-2*x-79-y)*pow((2*y+x) % q, -1, q) % q
    else:
        slope = (w-y)*pow((z-x) % q, -1, q) % q
    x_sum = (slope*slope+slope+1-x-z) % q
    y_sum = (-(slope+1)*x_sum-y+slope*x) % q
    result = (x_sum, y_sum)
    assert on_curve(result,q)
    return result


def multiply(n, P, q):
    result = None
    while n:
        if n & 1:
            result = add(result,P,q)
        P = add(P,P,q)
        n >>= 1
    return result


def determinant_mod(matrix,p):
    row = [r.copy() for r in matrix]
    determinant = 1
    for j in range(len(row)):
        lead = next((i for i in range(j, len(row)) if row[i][j] % p), None)
        if lead is None:
            return 0
        if lead != j:
            row[lead], row[j] = row[j], row[lead]
            determinant = -determinant
        z = row[j][j] % p
        determinant = determinant*z % p
        for i in range(j+1,len(row)):
            scale = row[i][j]*pow(z,-1,p) % p
            row[i] = [(u-scale*v) % p for u,v in zip(row[i],row[j])]
    return determinant % p


def saturation_character(p,q,count):
    if count % p or count % (p*p) == 0:
        return None
    out = [multiply(count//p,(x % q,y % q),q) for x,y in POINTS]
    generator = next((point for point in out if point is not None),None)
    if generator is None:
        return None
    logarithms = {multiply(k,generator,q): k for k in range(p)}
    assert len(logarithms) == p and multiply(p,generator,q) is None
    return [logarithms[point] for point in out]


def independent(row,basis,p):
    reduced = row.copy()
    for j in sorted(basis):
        if reduced[j]:
            reduced = [(u-reduced[j]*v) % p for u,v in zip(reduced,basis[j])]
    lead = next((j for j,x in enumerate(reduced) if x),None)
    if lead is None:
        return False
    basis[lead] = [x*pow(reduced[lead],-1,p) % p for x in reduced]
    return True


def main():
    for x,y in POINTS:
        assert y*y+x*y == x*x*x-x*x-79*x+289
    counts = {q:point_count(q) for q in range(3,2500) if is_prime(q) and CONDUCTOR%q}
    q_bad = 117223
    assert is_prime(q_bad) and 234446 == 2*q_bad
    assert point_count(q_bad) == q_bad
    assert counts[5] == 10 and counts[7] == 13
    output = {'basis':POINTS,'split_multiplicative_prime':q_bad,'euler':{},'saturation':{},'irreducibility':{}}
    for p in PRIMES:
        vals = []
        pivots = {}
        frobenius = None
        for q,n in counts.items():
            if q == p:
                continue
            ap = q+1-n
            delta = (ap*ap-4*q)%p
            if pow(delta,(p-1)//2,p)==p-1 and frobenius is None:
                frobenius = {'prime':q,'trace':ap,'discriminant_mod_p':delta}
            if len(vals)<4:
                row=saturation_character(p,q,n)
                if row is not None and independent(row,pivots,p):
                    vals.append({'prime':q,'point_count':n,'character':row})
            if frobenius is not None and len(vals)==4:
                break
        assert frobenius is not None and len(vals)==4
        det=determinant_mod([item['character'] for item in vals],p)
        assert det
        output['euler'][p] = {'count':counts[p],'trace':p+1-counts[p]}
        output['irreducibility'][p]=frobenius
        output['saturation'][p]={'rows':vals,'determinant_mod_p':det}
        print(f'p={p}: irreducible Frobenius at {frobenius["prime"]}, '
              f'saturation primes {[v["prime"] for v in vals]}, determinant {det}')
    Path(sys.argv[1]).write_text(json.dumps(output,indent=2)+'\n')


if __name__ == '__main__':
    main()

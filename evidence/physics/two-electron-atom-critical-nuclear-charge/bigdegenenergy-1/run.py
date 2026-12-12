#!/usr/bin/env python3
"""Construct an integer Hylleraas trial vector and certify its Rayleigh bound."""
import os

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'

import json
import math
import sys
from fractions import Fraction
from time import monotonic

import numpy as np

# Perimetric polynomials, encoded as (coefficient, x power, y power, z power).
AB = [(1,1,1,0), (1,1,0,1), (1,0,1,1), (1,0,0,2)]
ABU = [(1,2,1,0), (1,1,2,0), (2,1,1,1), (1,0,2,1),
       (1,2,0,1), (1,1,0,2), (1,0,1,2)]
NUC = [(2,1,1,0), (1,0,2,0), (2,1,0,1), (2,0,1,1), (1,2,0,0)]
X = [(1,2,0,1), (1,1,0,2)]
Y = [(1,0,2,1), (1,0,1,2)]
F = [(1,2,1,0), (1,1,2,0), (2,1,1,1)]
W = [[F+[(2,*v[1:]) for v in X], [], [(-1,*v[1:]) for v in X]],
     [[], F+[(2,*v[1:]) for v in Y], [(-1,*v[1:]) for v in Y]],
     [[(-1,*v[1:]) for v in X], [(-1,*v[1:]) for v in Y], X+Y]]
# Z0=P/Q is the reference charge for dilation. Multiply both forms by
# 2*Q**2*6400. In T the factor 6400 is accounted for by 8*W and 20*d_i.
P, Q = 9111, 10000
TA, VA, SA, RB = 2*Q*Q, -2*P*Q*6400, P*P*6400, 2*P*Q*6400


def exponents(degree):
    return np.array([(i,j,k) for i in range(degree+1)
                     for j in range(degree+1-i)
                     for k in range(degree+1-i-j)], dtype=np.intp)


def block(e, f, m, n):
    """Unsymmetrized (A,B) block, exactly as integer numerators over D."""
    limit = int(m.sum(axis=1).max()+n.sum(axis=1).max())+3
    rates = [a+b for a,b in zip(e,f)]  # exponent numerators over 20
    d = math.prod(a**(limit+1) for a in rates)
    t = [np.array([math.factorial(i)*20**(i+1)*a**(limit-i)
                   for i in range(limit+1)] + [0,0], dtype=object) for a in rates]
    # The two padding slots give zero for indices -1 and -2. Such terms
    # only arise when at least one monomial derivative vanishes.
    p = [m[:,i,None] for i in range(3)]
    q = [n[None,:,i] for i in range(3)]
    s = [p[i]+q[i] for i in range(3)]
    cache = {}

    def integral(poly, a=-1, b=-1):
        total = 0
        for c,i,j,k in poly:
            ijk = (i-(a==0)-(b==0), j-(a==1)-(b==1), k-(a==2)-(b==2))
            if ijk not in cache:
                cache[ijk] = (t[0][s[0]+ijk[0]] * t[1][s[1]+ijk[1]]) * t[2][s[2]+ijk[2]]
            total = total + c*cache[ijk]
        return total

    a = VA*integral(NUC) + SA*integral(ABU)
    b = RB*integral(AB)
    # All large integer arithmetic uses Python ints in object arrays.
    # The fixed-width derivative factors are bounded by 400*7*7 and 20*7*250.
    for i in range(3):
        for j in range(3):
            w = W[i][j]
            if w:
                a += (8*TA)*(400*p[i]*q[j]*integral(w,i,j)
                             -20*p[i]*f[j]*integral(w,i)
                             -20*q[j]*e[i]*integral(w,j)
                             +e[i]*f[j]*integral(w))
    return a,b,d


def matrices(rates, m):
    """Store exact symmetric blocks, and floating copies to propose vectors."""
    N = len(m)
    K = len(rates)*N
    A = np.empty((K,K), dtype=np.longdouble)
    B = np.empty_like(A)
    pieces = []
    ms = m[:,[1,0,2]]
    for i,e in enumerate(rates):
        si = slice(i*N, (i+1)*N)
        for j in range(i,len(rates)):
            sj = slice(j*N, (j+1)*N)
            f = rates[j]
            a,b,d = block(e, f, m, m)
            ax,bx,dx = block(e, (f[1],f[0],f[2]), m, ms)
            g = math.gcd(d,dx)
            a = a*(dx//g)+ax*(d//g)
            b = b*(dx//g)+bx*(d//g)
            den = d*(dx//g)
            pieces.append((si,sj,1 if i==j else 2,a,b,den))
            for mat,num in ((A,a),(B,b)):
                val = np.asarray(num,dtype=np.longdouble)/np.longdouble(den)
                mat[si,sj] = val
                if i!=j:
                    mat[sj,si] = val.T
    return A,B,pieces


def proposals(A,B):
    """Floating-point Rayleigh-Ritz search. No eigenvalue is certified here."""
    d = 1.0/np.sqrt(B.diagonal())
    ac, bc = (mat*d[:,None]*d[None,:] for mat in (A,B))
    s,u = np.linalg.eigh(np.asarray(bc,dtype=np.float64))
    # Try two truncations of the nearly dependent directions.
    for tol in (1e-13, 1e-14):
        good = s > tol*s[-1]
        v = np.asarray(u[:,good],dtype=np.longdouble)/np.sqrt(s[good])
        aa = np.asarray(v.T @ (ac @ v),dtype=np.float64)
        bb = np.asarray(v.T @ (bc @ v),dtype=np.float64)
        try:
            L = np.linalg.cholesky((bb+bb.T)*0.5)
        except np.linalg.LinAlgError:
            continue
        x = np.linalg.solve(L,(aa+aa.T)*0.5)
        h = np.linalg.solve(L,x.T)
        _, vec = np.linalg.eigh((h+h.T)*0.5)
        coef = (v @ np.linalg.solve(L.T,vec[:,0]))*d
        if np.all(np.isfinite(coef)) and np.any(coef):
            print(f'trial subspace dimension {sum(good)}',file=sys.stderr)
            # Select a trial vector on an integer grid fine enough for the
            # widely varying monomial scales. These integers are the witness.
            yield np.array([int(x) for x in np.rint(np.ldexp(coef/np.max(np.abs(coef)),160))],dtype=object)


def verify_vector(pieces,c):
    a,b = Fraction(0),Fraction(0)
    for si,sj,fac,A,B,d in pieces:
        left,right = c[si],c[sj]
        a += Fraction(fac*int(left @ (A @ right)),d)
        b += Fraction(fac*int(left @ (B @ right)),d)
    return a,b


def main():
    start = monotonic()
    degree = 7
    # Numerators over 20 of (beta,alpha,alpha+beta), prior to exchange.
    rates = [(q,19,q+19) for q in (1,2,6,12)] + [(18,26,44),(40,54,94),(110,140,250)]
    A,B,pieces = matrices(rates,exponents(degree))
    print(f'exact assembly in {monotonic()-start:.2f}s',file=sys.stderr,flush=True)
    best = None
    for c in proposals(A,B):
        a,b = verify_vector(pieces,c)
        if a < 0 < b:
            ratio = b/(-a)
            # Display-only decimal approximation; selection is exact.
            print(f'exact quotient, displayed approximately: {float(ratio):.17f}',file=sys.stderr)
            if best is None or ratio < best[0]:
                best = ratio,a,b
    if best is None:
        raise RuntimeError('no acceptable trial vector')
    ratio,a,b = best
    grid = 10**12
    hi = Fraction((ratio.numerator*grid)//ratio.denominator+1,grid)
    if not (hi*a+b < 0 and hi < Fraction(P,Q)):
        raise RuntimeError('strict binding or record check failed')
    print(f'exact certificate at {hi}; time {monotonic()-start:.2f}s',file=sys.stderr)
    print(json.dumps({'interval': ['1/2',str(hi)]}))


if __name__=='__main__':
    main()

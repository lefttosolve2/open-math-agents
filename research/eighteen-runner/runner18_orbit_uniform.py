#!/usr/bin/env python3
"""Exact rational-window certificate for the consecutive 17-speed residue orbit.
No external packages.  Usage: python3 runner18_orbit_uniform.py [P]
P=430 by default.  Proves the stated modular orbit result only, not a prime gate.
"""
from math import lcm, gcd
import sys

P = int(sys.argv[1]) if len(sys.argv)>1 else 430
assert P > 18
N = 17

def windows(parent, L, factor):
    """Return bit masks of choices allowing one common closed interval.
    For beta mod L, x=b/(L*q) gives coordinate i*x+beta*k_i/L.
    All endpoints and lengths are represented as integers over D.
    """
    D = 18 * L * lcm(*range(1,N+1)) * P
    width = D//P
    choices = [tuple(k+j*(L//factor) for j in range(factor)) for k in parent]
    tests = set()
    for beta in range(L):
        # Each good-band start is (j+1/18-beta*k/L)/i, modulo 1.
        starts = {0}
        for i, ks in enumerate(choices,1):
            for k in ks:
                for j in range(i):
                    x = ((18*L*j+L-18*beta*k) % (18*L*i)) * (D//(18*L*i))
                    if x+width <= D:
                        starts.add(x)
        for x in sorted(starts):
            row=[]
            for i, ks in enumerate(choices,1):
                bits=0
                for j,k in enumerate(ks):
                    r=(i*x+beta*k*(D//L))%D
                    if 18*r>=D and 18*(r+i*width)<=17*D:
                        bits |= 1<<j
                if not bits:
                    break
                row.append(bits)
            if len(row)==N:
                tests.add(tuple(row))
    return choices, sorted(tests)

def cascade(residue):
    parents=[(0,)*N]
    L=1
    for factor in (2,3,3):
        L*=factor
        survivors=[]
        visited=0
        for parent in parents:
            choices, tests=windows(parent,L,factor)
            full=(1<<len(tests))-1
            masks=[[0]*factor for _ in range(N)]
            for j,row in enumerate(tests):
                bit=1<<j
                for i,allowed in enumerate(row):
                    for c in range(factor):
                        if allowed&(1<<c): masks[i][c] |= bit
            # suffix[i] consists of windows compatible with EVERY choice
            # of EVERY coordinate from i onwards.
            suffix=[0]*(N+1);suffix[N]=full
            for i in range(N-1,-1,-1):
                suffix[i]=suffix[i+1]
                for b in masks[i]:suffix[i]&=b
            curr=[0]*N
            def visit(i, live):
                nonlocal visited
                visited+=1
                if live & suffix[i]:return
                if i==N:
                    assert live==0
                    w=[j+residue*k for j,k in enumerate(curr,1)]
                    if all(v%2==0 for v in w):return
                    if L%3==0 and all(v%3==0 for v in w):return
                    survivors.append(tuple(curr))
                    return
                for j,k in enumerate(choices[i]):
                    curr[i]=k
                    visit(i+1,live & masks[i][j])
            visit(0,full)
        parents=survivors
        print(f'q_mod_18={residue:2d} level={L:2d} survivors={len(parents)} nodes={visited}',flush=True)
        if not parents:break
    assert L==18 or not parents
    for k in parents:
        c=k[0]
        assert all(k_i==(c*i)%18 for i,k_i in enumerate(k,1)), k
        assert gcd(1+residue*c,18)==1
    return parents

if __name__=='__main__':
    for residue in (1,5,7,11,13,17):
        survivors=cascade(residue)
        print('scalar coefficients:',[k[0] for k in survivors],flush=True)
    print(f'PASS: all six classes, q >= {P}, gcd(q,18)=1; consecutive residue orbit only.')

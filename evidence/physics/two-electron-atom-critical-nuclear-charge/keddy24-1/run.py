#!/usr/bin/env python3
"""Exact integer interval-arithmetic certificate.

Z = 53/100.  For x,y>0 let Phi be the explicit positive symmetric sum of
separable exponential/power terms below and let
  L Phi = (-Delta_x/2-Delta_y/2-Z/x-Z/y+1/(x+y)+Z^2/2) Phi
(radial s-wave Laplacians).  This script proves L Phi > 0 for all x,y>0
(by symmetry x<=y) by interval branch-and-bound on four domains, using
only exact integer arithmetic (fixed-point intervals, scale 2^55) and a
rigorously enclosed table for exp(-t).  See README.md for the reduction
from the two-electron Hamiltonian and for the domain formulas.
"""
from fractions import Fraction
import json, sys, time

S = 1 << 55
Z = Fraction(53, 100)

# 1-D factors: ("e", a) = exp(-a r);  ("p", p, d) = (1+r/d)^(-p)
# Phi = sum_c c * (f(x)g(y)+f(y)g(x))  (single term if f==g; none here)
TERMS = [
    (("e", Fraction(0)), ("e", Fraction(53,100)), "0.228380142683"),
    (("e", Fraction(5,100)), ("p",1,15), "0.002575606950"),
    (("e", Fraction(10,100)), ("e", Fraction(55,100)), "0.009183276499"),
    (("e", Fraction(20,100)), ("e", Fraction(46,100)), "0.250555902949"),
    (("e", Fraction(20,100)), ("e", Fraction(50,100)), "0.166213877974"),
    (("e", Fraction(20,100)), ("e", Fraction(1)), "0.188766078078"),
    (("e", Fraction(30,100)), ("e", Fraction(180,100)), "0.037623073887"),
    (("e", Fraction(30,100)), ("p",1,15), "0.009557944085"),
    (("e", Fraction(40,100)), ("e", Fraction(250,100)), "0.028324333834"),
    (("e", Fraction(70,100)), ("p",5,1), "0.037560005877"),
    (("e", Fraction(85,100)), ("p",1,15), "0.035726997660"),
    (("p",1,4), ("p",1,15), "0.002458886993"),
    (("p",3,1), ("p",5,1), "0.003073872532"),
]
TERMS = [(a,b,Fraction(c)) for a,b,c in TERMS]
DIRECTED = []
for a,b,c in TERMS:
    DIRECTED.append((a,b,c))
    if a != b: DIRECTED.append((b,a,c))

# ---- fixed-point intervals: (lo,hi) integers representing [lo/S,hi/S] ----
def const(q):
    q = Fraction(q); v = q*S
    return (v.numerator//v.denominator, -((-v.numerator)//v.denominator))
def add(A,B): return (A[0]+B[0], A[1]+B[1])
def neg(A): return (-A[1], -A[0])
def sub(A,B): return (A[0]-B[1], A[1]-B[0])
def mul(A,B):
    if isinstance(B,(int,Fraction)): B = const(B)
    ps = (A[0]*B[0], A[0]*B[1], A[1]*B[0], A[1]*B[1])
    return (min(ps)//S, -((-max(ps))//S))
def div(A,B):
    assert B[0] > 0
    qs = [(a*S, b) for a in A for b in B]
    return (min(n//d for n,d in qs), max(-((-n)//d) for n,d in qs))
def pw(A,n):
    R = (S,S)
    for _ in range(n): R = mul(R,A)
    return R
ONE = (S,S); ZERO = (0,0)
ZC = const(Z); Z2H = const(Z*Z/2)

# ---- rigorous exp(-t) table, step 1/4096, t in [0,48] ----
STEP = 4096; TMAX = 48
def _exp_table():
    # e^(-1/4096) by Taylor with explicit remainder bound
    s = Fraction(1, STEP); total = Fraction(0); term = Fraction(1)
    for i in range(0, 10):
        if i: term = term * (-s) / i
        total += term
    # |remainder| <= s^10/10! / (1-s/11)  < s^10/10! * 2
    rem = 2 * s**10 / 3628800
    base = (const(total-rem)[0], const(total+rem)[1])
    tab = [(S,S)]
    for _ in range(STEP*TMAX): tab.append(mul(tab[-1], base))
    return tab
TAB = _exp_table()
def exp_neg(T):
    """Interval for exp(-t), t in fixed interval T (T may exceed table)."""
    lo, hi = T
    if hi <= 0: return ONE
    # lower bound: exp(-hi), round hi up to grid
    k = -((-hi*STEP)//S)
    lower = 0 if k > STEP*TMAX else TAB[max(k,0)][0]
    k2 = (lo*STEP)//S
    upper = S if k2 <= 0 else (TAB[STEP*TMAX][1] if k2 > STEP*TMAX else TAB[k2][1])
    return (lower, upper)

# ---- 1-D factors: f(r) and A_f(r) = r*(-f''/2 - f'/r)  [= r*T f] ----
_const_cache = {}
def C(q):
    if q not in _const_cache: _const_cache[q] = const(q)
    return _const_cache[q]
def func_r(fn, R):
    if fn[0] == "e":
        a = fn[1]
        if a == 0: return ONE, ZERO
        f = exp_neg(mul(R, C(a)))
        return f, mul(f, sub(C(a), mul(R, C(a*a/2))))
    _, p, d = fn
    RD = add(R, C(d))
    f = div(ONE, pw(add(ONE, mul(R, C(Fraction(1,d)))), p))
    A = mul(f, sub(div(C(p), RD), mul(div(R, mul(RD,RD)), C(Fraction(p*(p+1),2)))))
    return f, A
def func_v(fn, V):
    """f and A_f at r=1/v, V a fixed interval with V[1]>0."""
    if fn[0] == "p":
        _, p, d = fn; dv = mul(V, C(d))
        if V[0] > 0: base = div(dv, add(ONE, dv))
        else:
            b = div((dv[1],dv[1]), add(ONE,(dv[1],dv[1]))); base = (0, b[1])
        f = pw(base, p); q = div(ONE, add(ONE, dv))
        A = mul(mul(f, V), sub(mul(q, C(p)), mul(mul(q,q), C(Fraction(p*(p+1),2)))))
        return f, A
    a = fn[1]
    if a == 0: return ONE, ZERO
    ylo = (S*S)//V[1]           # floor of (1/v_hi)*S
    if V[0] == 0:
        # r >= r0 = 1/v_hi; in all uses a*r0 >= 2, so A_f<=0 and
        # |A_f| = a e^-s (s/2-1) <= a s e^-s/2 (s=a r), decreasing for s>=1
        R0 = (ylo, ylo+1); s = mul(R0, C(a))
        assert s[0] >= 2*S, "tail exp bound hypothesis"
        bd = mul(mul(C(a/2), s), exp_neg(s))[1]
        return (0, exp_neg(s)[1]), (-bd, 0)
    yhi = -((-(S*S))//V[0])
    return func_r(fn, (ylo, yhi))
def scaled_v(fn, V):
    """(g(1/v)/v, A_g(1/v)) for non-constant g."""
    if fn[0] == "p":
        _, p, d = fn; dv = mul(V, C(d))
        g1 = div(mul(pw(V, p-1), C(d**p)), pw(add(ONE, dv), p))
        return g1, func_v(fn, V)[1]
    a = fn[1]; assert a > 0
    f, Ag = func_v(fn, V); ylo = (S*S)//V[1]
    if V[0] == 0:
        # y e^(-a y) decreasing for y>=1/a (holds in all uses)
        assert mul((ylo,ylo), C(a))[0] >= S
        g1 = (0, mul((ylo+1,ylo+1), exp_neg(mul((ylo,ylo), C(a))))[1])
    else:
        g1 = mul((ylo, -((-(S*S))//V[0])), f)
    return g1, Ag

# ---- domain formulas (README.md, Section 3) ----
def core(T, Y):
    # G = x y (x+y) L Phi / y^2, x = t y
    X = mul(T, Y); T1 = add(T, ONE); F = ZERO; cache = {}
    def get(fn, w):
        if (fn,w) not in cache: cache[(fn,w)] = func_r(fn, X if w==0 else Y)
        return cache[(fn,w)]
    Cc = add(add(mul(mul(mul(T,T1),Y), Z2H), mul(T1, neg(ZC))),
             add(mul(mul(T,T1), neg(ZC)), T))
    for a,b,c in DIRECTED:
        f,Af = get(a,0); g,Ag = get(b,1)
        term = add(add(mul(T1, mul(Af,g)), mul(mul(T,T1), mul(f,Ag))), mul(Cc, mul(f,g)))
        F = add(F, mul(term, C(c)))
    return F
def strip(X, V):
    # S1 = x(1+x/y) L Phi, v=1/y
    W = add(ONE, mul(X,V)); F = ZERO; cache = {}
    def get(fn, w):
        if (fn,w) not in cache: cache[(fn,w)] = func_r(fn,X) if w==0 else func_v(fn,V)
        return cache[(fn,w)]
    Cc = add(add(mul(mul(X,W), Z2H), mul(W, neg(ZC))),
             add(mul(mul(mul(X,W),V), neg(ZC)), mul(X,V)))
    for a,b,c in DIRECTED:
        f,Af = get(a,0); g,Ag = get(b,1)
        term = add(add(mul(W, mul(Af,g)), mul(mul(mul(X,W),V), mul(f,Ag))), mul(Cc, mul(f,g)))
        F = add(F, mul(term, C(c)))
    return F
def strip_tail(X, V):
    # S1/v, v=1/y in [0,1/64].  The outer-constant term is exact:
    # inner exp(-Zx) solves the 1-D threshold equation, leaving x(1-Z(1+xv))f.
    W = add(ONE, mul(X,V)); F = ZERO; cache = {}
    Cc = add(add(mul(mul(X,W), Z2H), mul(W, neg(ZC))),
             add(mul(mul(mul(X,W),V), neg(ZC)), mul(X,V)))
    for a,b,c in DIRECTED:
        if a not in cache: cache[a] = func_r(a, X)
        f,Af = cache[a]
        if b == ("e", Fraction(0)):
            assert a == ("e", Z)
            term = mul(mul(X, sub(ONE, mul(W, ZC))), f)
        else:
            g1,Ag = scaled_v(b, V)
            term = add(mul(g1, add(mul(W,Af), mul(Cc,f))), mul(mul(mul(X,W),f), Ag))
        F = add(F, mul(term, C(c)))
    return F
def both_tail(U, V):
    # x y L Phi, u=1/x, v=1/y, u,v<=1/64. Channel terms exact (README).
    def h(a,b):
        # uv/(u+v) at fixed endpoints, outward via Fraction
        if a+b == 0: return Fraction(0)
        return Fraction(a*b, S*(a+b))
    R = (const(h(U[0],V[0]))[0], const(h(U[1],V[1]))[1])
    C0 = add(add(Z2H, mul(U, neg(ZC))), add(mul(V, neg(ZC)), R))
    F = ZERO
    for a,b,c in DIRECTED:
        if a == ("e", Fraction(0)) or b == ("e", Fraction(0)): continue
        f1,Af = scaled_v(a, U); g1,Ag = scaled_v(b, V)
        term = add(add(mul(Af,g1), mul(f1,Ag)), mul(C0, mul(f1,g1)))
        F = add(F, mul(term, C(c)))
    cch = sum(c for a,b,c in DIRECTED if b == ("e", Fraction(0)))
    gx,_ = scaled_v(("e", Z), U); gy,_ = scaled_v(("e", Z), V)
    fac = (const(-Z)[0], const(1-Z)[1])   # ((1-Z)u-Zv)/(u+v) etc. lie in [-Z,1-Z]
    F = add(F, mul(add(mul(gx,fac), mul(gy,fac)), C(cch)))
    return F

def to_iv(a, b): return (const(a)[0], const(b)[1])
def verify(name, fun, stack, split_first):
    n = 0; t0 = time.time()
    while stack:
        a,b,c,d = stack.pop(); n += 1
        F = fun(to_iv(a,b), to_iv(c,d))
        if F[0] > 0: continue
        if b-a < Fraction(1,10**7) and d-c < Fraction(1,10**9):
            raise AssertionError(f"{name}: unresolved box {(a,b,c,d)} -> {F}")
        if split_first(a,b,c,d):
            m = (a+b)/2; stack += [(a,m,c,d),(m,b,c,d)]
        else:
            m = (c+d)/2; stack += [(a,b,c,m),(a,b,m,d)]
    print(f"{name}: {n} boxes, all lower bounds > 0  ({time.time()-t0:.1f}s)", flush=True)
    return n

def main():
    F = Fraction; total = 0
    ys = [F(0),F(1,4),F(1,2),F(1),F(3,2),F(2),F(3),F(4),F(6),F(8)]
    total += verify("core  t in [0,1], y in [0,8]", core,
        [(F(i,20),F(i+1,20),ys[j],ys[j+1]) for i in range(20) for j in range(len(ys)-1)],
        lambda a,b,c,d: (b-a)*4 >= (d-c)/(1+c))
    vs = [F(1,64),F(1,48),F(1,32),F(1,24),F(1,16),F(1,12),F(1,8)]
    total += verify("mid   x in [0,64], y in [8,64]", strip,
        [(F(2*i),F(2*i+2),vs[j],vs[j+1]) for i in range(32) for j in range(len(vs)-1)],
        lambda a,b,c,d: (b-a)/16 >= (d-c))
    vs = [F(0),F(1,4096),F(1,1024),F(1,512),F(1,256),F(1,128),F(1,64)]
    total += verify("strip x in [0,64], y >= 64 (S1/v)", strip_tail,
        [(F(2*i),F(2*i+2),vs[j],vs[j+1]) for i in range(32) for j in range(len(vs)-1)],
        lambda a,b,c,d: (b-a)/32 >= (d-c))
    us = vs
    total += verify("both  x,y >= 64 (xy L)", both_tail,
        [(us[i],us[i+1],us[j],us[j+1]) for i in range(len(us)-1) for j in range(len(us)-1)],
        lambda a,b,c,d: (b-a) >= (d-c))
    print(f"TOTAL {total} boxes; L Phi > 0 on all domains; Z = 53/100")
    print(json.dumps({"interval": ["53/100", "1"]}))
if __name__ == "__main__":
    main()

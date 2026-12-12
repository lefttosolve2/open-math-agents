"""Offline development verifier for the exact Pythagorean orbit (Python 3.12)."""
from math import isqrt
import argparse
from functools import lru_cache
from contextlib import contextmanager
import json
import sys
import os

BITS = int(os.getenv("BITS", "420"))
D = 1 << BITS
Z = (0, 0)

@lru_cache(None)
def rscaled(a,b,bits):
    q = a << bits
    return q // b, -((-q) // b)

def rat(a,b=1):
    return rscaled(a,b,BITS)

@contextmanager
def arithmetic(bits):
    global BITS,D
    prev = BITS,D
    BITS,D = bits,1<<bits
    try:
        yield
    finally:
        BITS,D = prev

def rescale(a,k):
    if k>=0:
        return a[0]<<k,a[1]<<k
    return a[0]>>(-k),-((-a[1])>>(-k))

TWO = rat(2)

def add(a, b):
    return a[0]+b[0], a[1]+b[1]

def sub(a, b):
    return a[0]-b[1], a[1]-b[0]

def mul(a, b):
    x,y = a
    u,v = b
    if a == Z or b == Z:
        return Z
    if x >= 0:
        if u >= 0: l,h = x*u,y*v
        elif v <= 0: l,h = y*u,x*v
        else: l,h = y*u,y*v
    elif y <= 0:
        if u >= 0: l,h = x*v,y*u
        elif v <= 0: l,h = y*v,x*u
        else: l,h = x*v,x*u
    elif u >= 0: l,h = x*v,y*v
    elif v <= 0: l,h = y*u,x*u
    else: l,h = min(x*v,y*u),max(x*u,y*v)
    return l>>BITS, -((-h)>>BITS)

def sq(a):
    x,y = a
    xx,yy = x*x,y*y
    return (0 if x<=0<=y else min(xx,yy)>>BITS), -((-max(xx,yy))>>BITS)

def rec(a):
    x,y = a
    if x<=0<=y:
        raise ArithmeticError('interval denominator contains zero')
    return (D*D)//y, -((-D*D)//x)

def div(a,b):
    return mul(a,rec(b))

def sqrt(a):
    x,y = a
    u = isqrt(x*D)
    v = isqrt(y*D)
    return u, v + (v*v < y*D)

def v_add(a,b):
    return [add(x,y) for x,y in zip(a,b)]

def v_sub(a,b):
    return [sub(x,y) for x,y in zip(a,b)]

def scale(a,b):
    return [mul(a,x) for x in b]

def dot(a,b):
    return add(mul(a[0],b[0]),mul(a[1],b[1]))

def norm2(a):
    return add(sq(a[0]),sq(a[1]))

def norm(a):
    return sqrt(norm2(a))

def convolution(x, y, order, count):
    L = H = 0
    for t in range(count):
        a,b = x[t]
        c,d = y[order-t]
        if not (a or b) or not (c or d):
            continue
        if a>=0:
            if c>=0: L+=a*c; H+=b*d
            elif d<=0: L+=b*c; H+=a*d
            else: L+=b*c; H+=b*d
        elif b<=0:
            if c>=0: L+=a*d; H+=b*c
            elif d<=0: L+=b*d; H+=a*c
            else: L+=a*d; H+=a*c
        elif c>=0: L+=a*d; H+=b*d
        elif d<=0: L+=b*c; H+=a*c
        else: L+=min(a*d,b*c); H+=max(a*c,b*d)
    return L,H


class Chart:
    def __init__(self,i,j,k):
        self.indices = i,j,k
        m = (3,4,5)
        self.mi,self.mj,self.mk = mi,mj,mk = m[i],m[j],m[k]
        self.m = n = mi+mj
        nodes = [None]*11
        def op(t,a,b=None):
            nodes.append((t,a,b))
            return len(nodes)-1
        def K(a,b=1): return op('c',rat(a,b))
        def A(a,b): return op('+',a,b)
        def S(a,b): return op('-',a,b)
        def M(a,b): return op('*',a,b)
        def Q(a): return op('q',a)
        def cube(a): return M(a,Q(a))
        def C(a,b,e): return M(K(a,b),e)
        x,y,w,v,X,Y,P,Qp,u,U,t = range(11)
        rho = A(Q(x),Q(y))
        rx,ry = S(Q(x),Q(y)),C(2,1,M(x,y))
        AX,AY = A(X,C(mj,n,rx)),A(Y,C(mj,n,ry))
        BX,BY = S(X,C(mi,n,rx)),S(Y,C(mi,n,ry))
        pot = S(A(C(12,2*mk*n,A(Q(P),Q(Qp))),K(769,60)),A(C(mk*mi,1,u),C(mk*mj,1,U)))
        av,bv = C(mk*mi,1,cube(u)),C(mk*mj,1,cube(U))
        ax,ay,bx,by = M(av,AX),M(av,AY),M(bv,BX),M(bv,BY)
        gx,gy = S(C(mj,n,ax),C(mi,n,bx)),S(C(mj,n,ay),C(mi,n,by))
        xd,yd = C(n,4*mi*mj,w),C(n,4*mi*mj,v)
        rxd,ryd = C(2,1,S(M(x,xd),M(y,yd))),C(2,1,A(M(x,yd),M(y,xd)))
        Xd,Yd = C(12,n*mk,M(rho,P)),C(12,n*mk,M(rho,Qp))
        AXd,AYd = A(Xd,C(mj,n,rxd)),A(Yd,C(mj,n,ryd))
        BXd,BYd = S(Xd,C(mi,n,rxd)),S(Yd,C(mi,n,ryd))
        ud,Ud = C(-1,1,M(A(M(AX,AXd),M(AY,AYd)),cube(u))),C(-1,1,M(A(M(BX,BXd),M(BY,BYd)),cube(U)))
        wd = C(-2,1,A(M(x,pot),M(rho,A(M(x,gx),M(y,gy)))))
        vd = C(-2,1,A(M(y,pot),M(rho,S(M(x,gy),M(y,gx)))))
        Pd,Qd = C(-1,1,M(rho,A(ax,bx))),C(-1,1,M(rho,A(ay,by)))
        self.nodes,self.out = nodes,[xd,yd,wd,vd,Xd,Yd,Pd,Qd,ud,Ud,rho]

    def coeff(self,z,n):
        s = [[x] for x in z]+[[] for _ in self.nodes[11:]]
        tail = self.nodes[11:]
        for l in range(n):
            for i,(o,a,b) in enumerate(tail,11):
                if o=='c': c = a if l==0 else Z
                elif o=='+': c = add(s[a][l],s[b][l])
                elif o=='-': c = sub(s[a][l],s[b][l])
                elif o=='q':
                    x = s[a]
                    L,H = convolution(x,x,l,(l+1)//2)
                    c = (2*L)>>BITS, -( (-2*H)>>BITS )
                    if l%2==0:
                        c = add(c,sq(x[l//2]))
                else:
                    x,y = s[a],s[b]
                    if self.nodes[a] and self.nodes[a][0]=='c':
                        c = mul(x[0],y[l])
                    else:
                        L,H = convolution(x,y,l,l+1)
                        c = L>>BITS, -((-H)>>BITS)
                s[i].append(c)
            a = rat(1,l+1)
            for i,o in enumerate(self.out):
                s[i].append(mul(a,s[o][l]))
        return s[:11]
    
    def f(self,z):
        return [x[1] for x in self.coeff(z,1)]

    def pair_squared(self,z):
        x,y = z[:2]
        rr = [sub(sq(x),sq(y)),mul(TWO,mul(x,y))]
        R = z[4:6]
        return (sq(add(sq(x),sq(y))),
                norm2(v_add(R,scale(rat(self.mj,self.m),rr))),
                norm2(v_sub(R,scale(rat(self.mi,self.m),rr))))

    def encode(self,q,v,t):
        i,j,k = self.indices
        mi,mj,mk,n = self.mi,self.mj,self.mk,self.m
        r = v_sub(q[j],q[i])
        p = scale(rat(mi*mj,n),v_sub(v[j],v[i]))
        R = v_sub(q[k],v_add(scale(rat(mi,n),q[i]),scale(rat(mj,n),q[j])))
        P = scale(rat(mk*n,12),v_sub(v[k],v_add(scale(rat(mi,n),v[i]),scale(rat(mj,n),v[j]))))
        a,b = r
        z = norm(r)
        if a[0]+a[1]>=0:
            x = sqrt(mul(rat(1,2),add(z,a)))
            y = div(b,mul(TWO,x))
        else:
            y = sqrt(mul(rat(1,2),sub(z,a)))
            x = div(b,mul(TWO,y))
        w = mul(TWO,add(mul(x,p[0]),mul(y,p[1])))
        ww = mul(TWO,sub(mul(x,p[1]),mul(y,p[0])))
        return [x,y,w,ww,*R,*P,rec(norm(v_sub(q[k],q[i]))),rec(norm(v_sub(q[k],q[j]))),t]

    def decode(self,z):
        i,j,k = self.indices
        mi,mj,mk,n = self.mi,self.mj,self.mk,self.m
        x,y,w,v,X,Y,P,Qp,*_ = z
        rho = add(sq(x),sq(y))
        r = [sub(sq(x),sq(y)),mul(TWO,mul(x,y))]
        R = [X,Y]
        rv = scale(div(rat(n,2*mi*mj),rho),[sub(mul(x,w),mul(y,v)),add(mul(y,w),mul(x,v))])
        Rv = scale(rat(12,mk*n),[P,Qp])
        c,cv = scale(rat(-mk,12),R),scale(rat(-mk,12),Rv)
        q,vel = [None]*3,[None]*3
        q[i],q[j],q[k] = v_sub(c,scale(rat(mj,n),r)),v_add(c,scale(rat(mi,n),r)),scale(rat(n,12),R)
        vel[i],vel[j],vel[k] = v_sub(cv,scale(rat(mj,n),rv)),v_add(cv,scale(rat(mi,n),rv)),scale(rat(n,12),Rv)
        return q,vel

TAIL_BITS=85
TAIL_CHART={}
def step(g,z,h,p,e,rem):
    hr = 0,h[1]
    box = []
    for (l,u),a in zip(z,g.f(z)):
        x,y = mul(hr,a)
        pad = max(abs(x),abs(y))//3+h[1]//20
        box.append((l+min(0,x)-pad,u+max(0,y)+pad))
    for _ in range(9):
        b = [add(x,mul(hr,y)) for x,y in zip(z,g.f(box))]
        if all(x0<y0 and y1<x1 for (x0,x1),(y0,y1) in zip(box,b)):
            break
        box = [(l-(u-l)//8-1,u+(u-l)//8+1)
               for l,u in ((min(x0,y0),max(x1,y1)) for (x0,x1),(y0,y1) in zip(box,b))]
    else:
        return None
    ds2 = min(x[0] for x in g.pair_squared(box))
    if ds2<=0:
        return None
    def accept(coeff,order,shift,scale):
        cap = scale << shift if shift >= 0 else scale >> (-shift)
        return max(abs(t) for c in coeff for t in c[order]) <= cap
    main_bits=BITS
    tailbox=[rescale(a,TAIL_BITS-main_bits) for a in box]
    with arithmetic(TAIL_BITS):
        gt=TAIL_CHART.get(g.indices)
        if gt is None:
            gt=TAIL_CHART[g.indices]=Chart(*g.indices)
        if rem > 0 and p >= 24:
            if not accept(gt.coeff(tailbox,8),8,e*8-(rem*8//p)+9,D):
                return None
        b=gt.coeff(tailbox,p)
        if rem > 0 and not accept(b,p,e*p-rem,D):
            return None
    tail=[rescale(c[p],main_bits-TAIL_BITS) for c in b]
    a = g.coeff(z,p-1)
    result = []
    for coeff,e in zip(a,tail):
        for c in reversed(coeff):
            e = add(c,mul(h,e))
        result.append(e)
    return result,ds2

def escaped(g,z):
    if g.indices != (1,2,0):
        return False
    x,y,w,v,X,Y,P,Qp,*_ = z
    # ||r|| = rho, and r' = 9/(40 rho) * (x+iy)*(w+iv).
    rho = add(sq(x),sq(y))
    if rho[0] <= 0:
        return False
    R = [X,Y]
    d = norm(R)
    if d[0] < 6*D:
        return False
    Rv = scale(rat(4,9),[P,Qp])
    dr = div(dot(R,Rv),d)
    rv = scale(div(rat(9,40),rho),[sub(mul(x,w),mul(y,v)),add(mul(y,w),mul(x,v))])
    e = sub(mul(rat(1,2),norm2(rv)),div(rat(9),rho))
    rr = [sub(sq(x),sq(y)),mul(TWO,mul(x,y))]
    L = sub(mul(rr[0],rv[1]),mul(rr[1],rv[0]))
    far = d[0]>=20*D and dr[0]>=2*D and e[1]<=-6*D and (20*L[0]>=D or -20*L[1]>=D)
    near = 5*dr[0]>=14*D and e[1]<=-7*D and (4*L[0]>=D or -4*L[1]>=D)
    return far or near

def run(target,p,e0,maxsteps,rem):
    charts = [Chart(1,2,0),Chart(0,2,1),Chart(0,1,2)]
    q = [[rat(x),rat(y)] for x,y in ((1,3),(-2,-1),(1,-1))]
    v = [[Z,Z] for _ in q]
    k = 0
    g = charts[k]
    z = g.encode(q,v,Z)
    sep2 = 9*D
    e = e0
    mark = 2*D
    n,changes,passed = 0,0,False
    for n in range(1,maxsteps+1):
        if z[-1][0]>=target*D:
            break
        m0,m1,m2 = (a+b for a,b in g.pair_squared(z))
        i,j,k = g.indices
        if 625*m1<324*m0 and m1<m2:
            k = j
        elif 625*m2<324*m0 and m2<m1:
            k = i
        if k!=g.indices[2]:
            q,v = g.decode(z)
            g = charts[k]
            z = g.encode(q,v,z[-1])
            changes+=1
        local_rem = max(46, rem-(9*z[-1][0]//(2*D)))
        local_order = max(15, (p*local_rem + rem - 1)//rem)
        ans = None
        for _ in range(15):
            ans = step(g,z,rat(1,1<<e),local_order,e,local_rem)
            if ans is not None:
                break
            e += 1
        if ans is None:
            break
        z,lower = ans
        sep2 = min(sep2,lower)
        if z[-1][0]>=mark:
            print(f't >= {z[-1][0]/D:.8f} after {n} steps',file=sys.stderr,flush=True)
            mark += 2*D
        if escaped(g,z):
            passed = True
            break
        if max(y-x for x,y in z)*100>D:
            break
        if e>e0 and n%8==1:
            e -= 1
    print(json.dumps({'steps':n,'chart_changes':changes,'endpoint_time_numerators':[str(x) for x in z[-1]],
                      'min_squared_separation_numerator':str(sep2),'denominator':str(D)}))
    if not passed:
        raise SystemExit('did not establish permanent escape')
    print(json.dumps({'interval':['1','1']}))

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--target',type=int,default=85)
    ap.add_argument('--order',type=int,default=57)
    ap.add_argument('--step-log2',type=int,default=5)
    ap.add_argument('--max-steps',type=int,default=40000)
    ap.add_argument("--remainder-bits",type=int,default=333)
    args = ap.parse_args()
    run(args.target,args.order,args.step_log2,args.max_steps,args.remainder_bits)

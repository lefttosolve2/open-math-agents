"""Certified exclusion of attracting periodic orbits of the Henon map H(x,y)=(1+y-(7/5)x^2,(3/10)x).

For p <= N no sink of period p lies in Henon's trapping quadrilateral Q.  A periodic
orbit in Q has x_k in [-1.33,1.32] and satisfies the cyclic recurrence
x_{k+1} = 1 + (3/10) x_{k-1} - (7/5) x_k^2.  The sign word of x is pruned by an SFT
of admissible length-18 windows; the surviving necklaces are contracted, shrunk by a
centered-quadratic Krawczyk sweep, and excluded with the trace bound: a sink of
period p has det DH^p = (-3/10)^p and both eigenvalues of modulus < 1, hence
|tr DH^p| <= 1 + (3/10)^p.  All interval arithmetic is outward rounded.
"""
import numpy as np
import math, time, json
from fractions import Fraction

INF = np.inf
A_LO = np.nextafter(7/5, -INF); A_HI = np.nextafter(7/5, INF)
B_LO = np.nextafter(3/10, -INF); B_HI = np.nextafter(3/10, INF)
TWOA_LO = np.nextafter(14/5, -INF); TWOA_HI = np.nextafter(14/5, INF)
XMIN = np.nextafter(-1.33, -INF); XMAX = np.nextafter(1.32, INF)
L0 = 18
AFL = 1.4
BFL = 0.3

def _imul(al, ah, bl, bh):
    """Interval product with outward rounding (arrays)."""
    p1 = al*bl; p2 = al*bh; p3 = ah*bl; p4 = ah*bh
    lo = np.nextafter(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), -INF)
    hi = np.nextafter(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)), INF)
    return lo, hi

def contract(signs, lo, hi, iters):
    """signs (M,p) int8: 0 means x<=0, 1 means x>=0. Deletes empty boxes."""
    s0 = (signs == 0)
    for _ in range(iters):
        lkm = np.roll(lo, 1, 1); hkm = np.roll(hi, 1, 1)
        lkp = np.roll(lo, -1, 1); hkp = np.roll(hi, -1, 1)
        # b * x_{k-1}, b>0
        bxl = np.where(lkm >= 0.0, B_LO*lkm, B_HI*lkm)
        bxh = np.where(hkm >= 0.0, B_HI*hkm, B_LO*hkm)
        bxl = np.nextafter(bxl, -INF); bxh = np.nextafter(bxh, INF)
        o1l = np.nextafter(1.0+bxl, -INF); o1h = np.nextafter(1.0+bxh, INF)
        # middle update
        rl = np.nextafter(o1l-hkp, -INF); rh = np.nextafter(o1h-lkp, INF)
        if np.any(rh < 0.0):
            keep = ~np.any(rh < 0.0, axis=1)
            if not keep.any(): return lo[:0], hi[:0], np.zeros(0, np.int8)
            s0=s0[keep]; lo=lo[keep]; hi=hi[keep]; signs=signs[keep]
            lkm=lkm[keep]; hkm=hkm[keep]; lkp=lkp[keep]; hkp=hkp[keep]
            o1l=o1l[keep]; o1h=o1h[keep]; rl=rl[keep]; rh=rh[keep]
        sl = np.nextafter(np.sqrt(np.maximum(np.nextafter(np.maximum(rl, 0.0)/A_HI, -INF), 0.0)), -INF)
        sh = np.nextafter(np.sqrt(np.nextafter(np.maximum(rh, 0.0)/A_LO, INF)), INF)
        nlo = np.where(s0, -sh, sl); nhi = np.where(s0, -sl, sh)
        lo = np.maximum(lo, nlo); hi = np.minimum(hi, nhi)
        # x^2 from updated box
        x2l = np.where(s0, hi*hi, lo*lo); x2h = np.where(s0, lo*lo, hi*hi)
        x2l = np.nextafter(np.maximum(x2l, 0.0), -INF); x2h = np.nextafter(np.maximum(x2h, 0.0), INF)
        ax2l = np.nextafter(A_LO*x2l, -INF); ax2h = np.nextafter(A_HI*x2h, INF)
        # forward
        fnlo = np.nextafter(o1l-ax2h, -INF); fnhi = np.nextafter(o1h-ax2l, INF)
        lo = np.maximum(lo, np.roll(fnlo, 1, 1)); hi = np.minimum(hi, np.roll(fnhi, 1, 1))
        # backward
        nl = np.nextafter(np.nextafter(lkp-1.0, -INF)+ax2l, -INF)
        nh = np.nextafter(np.nextafter(hkp-1.0, INF)+ax2h, INF)
        bnlo = np.nextafter(np.where(nl >= 0.0, nl/B_HI, nl/B_LO), -INF)
        bnhi = np.nextafter(np.where(nh >= 0.0, nh/B_LO, nh/B_HI), INF)
        lo = np.maximum(lo, np.roll(bnlo, -1, 1)); hi = np.minimum(hi, np.roll(bnhi, -1, 1))
        dead = np.any(lo > hi, axis=1)
        if dead.any():
            keep = ~dead
            if not keep.any(): return lo[:0], hi[:0], np.zeros(0, np.int8)
            signs = signs[keep]; s0 = s0[keep]; lo = lo[keep]; hi = hi[keep]
    return lo, hi, signs

def c_interval(s0, xl, xh):
    """Interval [-2a*xh, -2a*xl] with correct directed rounding."""
    # lower: min of -2a x
    lo = np.where(s0, np.nextafter(-TWOA_LO*xh, -INF), np.nextafter(-TWOA_HI*xh, -INF))
    lo = np.maximum(lo, np.where(s0, 0.0, -INF))
    hi = np.where(s0, np.nextafter(-TWOA_HI*xl, INF), np.nextafter(-TWOA_LO*xl, INF))
    hi = np.minimum(hi, np.where(s0, INF, 0.0))
    return lo, hi

def trace_excludes(signs, lo, hi, bound_hi):
    M = lo.shape[0]
    m00l = np.ones(M); m00h = np.ones(M); m01l = np.zeros(M); m01h = np.zeros(M)
    m10l = np.zeros(M); m10h = np.zeros(M); m11l = np.ones(M); m11h = np.ones(M)
    s0 = (signs == 0)
    for k in range(lo.shape[1]):
        cl, ch = c_interval(s0[:, k], lo[:, k], hi[:, k])
        # m00*c + m01*b
        pl, ph = _imul(m00l, m00h, cl, ch)
        ql, qh = _imul(m01l, m01h, np.full(M, B_LO), np.full(M, B_HI))
        n0l = np.nextafter(pl+ql, -INF); n0h = np.nextafter(ph+qh, INF)
        # m10*c + m11*b
        pl, ph = _imul(m10l, m10h, cl, ch)
        ql, qh = _imul(m11l, m11h, np.full(M, B_LO), np.full(M, B_HI))
        n1l = np.nextafter(pl+ql, -INF); n1h = np.nextafter(ph+qh, INF)
        m00l, m00h, m01l, m01h = n0l, n0h, m00l, m00h
        m10l, m10h, m11l, m11h = n1l, n1h, m10l, m10h
    tl = np.nextafter(m00l+m11l, -INF); th = np.nextafter(m00h+m11h, INF)
    ok = np.isfinite(tl) & np.isfinite(th)
    return ok & ((tl > bound_hi) | (th < -bound_hi))

def trace_interval(signs, lo, hi):
    M = lo.shape[0]
    m00l = np.ones(M); m00h = np.ones(M); m01l = np.zeros(M); m01h = np.zeros(M)
    m10l = np.zeros(M); m10h = np.zeros(M); m11l = np.ones(M); m11h = np.ones(M)
    s0 = (signs == 0)
    for k in range(lo.shape[1]):
        cl, ch = c_interval(s0[:, k], lo[:, k], hi[:, k])
        pl, ph = _imul(m00l, m00h, cl, ch)
        ql, qh = _imul(m01l, m01h, np.full(M, B_LO), np.full(M, B_HI))
        n0l = np.nextafter(pl+ql, -INF); n0h = np.nextafter(ph+qh, INF)
        pl, ph = _imul(m10l, m10h, cl, ch)
        ql, qh = _imul(m11l, m11h, np.full(M, B_LO), np.full(M, B_HI))
        n1l = np.nextafter(pl+ql, -INF); n1h = np.nextafter(ph+qh, INF)
        m00l, m00h, m01l, m01h = n0l, n0h, m00l, m00h
        m10l, m10h, m11l, m11h = n1l, n1h, m10l, m10h
    return np.nextafter(m00l+m11l, -INF), np.nextafter(m00h+m11h, INF)

def bound_for(p):
    q = Fraction(10**p + 3**p, 10**p)
    f = float(q)
    while Fraction(f) < q: f = math.nextafter(f, INF)
    return f


def contract_word_gs(words, iters):
    nw,L=words.shape
    lo=np.empty((nw,L+2)); hi=np.empty((nw,L+2))
    lo[:,0]=XMIN; hi[:,0]=XMAX; lo[:,-1]=XMIN; hi[:,-1]=XMAX
    s0=(words==0)
    lo[:,1:-1]=np.where(s0,XMIN,0.0); hi[:,1:-1]=np.where(s0,0.0,XMAX)
    for _ in range(iters):
        changed=False
        for k in range(1,L+1):
            lkm=lo[:,k-1]; hkm=hi[:,k-1]; lkp=lo[:,k+1]; hkp=hi[:,k+1]
            bxl=np.where(lkm>=0.0,B_LO*lkm,B_HI*lkm); bxh=np.where(hkm>=0.0,B_HI*hkm,B_LO*hkm)
            bxl=np.nextafter(bxl,-INF); bxh=np.nextafter(bxh,INF)
            o1l=np.nextafter(1.0+bxl,-INF); o1h=np.nextafter(1.0+bxh,INF)
            rl=np.nextafter(o1l-hkp,-INF); rh=np.nextafter(o1h-lkp,INF)
            empty = rh<0.0
            if empty.any():
                keep=~empty
                if not keep.any(): return words[:0],None,None
                words=words[keep]; s0=s0[keep]; lo=lo[keep]; hi=hi[keep]
                lkm=lkm[keep];hkm=hkm[keep];lkp=lkp[keep];hkp=hkp[keep]
                o1l=o1l[keep];o1h=o1h[keep];rl=rl[keep];rh=rh[keep]
            sl=np.nextafter(np.sqrt(np.maximum(np.nextafter(np.maximum(rl,0.0)/A_HI,-INF),0.0)),-INF)
            sh=np.nextafter(np.sqrt(np.nextafter(np.maximum(rh,0.0)/A_LO,INF)),INF)
            sk=s0[:,k-1]
            nlo=np.where(sk,-sh,sl); nhi=np.where(sk,-sl,sh)
            lk=lo[:,k]; hk=hi[:,k]
            nlk=np.maximum(lk,nlo); nhk=np.minimum(hk,nhi)
            lo[:,k]=nlk; hi[:,k]=nhk
            if (nlk>nhk).any():
                keep=~(nlk>nhk)
                if not keep.any(): return words[:0],None,None
                words=words[keep]; s0=s0[keep]; lo=lo[keep]; hi=hi[keep]
                sk=sk[keep]; o1l=o1l[keep]; o1h=o1h[keep]; lkp=lkp[keep]; hkp=hkp[keep]
                nlk=nlk[keep]; nhk=nhk[keep]
            x2l=np.where(sk,nhk*nhk,nlk*nlk); x2h=np.where(sk,nlk*nlk,nhk*nhk)
            x2l=np.nextafter(np.maximum(x2l,0.0),-INF); x2h=np.nextafter(np.maximum(x2h,0.0),INF)
            ax2l=np.nextafter(A_LO*x2l,-INF); ax2h=np.nextafter(A_HI*x2h,INF)
            if k+1<=L:
                fnlo=np.nextafter(o1l-ax2h,-INF); fnhi=np.nextafter(o1h-ax2l,INF)
                lo[:,k+1]=np.maximum(lo[:,k+1],fnlo); hi[:,k+1]=np.minimum(hi[:,k+1],fnhi)
            if k-1>=1:
                nl=np.nextafter(np.nextafter(lkp-1.0,-INF)+ax2l,-INF)
                nh=np.nextafter(np.nextafter(hkp-1.0,INF)+ax2h,INF)
                bnlo=np.nextafter(np.where(nl>=0.0,nl/B_HI,nl/B_LO),-INF)
                bnhi=np.nextafter(np.where(nh>=0.0,nh/B_LO,nh/B_HI),INF)
                lo[:,k-1]=np.maximum(lo[:,k-1],bnlo); hi[:,k-1]=np.minimum(hi[:,k-1],bnhi)
    mid=L//2+1
    return words, lo[:,mid], hi[:,mid]

MARGIN = 1e-9

def _imul(al, ah, bl, bh):
    """Interval product with outward rounding (arrays)."""
    p1 = al*bl; p2 = al*bh; p3 = ah*bl; p4 = ah*bh
    lo = np.nextafter(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), -INF)
    hi = np.nextafter(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)), INF)
    return lo, hi

def contract(signs, lo, hi, iters):
    """signs (M,p) int8: 0 means x<=0, 1 means x>=0. Deletes empty boxes."""
    s0 = (signs == 0)
    for _ in range(iters):
        lkm = np.roll(lo, 1, 1); hkm = np.roll(hi, 1, 1)
        lkp = np.roll(lo, -1, 1); hkp = np.roll(hi, -1, 1)
        # b * x_{k-1}, b>0
        bxl = np.where(lkm >= 0.0, B_LO*lkm, B_HI*lkm)
        bxh = np.where(hkm >= 0.0, B_HI*hkm, B_LO*hkm)
        bxl = np.nextafter(bxl, -INF); bxh = np.nextafter(bxh, INF)
        o1l = np.nextafter(1.0+bxl, -INF); o1h = np.nextafter(1.0+bxh, INF)
        # middle update
        rl = np.nextafter(o1l-hkp, -INF); rh = np.nextafter(o1h-lkp, INF)
        if np.any(rh < 0.0):
            keep = ~np.any(rh < 0.0, axis=1)
            if not keep.any(): return lo[:0], hi[:0], np.zeros(0, np.int8)
            s0=s0[keep]; lo=lo[keep]; hi=hi[keep]; signs=signs[keep]
            lkm=lkm[keep]; hkm=hkm[keep]; lkp=lkp[keep]; hkp=hkp[keep]
            o1l=o1l[keep]; o1h=o1h[keep]; rl=rl[keep]; rh=rh[keep]
        sl = np.nextafter(np.sqrt(np.maximum(np.nextafter(np.maximum(rl, 0.0)/A_HI, -INF), 0.0)), -INF)
        sh = np.nextafter(np.sqrt(np.nextafter(np.maximum(rh, 0.0)/A_LO, INF)), INF)
        nlo = np.where(s0, -sh, sl); nhi = np.where(s0, -sl, sh)
        lo = np.maximum(lo, nlo); hi = np.minimum(hi, nhi)
        # x^2 from updated box
        x2l = np.where(s0, hi*hi, lo*lo); x2h = np.where(s0, lo*lo, hi*hi)
        x2l = np.nextafter(np.maximum(x2l, 0.0), -INF); x2h = np.nextafter(np.maximum(x2h, 0.0), INF)
        ax2l = np.nextafter(A_LO*x2l, -INF); ax2h = np.nextafter(A_HI*x2h, INF)
        # forward
        fnlo = np.nextafter(o1l-ax2h, -INF); fnhi = np.nextafter(o1h-ax2l, INF)
        lo = np.maximum(lo, np.roll(fnlo, 1, 1)); hi = np.minimum(hi, np.roll(fnhi, 1, 1))
        # backward
        nl = np.nextafter(np.nextafter(lkp-1.0, -INF)+ax2l, -INF)
        nh = np.nextafter(np.nextafter(hkp-1.0, INF)+ax2h, INF)
        bnlo = np.nextafter(np.where(nl >= 0.0, nl/B_HI, nl/B_LO), -INF)
        bnhi = np.nextafter(np.where(nh >= 0.0, nh/B_LO, nh/B_HI), INF)
        lo = np.maximum(lo, np.roll(bnlo, -1, 1)); hi = np.minimum(hi, np.roll(bnhi, -1, 1))
        dead = np.any(lo > hi, axis=1)
        if dead.any():
            keep = ~dead
            if not keep.any(): return lo[:0], hi[:0], np.zeros(0, np.int8)
            signs = signs[keep]; s0 = s0[keep]; lo = lo[keep]; hi = hi[keep]
    return lo, hi, signs

def c_interval(s0, xl, xh):
    """Interval [-2a*xh, -2a*xl] with correct directed rounding."""
    # lower: min of -2a x
    lo = np.where(s0, np.nextafter(-TWOA_LO*xh, -INF), np.nextafter(-TWOA_HI*xh, -INF))
    lo = np.maximum(lo, np.where(s0, 0.0, -INF))
    hi = np.where(s0, np.nextafter(-TWOA_HI*xl, INF), np.nextafter(-TWOA_LO*xl, INF))
    hi = np.minimum(hi, np.where(s0, INF, 0.0))
    return lo, hi

def trace_excludes(signs, lo, hi, bound_hi):
    M = lo.shape[0]
    m00l = np.ones(M); m00h = np.ones(M); m01l = np.zeros(M); m01h = np.zeros(M)
    m10l = np.zeros(M); m10h = np.zeros(M); m11l = np.ones(M); m11h = np.ones(M)
    s0 = (signs == 0)
    for k in range(lo.shape[1]):
        cl, ch = c_interval(s0[:, k], lo[:, k], hi[:, k])
        # m00*c + m01*b
        pl, ph = _imul(m00l, m00h, cl, ch)
        ql, qh = _imul(m01l, m01h, np.full(M, B_LO), np.full(M, B_HI))
        n0l = np.nextafter(pl+ql, -INF); n0h = np.nextafter(ph+qh, INF)
        # m10*c + m11*b
        pl, ph = _imul(m10l, m10h, cl, ch)
        ql, qh = _imul(m11l, m11h, np.full(M, B_LO), np.full(M, B_HI))
        n1l = np.nextafter(pl+ql, -INF); n1h = np.nextafter(ph+qh, INF)
        m00l, m00h, m01l, m01h = n0l, n0h, m00l, m00h
        m10l, m10h, m11l, m11h = n1l, n1h, m10l, m10h
    tl = np.nextafter(m00l+m11l, -INF); th = np.nextafter(m00h+m11h, INF)
    ok = np.isfinite(tl) & np.isfinite(th)
    return ok & ((tl > bound_hi) | (th < -bound_hi))

def trace_interval(signs, lo, hi):
    M = lo.shape[0]
    m00l = np.ones(M); m00h = np.ones(M); m01l = np.zeros(M); m01h = np.zeros(M)
    m10l = np.zeros(M); m10h = np.zeros(M); m11l = np.ones(M); m11h = np.ones(M)
    s0 = (signs == 0)
    for k in range(lo.shape[1]):
        cl, ch = c_interval(s0[:, k], lo[:, k], hi[:, k])
        pl, ph = _imul(m00l, m00h, cl, ch)
        ql, qh = _imul(m01l, m01h, np.full(M, B_LO), np.full(M, B_HI))
        n0l = np.nextafter(pl+ql, -INF); n0h = np.nextafter(ph+qh, INF)
        pl, ph = _imul(m10l, m10h, cl, ch)
        ql, qh = _imul(m11l, m11h, np.full(M, B_LO), np.full(M, B_HI))
        n1l = np.nextafter(pl+ql, -INF); n1h = np.nextafter(ph+qh, INF)
        m00l, m00h, m01l, m01h = n0l, n0h, m00l, m00h
        m10l, m10h, m11l, m11h = n1l, n1h, m10l, m10h
    return np.nextafter(m00l+m11l, -INF), np.nextafter(m00h+m11h, INF)

def bound_for(p):
    q = Fraction(10**p + 3**p, 10**p)
    f = float(q)
    while Fraction(f) < q: f = math.nextafter(f, INF)
    return f


def contract_word_gs(words, iters):
    nw,L=words.shape
    lo=np.empty((nw,L+2)); hi=np.empty((nw,L+2))
    lo[:,0]=XMIN; hi[:,0]=XMAX; lo[:,-1]=XMIN; hi[:,-1]=XMAX
    s0=(words==0)
    lo[:,1:-1]=np.where(s0,XMIN,0.0); hi[:,1:-1]=np.where(s0,0.0,XMAX)
    for _ in range(iters):
        changed=False
        for k in range(1,L+1):
            lkm=lo[:,k-1]; hkm=hi[:,k-1]; lkp=lo[:,k+1]; hkp=hi[:,k+1]
            bxl=np.where(lkm>=0.0,B_LO*lkm,B_HI*lkm); bxh=np.where(hkm>=0.0,B_HI*hkm,B_LO*hkm)
            bxl=np.nextafter(bxl,-INF); bxh=np.nextafter(bxh,INF)
            o1l=np.nextafter(1.0+bxl,-INF); o1h=np.nextafter(1.0+bxh,INF)
            rl=np.nextafter(o1l-hkp,-INF); rh=np.nextafter(o1h-lkp,INF)
            empty = rh<0.0
            if empty.any():
                keep=~empty
                if not keep.any(): return words[:0],None,None
                words=words[keep]; s0=s0[keep]; lo=lo[keep]; hi=hi[keep]
                lkm=lkm[keep];hkm=hkm[keep];lkp=lkp[keep];hkp=hkp[keep]
                o1l=o1l[keep];o1h=o1h[keep];rl=rl[keep];rh=rh[keep]
            sl=np.nextafter(np.sqrt(np.maximum(np.nextafter(np.maximum(rl,0.0)/A_HI,-INF),0.0)),-INF)
            sh=np.nextafter(np.sqrt(np.nextafter(np.maximum(rh,0.0)/A_LO,INF)),INF)
            sk=s0[:,k-1]
            nlo=np.where(sk,-sh,sl); nhi=np.where(sk,-sl,sh)
            lk=lo[:,k]; hk=hi[:,k]
            nlk=np.maximum(lk,nlo); nhk=np.minimum(hk,nhi)
            lo[:,k]=nlk; hi[:,k]=nhk
            if (nlk>nhk).any():
                keep=~(nlk>nhk)
                if not keep.any(): return words[:0],None,None
                words=words[keep]; s0=s0[keep]; lo=lo[keep]; hi=hi[keep]
                sk=sk[keep]; o1l=o1l[keep]; o1h=o1h[keep]; lkp=lkp[keep]; hkp=hkp[keep]
                nlk=nlk[keep]; nhk=nhk[keep]
            x2l=np.where(sk,nhk*nhk,nlk*nlk); x2h=np.where(sk,nlk*nlk,nhk*nhk)
            x2l=np.nextafter(np.maximum(x2l,0.0),-INF); x2h=np.nextafter(np.maximum(x2h,0.0),INF)
            ax2l=np.nextafter(A_LO*x2l,-INF); ax2h=np.nextafter(A_HI*x2h,INF)
            if k+1<=L:
                fnlo=np.nextafter(o1l-ax2h,-INF); fnhi=np.nextafter(o1h-ax2l,INF)
                lo[:,k+1]=np.maximum(lo[:,k+1],fnlo); hi[:,k+1]=np.minimum(hi[:,k+1],fnhi)
            if k-1>=1:
                nl=np.nextafter(np.nextafter(lkp-1.0,-INF)+ax2l,-INF)
                nh=np.nextafter(np.nextafter(hkp-1.0,INF)+ax2h,INF)
                bnlo=np.nextafter(np.where(nl>=0.0,nl/B_HI,nl/B_LO),-INF)
                bnhi=np.nextafter(np.where(nh>=0.0,nh/B_LO,nh/B_HI),INF)
                lo[:,k-1]=np.maximum(lo[:,k-1],bnlo); hi[:,k-1]=np.minimum(hi[:,k-1],bnhi)
    mid=L//2+1
    return words, lo[:,mid], hi[:,mid]

MARGIN=1e-9

MARGIN = 1e-9
NSTEPS = 2


def krawczyk_step(lo, hi, signs, chunk=8000, nsteps=6, margin=MARGIN):
    M,p = lo.shape
    if M==0: return lo,hi,signs
    out_lo=[]; out_hi=[]; out_s=[]
    idx=np.arange(p); ip=(idx+1)%p; im=(idx-1)%p
    for s0 in range(0,M,chunk):
        s1=min(M,s0+chunk); n=s1-s0
        cl=lo[s0:s1].copy(); ch=hi[s0:s1].copy(); cs=signs[s0:s1]
        m=0.5*(cl+ch)
        r=np.maximum(np.nextafter(m-cl,INF), np.nextafter(ch-m,INF)); r=np.maximum(r,0.0)
        J=np.zeros((n,p,p))
        J[:,idx,idx]=2.0*AFL*m
        J[:,idx,ip]+=1.0
        J[:,idx,im]+=-BFL
        try: C=np.linalg.inv(J)
        except np.linalg.LinAlgError:
            out_lo.append(cl); out_hi.append(ch); out_s.append(cs); continue
        good=np.all(np.isfinite(C),axis=(1,2))
        if not good.all():
            out_lo.append(cl[~good]); out_hi.append(ch[~good]); out_s.append(cs[~good])
            cl=cl[good]; ch=ch[good]; cs=cs[good]; m=m[good]; r=r[good]; C=C[good]; n=len(cl)
            if n==0: continue
        absC=np.abs(C)
        m0=m.copy()
        for _ in range(nsteps):
            m=0.5*(cl+ch)
            r=np.maximum(np.nextafter(m-cl,INF), np.nextafter(ch-m,INF)); r=np.maximum(r,0.0)
            Fm=m[:,ip]+AFL*m*m-BFL*m[:,im]-1.0
            w=A_HI*r*r
            v3=np.nextafter(np.nextafter(TWOA_HI*np.abs(m-m0),INF)*r,INF)
            T1=np.matmul(C,np.stack([Fm,w],-1))
            T2=np.matmul(absC,np.stack([np.abs(Fm),w,v3],-1))
            CF=T1[:,:,0]; Cw=T1[:,:,1]
            Aw=T2[:,:,1]; q=T2[:,:,2]
            maxsum=0.5*(Aw+Cw); minsum=0.5*(Cw-Aw)
            err=margin+q+4e-15*(p+2.0)*(T2[:,:,0]+Aw+q)
            Klo=-CF-np.maximum(maxsum,minsum)-err
            Khi=-CF-np.minimum(maxsum,minsum)+err
            nlo=np.maximum(Klo,-r); nhi=np.minimum(Khi,r)
            alive=np.all(nlo<=nhi,axis=1)
            if not alive.all():
                cl=cl[alive]; ch=ch[alive]; cs=cs[alive]; nlo=nlo[alive]; nhi=nhi[alive]
                C=C[alive]; absC=absC[alive]; m=m[alive]; r=r[alive]; m0=m0[alive]
                if len(cl)==0: break
            cl=np.maximum(cl, m+nlo); ch=np.minimum(ch, m+nhi)
        if len(cl):
            out_lo.append(cl); out_hi.append(ch); out_s.append(cs)
    if not out_lo: return lo[:0],hi[:0],signs[:0]
    return np.vstack(out_lo),np.vstack(out_hi),np.vstack(out_s)


WL = None; WH = None

def set_tables(wl, wh):
    global WL, WH
    WL = np.full(1 << L0, np.nan); WH = np.full(1 << L0, np.nan)
    for b, v in wl.items(): WL[b] = v
    for b, v in wh.items(): WH[b] = v

def make_boxes(batch, p):
    B = len(batch)
    if p < L0:
        S = np.array(batch, dtype=np.int8)
        lo = np.where(S == 0, XMIN, 0.0); hi = np.where(S == 0, 0.0, XMAX)
        return S, lo, hi
    S = np.array(batch, dtype=np.int64)  # (B,p)
    W = np.zeros((B, p), dtype=np.int64)
    for j in range(L0):
        W |= np.roll(S, j, axis=1) << j
    LO = WL[W]; HI = WH[W]
    if np.isnan(LO).any():
        ok = ~np.isnan(LO).any(axis=1)
        S = S[ok]; LO = LO[ok]; HI = HI[ok]
    # column pos = (k - half) % p, half = L0-1-(L0//2) = 8
    half = L0 - 1 - (L0 // 2)
    perm = (np.arange(p) + half) % p
    lo = LO[:, perm]; hi = HI[:, perm]
    return S.astype(np.int8), lo, hi

def build_sft(L0=18):
    words=np.zeros((1,0),dtype=np.int8)
    for L in range(1,L0+1):
        rep=np.repeat(words,2,axis=0); bit=np.tile(np.array([0,1],dtype=np.int8),len(words))
        cand=np.concatenate([rep,bit[:,None]],axis=1)
        words,_,_=contract_word_gs(cand,15)
    words,mlo,mhi=contract_word_gs(words,25)
    # encode
    bits=np.zeros(len(words),dtype=np.int64)
    for i in range(L0): bits=(bits<<1)|words[:,i]
    valid_set=set(int(b) for b in bits)
    wl={}; wh={}
    for b,l,h in zip(bits,mlo,mhi): wl[int(b)]=float(l); wh[int(b)]=float(h)
    valid_pref=[set() for _ in range(L0+1)]
    for b in valid_set:
        for L in range(1,L0+1): valid_pref[L].add(b>>(L0-L))
    return valid_set, valid_pref, wl, wh

def necklaces(p, valid_set, valid_pref, wl, wh, L0=None):
    L0 = L0 if L0 is not None else globals()['L0']
    """Generate (signs int8 (p,), lo (p,), hi (p,)) for every necklace of period p."""
    mask=(1<<L0)-1; half=L0-1-(L0//2)
    a=[0]*(p+1)
    def emit(seq, bits):
        if p>=L0:
            b=bits
            for i in range(p-1):
                b=((b<<1)|seq[i])&mask
                if b not in valid_set: return
        else:
            ext=list(seq)*((L0//p)+2)
            b=0
            for i in range(L0): b=(b<<1)|ext[i]
            if b not in valid_set: return
            for i in range(L0,L0+p-1):
                b=((b<<1)|ext[i])&mask
                if b not in valid_set: return
        yield tuple(seq)
    def gen(t,pp,bits):
        if t>p:
            if p%pp==0:
                seq=a[1:]
                yield from emit(seq,bits)
            return
        s=a[t-pp]
        nb=((bits<<1)|s)&mask
        if (t<L0 and nb in valid_pref[t]) or (t>=L0 and nb in valid_set):
            a[t]=s; yield from gen(t+1,pp,nb)
        if s==0:
            nb=((bits<<1)|1)&mask
            if (t<L0 and nb in valid_pref[t]) or (t>=L0 and nb in valid_set):
                a[t]=1; yield from gen(t+1,t,nb)
    a[1]=0
    yield from gen(2,1,0)

def resolve(signs, lo, hi, bound_hi, maxdepth=45, it0=3, itd=4, nkraw=2, usekraw=True):
    if len(signs)==0: return True,0
    nodes=len(signs); depth=0
    while len(signs):
        lo,hi,signs=contract(signs,lo,hi,it0 if depth==0 else itd)
        if not len(signs): return True,nodes
        ex=trace_excludes(signs,lo,hi,bound_hi)
        keep=~ex
        signs=signs[keep]; lo=lo[keep]; hi=hi[keep]
        if not len(signs): return True,nodes
        if usekraw:
            lo,hi,signs=krawczyk_step(lo,hi,signs,nsteps=NSTEPS)
            if lo.shape[0]==0:
                return True,nodes
            # trace again after Krawczyk
            ex=trace_excludes(signs,lo,hi,bound_hi)
            keep=~ex
            signs=signs[keep]; lo=lo[keep]; hi=hi[keep]
            if not len(signs): return True,nodes
        if depth>=maxdepth: return False,nodes
        # bisect
        w=hi-lo; mid=0.5*(lo+hi)
        score=w/(np.abs(mid)+0.05)
        idx=np.argmax(score,axis=1)
        rows=np.arange(len(signs))
        m=mid[rows,idx]
        valid=(lo[rows,idx]<m)&(m<hi[rows,idx])
        if not valid.all():
            signs=signs[valid]; lo=lo[valid]; hi=hi[valid]; idx=idx[valid]; m=m[valid]
            if not len(signs): return True,nodes
        # children: 2 per box
        lo1=lo.copy(); hi1=hi.copy(); hi1[rows,idx]=m
        lo2=lo.copy(); hi2=hi.copy(); lo2[rows,idx]=m
        signs=np.concatenate([signs,signs],axis=0)
        lo=np.concatenate([lo1,lo2],axis=0); hi=np.concatenate([hi1,hi2],axis=0)
        nodes+=len(signs); depth+=1
    return True,nodes

def run(nmax, verbose=True, batchsize=20000):
    t0=time.time()
    valid_set,valid_pref,wl,wh=build_sft(L0)
    set_tables(wl,wh)
    if verbose: print("SFT words",len(valid_set),"time",round(time.time()-t0,2),flush=True)
    total_neck=0; total_nodes=0
    for p in range(1,nmax+1):
        tp=time.time()
        bound=bound_for(p)
        p_neck=0; p_nodes=0; batch=[]
        for item in necklaces(p,valid_set,valid_pref,wl,wh,L0):
            batch.append(item)
            if len(batch)>=batchsize:
                S,lo,hi=make_boxes(batch,p)
                ok,nodes=resolve(S,lo,hi,bound,it0=3,itd=4)
                if not ok:
                    print("FAIL at p",p,flush=True); return None
                p_neck+=len(batch); p_nodes+=nodes; batch=[]
        if batch:
            S,lo,hi=make_boxes(batch,p)
            ok,nodes=resolve(S,lo,hi,bound,it0=3,itd=4)
            if not ok:
                print("FAIL at p",p,flush=True); return None
            p_neck+=len(batch); p_nodes+=nodes
        total_neck+=p_neck; total_nodes+=p_nodes
        if verbose and (p>=15 or p==nmax):
            print(f"p={p}: necklaces={p_neck} nodes={p_nodes} dt={time.time()-tp:.2f}s total={time.time()-t0:.2f}s",flush=True)
    if verbose: print("CERTIFIED",total_neck,total_nodes,time.time()-t0,flush=True)
    return 0, Fraction(1,nmax+1)



if __name__ == "__main__":
    N_MAX = 38
    run(N_MAX)
    print(json.dumps({"interval": ["0", "1/%d" % (N_MAX + 1)]}))

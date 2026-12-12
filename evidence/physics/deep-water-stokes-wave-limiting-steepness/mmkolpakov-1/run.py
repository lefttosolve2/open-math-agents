#!/usr/bin/env python3
"""Certified enclosure of the steepness H/lambda of the extreme Stokes wave on deep water.

Prints, on its last line, {"interval": ["a", "b"]} with exact decimal endpoints a < H/lambda < b.
Only numpy and mpmath are used; every floating-point operation is enclosed by outward rounding
(see README.md for the mathematics: Nekrasov's equation for f = sin(theta)/I, a contraction in the
weighted space ||phi|| = sup s^(3/4)|phi(s)|, and the formula for H/lambda).
Progress goes to standard error.
"""
# ---------------------------------------------------------------------------
# Part A. Interval arithmetic on numpy float64 arrays.
# Every elementary operation (+ - * /, sqrt) of IEEE 754 binary64 is correctly
# rounded to nearest, so the exact result lies within one unit in the last place
# of the computed one; widening the computed bound by one ulp with nextafter
# therefore gives a rigorous enclosure.  Transcendental functions are built
# only from these operations (series with explicit remainder bounds).
# ---------------------------------------------------------------------------
import math
import numpy as np
from fractions import Fraction
INF = np.inf
def dn(x): return np.nextafter(x, -INF)
def up(x): return np.nextafter(x, INF)
# The bounds need IEEE 754 gradual underflow: stop if the floating-point environment flushes
# subnormal results or operands to zero.
if not (np.float64(2.2250738585072014e-308) * np.float64(0.5) > 0.0 and np.float64(1e-310) * np.float64(1.0) > 0.0):
    raise SystemExit('subnormal numbers are flushed to zero in this environment: the bounds would not be rigorous')

class I:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=float)
        self.hi = np.asarray(lo if hi is None else hi, dtype=float)
    def __repr__(self): return 'I(%r, %r)' % (self.lo, self.hi)
    def __getitem__(self, k): return I(self.lo[k], self.hi[k])
    @property
    def shape(self): return np.broadcast(self.lo, self.hi).shape
    def mag(self): return np.maximum(np.abs(self.lo), np.abs(self.hi))
    def mig(self): return np.where((self.lo > 0) | (self.hi < 0), np.minimum(np.abs(self.lo), np.abs(self.hi)), 0.0)
    def __add__(a, b):
        b = cv(b); return I(dn(a.lo + b.lo), up(a.hi + b.hi))
    __radd__ = __add__
    def __neg__(a): return I(-a.hi, -a.lo)
    def __sub__(a, b):
        b = cv(b); return I(dn(a.lo - b.hi), up(a.hi - b.lo))
    def __rsub__(a, b): return cv(b) - a
    def __mul__(a, b):
        b = cv(b)
        p1 = a.lo * b.lo; p2 = a.lo * b.hi; p3 = a.hi * b.lo; p4 = a.hi * b.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return I(dn(lo), up(hi))
    __rmul__ = __mul__
    def recip(a):
        if not np.all((a.lo > 0) | (a.hi < 0)): raise ZeroDivisionError('interval contains 0')
        return I(dn(1.0 / a.hi), up(1.0 / a.lo))
    def __truediv__(a, b):
        b = cv(b)
        # division by an exact positive float is done directly (tighter)
        return a * b.recip() if not _exact_pos(b) else I(dn(np.minimum(a.lo / b.lo, a.lo / b.hi)), up(np.maximum(a.hi / b.lo, a.hi / b.hi)))
    def __rtruediv__(a, b): return cv(b) * a.recip()
    def sqr(a):
        m = a.mig(); M = a.mag()
        return I(dn(m * m), up(M * M))
    def __or__(a, b):  # hull
        b = cv(b); return I(np.minimum(a.lo, b.lo), np.maximum(a.hi, b.hi))
    def width(self): return up(self.hi - self.lo)

def _exact_pos(b):
    return bool(np.all(b.lo == b.hi) and np.all(b.lo > 0))

def cv(x):
    if isinstance(x, I): return x
    if isinstance(x, (int, np.integer)):
        if abs(int(x)) > 2**53: raise ValueError('integer too large')
        return I(float(x))
    if isinstance(x, float):
        return I(x)
    if isinstance(x, Fraction):
        return frac(x)
    raise TypeError('only exact constants may enter interval arithmetic: %r' % (x,))

def frac(q):
    """Enclosure of an exact rational number."""
    q = Fraction(q)
    f = float(q)  # nearest (Python's int/int division is correctly rounded)
    lo = f if Fraction(f) <= q else float(dn(f))
    hi = f if Fraction(f) >= q else float(up(f))
    return I(lo, hi)

def sqrt(a):
    if np.any(a.lo < 0): raise ValueError('sqrt of negative')
    return I(np.maximum(dn(np.sqrt(a.lo)), 0.0), up(np.sqrt(a.hi)))

def hull_scalar(a):
    return float(np.min(a.lo)), float(np.max(a.hi))

def fsum_bound(a):
    """Enclosure of the sum of all entries of interval array a (rigorous)."""
    lo = a.lo.ravel(); hi = a.hi.ravel(); n = lo.size
    # Kahan-free: use math.fsum on exact floats -> correctly rounded sum, then widen by 1 ulp
    return I(float(dn(math.fsum(lo))), float(up(math.fsum(hi))))

def cumsum_bound(a, axis):
    """Enclosure of cumulative sums along axis.  Recursive summation of n terms
    has error <= gamma_{n} * sum|x_i| with gamma_n = n u/(1-n u), u = 2^-53."""
    n = a.lo.shape[axis]
    u = 2.0 ** -53
    g = n * u / (1 - n * u) * 2.0
    slo = np.cumsum(a.lo, axis=axis); shi = np.cumsum(a.hi, axis=axis)
    alo = np.cumsum(np.abs(a.lo), axis=axis); ahi = np.cumsum(np.abs(a.hi), axis=axis)
    elo = up(up(g * alo) * 1.0000001); ehi = up(up(g * ahi) * 1.0000001)
    return I(dn(slo - elo), up(shi + ehi))

# ---------------------------------------------------------------------------
# Part B. Rigorous elementary functions on interval arrays.
# Constants pi and log 2 are taken from mpmath's interval arithmetic (mpmath.iv,
# 200 bits) and rounded outward to binary64.
# exp, log, sin, cos: range reduction with interval constants, Taylor/atanh
# series evaluated in interval arithmetic, explicit bound for the series tail.
# ---------------------------------------------------------------------------
import mpmath
def _const(x):
    a, b = x.a, x.b
    lo = float(a); hi = float(b)
    if mpmath.mpf(lo) > a: lo = float(dn(lo))
    if mpmath.mpf(hi) < b: hi = float(up(hi))
    return I(lo, hi)
mpmath.iv.prec = 200
PI = _const(mpmath.iv.pi)
LN2 = _const(mpmath.iv.log(2))
SQRT3 = _const(mpmath.iv.sqrt(3))
PIO2 = PI * 0.5
TWOPI = PI * 2.0
assert PI.lo < PI.hi and LN2.lo < LN2.hi

def _exp_pt(x, upper):
    """exp of a float array x, lower (upper=False) or upper bound."""
    x = np.asarray(x, float)
    if np.any(x > 700) or np.any(x < -700): raise OverflowError('exp argument out of range')
    n = np.rint(x / 0.6931471805599453)
    r = I(x) - LN2 * I(n)                     # |r| <= 0.3466 + tiny
    assert np.all(np.abs(r.lo) < 0.35) and np.all(np.abs(r.hi) < 0.35)
    K = 22
    s = I(1.0)
    for k in range(K, 0, -1):                 # Horner: 1 + r/1 (1 + r/2 (1 + ...))
        s = 1.0 + (r * s) / float(k)
    # |r|^{K+1}/(K+1)! e^{|r|} with |r| <= 7/20 and e^{7/20} <= 3/2, as an exact rational rounded up
    tail = frac(Fraction(7, 20) ** (K + 1) / math.factorial(K + 1) * Fraction(3, 2)).hi
    s = I(dn(s.lo - tail), up(s.hi + tail))
    v = np.ldexp(s.hi if upper else s.lo, n.astype(int))
    return v

def exp(a):
    a = cv(a)
    return I(_exp_pt(a.lo, False), _exp_pt(a.hi, True))

_INV_SQRT2 = 0.7071067811865476
def _log_pt(x, upper):
    x = np.asarray(x, float)
    if np.any(x <= 0): raise ValueError('log of nonpositive')
    m, e = np.frexp(x)                         # x = m 2^e exactly, m in [0.5,1)
    small = m < _INV_SQRT2
    m = np.where(small, m * 2.0, m); e = np.where(small, e - 1, e)   # m in [0.7071, 1.4143)
    M = I(m)
    y = (M - 1.0) / (M + 1.0)                  # |y| <= 0.1716
    y2 = y.sqr()
    K = 20
    s = I(0.0)
    for k in range(K, -1, -1):
        s = s * y2 + I(1.0) / float(2 * k + 1)
    s = y * s * 2.0
    # |y| <= (sqrt2-1)/(sqrt2+1) < 17158/100000; tail of 2 sum y^{2k+1}/(2k+1) beyond k = K
    ym = Fraction(17158, 100000)
    assert np.all(np.abs(y.lo) < 0.17158) and np.all(np.abs(y.hi) < 0.17158)
    tail = frac(2 * ym ** (2 * K + 3) / ((2 * K + 3) * (1 - ym * ym))).hi
    s = I(dn(s.lo - tail), up(s.hi + tail))
    r = s + LN2 * I(e.astype(float))
    return r.hi if upper else r.lo

def log(a):
    a = cv(a)
    return I(_log_pt(a.lo, False), _log_pt(a.hi, True))

def _sincos_reduced(r):
    """sin and cos of interval r with |r| <= 0.80 (Taylor, Horner, tail bound)."""
    r2 = r.sqr()
    K = 14
    s = I(1.0); c = I(1.0)
    for k in range(K, 0, -1):
        s = 1.0 - (r2 * s) / float((2 * k) * (2 * k + 1))
        c = 1.0 - (r2 * c) / float((2 * k - 1) * (2 * k))
    s = r * s
    # remainders r^{2K+3}/(2K+3)! (sin) and r^{2K+2}/(2K+2)! (cos), |r| <= 4/5: both <= (4/5)^{2K+1}/(2K+1)!
    tail = frac(Fraction(4, 5) ** (2 * K + 1) / math.factorial(2 * K + 1)).hi
    s = I(dn(s.lo - tail), up(s.hi + tail)); c = I(dn(c.lo - tail), up(c.hi + tail))
    return s, c

def sincos_thin(x):
    """sin, cos of float array x (|x| < 1e4), as intervals."""
    x = np.asarray(x, float)
    assert np.all(np.abs(x) < 1e4)
    k = np.rint(x / 1.5707963267948966)
    r = I(x) - PIO2 * I(k)
    assert np.all(np.abs(r.lo) <= 0.80) and np.all(np.abs(r.hi) <= 0.80)
    s, c = _sincos_reduced(r)
    q = np.mod(k, 4).astype(int)
    # sin(r + q pi/2), cos(r + q pi/2)
    S = I(np.select([q == 0, q == 1, q == 2, q == 3], [s.lo, c.lo, -s.hi, -c.hi]),
          np.select([q == 0, q == 1, q == 2, q == 3], [s.hi, c.hi, -s.lo, -c.lo]))
    C = I(np.select([q == 0, q == 1, q == 2, q == 3], [c.lo, -s.hi, -c.hi, s.lo]),
          np.select([q == 0, q == 1, q == 2, q == 3], [c.hi, -s.lo, -c.lo, s.hi]))
    return S, C

def sincos(a):
    """sin, cos of an interval array: value at the float midpoint, widened by the
    radius (both functions are 1-Lipschitz); clipped to [-1, 1]."""
    a = cv(a)
    mid = 0.5 * a.lo + 0.5 * a.hi
    rad = up(np.maximum(up(a.hi - mid), up(mid - a.lo)))
    S, C = sincos_thin(mid)
    S = I(np.maximum(dn(S.lo - rad), -1.0), np.minimum(up(S.hi + rad), 1.0))
    C = I(np.maximum(dn(C.lo - rad), -1.0), np.minimum(up(C.hi + rad), 1.0))
    return S, C

def power_pos(a, alpha):
    """a^alpha for a > 0 (alpha an exact float or interval)."""
    return exp(log(a) * alpha)

# ---------------------------------------------------------------------------
# Part C. Taylor jets with interval coefficients: a jet is a list
# [a_0, ..., a_n] of interval arrays, a_k = f^(k)(x)/k!.  Evaluated at a thin
# point x they give Taylor coefficients; evaluated with x an interval (a cell)
# they enclose f^(k)(xi)/k! for every xi in the cell (Lagrange remainder).
# ---------------------------------------------------------------------------
def jzero_like(a0, n): return [a0] + [I(np.zeros_like(a0.lo)) for _ in range(n)]
def jadd(a, b): return [x + y for x, y in zip(a, b)]
def jsub(a, b): return [x - y for x, y in zip(a, b)]
def jscale(a, c): return [x * c for x in a]
def jmul(a, b):
    n = min(len(a), len(b)) - 1
    out = []
    for k in range(n + 1):
        s = a[0] * b[k]
        for j in range(1, k + 1):
            s = s + a[j] * b[k - j]
        out.append(s)
    return out
def jexp(a):
    n = len(a) - 1
    e = [exp(a[0])]
    for k in range(1, n + 1):
        s = a[1] * e[k - 1]
        for j in range(2, k + 1):
            s = s + (a[j] * float(j)) * e[k - j]
        e.append(s / float(k) if k > 1 else s)
    return e
def jlog(a):
    n = len(a) - 1
    l = [log(a[0])]
    for k in range(1, n + 1):
        s = a[k]
        if k > 1:
            t = (l[1] * 1.0) * a[k - 1]
            for j in range(2, k):
                t = t + (l[j] * float(j)) * a[k - j]
            s = s - t / float(k)
        l.append(s / a[0])
    return l
def jsincos(a):
    n = len(a) - 1
    s0, c0 = sincos(a[0])
    S = [s0]; C = [c0]
    for k in range(1, n + 1):
        ss = a[1] * C[k - 1]; cc = a[1] * S[k - 1]
        for j in range(2, k + 1):
            ss = ss + (a[j] * float(j)) * C[k - j]
            cc = cc + (a[j] * float(j)) * S[k - j]
        if k > 1:
            ss = ss / float(k); cc = cc / float(k)
        S.append(ss); C.append(-cc)
    return S, C
def jderiv(a): return [a[k + 1] * float(k + 1) for k in range(len(a) - 1)]

# ---------------------------------------------------------------------------
# Part D. The approximate solution.  h(zeta) = sum_{j,k} c[j][k] (1-zeta)^{alpha_j} zeta^k,
# alpha_j = j*mu (mu a fixed binary64 number close to the first crest exponent),
# G = (1/3) log(1-zeta) + h.  On zeta = e^{is}, 0 < s < pi:
#   (1-e^{is})^alpha e^{iks} = rho^alpha e^{i phi},  rho = 2 sin(s/2), phi = alpha (s-pi)/2 + k s,
#   vbar = Re h = sum c rho^alpha cos phi,  thetabar = (pi-s)/6 - Im h = (pi-s)/6 - sum c rho^alpha sin phi,
#   E = e^{3 Re G} = rho e^{3 vbar},  R = E' - kappa sin(thetabar),  kappa = 2 e^{3 vbar(0)}.
# ---------------------------------------------------------------------------
INVFACT = [frac(Fraction(1, math.factorial(k))) for k in range(40)]
def ansatz_jets(X, n, ALPHA, COEF):
    """Jets of order n at X (interval array, shape (N,)): rho, cos(s/2), vbar, thetabar."""
    half = X * 0.5
    sh, ch = sincos(half)
    pat_s = [sh, ch, -sh, -ch]; pat_c = [ch, -sh, -ch, sh]
    rho = [pat_s[k % 4] * (INVFACT[k] * float(2.0 ** (1 - k))) for k in range(n + 1)]
    chalf = [pat_c[k % 4] * (INVFACT[k] * float(2.0 ** (-k))) for k in range(n + 1)]
    Kc = len(COEF[0]) - 1
    SB = []; CB = []
    for k in range(Kc + 1):
        s_, c_ = sincos(X * float(k)); SB.append(s_); CB.append(c_)
    logrho = None
    v = None; imh = None
    for j, al in enumerate(ALPHA):
        if al == 0.0:
            P = [I(np.ones_like(X.lo))] + [I(np.zeros_like(X.lo)) for _ in range(n)]
        else:
            if logrho is None: logrho = jlog(rho)
            P = jexp(jscale(logrho, al))
        sA, cA = sincos((X - PI) * (al * 0.5))
        Cj = [None] * (n + 1); Sj = [None] * (n + 1)
        for k in range(Kc + 1):
            c = COEF[j][k]
            if c == 0.0: continue
            cphi = cA * CB[k] - sA * SB[k]
            sphi = sA * CB[k] + cA * SB[k]
            dphi = frac(Fraction(al) / 2 + k)
            pw = I(1.0)
            pc = [cphi, -sphi, -cphi, sphi]; ps = [sphi, cphi, -sphi, -cphi]
            for m in range(n + 1):
                fac = pw * INVFACT[m] * c
                tc = pc[m % 4] * fac; ts = ps[m % 4] * fac
                Cj[m] = tc if Cj[m] is None else Cj[m] + tc
                Sj[m] = ts if Sj[m] is None else Sj[m] + ts
                pw = pw * dphi
        vj = jmul(P, Cj); ij = jmul(P, Sj)
        v = vj if v is None else jadd(v, vj)
        imh = ij if imh is None else jadd(imh, ij)
    lin = [(PI - X) / 6.0, I(np.zeros_like(X.lo)) + frac(Fraction(-1, 6))] + [I(np.zeros_like(X.lo)) for _ in range(n - 1)]
    th = jsub(lin[:n + 1], imh)
    return rho, chalf, v, th

def kappa_of(COEF):
    s = I(0.0)
    for c in COEF[0]: s = s + c
    return exp(s * 3.0) * 2.0, s

def residual_jets(X, n, ALPHA, COEF, KAPPA):
    """Jets of order n-1 of R, E, thetabar, vbar at X."""
    rho, chalf, v, th = ansatz_jets(X, n, ALPHA, COEF)
    e3v = jexp(jscale(v, 3.0))
    vp = jderiv(v)
    m = n
    E = jmul(rho, e3v)
    sth, cth = jsincos(th)
    R = jadd(jmul(chalf, e3v)[:m], jscale(jmul(jmul(rho, vp), e3v), 3.0))
    R = jsub(R, jscale(sth[:m], KAPPA))
    return R, E, th, v, sth, cth

# ---------------------------------------------------------------------------
# Part E. Bounds on the Bernoulli residual R(s) = E'(s) - kappa sin(thetabar(s)).
#  (a) s in (0, s0]:  R(s) = F(s, s^mu) with F analytic in (s, sigma) on the polydisc
#      |s|,|sigma| <= r0, F(0,0) = 0 (definition of kappa); |F| <= M there gives
#      |R(s)| <= |F_s| s + |F_sigma| s^mu + M t^2/(1-t),  t = max(s, s^mu)/r0.
#  (b) s in [s0, pi]: Taylor models of degree d on a geometric grid of cells.
# ---------------------------------------------------------------------------
def cosh_(x): e = exp(x); return (e + e.recip()) * 0.5
def sinh_(x): e = exp(x); return (e - e.recip()) * 0.5
def absI(x): return I(x.mig(), x.mag())
def maxI(*xs):
    lo = xs[0].lo; hi = xs[0].hi
    for x in xs[1:]: lo = np.maximum(lo, x.lo); hi = np.maximum(hi, x.hi)
    return I(lo, hi)

def small_s_data(ALPHA, COEF, KAPPA, V0, s0, r0):
    """Constants for s in (0, s0]: Dv, Dth (bounds of |vbar - vbar(0)|, |thetabar - pi/6|),
    and the polynomial-type bound Rhat(s) for |R(s)|, returned as a function."""
    mu = ALPHA[1]
    Kc = len(COEF[0]) - 1
    S0 = I(s0)
    a0 = [abs(c) for c in COEF[0]]
    # real s in (0,s0]
    Dv = I(0.0); Dth = S0 / 6.0
    for k in range(Kc + 1):
        Dv = Dv + I(a0[k]) * (S0.sqr() * float(k * k) * 0.5)
        Dth = Dth + I(a0[k]) * (S0 * float(k))
    for j in range(1, len(ALPHA)):
        sj = power_pos(S0, ALPHA[j]); aj = I(0.0)
        for c in COEF[j]: aj = aj + I(abs(c))
        Dv = Dv + aj * sj; Dth = Dth + aj * sj
    # first-order coefficients
    Fs = KAPPA * SQRT3 * 0.5 * (frac(Fraction(1, 6)) + sum((I(COEF[0][k]) * float(k) for k in range(1, Kc + 1)), I(0.0)))
    C1 = sum((I(c) for c in COEF[1]), I(0.0))
    smu, cmu = sincos(PI * (mu * 0.5))
    Fsig = KAPPA * C1 * 0.5 * (cmu * (I(1.0) + mu) * 3.0 - SQRT3 * smu)
    # polydisc bound
    R0 = I(r0)
    eta = sinh_(R0 * 0.5) / (R0 * 0.5) - 1.0
    assert eta.hi < 0.5
    one_m_eta = 1.0 - eta
    dV = I(0.0); W = I(0.0); dT = R0 / 6.0
    for k in range(Kc + 1):
        ck = I(a0[k]); kr = R0 * float(k); ch = cosh_(kr)
        dV = dV + ck * kr * ch
        dT = dT + ck * kr * ch
        W = W + ck * R0 * one_m_eta.recip() * float(k) * kr * ch
    for j in range(1, len(ALPHA)):
        al = ALPHA[j]; rj = R0
        for _ in range(j - 1): rj = rj * R0
        ga = power_pos(one_m_eta, -al); ga1 = power_pos(one_m_eta, -al - 1.0)
        for k, c in enumerate(COEF[j]):
            ck = I(abs(c)); dphi = frac(Fraction(al) / 2 + k); ch = cosh_(dphi * R0)
            dV = dV + rj * ga * ck * ch
            dT = dT + rj * ga * ck * ch
            W = W + rj * ck * (ga * al * cosh_(R0 * 0.5) * ch + R0 * ga1 * dphi * ch)
    M = KAPPA * 0.5 * exp(dV * 3.0) * (cosh_(R0 * 0.5) + W * 3.0) + KAPPA * (cosh_(dT) * 0.5 + SQRT3 * 0.5 * sinh_(dT))
    def Rhat(s):  # upper bound of |R(u)| for 0 < u <= s <= s0 (increasing in s)
        S = I(s); smu_ = power_pos(S, mu)
        t = maxI(S, smu_) / R0
        assert t.hi < 0.5
        return absI(Fs) * S + absI(Fsig) * smu_ + M * t.sqr() / (1.0 - t)
    return dict(Dv=Dv, Dth=Dth, Fs=Fs, Fsig=Fsig, M=M, Rhat=Rhat)

def var_grid(segments, smax_lo, hmax):
    """Edges from segments [(start, ratio), ...] (ratio used from start on), widths capped by hmax,
    last edge = float just above pi."""
    e = [segments[0][0]]; si = 0
    while True:
        while si + 1 < len(segments) and e[-1] >= segments[si + 1][0]: si += 1
        nx = e[-1] * segments[si][1]
        if nx - e[-1] > hmax: nx = e[-1] + hmax
        if nx >= smax_lo: break
        e.append(nx)
    e.append(float(PI.hi))
    return np.array(e)

def geom_grid(s0, q, smax_lo, hmax=None):
    """Cell endpoints s0 = e_0 < e_1 < ... < e_n, e_n = float just above pi:
    geometric with ratio q while the cells are shorter than hmax, then of length hmax."""
    e = [s0]
    while True:
        nx = e[-1] * q
        if hmax is not None and nx - e[-1] > hmax: nx = e[-1] + hmax
        if nx >= smax_lo: break
        e.append(nx)
    e.append(float(PI.hi))
    return np.array(e)

def taylor_bound(X, mid, rad, d, f_center, f_cell):
    """|f| on cells: sum_k |f_k(mid)| rad^k + |f_{d+1}(cell)| rad^{d+1}."""
    Rd = I(rad)
    tot = I(np.zeros_like(rad)); p = I(np.ones_like(rad))
    for k in range(d + 1):
        tot = tot + absI(f_center[k]) * p
        p = p * Rd
    tot = tot + absI(f_cell[d + 1]) * p
    return tot.hi


def residual_centre_hp(mids, ALPHA, COEF, prec=128):
    """R(m) = E'(m) - kappa sin(thetabar(m)) at the float points m, enclosed in mpmath interval arithmetic
    (angles a + k m by the exact recurrence e^{i(a + (k+1) m)} = e^{i(a + k m)} e^{i m})"""
    old = mpmath.iv.prec; mpmath.iv.prec = prec
    try:
        iv = mpmath.iv; PIv = iv.pi
        kap = 2 * iv.exp(3 * sum((iv.mpf(c) for c in COEF[0]), iv.mpf(0)))
        lo = np.empty(len(mids)); hi = np.empty(len(mids))
        for i, m in enumerate(mids):
            M_ = iv.mpf(float(m)); h = M_ / 2
            sh, ch = iv.sin(h), iv.cos(h)
            rho = 2 * sh
            cm, sm = iv.cos(M_), iv.sin(M_)
            v = iv.mpf(0); th = (PIv - M_) / 6; vp = iv.mpf(0)
            lrho = iv.log(rho)
            for j, al in enumerate(ALPHA):
                al = iv.mpf(al)
                ra = iv.exp(al * lrho) if j > 0 else iv.mpf(1)
                ra1 = ra / rho
                a = al * (M_ - PIv) / 2
                c, sn = iv.cos(a), iv.sin(a)                  # angle phi_{j0}
                for k, cf in enumerate(COEF[j]):
                    cf = iv.mpf(cf)
                    v += cf * ra * c
                    th -= cf * ra * sn
                    vp += cf * (al * ra1 * ch * c - ra * (al / 2 + k) * sn)
                    c, sn = c * cm - sn * sm, sn * cm + c * sm     # phi_{j,k+1} = phi_{jk} + m
            e3v = iv.exp(3 * v)
            R = e3v * (ch + 3 * rho * vp) - kap * iv.sin(th)
            lo[i] = float(dn(float(mpmath.mpf(R.a)))); hi[i] = float(up(float(mpmath.mpf(R.b))))
        return I(lo, hi)
    finally:
        mpmath.iv.prec = old

def residual_cells(edges, d, ALPHA, COEF, KAPPA, hp=False):
    lo = edges[:-1]; hi = edges[1:]
    mid = 0.5 * lo + 0.5 * hi
    rad = np.maximum(up(hi - mid), up(mid - lo))
    Xc = I(mid); Xw = I(lo, hi)
    Rc, Ec, thc, vc, sc, cc = residual_jets(Xc, d + 1, ALPHA, COEF, KAPPA)
    Rw, Ew, thw, vw, sw, cw = residual_jets(Xw, d + 2, ALPHA, COEF, KAPPA)
    if hp:
        Rh = residual_centre_hp(mid, ALPHA, COEF)
        Rc = [I(np.maximum(Rc[0].lo, Rh.lo), np.minimum(Rc[0].hi, Rh.hi))] + list(Rc[1:])
        assert np.all(Rc[0].lo <= Rc[0].hi)
    Rmax = taylor_bound(Xw, mid, rad, d, Rc, Rw)
    Rrng = tm_range(Rc, Rw, rad, d)
    Rrng = I(np.maximum(Rrng.lo, -Rmax), np.minimum(Rrng.hi, Rmax))
    # E on the cell: E(mid) + E'(cell)[-rad, rad];  E' on the cell
    Ecell = tm_range(Ec, Ew, rad, d)
    Epcell = tm_range(jderiv(Ec), jderiv(Ew), rad, d - 1)
    # int_lo^hi R = sum_k R_k(mid) int (x - mid)^k dx + R_{d+1}(cell) int (x - mid)^{d+1} dx (exact model)
    h1 = I(mid) - I(lo); h2 = I(hi) - I(mid)
    a1 = I(np.ones_like(rad)); a2 = I(np.ones_like(rad)); Jc = I(np.zeros_like(rad))
    for k in range(d + 2):
        a1 = a1 * h1; a2 = a2 * h2                       # h1^{k+1}, h2^{k+1}
        mk = (a2 + a1) / float(k + 1) if k % 2 == 0 else (a2 - a1) / float(k + 1)
        if k <= d:
            Jc = Jc + Rc[k] * mk
        else:
            wk = (a2 + a1) / float(k + 1)                 # int |x - mid|^{d+1}
            m = Rw[k].mag()
            Jc = Jc + I(-(I(m) * wk).hi, (I(m) * wk).hi)
    return dict(lo=lo, hi=hi, Rmax=Rmax, E=Ecell, Ep=Epcell, Jc=Jc, Rrng=Rrng)

# ---------------------------------------------------------------------------
# Part F. The weighted norm D of the linearised Nekrasov map at fbar.
# ---------------------------------------------------------------------------
def bernoulli_abs(nmax):
    """|B_{2k}| for k = 1..nmax as Fractions (Akiyama-Tanigawa)."""
    N = 2 * nmax
    A = [Fraction(0)] * (N + 1); B = []
    for m in range(N + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        B.append(A[0])            # B_m with B_1 = +1/2
    return [abs(B[2 * k]) for k in range(1, nmax + 1)]
_KCL = 34
_BCL = [frac(b / (2 * k * (2 * k + 1) * math.factorial(2 * k))) for k, b in enumerate(bernoulli_abs(_KCL), start=1)]
def _cl2_pos(y):
    """Cl2(y) for thin intervals y with 0 <= y <= 3.3: y - y log y + sum b_k y^{2k+1} + tail."""
    pos = y.lo > 0
    ys = I(np.where(pos, y.lo, 1.0), np.where(pos, y.hi, 1.0))
    y2 = ys.sqr()
    s = I(0.0)
    for k in range(_KCL, 0, -1):
        s = (s + _BCL[k - 1]) * y2
    # tail: b_k <= 2*zeta(2)/((2pi)^{2k} 2k(2k+1)),  y/(2pi) <= 0.526
    # (y/(2 pi))^2 <= (3.3/6.2831)^2 < 2766/10000, zeta(2) < 1645/1000; tail of sum_{k > K} b_k y^{2k+1}
    q = Fraction(2766, 10000)
    tail = frac(Fraction(33, 10) * 2 * Fraction(1645, 1000) * q ** (_KCL + 1) / (1 - q) / ((2 * _KCL + 2) * (2 * _KCL + 3))).hi
    v = ys * (1.0 - log(ys) + s)
    v = I(dn(v.lo - tail), up(v.hi + tail))
    return I(np.where(pos, v.lo, 0.0), np.where(pos, v.hi, 0.0))
def cl2(x):
    """Clausen function Cl2 on thin interval arrays x with |x| <= 2pi + 0.1."""
    x = cv(x)
    big = x.lo > 3.2; neg_big = x.hi < -3.2
    x = I(np.where(big, (x - TWOPI).lo, np.where(neg_big, (x + TWOPI).lo, x.lo)),
          np.where(big, (x - TWOPI).hi, np.where(neg_big, (x + TWOPI).hi, x.hi)))
    assert np.all(np.abs(x.lo) <= 3.3) and np.all(np.abs(x.hi) <= 3.3)
    # values at the endpoints (Cl2 is odd)
    def at(v):
        a = _cl2_pos(I(np.abs(v)))
        return I(np.where(v < 0, -a.hi, a.lo), np.where(v < 0, -a.lo, a.hi))
    L = at(x.lo); H = at(x.hi)
    h = x.hi - x.lo
    mono = (x.lo > -1.0) & (x.hi < 1.0)          # Cl2 increasing on (-pi/3, pi/3)
    hh = np.where(h > 0, np.maximum(up(h), 1e-300), 1e-300)   # x(2.2+log(2/x)) increases for small x
    var = (I(hh) * (log(I(2.0) / I(hh)) + frac(Fraction(22, 10)))).hi
    var = np.where(h > 0, var, 0.0)
    lo = np.where(mono, L.lo, np.minimum(L.lo, H.lo) - var)
    hi = np.where(mono, H.hi, np.maximum(L.hi, H.hi) + var)
    return I(dn(lo), up(hi))

def series_constants(beta):
    """M_l = int_0^inf l(1,x) x^{beta-1} dx = (4/pi) sum_{k odd} 1/(k^2-beta^2);
    M01 = int_0^1 l(1,x) x^{beta-1} dx = (2/pi) sum_{k odd} 1/(k(k+beta));
    Nloc = (1/(sqrt3 pi)) int_0^inf x^beta |log(x^2/|1-x^2|)| dx."""
    B = frac(beta)
    K = 200000
    k = np.arange(1, 2 * K, 2, dtype=float)       # odd k < 2K
    Ik = I(k)
    t1 = (Ik.sqr() - B.sqr()).recip()
    S1 = fsum_bound(t1); S1 = I(S1.lo, up(S1.hi + frac(Fraction(1, 4 * K)).hi))     # tail <= 1/(2(k_last+1))
    Ml = S1 * 4.0 / PI
    t2 = (Ik * (Ik + B)).recip()
    S2 = fsum_bound(t2); S2 = I(S2.lo, up(S2.hi + frac(Fraction(1, 2 * K)).hi))
    M01 = S2 * 2.0 / PI
    # Nloc pieces, a = 1/sqrt2, log a = -log2/2
    a = sqrt(I(0.5)); la = LN2 * (-0.5)
    b1 = B + 1.0
    a1b = power_pos(a, b1)
    P1 = a1b * 2.0 * ((b1.sqr()).recip() - la / b1)                 # int_0^a x^b (-2 log x)
    kk = np.arange(1, K + 1, dtype=float); Kk = I(kk)
    ex = Kk * 2.0 + b1                                                 # 2k+1+beta
    k1 = 1000                                                          # a^{2k+1+beta} < 2^-1000 beyond
    ap1 = exp(la * ex[:k1])
    apow = I(np.concatenate([ap1.lo, np.zeros(K - k1)]), np.concatenate([ap1.hi, np.full(K - k1, 1e-300)]))
    P2 = fsum_bound(apow / (Kk * ex)) * (-1.0); P2 = I(dn(P2.lo - 1e-300), P2.hi)   # tail beyond K < 2^-K
    Q1 = ((b1.sqr()).recip() * (-1.0) - a1b * (la / b1 - (b1.sqr()).recip())) * 2.0   # int_a^1 2 x^b log x
    Q2t = (1.0 - apow) / (Kk * ex)
    Q2 = fsum_bound(Q2t); Q2 = I(Q2.lo, up(Q2.hi + frac(Fraction(1, 2 * K)).hi))   # int_a^1 x^b(-log(1-x^2))
    Q3t = (Kk * (Kk * 2.0 - 1.0 - B)).recip()
    Q3 = fsum_bound(Q3t); Q3 = I(Q3.lo, up(Q3.hi + frac(Fraction(1, 2 * K)).hi))  # int_1^inf x^b(-log(1-x^-2))
    Nloc = (P1 + P2 + Q1 + Q2 + Q3) / (SQRT3 * PI)
    sym = (Q1 + Q2 + Q3 - P1 - P2) / (SQRT3 * PI)                     # signed integral (check value)
    return Ml, M01, Nloc, sym

def tm_range(fc, fw, rad, d):
    """Range of f over cells: sum_{k<=d} f_k(mid) [-rad,rad]^k + f_{d+1}(cell) [-rad,rad]^{d+1}."""
    out = fc[0]
    p = I(np.ones_like(rad))
    for k in range(1, d + 2):
        p = p * I(rad)
        box = I(-p.hi, p.hi) if k % 2 else I(np.zeros_like(rad), p.hi)
        out = out + (fc[k] if k <= d else fw[k]) * box
    return out

def cell_values(P, ALPHA, COEF, KAPPA, Rsup, d=3):
    """For cells p = 1..n of the extended grid P (P[0] = 0): enclosures of thetabar, E,
    cos/sin thetabar and Ibar = (E - int_0^s R)/kappa over each cell."""
    lo = P[1:-1]; hi = P[2:]
    mid = 0.5 * lo + 0.5 * hi
    rad = np.maximum(up(hi - mid), up(mid - lo))
    Rc, Ec, thc, vc, sc, cc = residual_jets(I(mid), d + 1, ALPHA, COEF, KAPPA)
    Rw, Ew, thw, vw, sw, cw = residual_jets(I(lo, hi), d + 2, ALPHA, COEF, KAPPA)
    th = tm_range(thc, thw, rad, d)
    E = tm_range(Ec, Ew, rad, d)
    sn, cs = sincos(th)
    rho = I(hi) * Rsup
    Ib = (E + I(-rho.hi, rho.hi)) / KAPPA
    assert np.all(Ib.lo > 0)
    return dict(th=th, E=E, sn=sn, cs=cs, Ib=Ib)

def opnorm_cells(P, cv_, beta, M01, Dth, s1):
    """Upper bound of sup_s (1/w(s)) int |k(s,t)| w(t) dt over s in [P[1], pi], w(t) = t^(beta-1)."""
    n1 = len(P) - 1                       # cells p = 0..n1-1, cell p = [P[p], P[p+1]]
    B = frac(beta)
    PP = I(P)
    sh, ch = sincos(PP * 0.5)
    # sin((P_a +- P_b)/2)
    SP = sh[:, None] * ch[None, :] + ch[:, None] * sh[None, :]
    SM = sh[:, None] * ch[None, :] - ch[:, None] * sh[None, :]
    # G(u,t) on boxes U_m x T_q (|m-q| >= 2).  For u > t, G decreases in u and increases in t
    # (dG/du = (cot((u+t)/2) - cot((u-t)/2))/(2pi) < 0, dG/dt = sin u/(2pi sin((u+t)/2) sin((u-t)/2)) > 0),
    # so its extreme values on a box are attained at two corners; symmetric for u < t.
    mm = np.arange(n1)[:, None]; qq0 = np.arange(n1)[None, :]
    farA = np.abs(mm - qq0) >= 2
    m1 = mm + 1; q1 = qq0 + 1
    gtA = mm > qq0
    # corner of the maximum: (P_m, P_{q+1}) if m > q else (P_{m+1}, P_q); minimum: (P_{m+1}, P_q) if m > q else (P_m, P_{q+1})
    amax = np.where(gtA, mm, m1); bmax = np.where(gtA, q1, qq0)
    amin = np.where(gtA, m1, mm); bmin = np.where(gtA, qq0, q1)
    def Gcorner(ai, bi):
        num = SP[ai, bi]; den = SM[ai, bi]
        den = I(np.abs(np.where(den.lo > 0, den.lo, -den.hi)), np.abs(np.where(den.lo > 0, den.hi, -den.lo)))
        ok = farA & (den.lo > 0) & (num.lo > 0)
        assert np.all(ok == farA)
        sf2 = lambda x: np.where(farA, x, 1.0)
        return log(I(sf2(num.lo), sf2(num.hi)) / I(sf2(den.lo), sf2(den.hi))) / PI
    GAhi = Gcorner(amax, bmax).hi
    GAlo = np.maximum(Gcorner(amin, bmin).lo, 0.0)
    # c = cos thetabar on u-cells (cell 0 from the crest bound)
    sc0, cc0 = sincos(I(dn((PI / 6.0 + Dth).lo), up((PI / 6.0 + Dth).hi)))
    sc1, cc1 = sincos(PI / 6.0 - Dth)
    clo = np.concatenate([[cc0.lo], cv_['cs'].lo]); chi = np.concatenate([[cc1.hi], cv_['cs'].hi])
    # weights
    q4 = sqrt(sqrt(PP))                                    # P^(1/4)
    assert beta == 0.25
    W = (q4[1:] - q4[:-1]) * 4.0                           # int_{T_q} t^{-3/4} dt
    wmax = I(np.concatenate([[np.inf], (q4[1:-1] * q4[1:-1] * q4[1:-1]).recip().hi]))   # P_q^{-3/4}
    invwmin = q4[1:] * q4[1:] * q4[1:]                     # 1/w_min(S_p) = P_{p+1}^{3/4}
    # Clausen matrices on the extended edges
    Pa = PP[:, None]; Pb = PP[None, :]
    CP = cl2(I(np.broadcast_to(Pa.lo, (n1 + 1, n1 + 1))) + I(np.broadcast_to(Pb.lo, (n1 + 1, n1 + 1))))
    CM = cl2(I(np.broadcast_to(Pa.lo, (n1 + 1, n1 + 1))) - I(np.broadcast_to(Pb.lo, (n1 + 1, n1 + 1))))
    m_ = np.arange(n1)[:, None]; q_ = np.arange(n1)[None, :]
    far = np.abs(m_ - q_) >= 2
    # F(m, P_q)
    F0 = (CM[1:, :-1] - CP[1:, :-1] - CM[:-1, :-1] + CP[:-1, :-1]) / PI
    # derivative over T_q: (1/pi) log |(cos t - cos B)/(cos t - cos A)|, written without
    # cancellation as (1/pi) log |sin((B+t)/2) sin((B-t)/2) / (sin((A+t)/2) sin((A-t)/2))|
    def sum_rng(aidx):      # range of sin((P_a + t)/2), t in T_q  -> arrays (len(aidx), n1)
        e1 = SP[aidx][:, :-1]; e2 = SP[aidx][:, 1:]
        lo_ = np.minimum(e1.lo, e2.lo)
        top = P[aidx][:, None] + P[1:][None, :]
        bot = P[aidx][:, None] + P[:-1][None, :]
        hi_ = np.where(top <= PI.lo * 0.999, np.maximum(e1.hi, e2.hi), np.where(bot >= PI.hi * 1.001, np.maximum(e1.hi, e2.hi), 1.0))
        return lo_, np.minimum(hi_, 1.0)
    def diff_rng(aidx):     # range of |sin((P_a - t)/2)|, t in T_q (no sign change: far cells only)
        e1 = SM[aidx][:, :-1]; e2 = SM[aidx][:, 1:]
        m1 = np.minimum(np.abs(e1.lo), np.abs(e1.hi)); M1 = np.maximum(np.abs(e1.lo), np.abs(e1.hi))
        m2 = np.minimum(np.abs(e2.lo), np.abs(e2.hi)); M2 = np.maximum(np.abs(e2.lo), np.abs(e2.hi))
        return np.minimum(m1, m2), np.maximum(M1, M2)
    ia = np.arange(n1); ib = ia + 1
    Bs = sum_rng(ib); As = sum_rng(ia); Bd = diff_rng(ib); Ad = diff_rng(ia)
    okd = far & (Bs[0] > 0) & (As[0] > 0) & (Bd[0] > 0) & (Ad[0] > 0)
    assert np.all(okd == far)
    sf = lambda x: np.where(far, x, 0.5)
    Ft_lo = (log(I(sf(Bs[0]))) + log(I(sf(Bd[0]))) - log(I(sf(As[1]))) - log(I(sf(Ad[1])))).lo
    Ft_hi = (log(I(sf(Bs[1]))) + log(I(sf(Bd[1]))) - log(I(sf(As[0]))) - log(I(sf(Ad[0])))).hi
    Ft = I(Ft_lo, Ft_hi) / PI
    hq = I(np.zeros(n1), up(P[1:] - P[:-1]))
    Ffar = F0 + Ft * hq[None, :]
    # near pieces: F in [0, Fup], Fup = (1/pi)[l_m log(2 smax) + 2 Cl2(l_m/2)]
    lm = I(up(P[1:] - P[:-1]))
    smax = np.where((P[1:][:, None] + P[1:][None, :]) <= PI.lo * 0.999, SP[1:, 1:].hi, 1.0)
    smax = np.minimum(smax, 1.0)
    Fup = (lm[:, None] * log(I(2.0 * smax)) + cl2(lm * 0.5)[:, None] * 2.0) / PI
    Fup = np.maximum(Fup.hi, 0.0)
    Fadj = (lm[:, None] * log(I(2.0 * smax)) + cl2(lm)[:, None]) / PI      # adjacent cells: one-sided
    Fadj = np.maximum(Fadj.hi, 0.0)
    lmG = lm[:, None] * I(GAlo, GAhi)
    Flo = np.where(far, np.maximum(np.maximum(Ffar.lo, lmG.lo), 0.0), 0.0)
    Fhi = np.where(far, np.minimum(Ffar.hi, lmG.hi), Fup)
    assert np.all(Fhi >= Flo)
    # cumulative M over u-cells m < p
    CF = I(clo[:, None] * Flo, None) ; CF = I(dn(clo[:, None] * Flo), up(chi[:, None] * Fhi))
    cum = cumsum_bound(CF, axis=0)
    # s-cells p with P_p >= s1 (row p uses cell values cv_[p-1])
    p_ = np.arange(1, n1)
    p_ = p_[P[p_] >= s1]
    Mlo = cum.lo[p_ - 1, :]
    assert np.all(P[p_] >= s1)
    Mhi = up(cum.hi[p_ - 1, :] + up(chi[p_][:, None] * Fhi[p_, :]))
    M = I(np.maximum(Mlo, 0.0), Mhi)
    pp = p_[:, None]; qq = np.arange(n1)[None, :]
    farG = np.abs(pp - qq) >= 2
    G = I(GAlo[p_, :], GAhi[p_, :])
    a = (cv_['cs'] / (cv_['Ib'] * 3.0))[p_ - 1]
    b = (cv_['sn'] / (cv_['Ib'].sqr() * 3.0))[p_ - 1]
    Kb = a[:, None] * G - b[:, None] * M
    kmax = Kb.mag()
    Bfar = up(kmax * W.hi[None, :])
    # near boxes (|p - q| <= 1): if k >= 0 on the box (a_lo Gmin - b_hi M_hi >= 0, Gmin at the
    # corner (P_min(p,q), P_max(p,q)+1)), then int |k| w <= wmax a_hi int G dt - b_lo M_lo W_q;
    # otherwise int |k| w <= wmax a_hi int G dt + b_hi M_hi W_q.
    Bnear = np.full_like(Bfar, np.inf)          # every near box must be filled below, else D = inf
    row = {p: i for i, p in enumerate(p_)}
    for dq in (-1, 0, 1):
        q = p_ + dq
        ok = (q >= 1) & (q < n1)
        pv = p_[ok]; qv = q[ok]; ri = np.array([row[p] for p in pv], dtype=int)
        IG = np.where(qv == pv, Fup[qv, pv], Fadj[qv, pv])
        intG = up(wmax.hi[qv] * IG)
        i0 = np.minimum(pv, qv); i1 = np.maximum(pv, qv) + 1
        num = SP[i0, i1]; den = SM[i1, i0]
        Gmin = (log(num) - log(den)) / PI
        Gm = I(np.maximum(Gmin.lo, 0.0))
        klo = (I(a.lo[ri]) * Gm - I(b.hi[ri]) * I(Mhi[ri, qv])).lo     # interval arithmetic, rounded down
        pos = klo > 0
        bMW = b[ri] * M[ri, qv] * W[qv]
        v_pos = np.maximum((I(a.hi[ri]) * I(intG) - I(bMW.lo)).hi, 0.0)
        v_crude = (I(a.hi[ri]) * I(intG) + I(b.hi[ri]) * I(Mhi[ri, qv]) * I(W.hi[qv])).hi
        Bnear[ri, qv] = np.where(pos, v_pos, v_crude)
    Btot = np.where(farG, Bfar, Bnear)
    assert np.all(np.isfinite(Btot))
    N = (I(up(Btot.sum(axis=1) * (1 + 4e-16 * n1))) * I(invwmin.hi[p_])).hi   # sum of n1 nonnegative terms: rel. error <= n1 u
    return N, P[p_], dict(G=G, M=M, a=a, b=b)

def opnorm_small(s0, beta, Ml, Nloc, Dth):
    """Bound of the weighted row norm for s in (0, s0] (local model plus perturbations)."""
    B = frac(beta); S0 = I(s0)
    th_lo = PI / 6.0 - Dth; th_hi = PI / 6.0 + Dth
    sl, cl = sincos(th_lo); su, cu = sincos(th_hi)
    # Ibar/s in [sin(pi/6 - Dth), sin(pi/6 + Dth)], c in [cos(pi/6+Dth), cos(pi/6-Dth)]
    Iq = I(sl.lo, su.hi); C = I(cu.lo, cl.hi); Sn = I(sl.lo, su.hi)
    ea = C / (SQRT3 * Iq) - 1.0
    eb = Sn * C / (SQRT3 * Iq.sqr()) - 1.0
    eps_a = ea.mag(); eps_b = eb.mag()
    ymax = (S0 + PI) * 0.5
    sy, cy = sincos(ymax)
    K1 = (ymax.recip() - cy / sy) / ymax
    c1 = (B + 1.0).recip() + (B + 2.0).recip()
    pb = power_pos(PI, B); p1b = pb * PI
    s1b = power_pos(S0, 1.0 - B); s2b = power_pos(S0, 2.0 - B)
    T1 = I(eps_a) * Ml / SQRT3
    T3 = I(eps_b) * Ml / (SQRT3 * (B + 1.0))
    T2 = K1 / (SQRT3 * PI * 2.0) * (S0.sqr() * c1 + s2b * pb / B + s1b * p1b / (B + 1.0))
    T4 = K1 / (SQRT3 * PI * 2.0) * (S0.sqr() * c1 + s2b * pb / (B * 3.0) + s1b * p1b / ((B + 1.0) * 2.0))
    return (Nloc + T1 + T2 + T3 + T4).hi, dict(T1=T1.hi, T2=T2.hi, T3=T3.hi, T4=T4.hi)

# ---------------------------------------------------------------------------
# Part G/H. Contraction argument and the enclosure of H/lambda.
# ---------------------------------------------------------------------------
import sys, time, json as _json
def log_(msg): print(msg, file=sys.stderr, flush=True)
from decimal import Decimal as _Dec, ROUND_CEILING as _RC, ROUND_FLOOR as _RF
def _f(x, nd, up_):
    """x (a binary64 number) with nd decimals, rounded up (up_=True) or down: printed bounds stay valid"""
    return format(_Dec(float(x)).quantize(_Dec(1).scaleb(-nd), rounding=_RC if up_ else _RF), 'f')
def _e(x, nd, up_):
    """x in scientific notation with nd decimals of the mantissa, rounded up or down"""
    x = float(x)
    if x == 0: return '0'
    d = _Dec(x); e = d.adjusted()
    m = d.scaleb(-e).quantize(_Dec(1).scaleb(-nd), rounding=_RC if up_ else _RF)
    if abs(m) >= 10: e += 1; m = d.scaleb(-e).quantize(_Dec(1).scaleb(-nd), rounding=_RC if up_ else _RF)
    return '%se%+03d' % (format(m, 'f'), e)


# ---------------------------------------------------------------------------
# Crest expansion of the residual: R(s) = F(s, sigma), sigma = s^mu, F analytic on the polydisc
# |s|, |sigma| <= r0 with |F| <= M (small_s_data). Its Taylor coefficients F_ab (a + b <= n) are computed
# exactly as truncated power series in mpmath interval arithmetic; the homogeneous parts P_k of F satisfy
# |P_k(s, sigma)| <= M t^k, t = max(|s|, |sigma|)/r0 (Cauchy, as in Lemma 2), so
# |R(s) - sum_{a+b<=n} F_ab s^a sigma^b| <= M t^(n+1)/(1 - t).
# ---------------------------------------------------------------------------
_iv = mpmath.iv
def _bv_zeros(n): return [[_iv.mpf(0) for b in range(n + 1 - a)] for a in range(n + 1)]
def _bv_add(X, Y): return [[X[a][b] + Y[a][b] for b in range(len(X[a]))] for a in range(len(X))]
def _bv_scal(X, c): return [[X[a][b] * c for b in range(len(X[a]))] for a in range(len(X))]
def _bv_mul(X, Y):
    n = len(X) - 1; Z = _bv_zeros(n)
    nzX = [(i, j, X[i][j]) for i in range(n + 1) for j in range(n + 1 - i) if not (X[i][j].a == 0 and X[i][j].b == 0)]
    nzY = [(i, j, Y[i][j]) for i in range(n + 1) for j in range(n + 1 - i) if not (Y[i][j].a == 0 and Y[i][j].b == 0)]
    for i, j, x in nzX:
        for k, l, y in nzY:
            if i + k + j + l <= n: Z[i + k][j + l] += x * y
    return Z
def _bv_const(n, c): Z = _bv_zeros(n); Z[0][0] = _iv.mpf(c); return Z
def _bv_series(Y, co):
    """sum_k co[k] Y^k, Y without constant term: exact at total degree <= n"""
    n = len(Y) - 1; Z = _bv_const(n, co[0]); Pw = _bv_const(n, 1)
    for k in range(1, n + 1):
        Pw = _bv_mul(Pw, Y)
        Z = _bv_add(Z, _bv_scal(Pw, co[k]))
    return Z
def _bv_split(X):
    c = X[0][0]; Y = [row[:] for row in X]; Y[0][0] = _iv.mpf(0); return c, Y
def _bv_exp(X):
    n = len(X) - 1; c, Y = _bv_split(X)
    return _bv_scal(_bv_series(Y, [_iv.mpf(1) / mpmath.factorial(k) for k in range(n + 1)]), _iv.exp(c))
def _bv_sincos(X):
    n = len(X) - 1; c, Y = _bv_split(X)
    co = [_iv.mpf(0)] * (n + 1); si = [_iv.mpf(0)] * (n + 1)
    for k in range(n + 1):
        f = _iv.mpf(1) / mpmath.factorial(k)
        if k % 2 == 0: co[k] = f * (-1) ** (k // 2)
        else: si[k] = f * (-1) ** (k // 2)
    C0 = _bv_series(Y, co); S0 = _bv_series(Y, si)
    sc, cc = _iv.sin(c), _iv.cos(c)
    return _bv_add(_bv_scal(S0, cc), _bv_scal(C0, sc)), _bv_add(_bv_scal(C0, cc), _bv_scal(S0, -sc))
def crest_series(ALPHA, COEF, n, prec=160):
    """F_ab, a + b <= n, for F(s, sigma) = cos(s/2) e^{3V} + 3 W e^{3V} - kappa sin(Theta) (README section 5)"""
    old = _iv.prec; _iv.prec = prec
    try:
        PIv = _iv.pi
        kap = 2 * _iv.exp(3 * sum((_iv.mpf(c) for c in COEF[0]), _iv.mpf(0)))
        def uni(co):
            Z = _bv_zeros(n)
            for a in range(n + 1): Z[a][0] = co[a]
            return Z
        S = uni([_iv.mpf(0), _iv.mpf(1)] + [_iv.mpf(0)] * (n - 1))
        gc = [_iv.mpf(0)] * (n + 1)
        for m in range(0, n // 2 + 1): gc[2 * m] = _iv.mpf((-1) ** m) / (4 ** m * mpmath.factorial(2 * m + 1))
        gm1 = uni(gc); gm1[0][0] = _iv.mpf(0)                       # g - 1, g = 2 sin(s/2)/s
        lg = _bv_series(gm1, [_iv.mpf(0)] + [_iv.mpf((-1) ** (k + 1)) / k for k in range(1, n + 1)])
        sh, ch = _bv_sincos(_bv_scal(S, _iv.mpf(1) / 2))
        V = _bv_zeros(n); W = _bv_zeros(n); T = _bv_zeros(n)
        for j, al in enumerate(ALPHA):
            al = _iv.mpf(al)
            ga = _bv_exp(_bv_scal(lg, al)); ga1 = _bv_exp(_bv_scal(lg, al + 1))
            Cj = _bv_zeros(n); Sj = _bv_zeros(n); Cpj = _bv_zeros(n)
            for k, c in enumerate(COEF[j]):
                b = al / 2 + k
                sphi, cphi = _bv_sincos(_bv_add(_bv_const(n, -al * PIv / 2), _bv_scal(S, b)))
                Cj = _bv_add(Cj, _bv_scal(cphi, _iv.mpf(c))); Sj = _bv_add(Sj, _bv_scal(sphi, _iv.mpf(c)))
                Cpj = _bv_add(Cpj, _bv_scal(sphi, -_iv.mpf(c) * b))
            sj = _bv_zeros(n)
            if j <= n: sj[0][j] = _iv.mpf(1)
            V = _bv_add(V, _bv_mul(sj, _bv_mul(ga, Cj)))
            T = _bv_add(T, _bv_mul(sj, _bv_mul(ga, Sj)))
            W = _bv_add(W, _bv_mul(sj, _bv_add(_bv_scal(_bv_mul(ga, _bv_mul(ch, Cj)), al), _bv_mul(S, _bv_mul(ga1, Cpj)))))
        Theta = _bv_add(_bv_add(_bv_const(n, PIv / 6), _bv_scal(S, _iv.mpf(-1) / 6)), _bv_scal(T, -1))
        sT, _ = _bv_sincos(Theta)
        Fs = _bv_add(_bv_mul(_bv_add(ch, _bv_scal(W, 3)), _bv_exp(_bv_scal(V, 3))), _bv_scal(sT, -kap))
        return Fs
    finally:
        _iv.prec = old

def crest_series_bound(Fs, lo, hi, mu, M, r0):
    """upper bound of |R(s)| for s in [lo, hi] (0 < lo <= hi, hi^mu < r0 / 2)"""
    n = len(Fs) - 1
    S = _iv.mpf([lo, hi]); Sg = _iv.mpf([_iv.mpf(lo) ** _iv.mpf(mu), _iv.mpf(hi) ** _iv.mpf(mu)])
    Sg = _iv.mpf([Sg.a, Sg.b])
    tot = _iv.mpf(0); pa = _iv.mpf(1)
    for a in range(n + 1):
        pb = _iv.mpf(1)
        for b in range(n + 1 - a):
            tot += Fs[a][b] * pa * pb
            pb *= Sg
        pa *= S
    t = _iv.mpf(max(mpmath.mpf(hi), Sg.b)) / _iv.mpf(r0)
    t = _iv.mpf(t.b)
    assert t.b < 0.5
    rem = _iv.mpf(float(M.hi)) * t ** (n + 1) / (1 - t)
    lo_ = tot - rem; hi_ = tot + rem
    return float(dn(float(mpmath.mpf(lo_.a)))), float(up(float(mpmath.mpf(hi_.b))))

def certify(ALPHA, COEF, prm):
    t0 = time.time()
    beta = prm['beta']; B = frac(beta)
    KAPPA, V0 = kappa_of(COEF)
    log_('kappa in [%.17g, %.17g]' % (KAPPA.lo, KAPPA.hi))
    Ml, M01, Nloc, sym = series_constants(beta)
    log_('M_l = %s, local norm N_loc = %s' % (_f(Ml.hi, 8, True), _f(Nloc.hi, 8, True)))
    # ---- residual -------------------------------------------------------
    s0 = prm['s0']
    sd = small_s_data(ALPHA, COEF, KAPPA, V0, s0, prm['r0'])
    Rhat0 = sd['Rhat'](s0)
    edges = var_grid([(s0, prm['qR'])], float(PI.lo), prm['hR'])
    rc = residual_cells(edges, prm['dR'], ALPHA, COEF, KAPPA, hp=True)
    # crest cells: the two-variable expansion (much tighter than the binary64 Taylor models there)
    Fser = crest_series(ALPHA, COEF, prm['nser'])
    ncs = 0
    for i in np.where(rc['hi'] <= prm['sser'])[0]:
        bl, bh = crest_series_bound(Fser, float(rc['lo'][i]), float(rc['hi'][i]), ALPHA[1], sd['M'], prm['r0'])
        b = max(-bl, bh)
        if b < rc['Rmax'][i]:
            rc['Rmax'][i] = b; ncs += 1
        rc['Rrng'].lo[i] = max(rc['Rrng'].lo[i], bl); rc['Rrng'].hi[i] = min(rc['Rrng'].hi[i], bh)
        assert rc['Rrng'].lo[i] <= rc['Rrng'].hi[i]
    # |R| <= Rmax on each cell also bounds the cell integral; take the better of the two
    Rm = I(rc['Rmax']); wid = I(rc['lo'], rc['hi']); wid = I(up(rc['hi'] - rc['lo']))
    Jc = rc['Jc']
    Jc = I(np.maximum(Jc.lo, -(Rm * wid).hi), np.minimum(Jc.hi, (Rm * wid).hi))
    Rsup = float(max(rc['Rmax'].max(), Rhat0.hi))
    width = up(rc['hi'] - rc['lo'])
    # signed integral of R from 0 to the left end of each cell, then |int_0^s R| on the cell
    J0 = I(s0) * Rhat0
    Jcum = cumsum_bound(Jc, axis=0)
    Jstart = I(np.concatenate([[0.0], Jcum.lo[:-1]]), np.concatenate([[0.0], Jcum.hi[:-1]]))
    Jstart = I(Jstart.lo - J0.hi, Jstart.hi + J0.hi)
    Jstart = I(dn(Jstart.lo), up(Jstart.hi))
    rho = (I(Jstart.mag()) + Rm * wid).hi                                          # |int_0^s R| on each cell
    log_('residual: crest expansion of degree %d on %d cells up to s = %.0e; |int_0^s R| <= %s'
         % (prm['nser'], ncs, prm['sser'], _e(rho.max(), 3, True)))
    E, Ep = rc['E'], rc['Ep']
    assert np.all(E.lo > rho)
    # int_0^s R for s in the cell lies in the hull of Jstart and Jstart + Rrng * width
    Rr = rc['Rrng']
    Jcell = I(dn(Jstart.lo + np.minimum(0.0, (Rr * wid).lo)), up(Jstart.hi + np.maximum(0.0, (Rr * wid).hi)))
    numI = Ep * Jcell - E * Rr
    num = I(numI.mag())
    den = I(E.lo) * (I(E.lo) - I(rho))
    resw_cells = (num / den * power_pos(I(rc['hi']), 1.0 - B)).hi
    # (0, s0]
    Dv, Dth = sd['Dv'], sd['Dth']
    S0 = I(s0)
    e_lo = (1.0 - S0.sqr() / 24.0) * KAPPA * 0.5 * exp(Dv * (-3.0))
    e_hi = KAPPA * 0.5 * exp(Dv * 3.0)
    sdt, _ = sincos(PI / 6.0 + Dth)
    Ep0 = KAPPA * sdt + Rhat0
    resw_small = ((e_hi + Ep0) * Rhat0 / (e_lo * (e_lo - Rhat0) * power_pos(S0, B))).hi
    delta = float(max(resw_cells.max(), resw_small))
    log_('residual: sup|R| <= %s, weighted residual delta <= %s (cells %d, %.1f s)' % (_e(Rsup, 3, True), _e(delta, 3, True), len(width), time.time() - t0))
    # ---- operator norm ----------------------------------------------------
    P = np.concatenate([[0.0], var_grid([(s0, prm['qD0']), (prm['sD'], prm['qD'])], float(PI.lo), prm['hD'])])
    s1 = float(P[np.searchsorted(P, prm['s1'])])          # an edge of the grid: rows cover [s1, pi]
    cvals = cell_values(P, ALPHA, COEF, KAPPA, I(Rsup))
    Ncells, Srows, _ = opnorm_cells(P, cvals, beta, M01, Dth, s1)
    sd1 = small_s_data(ALPHA, COEF, KAPPA, V0, s1, prm['r0'])
    Dsmall, parts = opnorm_small(s1, beta, Ml, Nloc, sd1['Dth'])
    D = float(max(Ncells.max(), Dsmall))
    log_('operator norm: D <= %s (cells %s, s<=%.0e: %s; %d cells, %.1f s)' % (_f(D, 6, True), _f(Ncells.max(), 6, True), s1, _f(Dsmall, 6, True), len(P) - 2, time.time() - t0))
    assert D < 1
    # ---- constants for the nonlinear part --------------------------------
    hiP = I(P[2:]); loP = I(P[1:-1])
    sl, _ = sincos(PI / 6.0 - Dth); su, _ = sincos(PI / 6.0 + Dth)
    g1 = min(float((cvals['Ib'] / hiP).lo.min()), float(sl.lo))
    g2 = max(float((cvals['Ib'] / loP).hi.max()), float(su.hi))
    Smax = max(float(cvals['sn'].hi.max()), float(su.hi))
    gE = min(float((cvals['E'] / hiP).lo.min()), float(e_lo.lo))
    thmax = max(float(cvals['th'].hi.max()), float((PI / 6.0 + Dth).hi))
    log_('Ibar/s in [%s, %s], sin(thetabar) <= %s, E/s >= %s, thetabar <= %s' % (_f(g1, 6, False), _f(g2, 6, True), _f(Smax, 9, True), _f(gE, 6, False), _f(thmax, 9, True)))
    p = Ml / 3.0
    pib = power_pos(PI, B)
    def C2_of(r):
        R_ = I(r)
        g1p = I(g1) - R_ * p * pib / (B + 1.0)
        assert g1p.lo > 0
        g3 = I(g2) * 2.0 + R_ * p * pib / (B + 1.0)
        t = g1p.recip() + ((B + 1.0) * I(g1) * g1p).recip() \
            + (g1p.sqr().recip() + I(Smax) * g3 / ((B + 1.0) * g1p.sqr() * I(g1).sqr())) / (B + 1.0) \
            + I(Smax) / (I(g1).sqr() * (B * 2.0 + 1.0))
        return (Ml * p * pib * t / 3.0).hi
    # ---- contraction -----------------------------------------------------
    r = float(up((I(delta) / (1.0 - I(D) - prm['eps_r'])).hi))     # delta + (D + C2 r) r <= r needs C2 r <= eps_r
    C2 = float(C2_of(r))
    lip = I(D) + I(C2) * I(r)
    selfmap = I(delta) + lip * I(r)
    ok = (lip.hi < 1.0) and (selfmap.hi <= r)
    log_('contraction: r = %s, C2 <= %s, Lipschitz <= %s, delta + Lip r <= %s <= r: %s' % (_e(r, 4, True), _f(C2, 3, True), _f(lip.hi, 6, True), _e(selfmap.hi, 4, True), ok))
    assert ok
    # the same two inequalities for a large radius: uniqueness of the fixed point in that ball
    rb = 1e-3
    lipb = I(D) + I(float(C2_of(rb))) * I(rb)
    okb = (lipb.hi < 1.0) and ((I(delta) + lipb * I(rb)).hi <= rb)
    log_('local uniqueness: the contraction inequalities also hold for r = %.0e (Lipschitz <= %s): %s' % (rb, _f(lipb.hi, 4, True), okb))
    assert okb
    # ---- positivity: fbar = E'/E = (kappa sin(thetabar) + R)/E >= 0 on (0, pi], so fbar lies in the
    # closed set {f >= 0}, which Psi maps into itself; hence the fixed point is >= 0 and theta > 0.
    snlo = (KAPPA * cvals['sn']).lo
    posc = dn(snlo - Rsup) > 0
    idx = np.where(~posc)[0]
    if idx.size:
        # the undecided cells must be the last ones (next to pi); there thetabar(pi) = R(pi) = 0
        # (E is even about pi), so for t in them, with eps = pi - t:
        # kappa sin(thetabar) + R >= eps [kappa m1 (1 - thmax^2/6) - max|R'|], m1 = min(-thetabar').
        first = int(idx[0])
        assert np.all(idx == np.arange(first, len(posc)))
        ed = np.linspace(P[1:-1][first], P[-1], 401); ed[-1] = P[-1]
        lo_t = ed[:-1]; hi_t = ed[1:]
        Rj, Ej, thj, vj, snj, csj = residual_jets(I(lo_t, hi_t), 2, ALPHA, COEF, KAPPA)
        m1 = float(np.min(-thj[1].hi)); R1 = float(np.max(Rj[1].mag())); thx = float(np.max(thj[0].hi))
        assert m1 > 0 and thx < 1
        margin = (KAPPA * I(m1) * (1.0 - I(thx).sqr() / 6.0) - R1).lo
        log_('positivity near pi: %d subcells from s = %.4f, kappa*min(-thetabar\') - max|R\'| >= %s > 0' % (len(lo_t), lo_t[0], _e(margin, 3, False)))
        assert margin > 0
    sl0, _ = sincos(PI / 6.0 - Dth)
    assert (KAPPA * sl0).lo > Rsup             # (0, s0]: fbar > 0
    log_('positivity: fbar >= 0 on (0, pi], so max(fbar,0) = fbar is in the ball')
    # ---- univalence of the conformal map (README section 9, Lemmas 4 and 5) --------------------
    # Theta >= sup|theta| on R (theta odd, 0 < theta <= thetabar + r p s^beta on (0, pi]);
    # w = (1/3) log(I/(2 sin(s/2))) lies in [w_min, w_max] on (0, pi] because
    # g1p s <= I(s) <= s sin(Theta) and 2s/pi <= 2 sin(s/2) <= s;
    # then Re Z' >= kappa0 = 2^(-1/3) e^(-w_max) cos(Theta) on the closed upper half-plane.
    Theta = I(thmax) + I(r) * p * pib
    sT, cT = sincos(Theta)
    g1p = I(g1) - I(r) * p * pib / (B + 1.0)
    uni_ok = bool(Theta.hi < (PI * 0.5).lo and cT.lo > 0 and g1p.lo > 0)
    if uni_ok:
        w_max = log(PI * 0.5 * I(sT.hi)) / 3.0
        w_min = log(g1p) / 3.0
        kappa0 = exp(LN2 * frac(Fraction(-1, 3))) * exp(-I(w_max.hi)) * I(cT.lo)
        uni_ok = bool(kappa0.lo > 0)
        log_('univalence: sup|theta| <= %s < pi/2, w in [%s, %s], Re Z\' >= kappa0 = %s > 0: %s'
             % (_f(Theta.hi, 12, True), _f(w_min.lo, 6, False), _f(w_max.hi, 6, True), _f(kappa0.lo, 6, False), uni_ok))
    if not uni_ok:
        log_('univalence: check FAILED')
        raise SystemExit(1)
    # ---- H/lambda ------------------------------------------------------------
    vpi = I(0.0); h0 = I(0.0)
    for j, al in enumerate(ALPHA):
        two_al = exp(LN2 * al)
        for k, c in enumerate(COEF[j]):
            vpi = vpi + two_al * c * (1.0 if k % 2 == 0 else -1.0)
        h0 = h0 + COEF[j][0]
    X0 = exp(LN2 * frac(Fraction(2, 3))) * 3.0 / (PI * 4.0 * KAPPA) * exp(vpi * 2.0 + h0)
    # eta(s) = (kappa Delta I(s) - int_0^s R)/E(s), |Delta I| <= r p s^{1+beta}/(1+beta):
    # pointwise bound on each residual cell and on (0, s0] (E >= e_lo s there)
    cI = KAPPA * I(r) * p / (B + 1.0)
    eta_c = (cI * power_pos(I(rc['hi']), B + 1.0) + I(rho)) / I(E.lo)
    eta_c = eta_c.hi
    assert eta_c.max() < 0.5
    eta_0 = ((cI * power_pos(S0, B) + Rhat0) / e_lo).hi
    assert eta_0 < 0.5
    Lsum = fsum_bound(I(eta_c) / (1.0 - I(eta_c)) * I(width))
    Lam = (Lsum + S0 * I(eta_0) / (1.0 - I(eta_0))) / (PI * 3.0)
    Lam = I(Lam.hi)
    eta = I(eta_c[-1])                                   # eta(pi): the last cell ends at pi
    assert rc['hi'][-1] >= PI.hi
    two3 = frac(Fraction(2, 3))
    lo = X0 * exp(log(1.0 - eta) * two3) * exp(-Lam)
    hi = X0 * exp(log(1.0 + eta) * two3) * exp(Lam)
    HL = I(lo.lo, hi.hi)
    log_('H/lambda in [%s, %s], width <= %s; theta <= %s; total %.1f s' % (_f(HL.lo, 15, False), _f(HL.hi, 15, True), _e(up(HL.hi - HL.lo), 3, True), _f((I(thmax) + I(r) * p * pib).hi, 12, True), time.time() - t0))
    return dict(HL=HL, D=D, delta=delta, r=r, C2=C2, Rsup=Rsup, kappa=KAPPA, Nloc=float(Nloc.hi), Ml=float(Ml.hi),
                g1=g1, g2=g2, Smax=Smax, gE=gE, eta=float(eta.hi), X0=X0, Dsmall=float(Dsmall), Dcells=float(Ncells.max()))

# ---------------------------------------------------------------------------
# Data: the approximate solution (binary64 numbers, used as exact rationals).
# h(zeta) = sum_j sum_k C[j][k] (1-zeta)^{ALPHA[j]} zeta^k, ALPHA[j] = j*mu.
# ---------------------------------------------------------------------------
ALPHA_HEX = ["0x0.0p+0", "0x1.9af8c06605e40p-1", "0x1.9af8c06605e40p+0", "0x1.343a904c846b0p+1"]
K_DEG = 20
COEF_HEX = [
"-0x1.325cce94ab346p-2",
"-0x1.3de891b31b0b5p-3",
"-0x1.527867ab55e4cp-9",
"-0x1.a5d84c80c7a93p-7",
"-0x1.ad22e44e419adp-7",
"-0x1.5c18ffc2cc402p-8",
"0x1.f60e3237fb050p-9",
"0x1.2e2e88b784708p-7",
"0x1.25cbc25937ed5p-7",
"0x1.1820086666acdp-8",
"-0x1.83fb96c61c130p-10",
"-0x1.22eb1b1020288p-8",
"-0x1.4b20ac143cce5p-9",
"0x1.4a164c1af4f95p-9",
"0x1.592ee3ef1d8a7p-8",
"0x1.248359a3860d3p-10",
"-0x1.93ffe35533a4fp-8",
"-0x1.4e8bcb58664f3p-8",
"0x1.1d9be0dc86229p-10",
"-0x1.a957a9f34cf30p-8",
"0x1.1c1b49425277fp-7",
"-0x1.97bb6082e3d62p-3",
"-0x1.f967268a90f1dp-5",
"-0x1.0505df16736d6p-7",
"0x1.3bbfb3616b981p-7",
"0x1.b227ca6c8a05fp-7",
"0x1.75806dc41dbacp-7",
"0x1.038337a9b0766p-7",
"0x1.533c798f72d10p-8",
"0x1.1687f29b39298p-8",
"0x1.26f4c8ad9c39cp-8",
"0x1.febde6427a880p-9",
"0x1.35a4cbc59b9d6p-11",
"-0x1.3f27f604c6c4ap-8",
"-0x1.1bc5b46f16ba4p-7",
"-0x1.b7e165f443640p-8",
"-0x1.679cb96a1a5dap-10",
"-0x1.25a03fc3dea0bp-9",
"-0x1.bfb873838d400p-8",
"0x1.0e476b91e2362p-7",
"0x1.04374b48e9cadp-7",
"-0x1.e2e8573d49149p-10",
"-0x1.ca0063b9241bfp-5",
"-0x1.7e93be46cad22p-9",
"0x1.b37c21dcd4243p-7",
"0x1.1b7115f552a00p-6",
"0x1.3a683a397192dp-6",
"0x1.3ffce5145c0e9p-6",
"0x1.0e2dc547ac016p-6",
"0x1.3cd04a62ff9f6p-7",
"0x1.1cfc400de8d5dp-10",
"-0x1.779ffc0b0d643p-8",
"-0x1.014ebaa84a7f8p-7",
"-0x1.53afee1a11242p-8",
"-0x1.483e3d4d7f546p-10",
"-0x1.53915a50088ddp-11",
"-0x1.b45fbbd61e71bp-9",
"-0x1.1f0342075ace3p-9",
"0x1.429f96e174575p-8",
"0x1.4974eb521dc1fp-10",
"-0x1.aabd0de0862c2p-11",
"-0x1.9f545882bc36bp-8",
"-0x1.59f6247c66fd5p-16",
"0x1.11756a660bbcep-7",
"0x1.029d6e7e18832p-5",
"0x1.ca927f93bda9fp-6",
"0x1.07102cf05e863p-6",
"0x1.d5b4a0270b1fep-8",
"0x1.1a68f84bffe74p-8",
"0x1.772a8eae42e0dp-8",
"0x1.01915fc6a206dp-7",
"0x1.e35eba81846bbp-8",
"0x1.5af9790803825p-9",
"-0x1.57495622b3720p-8",
"-0x1.9c5b5f238df85p-7",
"-0x1.ee8a665e91fb0p-7",
"-0x1.8169e5e8bb713p-7",
"-0x1.072f346267591p-7",
"-0x1.808b9347d5c19p-7",
"-0x1.2975949dff064p-6",
"-0x1.1a0f8e0dbebe1p-7",
"-0x1.f7e05f21c0187p-8",
"-0x1.2580f72b8907ep-14",
"0x1.b53a0fad1542bp-25"
]

PARAMS = dict(beta=0.25,        # weight w(s) = s^(beta-1)
              s0=1e-12, r0=0.05,          # small-s region of the residual / polydisc radius
              qR=1.05, hR=0.004, dR=10,   # residual grid: ratio, max cell length, Taylor degree
              nser=12, sser=5e-4,         # crest expansion of R: total degree, used on cells up to sser
              eps_r=1e-6,                 # radius r = delta/(1 - D - eps_r), checked below
              s1=1e-6,                    # operator-norm rows: local analysis below s1
              qD0=1.3, sD=1e-8, qD=1.02, hD=0.01)   # operator-norm grid


# ---------------------------------------------------------------------------
# Add-on: open re-check of global uniqueness (Kobayashi, MHF 2007-8, Thms 2.1-2.3) with our own
# discretisation; see README section 9b. It runs after the enclosure above is complete, writes only to
# standard error and cannot change the printed interval: any failure or overrun only reports that the
# uniqueness re-check did not complete.
# ---------------------------------------------------------------------------
_KOBAYASHI_SRC = r'''"""Rigorous re-implementation (own discretization) of Kobayashi's global-uniqueness criterion
for the limiting Nekrasov equation (MHF Preprint 2007-8, Theorems 2.1-2.3).

Every solution theta of (1.1) in the class 0 < theta < pi/2, theta(pi) = 0 satisfies
L_n <= theta <= U_n for the step functions produced here (Thm 2.2 start + Thm 2.1 iteration,
with J bounded from above/below cell by cell).  Then Thm 2.3: if sup G(U,L,g)/g < 1 the
solution is unique.  All bounds use outward-rounded interval arithmetic (run.py primitives).

Discretisation (ours, not Kobayashi's):
 * cells (x_k, x_{k+1}]: x_1 = X1, geometric ratio Q up to XG, then uniform step H to pi;
 * crest cell (0, x_1]: scale-invariant bound with the dilogarithm (closed form of the
   local integral) plus a far part;
 * other cells S = [s0, s1], r = s1/s0: (A) t <= TAU* s: scaled variable t = s tau, window
   envelopes max/min of sin U, sin L over [y, r y] (removes the s-dependence), panels in tau;
   (B) t >= TAU* s: box bounds in (s, t) using monotonicity of the integrand in a, b, m.
"""
import sys, time, math
import numpy as np
from fractions import Fraction

I, dn, up = R.I, R.dn, R.up
PI = R.PI; PIL, PIH = float(PI.lo), float(PI.hi)
TWOPIL, TWOPIH = float((PI * 2.0).lo), float((PI * 2.0).hi)
SIXPI = PI * 6.0

def log(a): return R.log(a)
def sincos(a): return R.sincos(a)

# ------------------------------------------------------------------ parameters
P = dict(CHUNK=60, TA=1.0003, TT=1e7, DOSC=0.0, TAG='run', NA1=2500, NA2=2500, NA3=2500, X1=1e-10, Q=1.02, XG=0.1, H=0.004, TAUS=32.0, GA=1.03, DELTA=1e-7, TAU0=1e-7,
         GB=1.02, KW=1e4, NIT=150, NPOW=12, WORKERS=8)
def make_grid():
    x = [0.0, P['X1']]
    while x[-1] < P['XG']: x.append(x[-1] * P['Q'])
    n = int(math.ceil((PIH - x[-1]) / P['H']))
    xs = np.linspace(x[-1], PIH, n + 1)[1:]
    return np.array(x + list(xs))

# ------------------------------------------------------------------ step-function utilities
class Sparse:
    """range max / min over cell values (inclusive index ranges)"""
    def __init__(self, v, op):
        self.op = op; self.t = [np.asarray(v, float)]
        k = 1
        while 2 * k <= len(v):
            p = self.t[-1]; self.t.append(op(p[:-k], p[k:])); k *= 2
    def q(self, i, j):
        i = np.asarray(i); j = np.asarray(j)
        n = np.maximum(j - i + 1, 1)
        k = np.frexp(n.astype(float))[1] - 1          # floor(log2 n), exact
        k = np.minimum(k, len(self.t) - 1)
        out = np.empty(np.broadcast(i, j).shape)
        for kk in np.unique(k):
            m = (k == kk)
            tt = self.t[kk]
            out[m] = self.op(tt[np.broadcast_to(i, m.shape)[m]], tt[(np.broadcast_to(j, m.shape)[m] - (1 << kk) + 1)])
        return out

def cell_of(x):
    """cell index k with x_k < x <= x_{k+1} (x in (0, pi]); x <= 0 -> 0"""
    return np.clip(np.searchsorted(X, x, side='left') - 1, 0, N - 1)

class Cum:
    """cumulative integral C(x) = int_0^x f of a nonnegative step function f (interval per cell)"""
    def __init__(self, flo, fhi):
        self.flo = np.maximum(np.asarray(flo, float), 0.0); self.fhi = np.asarray(fhi, float)
        c = R.cumsum_bound(I(self.flo, self.fhi) * WID, axis=0)
        self.clo = np.concatenate([[0.0], np.maximum(c.lo, 0.0)]); self.chi = np.concatenate([[0.0], c.hi])
        self.smax = Sparse(self.fhi, np.maximum); self.smin = Sparse(self.flo, np.minimum)
    def hi(self, x):
        x = np.minimum(np.maximum(x, 0.0), X[-1]); k = cell_of(x)
        return up(self.chi[k] + up(self.fhi[k] * np.maximum(up(x - X[k]), 0.0)))
    def lo(self, x):
        x = np.minimum(np.maximum(x, 0.0), X[-1]); k = cell_of(x)
        return np.maximum(dn(self.clo[k] + dn(self.flo[k] * np.maximum(dn(x - X[k]), 0.0))), 0.0)
    def maxf(self, a, b):   # max of f over [a, b]
        return self.smax.q(cell_of(a), np.maximum(cell_of(b), cell_of(a)))
    def minf(self, a, b):
        return self.smin.q(cell_of(a), np.maximum(cell_of(b), cell_of(a)))

def window(vlo, vhi, rhi):
    """forward max window [y, r y] of vhi and backward min window [y/r, y] of vlo, as step functions"""
    jf = cell_of(up(X[1:] * rhi)); jb = cell_of(dn(X[:-1] / rhi))
    jb = np.minimum(jb, np.arange(N))
    smax = Sparse(vhi, np.maximum); smin = Sparse(vlo, np.minimum)
    ar = np.arange(N)
    return smax.q(ar, np.maximum(jf, ar)), smin.q(jb, ar)

_YM = Fraction(17158, 100000); _KL = 8
_LTAIL = float(R.frac(2 * _YM ** (2 * _KL + 3) / ((2 * _KL + 3) * (1 - _YM * _YM))).hi)
def _logpt(x, upper):
    """log of float array x > 0 (run.py's method with 9 atanh terms; |y| <= 0.1716)"""
    m, e = np.frexp(x)
    small = m < 0.7071067811865476
    m = np.where(small, m * 2.0, m); e = np.where(small, e - 1, e)
    M = I(m); y = (M - 1.0) / (M + 1.0); y2 = y.sqr()
    assert np.all(np.abs(y.lo) < 0.17158) and np.all(np.abs(y.hi) < 0.17158)
    sm = I(0.0)
    for k in range(_KL, -1, -1):
        sm = sm * y2 + I(1.0) / float(2 * k + 1)
    sm = y * sm * 2.0
    sm = I(dn(sm.lo - _LTAIL), up(sm.hi + _LTAIL))
    r = sm + R.LN2 * I(e.astype(float))
    return r.hi if upper else r.lo
def Ilog1p_hi(x):   # upper bound of log(1+x) for x >= 0 (x an upper bound of the true argument)
    x = np.asarray(x, float)
    bad = ~np.isfinite(x) | (x > 1e300)          # nan/inf (0/0, x/0): no information -> +inf
    xx = np.where(bad, 0.0, np.maximum(x, 0.0))
    return np.where(bad, np.inf, _logpt(up(1.0 + xx), True))
def Ilog1p_lo(x):
    x = np.asarray(x, float)
    bad = ~np.isfinite(x)
    xx = np.where(bad, 0.0, np.minimum(np.maximum(x, 0.0), 1e300))
    return np.where(bad, 0.0, np.maximum(_logpt(np.maximum(dn(1.0 + xx), 1.0), False), 0.0))

def cotint(ta, tb):
    """enclosure of int_ta^tb cot(t/2) dt = 2 log(sin(tb/2)/sin(ta/2)), 0 < ta <= tb <= pi"""
    sa, _ = sincos(I(ta) * 0.5); sb, _ = sincos(I(tb) * 0.5)
    v = (log(I(np.maximum(sb.lo, 1e-300), sb.hi)) - log(I(np.maximum(sa.lo, 1e-300), sa.hi))) * 2.0
    return np.maximum(v.lo, 0.0), v.hi

# ------------------------------------------------------------------ panels
def tau_panels():
    """panel density ~ 1/sqrt(|F'| w): Chebyshev-type in (0,1), quadratic in (1,2), tau^(-1/2) in (2, TAU*)"""
    n1, n2, n3 = P['NA1'], P['NA2'], P['NA3']
    v = np.arange(n1 + 1) / n1
    t1 = np.sin(np.pi * v / 2) ** 2; t1[-1] = 1.0
    t2 = 1.0 + (np.arange(n2 + 1) / n2) ** 2
    w = np.linspace(2 ** -0.5, P['TAUS'] ** -0.5, n3 + 1)
    t3 = 1.0 / w ** 2; t3[0] = 2.0; t3[-1] = P['TAUS']
    br = np.unique(np.concatenate([t1[1:], t2, t3]))
    return br

# cells: groups with a common window ratio
def groups():
    gs = []; k = 0; ncell = N - 1
    geo = np.where(S0 < P['XG'] * 0.999)[0]
    for c in np.array_split(geo, max(1, int(np.ceil(len(geo) / P['CHUNK'])))): gs.append(c)
    rest = np.arange(len(geo), ncell)
    for c in np.array_split(rest, max(1, int(np.ceil(len(rest) / P['CHUNK'])))): gs.append(c)
    return gs

def setup(**kw):
    """(re)build the grid, the panels and the cell groups for parameters kw"""
    global X, N, WID, TB, I1, S0, S1, RLO, RHI, GROUPS
    P.update(kw)
    X = make_grid(); N = len(X) - 1
    WID = I(dn(X[1:] - X[:-1]), up(X[1:] - X[:-1]))
    TB = tau_panels(); I1 = int(np.where(TB == 1.0)[0][0])
    S0 = X[1:-1]; S1 = X[2:]
    RLO = dn(S1 / S0); RHI = up(S1 / S0)
    GROUPS = groups()

def region_a_weights():
    """per cell: t0 = s0 tau panels (upper, outward) and t1 = s1 tau panels (lower, inward)"""
    out = {}
    ta = np.outer(S0, TB[:-1]); tb = np.outer(S0, TB[1:])
    ta = dn(ta); tb = np.minimum(up(tb), PIH)
    valid_u = ta < PIL
    wlo, whi = cotint(np.where(valid_u, ta, 1.0), np.where(valid_u, np.maximum(tb, ta), 1.0))
    out['Au'] = (ta, tb, np.where(valid_u, whi, 0.0))
    ta1 = up(np.outer(S1, TB[:-1])); tb1 = np.minimum(dn(np.outer(S1, TB[1:])), PIL)
    valid_l = ta1 < tb1
    wlo1, _ = cotint(np.where(valid_l, ta1, 1.0), np.where(valid_l, tb1, 1.0))
    out['Al'] = (ta1, tb1, np.where(valid_l, wlo1, 0.0))
    return out

def region_b_panels(start, lower):
    """geometric panels from start to pi, per cell (padded)"""
    g = P['GB']; n = 2; x = float(np.min(start))
    while x < PIH: x *= g; n += 1                      # number of panels (a grid choice only)
    t = np.outer(start, g ** np.arange(n + 1))
    t = np.minimum(t, PIL if lower else PIH)
    ta, tb = t[:, :-1], t[:, 1:]
    inside = ta < PIL                      # panels must lie in (0, pi)
    if lower: ta = up(ta); tb = dn(tb)
    else: ta = dn(ta); tb = up(np.minimum(tb, PIH)); tb = np.minimum(tb, PIH)
    valid = (ta < tb) & inside
    wlo, whi = cotint(np.where(valid, ta, 1.0), np.where(valid, tb, 1.0))
    return ta, tb, np.where(valid, wlo if lower else whi, 0.0)

# ------------------------------------------------------------------ bounds of J on cells k >= 1
def box_b_upper(s0, s1, ta, tb, CU, CL):
    """region B (t >= TAU* s0 > s1 >= s): F(m,a,b) <= F(min(m_hi,a_lo), a_lo, b_hi)"""
    alo = dn(ta - s1[:, None]); ahi = up(tb - s0[:, None])
    ulo = dn(s0[:, None] + ta); uhi = up(s1[:, None] + tb)
    bhi = np.where((ulo <= PIH) & (uhi >= PIL), PIH, np.maximum(np.minimum(uhi, up(TWOPIH - ulo)), np.minimum(ulo, up(TWOPIH - ulo))))
    bhi = np.maximum(np.minimum(bhi, PIH), np.minimum(uhi, up(TWOPIH - ulo)))
    bhi = np.minimum(bhi, PIH)
    lenhi = np.minimum(up(2 * s1)[:, None], up(TWOPIH - 2 * ta))
    lenhi = np.maximum(lenhi, 0.0)
    Nhi = np.minimum(up(CU.hi(bhi) - CU.lo(alo)), up(lenhi * CU.maxf(alo, bhi)))
    Nhi = np.maximum(Nhi, 0.0)
    m = np.minimum(np.broadcast_to(s1[:, None], alo.shape), alo)
    Dlo = dn(dn(CL.lo(m) + CU.lo(alo)) - CU.hi(m))
    Dlo = np.maximum(Dlo, CL.lo(alo))                 # D >= int_0^a sin L as well
    return Nhi, Dlo

def box_b_lower(s0, s1, ta, tb, CU, CL):
    alo = dn(ta - s1[:, None]); ahi = up(tb - s0[:, None])
    ulo = dn(s0[:, None] + ta); uhi = up(s1[:, None] + tb)
    blo = dn(np.minimum(ulo, TWOPIL - uhi)); blo = np.maximum(blo, 0.0)
    lenlo = np.maximum(np.minimum(dn(2 * s0)[:, None], dn(TWOPIL - 2 * tb)), 0.0)
    Nlo = np.maximum(dn(CL.lo(blo) - CL.hi(ahi)), dn(lenlo * CL.minf(alo, up(s1[:, None] + tb))))
    Nlo = np.maximum(Nlo, 0.0)
    m = np.minimum(np.broadcast_to(s1[:, None], ahi.shape), ahi)
    Dhi = up(up(CU.hi(m) + CL.hi(ahi)) - CL.lo(m))
    return Nlo, Dhi

def J_cells(idx, CU, CL, WA, WB, Uv, Lv):
    """upper and lower bounds of J on cells idx (indices into S0/S1)"""
    s0 = S0[idx]; s1 = S1[idx]; rlo = RLO[idx]; rhi = RHI[idx]
    rw = float(rhi.max())
    PhiU, LamL = window(Lv['slo'], Uv['shi'], rw)          # max sinU fwd, min sinL bwd
    PhiL, LamU = window(Uv['slo'], Lv['shi'], rw)          # max sinL fwd, min sinU bwd
    CPhiU = Cum(PhiU, PhiU); CLamL = Cum(LamL, LamL); CPhiL = Cum(PhiL, PhiL); CLamU = Cum(LamU, LamU)
    # ---------------- region A upper (t0 = s0 tau)
    ta, tb, w = WA['Au'][0][idx], WA['Au'][1][idx], WA['Au'][2][idx]
    S0c = s0[:, None]
    leftside = (TB[1:] <= 1.0)[None, :]
    alo = np.where(leftside, dn(S0c - tb), dn(ta - S0c)); alo = np.maximum(alo, 0.0)
    ahi = np.where(leftside, up(S0c - ta), up(tb - S0c))
    ulo = dn(S0c + ta); uhi = up(S0c + tb)
    bhi = np.where((ulo <= PIH) & (uhi >= PIL), PIH, np.maximum(np.minimum(ulo, up(TWOPIH - ulo)), np.minimum(uhi, up(TWOPIH - uhi))))
    bhi = np.minimum(bhi, PIH)
    lenhi = np.where(leftside, np.minimum(up(2 * tb), up(TWOPIH - 2 * S0c)), np.minimum(up(2 * S0c), up(TWOPIH - 2 * ta)))
    lenhi = np.maximum(lenhi, 0.0)
    mx = CPhiU.maxf(alo, bhi)
    Nhi = np.maximum(np.minimum(up(CPhiU.hi(bhi) - CPhiU.lo(alo)), up(lenhi * mx)), 0.0)
    mhi = np.minimum(S0c, ahi); mp = np.minimum(mhi, alo)
    rl = rlo[:, None]; rh = rhi[:, None]
    Dlo = dn(dn(CLamL.lo(dn(rl * mp)) + CLamU.lo(dn(rl * alo))) - CLamU.hi(up(rh * mp)))
    Dlo = np.maximum(Dlo, CLamL.lo(dn(rl * alo)) * (alo <= S0c))   # m = a there: D = C_LamL(r a)
    with np.errstate(divide='ignore', invalid='ignore'):
        x = up(up(rh * Nhi) / Dlo)
    x = np.where(Dlo > 0, x, np.inf)
    gen = np.ones_like(x, bool); gen[:, 0] = False; gen[:, I1 - 1] = False; gen[:, I1] = False
    F = np.zeros_like(x)
    ok = gen & (w > 0)
    F[ok] = Ilog1p_hi(x[ok])
    upA = up(np.sum(up(F * w), axis=1) * (1 + 4e-16 * x.shape[1]))
    # first panel: <= 4 r t_b max/D
    first = up(up(up(up(4.0 * rhi) * tb[:, 0]) * mx[:, 0]) / Dlo[:, 0])
    # panels adjacent to tau = 1: F <= log(1 + c/a), c = r N/(r lam), int_0^l log(1+c/x) dx
    inner = np.zeros(len(idx))
    for j in (I1 - 1, I1):
        l = up(np.maximum(ahi[:, j], 0.0))
        lam = CLamL.minf(np.zeros_like(l), up(rhi * l))
        c = up(up(rhi * Nhi[:, j]) / dn(rlo * lam))
        val = up(up(l * Ilog1p_hi(up(c / l))) + up(c * Ilog1p_hi(up(l / c))))
        tmin = ta[:, j] if j == I1 else ta[:, j]
        cmax = cotint_max(tmin)
        inner = up(inner + up(val * cmax))
    JA_up = up(up(upA + first) + inner)
    # ---------------- region B upper: t from TAUS s0 to pi
    tbB, tbB2, wB = WB['u']
    tbB, tbB2, wB = tbB[idx], tbB2[idx], wB[idx]
    Nhi, Dlo = box_b_upper(s0, s1, tbB, tbB2, CU, CL)
    with np.errstate(divide='ignore', invalid='ignore'):
        x = np.where(wB > 0, up(Nhi / Dlo), 0.0)
    okB = wB > 0
    FB = np.zeros_like(x); FB[okB] = Ilog1p_hi(x[okB])
    JB_up = up(np.sum(up(FB * wB), axis=1) * (1 + 4e-16 * x.shape[1]))
    Jup = up((I(up(JA_up + JB_up)) / SIXPI).hi)
    DBG.update(upA=upA/6/np.pi, first=first/6/np.pi, inner=inner/6/np.pi, JB=JB_up/6/np.pi)
    # ---------------- region A lower (t1 = s1 tau)
    ta, tb, w = WA['Al'][0][idx], WA['Al'][1][idx], WA['Al'][2][idx]
    S1c = s1[:, None]
    alo = np.where(leftside, dn(S1c - tb), dn(ta - S1c)); alo = np.maximum(alo, 0.0)
    ahi = np.where(leftside, up(S1c - ta), up(tb - S1c))
    ulo = dn(S1c + ta); uhi = up(S1c + tb)
    blo = np.maximum(dn(np.minimum(ulo, TWOPIL - uhi)), 0.0)
    bhi = np.minimum(np.where((ulo <= PIH) & (uhi >= PIL), PIH, np.maximum(np.minimum(ulo, up(TWOPIH - ulo)), np.minimum(uhi, up(TWOPIH - uhi)))), PIH)
    lenlo = np.where(leftside, np.minimum(dn(2 * ta), dn(TWOPIL - 2 * S1c)), np.minimum(dn(2 * S1c), dn(TWOPIL - 2 * tb)))
    lenlo = np.maximum(lenlo, 0.0)
    Nlo = np.maximum(dn(CLamL.lo(blo) - CLamL.hi(ahi)), dn(lenlo * CLamL.minf(alo, bhi)))
    Nlo = np.maximum(Nlo, 0.0)
    mpp = np.minimum(S1c, ahi)
    Dhi = up(up(CPhiU.hi(up(mpp / rl)) + CPhiL.hi(up(ahi / rl))) - CPhiL.lo(dn(mpp / rh)))
    gen = (w > 0); gen[:, 0] = False; gen[:, I1 - 1] = False; gen[:, I1] = False
    xl = np.zeros_like(Nlo)
    xl[gen] = dn(dn(Nlo[gen] / rh.repeat(Nlo.shape[1], 1)[gen]) / Dhi[gen])
    Fl = np.zeros_like(xl); Fl[gen] = Ilog1p_lo(xl[gen])
    JA_lo = dn(np.sum(dn(Fl * w), axis=1) * (1 - 4e-16 * xl.shape[1]))
    # ---------------- region B lower: t from TAUS s1 to pi
    ta, tb, wB = WB['l']; ta, tb, wB = ta[idx], tb[idx], wB[idx]
    Nlo, Dhi = box_b_lower(s0, s1, ta, tb, CU, CL)
    okB = (wB > 0) & (Nlo > 0)
    xl = np.zeros_like(Nlo); xl[okB] = dn(Nlo[okB] / Dhi[okB])
    FB = np.zeros_like(xl); FB[okB] = Ilog1p_lo(xl[okB])
    JB_lo = dn(np.sum(dn(FB * wB), axis=1) * (1 - 4e-16 * xl.shape[1]))
    Jlo = dn((I(dn(JA_lo + JB_lo)) / SIXPI).lo)
    DBG.update(loA=JA_lo/6/np.pi, loB=JB_lo/6/np.pi)
    return Jup, Jlo

def cotint_max(t):
    """upper bound of cot(t/2) (t > 0 small or moderate)"""
    s, c = sincos(I(t) * 0.5)
    return (c / I(np.maximum(s.lo, 1e-300), s.hi)).hi

# ------------------------------------------------------------------ crest cell (0, x_1]
import mpmath
_iv = mpmath.iv
def _li2_series(x, K=60):
    """sum_{k>=1} x^k/k^2 for an interval 0 <= x <= 0.51, with the tail bound"""
    s = _iv.mpf(0); p = _iv.mpf(1)
    for k in range(1, K + 1):
        p = p * x; s = s + p / (k * k)
    xb = float(mpmath.mpf(x.b))
    assert 0 <= xb <= 0.51
    tail = mpmath.mpf(xb) ** (K + 1) / ((K + 1) ** 2 * (1 - mpmath.mpf(xb)))
    return s + _iv.mpf([0, tail * (1 + mpmath.mpf(2) ** -40)])

def _li2_point(zf):
    """enclosure of Li2(z) for a float z < 1 (Li2 is increasing on (-inf, 1))"""
    z = _iv.mpf(zf); pi2_6 = _iv.pi ** 2 / 6
    if zf < -1:
        w = 1 / z                                  # in (-1, 0)
        return -pi2_6 - _iv.log(-z) ** 2 / 2 - _li2_w(w)
    if zf <= 0:
        return _li2_w(z)
    if zf <= 0.5:
        return _li2_series(z)
    return pi2_6 - _iv.log(z) * _iv.log(1 - z) - _li2_series(1 - z)

def _li2_w(w):
    """Li2(w), w in [-1, 0]: Landen, Li2(w) = -Li2(w/(w-1)) - log^2(1-w)/2, w/(w-1) in [0, 1/2]"""
    x = w / (w - 1)
    x = _iv.mpf([max(mpmath.mpf(0), x.a), x.b])
    return -_li2_series(x) - _iv.log(1 - w) ** 2 / 2

_TAUP = None
def _taup():
    """geometric panels on [2, TT] (ratio TA) for the two tau > 2 integrals of the crest cell"""
    global _TAUP
    if _TAUP is None or _TAUP[0] != (P['TA'], P['TT']):
        n = 0; x = 2.0
        while x < P['TT']: x *= P['TA']; n += 1          # number of panels (a grid choice only)
        t = 2.0 * P['TA'] ** np.arange(n + 1); t[0] = 2.0; t[-1] = max(t[-1], P['TT'])
        _TAUP = ((P['TA'], P['TT']), t[:-1], t[1:], up(t[1:] - t[:-1]), dn(t[1:] - t[:-1]))
    return _TAUP[1:]

def _tail_sum(fa_hi, fb_lo, dhi, dlo, upper):
    return float(up(np.sum(up(fa_hi * dhi)) * (1 + 4e-16 * len(dhi)))) if upper else \
           float(dn(np.sum(dn(fb_lo * dlo)) * (1 - 4e-16 * len(dlo))))

def _A_int(rho, upper):
    """int_2^inf (2/tau) log(1 + 2 rho/(tau - 1)) dtau (decreasing integrand), upper or lower bound"""
    ta, tb, dhi, dlo = _taup()
    if upper:
        x = up(up(2.0 * rho) / dn(ta - 1.0)); f = up(up(2.0 / ta) * Ilog1p_hi(x))
        tail = float(up(up(4.0 * rho) * float(log(I(P['TT']) / I(P['TT'] - 1.0)).hi)))
        return float(up(_tail_sum(f, None, dhi, dlo, True) + tail))
    x = dn(dn(2.0 * rho) / up(tb - 1.0)); f = dn(dn(2.0 / tb) * Ilog1p_lo(x))
    return _tail_sum(None, f, dhi, dlo, False)

def _B_int(Phi, Lam, Psi, upper):
    """int_2^inf (2/tau) log(1 + 2 Phi/(Lam + Psi (tau - 2))) dtau (decreasing integrand)"""
    ta, tb, dhi, dlo = _taup()
    if upper:
        x = up(up(2.0 * Phi) / dn(Lam + dn(Psi * dn(ta - 2.0)))); f = up(up(2.0 / ta) * Ilog1p_hi(x))
        tail = float(up(up(2.0 * up(Phi / Psi)) * float(log(I(P['TT']) / I(P['TT'] - 2.0)).hi)))
        return float(up(_tail_sum(f, None, dhi, dlo, True) + tail))
    x = dn(dn(2.0 * Phi) / up(Lam + up(Psi * up(tb - 2.0)))); f = dn(dn(2.0 / tb) * Ilog1p_lo(x))
    return _tail_sum(None, f, dhi, dlo, False)

def crest_local(Phi, Lam, Psi, upper):
    """(1/6pi) int_0^inf (2/tau) log(1 + N/D) dtau on the crest cell (README section 9b):
    int_0^2 = J_inf(rho) - A(rho), J_inf(rho) = 4 (pi^2/6 - Li2(1 - 2 rho)), rho = Phi/Lam; tau > 2: B."""
    rho = float(up(Phi / Lam)) if upper else float(dn(Phi / Lam))
    li = _li2_point(float(dn(1.0 - 2.0 * rho)) if upper else float(up(1.0 - 2.0 * rho)))
    # 1 - 2 rho is rounded so that Li2 moves in the safe direction (Li2 increasing)
    Jinf = 4 * (_iv.pi ** 2 / 6 - li)
    if upper:
        tot = Jinf - _iv.mpf(_A_int(rho, False)) + _iv.mpf(_B_int(Phi, Lam, Psi, True))
        return float(mpmath.mpf((tot / (6 * _iv.pi)).b)) * (1 + 2 ** -50)
    tot = Jinf - _iv.mpf(_A_int(rho, True)) + _iv.mpf(_B_int(Phi, Lam, Psi, False))
    return float(mpmath.mpf((tot / (6 * _iv.pi)).a)) * (1 - 2 ** -50)

def crest(CU, CL, Uv, Lv):
    x1 = X[1]; W = P['KW'] * x1
    kW = cell_of(W)
    Phi = float(np.max(Uv['shi'][:kW + 1])); Psi = float(np.min(Uv['slo'][:kW + 1]))
    Lam = float(np.min(Lv['slo'][:kW + 1])); PhiL = float(np.max(Lv['shi'][:kW + 1]))
    if Lam <= 0: return PIH / 2, 0.0
    near_up = crest_local(Phi, Lam, Psi, True)
    # far part t in [W - x1, pi], s in [0, x1]: box bound
    st = dn(W - x1)
    ta, tb, wB = region_b_panels(np.array([st]), False)
    Nhi, Dlo = box_b_upper(np.array([0.0]), np.array([x1]), ta, tb, CU, CL)
    x = np.where(wB > 0, up(Nhi / Dlo), 0.0)
    F = np.zeros_like(x); F[wB > 0] = Ilog1p_hi(x[wB > 0])
    far = float(up(np.sum(up(F * wB)) * (1 + 4e-16 * x.size)))
    Jup = float(up(near_up + float((I(far) / SIXPI).hi)))
    # lower: N >= Lam (b-a), D <= Phi a (tau<2), D <= Phi + PhiL (tau-2) (tau>2); truncation tau < K and cot >= 2/tau - s^2 tau/4
    K = float(dn((W - x1) / x1))
    near_lo = crest_local(Lam, Phi, PhiL, False)
    corr = float(up(up(4.0 * float(log(I(K) / I(K - 1.0)).hi)) + up(up(up(x1 * x1) / 4.0) * up(7.7 + up(4.0 * K)))))
    Jlo = float(dn(near_lo - float((I(corr) / SIXPI).hi)))
    return Jup, Jlo

# ------------------------------------------------------------------ G(U, L, g) upper bounds (Thm 2.3)
def G_cells(idx, CU, CL, CG, WA, WB, Uv, Lv, Gam):
    """upper bound of sup_{s in cell} G(U, L, g)(s); Gam = cos(L).hi * g per cell"""
    s0 = S0[idx]; s1 = S1[idx]; rlo = RLO[idx]; rhi = RHI[idx]
    rw = float(rhi.max())
    PhiU, LamL = window(Lv['slo'], Uv['shi'], rw)
    GamW, _ = window(Gam, Gam, rw)
    CPhiU = Cum(PhiU, PhiU); CLamL = Cum(LamL, LamL); CGam = Cum(GamW, GamW)
    ta, tb, w = WA['Au'][0][idx], WA['Au'][1][idx], WA['Au'][2][idx]
    S0c = s0[:, None]; rl = rlo[:, None]; rh = rhi[:, None]
    leftside = (TB[1:] <= 1.0)[None, :]
    alo = np.maximum(np.where(leftside, dn(S0c - tb), dn(ta - S0c)), 0.0)
    ahi = np.where(leftside, up(S0c - ta), up(tb - S0c))
    ulo = dn(S0c + ta); uhi = up(S0c + tb)
    bhi = np.minimum(np.where((ulo <= PIH) & (uhi >= PIL), PIH, np.maximum(np.minimum(ulo, up(TWOPIH - ulo)), np.minimum(uhi, up(TWOPIH - uhi)))), PIH)
    lenhi = np.maximum(np.where(leftside, np.minimum(up(2 * tb), up(TWOPIH - 2 * S0c)), np.minimum(up(2 * S0c), up(TWOPIH - 2 * ta))), 0.0)
    mxU = CPhiU.maxf(alo, bhi); mxG = CGam.maxf(alo, bhi)
    Nhi = np.maximum(np.minimum(up(CPhiU.hi(bhi) - CPhiU.lo(alo)), up(lenhi * mxU)), 0.0)
    Qd = np.maximum(np.minimum(up(CGam.hi(bhi) - CGam.lo(alo)), up(lenhi * mxG)), 0.0)
    mhi = np.minimum(S0c, ahi)
    z = np.zeros_like(ahi)
    q2 = up(CGam.maxf(z, ahi) / CLamL.minf(z, up(rh * ahi)))
    with np.errstate(divide='ignore', invalid='ignore'):
        q1 = up(up(rh * CGam.hi(mhi)) / CLamL.lo(dn(rl * alo)))
    q1 = np.where(np.isfinite(q1) & (alo > 0), q1, np.inf)
    QIa = np.minimum(q1, q2)
    blo = np.maximum(dn(np.minimum(dn(rl * dn(S0c + ta)), dn(TWOPIL - up(rh * up(S0c + tb))))), 0.0)
    Ib = CLamL.lo(blo)
    num = up(up(Nhi * QIa) + Qd)
    with np.errstate(divide='ignore', invalid='ignore'):
        val = up(up(rh * num) / Ib)
    val = np.where(Ib > 0, val, np.inf)
    # scale-free bound: N <= (b-a) max sinU <= b max sinU, Q(b)-Q(a) <= b max Gam, I(b) >= b min_{[0,b]} sin L,
    # Q(m)/I(a) <= max Gam / min_{[0,a]} sin L; b <= min(s1 (1+tau_b), 2pi - s0 (1+tau_a)) in original units
    tauA = TB[:-1][None, :]; tauB = TB[1:][None, :]
    borig = np.minimum(up(s1[:, None] * up(1.0 + tauB)), up(TWOPIH - dn(S0c * dn(1.0 + tauA))))
    borig = np.minimum(np.maximum(borig, 0.0), PIH)
    mL = CL.minf(np.zeros_like(borig), borig)
    MU = float(np.max(Uv['shi'])); MG = float(np.max(Gam))
    with np.errstate(divide='ignore', invalid='ignore'):
        valt = up(up(up(MU * up(MG / mL)) + MG) / mL)
    val = np.minimum(val, np.where(mL > 0, valt, np.inf))
    ok = w > 0; ok[:, 0] = False
    assert np.all(np.isfinite(val[ok])), 'G region A'
    GA = up(np.sum(np.where(ok, up(val * w), 0.0), axis=1) * (1 + 4e-16 * w.shape[1]))
    # first panel: cot <= 2/t, N <= 2 t maxPhiU, Qd <= 2 t maxGam
    # tau in (0, TB[0]]: m <= s0, a in [s0 - tb, s0], b >= s (so I(b) >= (s/s1) C_LamL(s1) = (s/s1) C_LamL(r s0))
    alo0 = dn(s0 - tb[:, 0]); z0 = np.zeros_like(s0)
    q10 = up(up(rhi * CGam.hi(s0)) / CLamL.lo(dn(rlo * alo0)))
    q20 = up(CGam.maxf(z0, s0) / CLamL.minf(z0, up(rhi * s0)))
    QIa0 = np.minimum(np.where(np.isfinite(q10), q10, np.inf), np.where(np.isfinite(q20), q20, np.inf))
    Ib0 = CLamL.lo(dn(rlo * s0))
    first = up(up(up(4.0 * tb[:, 0]) * up(rhi * up(up(mxU[:, 0] * QIa0) + mxG[:, 0]))) / Ib0)
    assert np.all(np.isfinite(first)), 'G first panel'
    # region B
    ta, tb, wB = WB['u']; ta, tb, wB = ta[idx], tb[idx], wB[idx]
    GB = gbox(s0, s1, ta, tb, wB, CU, CL, CG)
    return up((I(up(up(GA + first) + GB)) / SIXPI).hi)

def gbox(s0, s1, ta, tb, wB, CU, CL, CG):
    alo = np.maximum(dn(ta - s1[:, None]), 0.0); ahi = up(tb - s0[:, None])
    ulo = dn(s0[:, None] + ta); uhi = up(s1[:, None] + tb)
    bhi = np.minimum(np.where((ulo <= PIH) & (uhi >= PIL), PIH, np.maximum(np.minimum(ulo, up(TWOPIH - ulo)), np.minimum(uhi, up(TWOPIH - uhi)))), PIH)
    blo = np.maximum(dn(np.minimum(ulo, TWOPIL - uhi)), 0.0)
    lenhi = np.maximum(np.minimum(up(2 * s1)[:, None], up(TWOPIH - 2 * ta)), 0.0)
    Nhi = np.maximum(np.minimum(up(CU.hi(bhi) - CU.lo(alo)), up(lenhi * CU.maxf(alo, bhi))), 0.0)
    Qd = np.maximum(np.minimum(up(CG.hi(bhi) - CG.lo(alo)), up(lenhi * CG.maxf(alo, bhi))), 0.0)
    m = np.minimum(np.broadcast_to(s1[:, None], ahi.shape), ahi)
    ok = wB > 0
    with np.errstate(divide='ignore', invalid='ignore'):
        QIa = up(CG.hi(m) / CL.lo(alo))
        val = up(up(up(Nhi * QIa) + Qd) / CL.lo(blo))
        mL = CL.minf(np.zeros_like(bhi), bhi)
        MU = float(np.max(CU.fhi)); MG = float(np.max(CG.fhi))
        valt = up(up(up(MU * up(MG / mL)) + MG) / mL)
    val = np.where(np.isfinite(val), val, np.inf)
    val = np.minimum(val, np.where(mL > 0, valt, np.inf))
    assert np.all(np.isfinite(val[ok])), 'G region B'
    return up(np.sum(np.where(ok, up(val * wB), 0.0), axis=1) * (1 + 4e-16 * wB.shape[1]))

def G_crest(CU, CL, CG, Uv, Lv, Gam):
    x1 = X[1]; W = P['KW'] * x1; kW = cell_of(W)
    Phi0 = float(np.max(Uv['shi'][:kW + 1])); LamW = float(np.min(Lv['slo'][:kW + 1])); GamW = float(np.max(Gam[:kW + 1]))
    rho = I(Phi0) / I(LamW)
    A1 = R.LN2 * 4.0 + (R.log(I(4.0)) - R.log(I(3.0))) * 6.0
    A2 = R.LN2 * 8.0
    near = (I(GamW) / I(LamW)) * (rho * A1 + A2)
    st = dn(W - x1)
    ta, tb, wB = region_b_panels(np.array([st]), False)
    far = gbox(np.array([0.0]), np.array([x1]), ta, tb, wB, CU, CL, CG)[0]
    return float(((near + I(far)) / SIXPI).hi)

def Gstar(U, L, g, WA, WB):
    Uv, Lv = stepdata(U, L)
    Gam = up(Lv['chi'] * g)
    CU = Cum(Uv['slo'], Uv['shi']); CL = Cum(Lv['slo'], Lv['shi']); CG = Cum(Gam, Gam)
    out = np.full(N, np.inf)
    for idx in GROUPS:
        out[idx + 1] = G_cells(idx, CU, CL, CG, WA, WB, Uv, Lv, Gam)
    out[0] = G_crest(CU, CL, CG, Uv, Lv, Gam)
    return out

def criterion(U, L, WA, WB, npow, g=None, deadline=None, target=None):
    g = np.ones(N) if g is None else g
    t0 = time.time()
    for it in range(npow):
        Gg = Gstar(U, L, g, WA, WB)
        ratio = up(Gg / g)
        k = int(np.argmax(ratio))
        LOG('power %2d: sup G*(g)/g <= %.6f at s=%.3g  (%.0f s)' % (it, ratio.max(), X[k], time.time() - t0))
        if target is not None and ratio.max() < target: return float(ratio.max()), g, ratio
        if deadline is not None and time.time() > deadline: return float(ratio.max()), g, ratio
        g_cert = g
        g = np.maximum(Gg / Gg.max(), 1e-6)
    return float(ratio.max()), g_cert, ratio      # g_cert is the g for which ratio was certified

# ------------------------------------------------------------------ iteration
def stepdata(U, L):
    sU, cU = sincos(I(U)); sL, cL = sincos(I(L))
    return dict(shi=sU.hi, slo=np.maximum(sU.lo, 0.0), chi=cU.hi), dict(shi=sL.hi, slo=np.maximum(sL.lo, 0.0), chi=cL.hi)

DBG = {}
def LOG(m): print(m, file=sys.stderr, flush=True)

def iterate(U, L, WA, WB, nit, deadline=None, stall=0.002):
    """bound iteration (Thm 2.1); stops after nit steps, at the deadline, or when the max gap
    improves by less than a relative `stall` over 3 steps"""
    hist = []; t0 = time.time()
    for it in range(nit):
        Uv, Lv = stepdata(U, L)
        CU = Cum(Uv['slo'], Uv['shi']); CL = Cum(Lv['slo'], Lv['shi'])
        Jup = np.full(N, np.inf); Jlo = np.full(N, -np.inf)
        for idx in GROUPS:
            ju, jl = J_cells(idx, CU, CL, WA, WB, Uv, Lv)
            Jup[idx + 1] = ju; Jlo[idx + 1] = jl
        cu, cl = crest(CU, CL, Uv, Lv)
        Jup[0] = cu; Jlo[0] = cl
        U = np.minimum(U, Jup); L = np.maximum(L, Jlo)
        assert np.all(L <= U), 'lower bound above upper bound'
        gap = U - L; hist.append(float(gap.max()))
        if it % 5 == 0:
            LOG('it %3d  max gap %.3e  crest [%.6f, %.6f]  (%.0f s)' % (it, gap.max(), L[0], U[0], time.time() - t0))
        if len(hist) > 4 and hist[-1] < 0.2 and hist[-1] > (1 - stall) * hist[-4]: break
        if deadline is not None and time.time() > deadline: break
    return U, L, hist

def project(Xc, Uc, Lc):
    """step bounds on the old grid Xc -> valid step bounds on the current grid X"""
    ia = np.clip(np.searchsorted(Xc, X[:-1], side='right') - 1, 0, len(Uc) - 1)
    ib = np.clip(np.searchsorted(Xc, X[1:], side='left') - 1, 0, len(Uc) - 1)
    ib = np.maximum(ib, ia)
    return Sparse(Uc, np.maximum).q(ia, ib), Sparse(Lc, np.minimum).q(ia, ib)

STAGES = [dict(X1=1e-8, Q=1.08, XG=0.1, H=0.02, NA1=300, NA2=300, NA3=200, GB=1.05, NIT=80),
          dict(X1=1e-10, Q=1.02, XG=0.1, H=0.004, NA1=1200, NA2=1200, NA3=800, GB=1.03, NIT=40)]

NPOW = 12       # fixed number of power steps for g: the printed bound does not depend on the machine

def uniqueness(budget=None, target=None, npow=NPOW, stages=None):
    """returns (certified sup G/g or None, log lines); never raises"""
    t0 = time.time(); deadline = None        # fixed work; the caller's SIGALRM is the only time limit
    try:
        Xc = None
        for k, st in enumerate(stages or STAGES):
            setup(**st)
            WA = region_a_weights()
            WB = dict(u=region_b_panels(dn(P['TAUS'] * S0), False), l=region_b_panels(up(P['TAUS'] * S1), True))
            if Xc is None:
                U = np.full(N, float(up(PIH / 2))); L = np.where(X[1:] <= PIL / 2, float(dn(0.00005)), 0.0)
            else:
                U, L = project(Xc, U, L)
            LOG('stage %d: %d cells, %d tau panels, weights %.0f s' % (k, N, len(TB) - 1, time.time() - t0))
            U, L, hist = iterate(U, L, WA, WB, st['NIT'], deadline=deadline)
            Xc = X.copy()
            LOG('stage %d: max gap %.3e after %d its (%.0f s)' % (k, hist[-1], len(hist), time.time() - t0))
        val, g, ratio = criterion(U, L, WA, WB, npow)
        LOG('uniqueness: sup G(U,L,g)/g <= %.6f after k = %d/%d power steps (%.0f s)' % (val, npow, npow, time.time() - t0))
        return val, npow
    except Exception as e:      # the add-on must never break the main proof
        LOG('uniqueness check failed: %r' % (e,))
        return None

'''

def uniqueness_check(budget):
    import types
    ns = {'__name__': 'kobayashi',
          'R': types.SimpleNamespace(**{k: globals()[k] for k in ['I', 'LN2', 'PI', 'cumsum_bound', 'dn', 'frac', 'log', 'sincos', 'up']})}
    import signal
    def _stop(signum, frame): raise TimeoutError('hard time limit of the add-on')
    hard = int(UNIQ_HARD - (time.time() - T_START))
    if hard < 30: return None
    old_handler = signal.signal(signal.SIGALRM, _stop); signal.alarm(hard)
    try:
        exec(compile(_KOBAYASHI_SRC, 'kobayashi', 'exec'), ns)
        return ns['uniqueness']()
    except BaseException as e:      # also the alarm and MemoryError
        log_('uniqueness re-check: not completed (%r)' % (e,))
        return None
    finally:
        signal.alarm(0); signal.signal(signal.SIGALRM, old_handler)

T_START = time.time()
UNIQ_BUDGET = 480.0     # not a truncation: only decides whether the add-on starts
UNIQ_TOTAL = 540.0      # do not start it after this total time
UNIQ_HARD = 570.0       # hard stop of the add-on (SIGALRM), inside the 600 s limit

def main():
    ALPHA = [float.fromhex(a) for a in ALPHA_HEX]
    c = [float.fromhex(x) for x in COEF_HEX]
    COEF = [c[j * (K_DEG + 1):(j + 1) * (K_DEG + 1)] for j in range(len(ALPHA))]
    # exponents must be exact integer multiples of mu (as rationals), used in the small-s analysis
    assert ALPHA[0] == 0.0 and all(Fraction(ALPHA[j]) == j * Fraction(ALPHA[1]) for j in range(len(ALPHA)))
    out = certify(ALPHA, COEF, PARAMS)
    HL = out['HL']
    lo = Fraction(float(HL.lo)); hi = Fraction(float(HL.hi))
    den = 10 ** 15
    a = Fraction(math.floor(lo * den), den); b = Fraction(math.ceil(hi * den), den)
    assert a <= lo and hi <= b
    fmt = lambda q: '%d.%015d' % (q.numerator * (den // q.denominator) // den, q.numerator * (den // q.denominator) % den)
    log_('enclosure [%s, %s], width %s' % (fmt(a), fmt(b), float(b - a)))
    budget = min(UNIQ_BUDGET, UNIQ_TOTAL - (time.time() - T_START))
    if budget > 60:
        r = uniqueness_check(budget)
        v, k = r if r is not None else (None, 0)
        if v is not None and v < 1:
            log_('global uniqueness (Kobayashi criterion, own discretisation): sup G/g <= %.6f < 1 (k = %d/%d power steps)' % (v, k, k))
        else:
            log_('global uniqueness re-check: not completed or not verified; the enclosure above does not depend on it')
    print(_json.dumps({"interval": [fmt(a), fmt(b)]}))

if __name__ == '__main__':
    main()

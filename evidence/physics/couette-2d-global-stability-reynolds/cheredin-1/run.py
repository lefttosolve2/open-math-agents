#!/usr/bin/env python3
"""Verify a bound on 1/Re_G for plane Couette flow at L = 1659/1000."""

import json
import re
from fractions import Fraction

from mpmath import iv

# Copyright (c) 2026 Aoran Zhang
# Adapted from the MIT-licensed K1.py checker (Zenodo 10.5281/zenodo.24031059).
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.


class Interval:
    __slots__ = ("value",)

    def __init__(self, value=0, radius=None):
        if isinstance(value, Interval):
            self.value = value.value
        elif isinstance(value, Fraction):
            self.value = iv.mpf(value.numerator) / value.denominator
        else:
            self.value = iv.mpf(value)
        if radius is not None:
            bound = Interval(radius).value.b
            self.value += iv.mpf([-bound, bound])

    @staticmethod
    def from_value(value):
        wrapped = object.__new__(Interval)
        wrapped.value = value
        return wrapped

    @staticmethod
    def cast(value):
        if isinstance(value, Interval):
            return value.value
        if isinstance(value, (int, Fraction)):
            return Interval(value).value
        return NotImplemented

    def __add__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        return self.from_value(self.value + other)

    __radd__ = __add__

    def __sub__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        return self.from_value(self.value - other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        return self.from_value(self.value * other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        if 0 in other:
            raise ArithmeticError("interval denominator contains zero")
        return self.from_value(self.value / other)

    def __rtruediv__(self, other):
        return Interval(other) / self

    def __pow__(self, exponent):
        return self.from_value(self.value**exponent)

    def __neg__(self):
        return self.from_value(-self.value)

    def __abs__(self):
        return self.from_value(abs(self.value))

    def __lt__(self, other):
        return bool(self.value.b < self.cast(other).a)

    def __le__(self, other):
        return bool(self.value.b <= self.cast(other).a)

    def __gt__(self, other):
        return bool(self.value.a > self.cast(other).b)

    def __ge__(self, other):
        return bool(self.value.a >= self.cast(other).b)

    def contains(self, value):
        return self.cast(value) in self.value

    def is_zero(self):
        return self.value == iv.mpf(0)

    def sqrt(self):
        return self.from_value(iv.sqrt(self.value))

    def nonnegative_part(self):
        lower = max(iv.mpf(0), self.value.a)
        upper = max(iv.mpf(0), self.value.b)
        return self.from_value(iv.mpf([lower, upper]))

    @classmethod
    def pi(cls):
        return cls(iv.pi)


class ComplexInterval:
    __slots__ = ("real", "imag")

    def __init__(self, real=0, imag=0):
        self.real = Interval(real)
        self.imag = Interval(imag)

    @classmethod
    def cast(cls, value):
        if isinstance(value, cls):
            return value
        if isinstance(value, (int, Fraction, Interval)):
            return cls(value)
        return NotImplemented

    def __add__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        return ComplexInterval(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return ComplexInterval(-self.real, -self.imag)

    def __sub__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.cast(other)
        if other is NotImplemented:
            return NotImplemented
        return ComplexInterval(self.real * other.real - self.imag * other.imag,
                               self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __abs__(self):
        return (self.real**2 + self.imag**2).sqrt()

    def conjugate(self):
        return ComplexInterval(self.real, -self.imag)


class Polynomial:
    """Dense monomial coefficients, in ascending degree order."""

    def __init__(self, coefficients=()):
        if isinstance(coefficients, (int, Fraction, Interval, ComplexInterval)):
            coefficients = [coefficients]
        self.coefficients = list(coefficients)
        while self.coefficients and self.coefficients[-1] == 0:
            self.coefficients.pop()

    @staticmethod
    def cast(value):
        if isinstance(value, Polynomial):
            return value
        return Polynomial(value)

    def coeffs(self):
        return self.coefficients[:]

    def length(self):
        return len(self.coefficients)

    def __call__(self, x):
        total = 0
        for c in reversed(self.coefficients):
            total = total * x + c
        return total

    def __add__(self, other):
        a, b = self.coefficients, self.cast(other).coefficients
        n = min(len(a), len(b))
        return Polynomial([a[i] + b[i] for i in range(n)] + a[n:] + b[n:])

    __radd__ = __add__

    def __neg__(self):
        return Polynomial([-c for c in self.coefficients])

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Polynomial):
            return Polynomial([c * other for c in self.coefficients])
        a, b = self.coefficients, other.coefficients
        if not a or not b:
            return Polynomial()
        result = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x != 0:
                for j, y in enumerate(b):
                    if y != 0:
                        result[i + j] += x * y
        return Polynomial(result)

    __rmul__ = __mul__

    def derivative(self):
        return Polynomial([i * c for i, c in enumerate(self.coefficients) if i])

    def integral(self):
        return Polynomial([0] + [Fraction(c) / i for i, c in enumerate(self.coefficients, 1)])

    def left_shift(self, offset):
        return Polynomial([0] * offset + self.coefficients)


MAXDIG = 300
LQ = Fraction(1659, 1000)
HALF = Fraction(1, 2)
EPS = ['eps0', 'eps1', 'eps2', 'eps3', 'eps4', 'eps5', 'eps6']


class Bad(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Bad(msg)


# ============================================================ parsing and (C1)
RAT = re.compile(r'(-?)([0-9]+)(?:/([0-9]+))?')
DEC = re.compile(r'(-?)([0-9]+)\.([0-9]+)')


def rat(v):
    """Exact rational from a JSON integer or a string 'p', 'p/q' or 'd.ddd' (optional '-')."""
    if type(v) is int:
        return Fraction(v)
    need(type(v) is str, 'number must be a JSON integer or a string')
    m = RAT.fullmatch(v)
    if m:
        s, p, q = m.groups()
        need(len(p) <= MAXDIG and (q is None or len(q) <= MAXDIG), 'too many digits')
        need(q is None or int(q) != 0, 'zero denominator')
        x = Fraction(int(p), int(q) if q else 1)
    else:
        m = DEC.fullmatch(v)
        need(m is not None, 'malformed number %r' % v[:40])
        s, a, b = m.groups()
        need(len(a) <= MAXDIG and len(b) <= MAXDIG, 'too many digits')
        x = Fraction(int(a) * 10 ** len(b) + int(b), 10 ** len(b))
    return -x if s else x


def integer(v, lo, hi):
    x = rat(v)
    need(x.denominator == 1 and lo <= x <= hi, 'integer out of range')
    return int(x.numerator)


def obj(v, keys, opt=()):
    need(type(v) is dict and set(keys) <= set(v) <= set(keys) | set(opt), 'wrong key set')
    return v


def parse(c):
    obj(c, ['format', 'L', 'R_star', 'gamma0', 'gamma1', 'gamma2', 'r', 'eps', 'modes',
            'kappa1', 'kappa2', 'Qop', 'tail', 'sos'], ['comment'])
    need('comment' not in c or type(c['comment']) is str, 'comment must be a string')
    need(c['format'] == 'couette2d-dcg-quartic-v1', 'wrong format')
    need(rat(c['L']) == LQ, 'L must be 1659/1000')
    d = {k: rat(c[k]) for k in ['R_star', 'gamma0', 'gamma1', 'gamma2', 'r', 'kappa1', 'kappa2']}
    need(d['R_star'] > 0 and d['r'] > 0, 'need R* > 0 and r > 0')
    need(d['gamma0'] >= 0 and d['gamma2'] >= 0, 'need gamma0, gamma2 >= 0')
    need(d['gamma1'] > d['gamma0'] ** 2 + d['gamma2'], 'need gamma1 > gamma0^2 + gamma2')
    d['eps'] = {k: rat(v) for k, v in obj(c['eps'], EPS).items()}
    need(all(x > 0 for x in d['eps'].values()), 'eps must be > 0')
    need(type(c['modes']) is list and len(c['modes']) == 2, 'modes must be two lists')
    z = []
    for md in c['modes']:
        need(type(md) is list and 1 <= len(md) <= 159, 'mode length must be 1..159')
        z.append([rat(x) for x in md])
    n = max(len(z[0]), len(z[1]))
    z = [zz + [Fraction(0)] * (n - len(zz)) for zz in z]           # z[j][i] multiplies i^n g_n, n = i+2
    need(any(x != 0 for x in z[0]) and any(x != 0 for x in z[1]), 'zero mode')
    p = next(i for i, x in enumerate(z[0]) if x != 0)          # rank-2 test
    need(any(z[1][i] * z[0][p] != z[0][i] * z[1][p] for i in range(n)), 'modes linearly dependent')
    d['z'], d['nmax'] = z, 2 + max(i for i in range(n) if z[0][i] != 0 or z[1][i] != 0)
    q = obj(c['Qop'], ['bound1', 'bound2'])
    d['Qbar'] = [rat(q['bound1']), rat(q['bound2'])]
    need(d['Qbar'][0] > 0 and d['Qbar'][1] > 0, 'Qop bounds must be > 0')
    t = obj(c['tail'], ['N1', 'beta', 'N2', 'Kmax'])
    d['N1'], d['N2'] = integer(t['N1'], 4, 400), integer(t['N2'], 4, 400)
    d['Kmax'], d['beta'] = integer(t['Kmax'], 1, 60), rat(t['beta'])
    need(d['beta'] >= 0, 'tail.beta must be >= 0')
    need(d['N1'] >= d['nmax'] + 4, 'N1 < largest nonzero mode index + 4')
    s = obj(c['sos'], ['basis', 'gram', 'mu'])
    need(type(s['basis']) is list and 1 <= len(s['basis']) <= 44, 'basis size')
    basis = []
    for b in s['basis']:
        need(type(b) is list and len(b) == 8, 'exponent vector must have length 8')
        b = tuple(integer(e, 0, 2) for e in b)
        need(sum(b) in (1, 2), 'basis monomial degree must be 1 or 2')
        basis.append(b)
    K = len(basis)
    need(len(set(basis)) == K, 'basis not distinct')
    need(type(s['gram']) is list and len(s['gram']) == K, 'gram size')
    G = []
    for row in s['gram']:
        need(type(row) is list and len(row) == K, 'gram size')
        G.append([rat(x) for x in row])
    need(all(G[i][j] == G[j][i] for i in range(K) for j in range(i)), 'gram not symmetric')
    d['basis'], d['G'], d['mu'] = basis, G, rat(s['mu'])
    need(d['mu'] > 0, 'mu must be > 0')
    return d


# ============================================================ (C2), (C3): energy forms
def band_forms(Nmax):
    """Exact real banded matrices in the coordinates z_n of f = sum_n z_n i^n g_n, n = 2..Nmax:
    z^*W0 z = int|f|^2, z^*W1 z = int|f'|^2, z^*Y z = int Im(conj(f) f'), int|f''|^2 = sum|z_n|^2/(2n+1).
    With x = 2y: g_n = sum_k e_nk P_k(x), g_n' = sum_k d_nk P_k(x), int_{-1/2}^{1/2} P_k(x)^2 dy = 1/(2k+1).
    The phases i^(n-m) (W0, W1; n-m even) and i^(n-m-1) (Y_mn = i^(n-m-1) int g_m g_n'; n-m odd) are real."""
    e = {n: {n - 2: Fraction(1, 4 * (2*n + 1) * (2*n - 1)), n: Fraction(-1, 2 * (2*n - 1) * (2*n + 3)),
             n + 2: Fraction(1, 4 * (2*n + 1) * (2*n + 3))} for n in range(2, Nmax + 1)}
    d = {n: {n - 1: Fraction(-1, 2 * (2*n + 1)), n + 1: Fraction(1, 2 * (2*n + 1))} for n in range(2, Nmax + 1)}

    def ip(A, B, m, n):
        return sum((A[m][k] * B[n][k] / (2*k + 1) for k in A[m] if k in B[n]), Fraction(0))
    W0, W1, Y = {}, {}, {}
    for m in range(2, Nmax + 1):
        for n in range(m, min(m + 4, Nmax) + 1):
            s = n - m
            if s % 2 == 0:
                sg = 1 - 2 * ((s // 2) % 2)
                W0[m, n] = W0[n, m] = sg * ip(e, e, m, n)
                W1[m, n] = W1[n, m] = sg * ip(d, d, m, n)
            else:
                sg = 1 - 2 * (((s - 1) // 2) % 2)
                Y[m, n] = Y[n, m] = sg * ip(e, d, m, n)
    return W0, W1, Y


def ldl_pd(rows, first):
    """LDL^T (no pivoting) of a symmetric matrix in envelope storage, rows[i][j - first[i]] = M_ij
    for first[i] <= j <= i.  True iff every pivot is provably > 0 (then M is positive definite)."""
    Ls, D = [], []
    for i, row in enumerate(rows):
        fi, li, ui = first[i], [], []
        for j in range(fi, i):
            fj, Lj, s = first[j], Ls[j], row[j - fi]
            for k in range(max(fi, fj), j):
                s -= ui[k - fi] * Lj[k - fj]
            ui.append(s)
            li.append(s / D[j])
        s = row[i - fi]
        for k in range(fi, i):
            s -= ui[k - fi] * li[k - fi]
        if not s > 0:
            return False
        D.append(s)
        Ls.append(li)
    return True


def coercive(forms, a, kappa, nu, N, beta=0, zetas=()):
    """Prove kappa <f,f>_a - N_{a,nu}(f) >= 0 for all f in H^2_0 (on <F_j, f>_a = 0 for the raw
    modes F_j = sum zeta_n i^n g_n, if given).  Divided by L, the form is
    F = (kappa + 2 nu a^2) W1 + (kappa a^2 + nu a^4) W0 - a Y + nu W2."""
    W0, W1, Y = forms
    c1, c0 = kappa + 2 * nu * a * a, kappa * a * a + nu * a ** 4

    def F(m, n):
        v = c1 * W1.get((m, n), 0) + c0 * W0.get((m, n), 0) - a * Y.get((m, n), 0)
        return v + Fraction(1, 2*n + 1) * nu if m == n else v
    # Tail n > N.  Lemma: for g in span{P_k(2y): k >= M} and G = int_{-1/2}^y g,
    # int|G|^2 <= int|g|^2 / ((2M-1)(2M+3)).  With f'' (M = N+1) and f' (M = N) this gives
    # int|f'|^2 <= cN int|f''|^2, int|f|^2 <= (cN/w) int|f''|^2, |int Im(conj f f')| <= cN/sqrt(w) int|f''|^2,
    # so the tail block is >= tau W2.
    cN, w = Fraction(1, (2*N + 1) * (2*N + 5)), (2*N - 1) * (2*N + 3)
    neg = lambda x: (-x).nonnegative_part()
    tau = nu - neg(c1) * cN - neg(c0) * cN / w - a * cN / Interval(w).sqrt()
    if not tau > 0:
        return False
    us = []                                  # u_j = (W1 + a^2 W0) zeta_j, support n <= nmax + 4 <= N
    for zeta in zetas:
        u = {}
        for i, x in enumerate(zeta):
            if x != 0:
                m = i + 2
                for n in range(max(2, m - 4), m + 5):
                    u[n] = u.get(n, 0) + (W1.get((n, m), 0) + a * a * W0.get((n, m), 0)) * x
        us.append(u)
    dense = max([max(u) - 1 for u in us], default=0)       # rows i < dense are full (rank-2 term)
    rows, first = [], []
    for m in range(2, N + 1):
        i = m - 2
        fi = 0 if i < dense else max(0, i - 4)
        row = []
        for n in range(fi + 2, m + 1):
            v = F(m, n) if m - n <= 4 else Interval(0)
            for u in us:
                if m in u and n in u:
                    v += beta * u[m] * u[n]
            row.append(v)
        rows.append(row)
        first.append(fi)
    for t in range(N + 1, N + 5):            # Schur complement of the tail block (>= tau W2)
        for m in range(max(2, t - 4), N + 1):
            for n in range(max(2, t - 4), m + 1):
                rows[m - 2][n - 2 - first[m - 2]] -= (2*t + 1) / tau * F(m, t) * F(n, t)
    return ldl_pd(rows, first)


# ============================================================ polynomial tools
def g_poly(n):
    """Exact g_n: g_n'' = P_n(2y), g_n(-1/2) = g_n'(-1/2) = 0 (then also 0 at +1/2)."""
    previous, current = Polynomial(1), Polynomial([0, 2])
    for k in range(1, n):
        next_poly = (current.left_shift(1) * (4 * k + 2) - previous * k) * Fraction(1, k + 1)
        previous, current = current, next_poly
    p = current
    d1 = p.integral()
    d1 -= d1(-HALF)
    g = d1.integral()
    g -= g(-HALF)
    need(g(HALF) == 0 and d1(HALF) == 0, 'internal: g_n not in H^2_0')
    return g


def iexact(p):
    q = p.integral()
    return q(HALF) - q(-HALF)


def cj(p):
    return Polynomial([c.conjugate() for c in p.coeffs()])


def sq(p):
    return p * cj(p)


def integ(p, w):
    """int_{-1/2}^{1/2} p(y) wt(y) dy from the moments w[k] = int y^k wt(y) dy (None = exactly 0)."""
    cs = p.coeffs()
    need(len(cs) <= len(w), 'internal: moment table too short')
    s = ComplexInterval(0)
    for k, c in enumerate(cs):
        if w[k] is not None:
            s += c * w[k]
    return s


def real(z):
    """The matrices H, T, Gam, C, Wv are real: zeta is real, g_n has parity (-1)^n and the
    Gram-Schmidt coefficients are real, so phi(-y) = conj(phi(y)); every integrand below is then
    invariant under (y -> -y, conjugation).  The vanishing imaginary part is double-checked."""
    need(z.imag.contains(0), 'internal: expected a real value')
    return z.real


def trig_moments(c, D):
    """cos_k = int y^k cos(cy), sin_k = int y^k sin(cy) over (-1/2,1/2), k = 0..D, from
    int_0^{1/2} y^k e^{icy} dy = 2^-(k+1) sum_j i^j t_j/(k+j+1), t_j = (c/2)^j/j!;
    the series tail after j = J is <= 2 t_J once J + 1 > c."""
    h, t = c / 2, [Interval(1)]
    eps = Interval(Fraction(1, 2 ** (iv.prec + 16)))
    while not (len(t) > 2 * h + 1 and t[-1] < eps):
        t.append(t[-1] * h / len(t))
    J, tail = len(t) - 1, 2 * t[-1] * Interval(0, 1)
    cos, sin = [], []
    for k in range(D + 1):
        s = tail
        for j in range(k % 2, J, 2):
            s += (t[j] if (j // 2) % 2 == 0 else -t[j]) / (k + j + 1)
        s *= Fraction(1, 2 ** k)
        cos.append(s if k % 2 == 0 else None)
        sin.append(s if k % 2 == 1 else None)
    return cos, sin


def sup_le(s, M2, Q, n0=512, budget=200000):
    """Prove |s(y)| <= Q on [-1/2,1/2] (s a polynomial, M2 >= sup|s''|).  On [m-h, m+h]:
    |s| <= max(|s(m) + h s'(m)|, |s(m) - h s'(m)|) + h^2 M2/2 (Taylor; |s(m) + t s'(m)| is convex
    in t).  Adaptive bisection; False if a midpoint value exceeds Q or the budget runs out."""
    ds = s.derivative()
    stack = [(Fraction(2*i + 1, 2*n0) - HALF, Fraction(1, 2*n0)) for i in range(n0)]
    while stack:
        budget -= 1
        if budget < 0:
            return False
        m, h = stack.pop()
        v, dv, ha = s(ComplexInterval(m)), ds(ComplexInterval(m)), Interval(h)
        err = ha * ha * M2 / 2
        if abs(v + ha * dv) + err <= Q and abs(v - ha * dv) + err <= Q:
            continue
        if abs(v) > Q or h < Fraction(1, 2 ** 40):
            return False
        stack += [(m - h / 2, h / 2), (m + h / 2, h / 2)]
    return True


# ============================================================ sparse polynomials in 8 variables
def padd(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r[k] + v if k in r else v
    return r


def pmul(*ps):
    r = {(0,) * 8: Interval(1)}
    for p in ps:
        out = {}
        for k1, v1 in r.items():
            for k2, v2 in p.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                out[k] = out[k] + v1 * v2 if k in out else v1 * v2
        r = out
    return r


def psc(c, p):
    return {k: c * v for k, v in p.items()}


def gram_pd(G, mu):
    """Certify all LDLᵀ pivots of G − mu I using outward-rounded intervals."""
    rows = [[Interval(G[i][j] - (mu if i == j else 0))
             for j in range(i + 1)] for i in range(len(G))]
    return ldl_pd(rows, [0] * len(G))


# ============================================================ numeric conditions (C2)-(C6)
def numeric(d, prec):
    nu, z, nmax = 1 / d['R_star'], d['z'], d['nmax']

    # (C2), (C3)
    iv.prec = prec + d['beta'].numerator.bit_length()     # the rank-2 term beta u u^T cancels ~log2(beta) bits
    pi = Interval.pi()
    al = 2 * pi / Interval(LQ)
    forms = band_forms(max(d['N1'], d['N2']) + 4)
    if not coercive(forms, al, d['kappa1'], nu, d['N1'], d['beta'], z):
        return False, '(C2) not proved'
    iv.prec = prec
    pi = Interval.pi()
    al = 2 * pi / Interval(LQ)
    for k in range(2, d['Kmax'] + 1):
        if not coercive(forms, k * al, d['kappa2'], nu, d['N2']):
            return False, '(C3) not proved at k=%d' % k
    if not 1 / Interval(2) - nu * ((d['Kmax'] + 1) ** 2 * al * al + pi * pi) <= d['kappa2']:
        return False, '(C3) analytic bound for k > Kmax fails'

    # modes: exact raw modes F_j = A_j + i B_j, real Gram matrix, Gram-Schmidt in <.,.>_alpha
    deg = nmax + 2
    iv.prec = prec + 6 * deg + 64     # monomial basis on [-1/2,1/2]: products lose up to ~5 deg bits
    eps = {k: Interval(v) for k, v in d['eps'].items()}
    pi = Interval.pi()
    L, sL = Interval(LQ), Interval(LQ).sqrt()
    al = 2 * pi / L
    al2 = al * al
    ia = ComplexInterval(0, al)
    gs = {n: g_poly(n) for n in range(2, nmax + 1)}
    AB = []
    for zz in z:
        A, B = Polynomial(), Polynomial()
        for i, x in enumerate(zz):
            n = i + 2
            if x != 0 and n % 2 == 0:
                A += x * (1 - 2 * ((n // 2) % 2)) * gs[n]
            elif x != 0:
                B += x * (1 - 2 * (((n - 1) // 2) % 2)) * gs[n]
        AB.append((A, B))
    Gr = [[None] * 2 for _ in range(2)]
    for i in range(2):
        for j in range(2):
            (Ai, Bi), (Aj, Bj) = AB[i], AB[j]
            dAi, dBi, dAj, dBj = Ai.derivative(), Bi.derivative(), Aj.derivative(), Bj.derivative()
            need(iexact(Ai * Bj - Bi * Aj) == 0 and iexact(dAi * dBj - dBi * dAj) == 0, 'internal: parity')
            Gr[i][j] = L * (iexact(dAi * dAj + dBi * dBj) + al2 * iexact(Ai * Aj + Bi * Bj))
    Fp = []
    for A, B in AB:
        n = max(A.length(), B.length())
        a, b = A.coeffs() + [0] * (n - A.length()), B.coeffs() + [0] * (n - B.length())
        Fp.append(Polynomial([ComplexInterval(x, y) for x, y in zip(a, b)]))
    if not Gr[0][0] > 0:
        return False, 'Gram-Schmidt failed'
    r12 = Gr[0][1] / Gr[0][0]
    v2 = Gr[1][1] - Gr[0][1] * r12
    if not v2 > 0:
        return False, 'Gram-Schmidt failed (modes nearly dependent)'
    s11, s22 = 1 / Gr[0][0].sqrt(), 1 / v2.sqrt()
    s21 = -r12 * s22
    ph = [Fp[0] * ComplexInterval(s11), Fp[0] * ComplexInterval(s21) + Fp[1] * ComplexInterval(s22)]
    cz = [[s11 * x for x in z[0]], [s21 * x + s22 * y for x, y in zip(z[0], z[1])]]  # coeff of i^n g_n
    d1 = [p.derivative() for p in ph]
    d2 = [p.derivative() for p in d1]
    d4 = [p.derivative().derivative() for p in d2]
    cph, cd1 = [cj(p) for p in ph], [cj(p) for p in d1]

    MU = [Interval(Fraction(1, (k + 1) * 2 ** k)) if k % 2 == 0 else None for k in range(4 * deg + 8)]
    COS2, SIN2 = trig_moments(2 * pi, 2 * deg + 4)
    COS4, _ = trig_moments(4 * pi, 2 * deg + 4)
    I = lambda p: integ(p, MU)
    rng = range(2)

    H = [[real(L * I(-ia * cph[i] * d1[j] - nu * (cj(d2[i]) * d2[j] + 2 * al2 * cd1[i] * d1[j]
                                               + al2 * al2 * cph[i] * ph[j]))) for j in rng] for i in rng]
    rho = []
    for j in rng:
        Rj = -ia * d1[j] - nu * (d4[j] - 2 * al2 * d2[j] + al2 * al2 * ph[j])
        for m in rng:
            Rj += (d2[m] - al2 * ph[m]) * ComplexInterval(H[m][j])
        rho.append((L * real(I(sq(Rj)))).nonnegative_part().sqrt() / (pi * pi + al2).sqrt())
    T, Gam, C, C_primary, Wv = ([[None] * 2 for _ in rng] for _ in range(5))
    for k in rng:
        for j in rng:
            q = al2 * ph[k] * cph[j] + d1[k] * cd1[j]
            T[k][j] = real(ia * L * I(q.left_shift(1)))
            Gam[k][j] = real(al2 * L * I(q.left_shift(2)))
            C_primary[k][j] = real(-4 * pi * ia * sL
                                   * integ(ph[k] * cd1[j] - d1[k] * cph[j], COS2))
            C[k][j] = C_primary[k][j] + 4 * pi**2 / eps['eps3'] * real(I(q) + integ(q, COS4))
            Wv[k][j] = real(ia * sL * integ((d2[k] + al2 * ph[k]) * cph[j] + 2 * d1[k] * cd1[j], SIN2))
    # The k=1 remainder is orthogonal to the two normalized primary modes.
    # Subtract the squared projection from the mixed term's Young bound.
    for i in rng:
        for j in rng:
            projection = sum(C_primary[k][i] * C_primary[k][j] for k in rng)
            C[i][j] -= projection / (2 * eps['eps3'])

    a_ = [2 * ia * d1[j] for j in rng]
    b_ = [d2[j] + al2 * ph[j] for j in rng]
    nrm = lambda w1, w2: (L * real(I(sq(w1) + sq(w2)))).nonnegative_part().sqrt()
    Nq = [[nrm(a_[j] * (ia * ph[k]) + b_[j] * d1[k], b_[j] * (ia * ph[k]) - a_[j] * d1[k])
           for k in rng] for j in rng]
    Nb = [[nrm(a_[j] * (-ia * cph[k]) + b_[j] * cd1[k], b_[j] * (-ia * cph[k]) - a_[j] * cd1[k])
           for k in rng] for j in rng]
    N0, Z = [], []
    for j in rng:
        q = sq(a_[j]) + sq(b_[j])
        N0.append((real(I(q) - integ(q, COS4)) / 2).nonnegative_part().sqrt())
        Z.append(L * real(I(sq(d2[j] - al2 * ph[j]))))

    # (C4): sup|a_j +- i b_j| <= Qbar_j, i.e. Qbar_j^2 >= |a|^2 + |b|^2 + 2|Im(conj(a) b)|.
    # s'' = 2i al phi''' +- i(phi'''' + al^2 phi''), phi'' = sum c_n i^n P_n(2y), |P_n^(k)| <= P_n^(k)(1).
    for j in rng:
        M2 = sum((abs(x) * (2 * al * n * (n + 1) + Fraction((n - 1) * n * (n + 1) * (n + 2), 2) + al2)
                  for n, x in enumerate(cz[j], 2)), Interval(0))
        for sgn in (1, -1):
            if not sup_le(a_[j] + ComplexInterval(0, sgn) * b_[j], M2, Interval(d['Qbar'][j])):
                return False, '(C4) Qbar_%d not proved' % (j + 1)

    # (C5'): sharpened mean mode estimate from the README
    g0, g1, g2 = (Interval(d[k]) for k in ('gamma0', 'gamma1', 'gamma2'))
    required = (Interval(Fraction(9, 8)) * g0**2
                + 2 * g2 * ((Z[0] + Z[1]) / (2 * (pi * pi + al2))).sqrt())
    if not g1 >= required:
        return False, '(C5 improved) fails'

    # (C6): P = -S - r E^2 in X = (c0, x1, y1, x2, y2, q0, q1, q2); all 2x2 matrices are real,
    # so h_M = M11 |c1|^2 + M22 |c2|^2 + (M12 + M21)(x1 x2 + y1 y2).
    X = [{tuple(int(i == j) for j in range(8)): Interval(1)} for i in range(8)]
    c0, x1, y1, x2, y2, q0, q1, q2 = X
    one = {(0,) * 8: Interval(1)}
    E = padd(*[pmul(x, x) for x in X])
    c1s, c2s = padd(pmul(x1, x1), pmul(y1, y1)), padd(pmul(x2, x2), pmul(y2, y2))
    re12 = padd(pmul(x1, x2), pmul(y1, y2))
    hform = lambda M: padd(psc(M[0][0], c1s), psc(M[1][1], c2s), psc(M[0][1] + M[1][0], re12))
    lam0, kap0 = -4 * pi * pi * nu, -pi * pi * nu
    sw = [1, 0]                                        # sigma(1) = 2, sigma(2) = 1 (0-based)
    K_ = [[H[sw[i]][l] + T[sw[i]][l] for l in rng] for i in rng]
    B = [[K_[i][l] + K_[l][i] + Gam[sw[i]][sw[l]] / eps['eps0'] for l in rng] for i in rng]
    B[0][0] += rho[1]
    B[1][1] += rho[0]
    D = [[2 * (Wv[sw[i]][l] + Wv[sw[l]][i]) for l in rng] for i in rng]
    Qb = [Interval(x) for x in d['Qbar']]
    eta0 = eps['eps1'] * Qb[1] + eps['eps2'] * Qb[0]
    eta1, eta2 = Qb[1] / eps['eps1'], Qb[0] / eps['eps2']
    tau2 = 4 * pi / sL
    tau1 = tau2 + 2 * eps['eps3']
    omega = eps['eps0'] + rho[0] + rho[1]
    sb, sn, r2 = Nb[0][0] + Nb[1][1], Nq[0][0] + Nq[1][1], Interval(2).sqrt()
    e4, e5, e6 = eps['eps4'], eps['eps5'], eps['eps6']
    cubic = [(2 * e6 * N0[0] + 2 * e5 * N0[1], q1, pmul(c0, c0)), (2 * N0[1] / e5, q1, c1s),
             (2 * N0[0] / e6, q1, c2s), (2 * r2 * Nb[1][0] + r2 * sb / e4, q0, c1s),
             (2 * r2 * Nb[0][1] + r2 * e4 * sb, q0, c2s), (2 * Nq[1][0] + sn / e4, q2, c1s),
             (2 * Nq[0][1] + e4 * sn, q2, c2s)]
    Phi = padd(psc(2, E), psc(2 * g0, c0), psc(g1, one))
    Lam = padd(psc(lam0, pmul(c0, c0)), hform([[H[0][0] + rho[0], H[0][1]], [H[1][0], H[1][1] + rho[1]]]),
               psc(kap0, pmul(q0, q0)), psc(d['kappa1'] + rho[0] + rho[1], pmul(q1, q1)),
               psc(Interval(d['kappa2']), pmul(q2, q2)))
    Sig0 = padd(psc(2 * lam0, pmul(E, c0)), pmul(E, hform(C)),
                pmul(E, padd(psc(tau1, pmul(q1, q1)), psc(tau2, pmul(q2, q2)))))
    Sig2 = padd(hform(B), pmul(c0, hform(D)), psc(omega, pmul(q1, q1)),
                pmul(padd(psc(eta0, one), psc(eta1, c1s), psc(eta2, c2s)),
                     padd(psc(r2, pmul(q0, q1)), pmul(q1, q2), pmul(q2, q2))),
                *[psc(bc, pmul(qv, mv)) for bc, qv, mv in cubic])
    S = padd(psc(2, pmul(Lam, Phi)), psc(g0, Sig0), psc(g2, Sig2))
    P = padd(psc(-1, S), psc(-Interval(d['r']), pmul(E, E)))

    basis, G, K = d['basis'], d['G'], len(d['basis'])
    mul = lambda a, b: tuple(x + y for x, y in zip(a, b))
    pair, mGm = {}, {}
    for i in range(K):
        for j in range(K):
            mo = mul(basis[i], basis[j])
            mGm[mo] = mGm.get(mo, 0) + G[i][j]
            if j >= i:
                pair.setdefault(mo, (i, j))         # first pair i <= j in row-major order
    frob2 = Interval(0)
    for mo in set(P) | set(mGm):
        res = P.get(mo, Interval(0)) - Interval(mGm.get(mo, Fraction(0)))
        if res.is_zero():
            continue
        if mo not in pair:
            return False, '(C6) monomial %s not representable' % (mo,)
        frob2 += res**2 if pair[mo][0] == pair[mo][1] else res**2 / 2
    if not frob2 < Interval(d['mu'] ** 2):
        return False, '(C6) ||dG||_F >= mu'
    if not gram_pd(G, d['mu']):
        return False, '(C6) G - mu I not positive definite'
    return True, 'ok'



# Exact certificate data; see README.md for their provenance.
CERTIFICATE = r'''
{
 "format": "couette2d-dcg-quartic-v1",
 "L": "1659/1000",
 "R_star": "200",
 "gamma0": "644899915642739/12500000000000000",
 "gamma1": "2331811477266433000000000000000000000000001/500000000000000000000000000000000000000000000",
 "gamma2": "913632885990063/2500000000000000000",
 "r": "1/10000000000",
 "eps": {
  "eps0": "8678466032296579783984077928682586076275599619/1000000000000000000000000000000000000000000000",
  "eps1": "63704938023587602403025419731312111745390881/1000000000000000000000000000000000000000000000",
  "eps2": "1905213668580526647904955067441406805534211/500000000000000000000000000000000000000000000",
  "eps3": "23068898545544369450588256526470928032851227161/1000000000000000000000000000000000000000000000",
  "eps4": "11062447593775823813273798956916599473108669663/500000000000000000000000000000000000000000000",
  "eps5": "1830160774935798189597959307782626869649125919/1000000000000000000000000000000000000000000000",
  "eps6": "60685362859665512304419511811919035007951021/500000000000000000000000000000000000000000000"
 },
 "modes": [
  [
   "-5791066515478339/781250000000000",
   "-1164496482472717/97656250000000",
   "-3980036988092867/781250000000000",
   "-8947650171453339/6250000000000000",
   "-5665285625224247/6250000000000000",
   "-7598146198252817/50000000000000000",
   "618103072724779/10000000000000000",
   "916256504202507/50000000000000000",
   "407482770452643/50000000000000000",
   "432497253155297/100000000000000000",
   "28238297638473/25000000000000000",
   "5396586925853/20000000000000000",
   "925801573903/12500000000000000",
   "198343512473/12500000000000000",
   "150651938217/50000000000000000",
   "60095156091/100000000000000000",
   "1340642671/12500000000000000",
   "431532827/25000000000000000",
   "277883903/100000000000000000",
   "4212651/10000000000000000",
   "589251/10000000000000000",
   "410421/50000000000000000",
   "53367/50000000000000000",
   "393/3125000000000000",
   "-1763/12500000000000000",
   "2381/4000000000000000",
   "-3487/50000000000000000",
   "-693/6250000000000000",
   "-12973/50000000000000000",
   "1467/100000000000000000",
   "-16671/50000000000000000",
   "3291/20000000000000000",
   "10179/50000000000000000",
   "13801/100000000000000000",
   "31589/100000000000000000",
   "6397/100000000000000000",
   "5953/20000000000000000",
   "1757/6250000000000000",
   "53041/100000000000000000"
  ],
  [
   "660925523074647/97656250000000",
   "-3723387895105273/390625000000000",
   "-6497549167522929/390625000000000",
   "-2836526623927591/195312500000000",
   "-42482201724481/3906250000000",
   "-462873542702649/78125000000000",
   "-8425268843501231/3125000000000000",
   "-6675490740624399/6250000000000000",
   "-91683356939881/250000000000000",
   "-352178554495123/3125000000000000",
   "-156497969581641/5000000000000000",
   "-61858937847/7812500000000",
   "-4608653593033/2500000000000000",
   "-39738039623413/100000000000000000",
   "-997234064853/12500000000000000",
   "-93687539773/6250000000000000",
   "-16545560501/6250000000000000",
   "-11028388993/25000000000000000",
   "-1739417851/25000000000000000",
   "-520935929/50000000000000000",
   "-74251737/50000000000000000",
   "-20243871/100000000000000000",
   "-1347453/50000000000000000",
   "-369117/100000000000000000",
   "-34391/20000000000000000",
   "1789/12500000000000000",
   "-79853/100000000000000000",
   "-37963/50000000000000000",
   "-119031/100000000000000000",
   "-17851/12500000000000000",
   "-21979/12500000000000000",
   "29849/50000000000000000",
   "29803/50000000000000000",
   "-10407/20000000000000000",
   "77901/50000000000000000",
   "36877/50000000000000000",
   "5637/6250000000000000",
   "8583/6250000000000000",
   "9361/10000000000000000"
  ]
 ],
 "kappa1": "-865722366441/1000000000000",
 "kappa2": "-656863743/5000000000",
 "Qop": {
  "bound1": "10822871558271686057044538335324919190323/1250000000000000000000000000000000000000",
  "bound2": "1885734658314860302746069559821021361303/156250000000000000000000000000000000000"
 },
 "tail": {
  "N1": 60,
  "beta": "1000000",
  "N2": 40,
  "Kmax": 2
 },
 "sos": {
  "basis": [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 2]],
  "mu": "1/10000000",
  "gram": [
   ["1841124545483157283149006044948507578918486137453728675900127361681/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","305515538193107181304447387881573925846097076030025348935195723834421/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","23441245161139881999999999999999999999999999999999999999999891244077/10000000000000000000000000000000000000000000000000000000000000000000000","-6483552450105089198508052988024637613887712250713385460478226141101/2000000000000000000000000000000000000000000000000000000000000000000000","9190537708803893400000000000000000000000000000000000000000461831027/10000000000000000000000000000000000000000000000000000000000000000000000","705323343212699427582532703256983111380698210368335509420463139461/200000000000000000000000000000000000000000000000000000000000000000000","0","102350695437525641460096212507751663998620579277547957291825571989/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","705323343212699427582532703256983111380698210368335509420463139461/200000000000000000000000000000000000000000000000000000000000000000000","0","102350695437525641460096212507751663998620579277547957291825571989/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","164797769637570722815245896249633126588621453409700244407008328288403/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","164797769637570722815245896249633126588621453409700244407008328288403/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","4113205714404856331527961742598370365381067251876584308450240295627/1250000000000000000000000000000000000000000000000000000000000000000000","-7357305469921737999999999999999999999999999999999999999999879391461/5000000000000000000000000000000000000000000000000000000000000000000000","154461361236714259999999999999999999999999999999999999999982706941/100000000000000000000000000000000000000000000000000000000000000000000","25467688895904344517883568124027763950070482909443416169018974205591/5000000000000000000000000000000000000000000000000000000000000000000000","5161555999977151000000000000000000000000000000000000000001937804913/5000000000000000000000000000000000000000000000000000000000000000000000","-1222773006188026874957903042900271605769822124687235948591278824839/312500000000000000000000000000000000000000000000000000000000000000000"],
   ["0","253633999791759722706119333470715874002645259450581058220766030291/5000000000000000000000000000000000000000000000000000000000000000000000","0","-117595951208662755753804213185657442096473647705584227372756146117/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","29385491116814559999999999999999999999999999999999999999998290312119/10000000000000000000000000000000000000000000000000000000000000000000000","0","142308571861002688000000000000000000000000000000000000000003093/40000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-1028159647204683200000000000000000000000000000000000000000103283857/400000000000000000000000000000000000000000000000000000000000000000000","-315079263753024799999999999999999999999999999999999999999979463297/5000000000000000000000000000000000000000000000000000000000000000000000","3930678222246975999999999999999999999999999999999999999999688542363/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","1093741390204373879999999999999999999999999999999999999999993276567/10000000000000000000000000000000000000000000000000000000000000000000000","-412262271345358900000000000000000000000000000000000000000019346289/5000000000000000000000000000000000000000000000000000000000000000000000","842716279275114719999999999999999999999999999999999999999999864337/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","253633999791759722706119333470715874002645259450581058220766030291/5000000000000000000000000000000000000000000000000000000000000000000000","0","-117595951208662755753804213185657442096473647705584227372756146117/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","29385491116814559999999999999999999999999999999999999999998290312119/10000000000000000000000000000000000000000000000000000000000000000000000","0","142308571861002688000000000000000000000000000000000000000003093/40000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-1028159647204683200000000000000000000000000000000000000000103283857/400000000000000000000000000000000000000000000000000000000000000000000","-315079263753024799999999999999999999999999999999999999999979463297/5000000000000000000000000000000000000000000000000000000000000000000000","3930678222246975999999999999999999999999999999999999999999688542363/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","1093741390204373879999999999999999999999999999999999999999993276567/10000000000000000000000000000000000000000000000000000000000000000000000","-412262271345358900000000000000000000000000000000000000000019346289/5000000000000000000000000000000000000000000000000000000000000000000000","842716279275114719999999999999999999999999999999999999999999864337/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","-117595951208662755753804213185657442096473647705584227372756146117/5000000000000000000000000000000000000000000000000000000000000000000000","0","5332574392273793345313774563338086911652921281457305569291415245549/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-52541615469311460000000000000000000000000000000000000000002031705543/10000000000000000000000000000000000000000000000000000000000000000000000","0","145403482012847629999999999999999999999999999999999999999996133948127/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","10481425456860080000000000000000000000000000000000000000000023460759/5000000000000000000000000000000000000000000000000000000000000000000000","1323720252047962159999999999999999999999999999999999999999986776167/400000000000000000000000000000000000000000000000000000000000000000000","-14773175668289807999999999999999999999999999999999999999999238927639/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-668064523165531879999999999999999999999999999999999999999996684152427/10000000000000000000000000000000000000000000000000000000000000000000000","2677683351434462400000000000000000000000000000000000000000225997189/2000000000000000000000000000000000000000000000000000000000000000000000","-127595295212984699999999999999999999999999999999999999999990365643039/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","-117595951208662755753804213185657442096473647705584227372756146117/5000000000000000000000000000000000000000000000000000000000000000000000","0","5332574392273793345313774563338086911652921281457305569291415245549/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-52541615469311460000000000000000000000000000000000000000002031705543/10000000000000000000000000000000000000000000000000000000000000000000000","0","145403482012847629999999999999999999999999999999999999999996133948127/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","10481425456860080000000000000000000000000000000000000000000023460759/5000000000000000000000000000000000000000000000000000000000000000000000","1323720252047962159999999999999999999999999999999999999999986776167/400000000000000000000000000000000000000000000000000000000000000000000","-14773175668289807999999999999999999999999999999999999999999238927639/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-668064523165531879999999999999999999999999999999999999999996684152427/10000000000000000000000000000000000000000000000000000000000000000000000","2677683351434462400000000000000000000000000000000000000000225997189/2000000000000000000000000000000000000000000000000000000000000000000000","-127595295212984699999999999999999999999999999999999999999990365643039/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","0","0","0","2301405681853946603936257556185634473648107671817160844875159202101/5000000000000000000000000000000000000000000000000000000000000000000000","-16187799254116557471764187228847030443293916695141521759914882823/78125000000000000000000000000000000000000000000000000000000000000000","0","-11720622580569940999999999999999999999999999999999999999999945622039/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","59926061690657369999999999999999999999999999999999999999997969776097/5000000000000000000000000000000000000000000000000000000000000000000000","-49066382040082404000000000000000000000000000000000000000005108713147/10000000000000000000000000000000000000000000000000000000000000000000000","-29138820782530463999999999999999999999999999999999999999997240938693/10000000000000000000000000000000000000000000000000000000000000000000000","-16944219624053842434476824692788555475452013552908218469198034774043/10000000000000000000000000000000000000000000000000000000000000000000000","0","-11028296151962266940000000000000000000000000000000000000000020099043/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-16944219624053842434476824692788555475452013552908218469198034774043/10000000000000000000000000000000000000000000000000000000000000000000000","0","-11028296151962266940000000000000000000000000000000000000000020099043/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-72048511214223583348679074797606797445522953926854724749742265516703/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-72048511214223583348679074797606797445522953926854724749742265516703/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-414752220935449880000000000000000000000000000000000000000019061779/2000000000000000000000000000000000000000000000000000000000000000000000","25150263387496199999999999999999999999999999999999999999999290745277/10000000000000000000000000000000000000000000000000000000000000000000000","10772687841689402000000000000000000000000000000000000000001310721341/5000000000000000000000000000000000000000000000000000000000000000000000","43355613887333026000000000000000000000000000000000000000003765233789/10000000000000000000000000000000000000000000000000000000000000000000000","2275703292565751249999999999999999999999999999999999999999945579487/1250000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","-16187799254116557471764187228847030443293916695141521759914882823/78125000000000000000000000000000000000000000000000000000000000000000","6129040766585884355542807653189154112769402390957145804713197241689/1250000000000000000000000000000000000000000000000000000000000000000000","-146515233600926129011378579099268424075724196401796264763930228293/1000000000000000000000000000000000000000000000000000000000000000000000","-934436510652329850000000000000000000000000000000000000000021612239/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","15945248244981470000000000000000000000000000000000000000001216874017/2500000000000000000000000000000000000000000000000000000000000000000000","188837996921404459999999999999999999999999999999999999999990360807447/2000000000000000000000000000000000000000000000000000000000000000000000","27758320576780373999999999999999999999999999999999999999998868806439/10000000000000000000000000000000000000000000000000000000000000000000000","-9610511858716458807473762275625520269355765848173911602860235564011/10000000000000000000000000000000000000000000000000000000000000000000000","0","-16134240879254168099999999999999999999999999999999999999999815355799/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-9610511858716458807473762275625520269355765848173911602860235564011/10000000000000000000000000000000000000000000000000000000000000000000000","0","-16134240879254168099999999999999999999999999999999999999999815355799/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-139280717930390296317401534019263757285820075386785421282678963905591/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-139280717930390296317401534019263757285820075386785421282678963905591/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","1036880552338624700000000000000000000000000000000000000000047654447/5000000000000000000000000000000000000000000000000000000000000000000000","-21545375683378804000000000000000000000000000000000000000002621442683/10000000000000000000000000000000000000000000000000000000000000000000000","-3693981709649015000000000000000000000000000000000000000000328737917/1250000000000000000000000000000000000000000000000000000000000000000000","0","-18402559124363180000000000000000000000000000000000000000000497280853/10000000000000000000000000000000000000000000000000000000000000000000000","2706160057165323199999999999999999999999999999999999999999928619023/1000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","-146515233600926129011378579099268424075724196401796264763930228293/1000000000000000000000000000000000000000000000000000000000000000000000","9323154647402186128882180418014631518485521326874018704719022932303/10000000000000000000000000000000000000000000000000000000000000000000000","-2297634427200973350000000000000000000000000000000000000000115457757/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","855792791178689874999999999999999999999999999999999999999935640287/625000000000000000000000000000000000000000000000000000000000000000000","-38081432576734676000000000000000000000000000000000000000002744416267/10000000000000000000000000000000000000000000000000000000000000000000000","276522888112884199999999999999999999999999999999999999999987314462627/10000000000000000000000000000000000000000000000000000000000000000000000","-6738740919633030141576230611482932708643015828859687909798642353519/2000000000000000000000000000000000000000000000000000000000000000000000","0","164993660498659912499999999999999999999999999999999999999988118843/156250000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-6738740919633030141576230611482932708643015828859687909798642353519/2000000000000000000000000000000000000000000000000000000000000000000000","0","164993660498659912499999999999999999999999999999999999999988118843/156250000000000000000000000000000000000000000000000000000000000000000","0","0","0","-50227290696283319838835696736290712507536081417747832274029619420647/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-50227290696283319838835696736290712507536081417747832274029619420647/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-12575131693748099999999999999999999999999999999999999999999645372639/5000000000000000000000000000000000000000000000000000000000000000000000","-2760752042028181200000000000000000000000000000000000000000227066091/2000000000000000000000000000000000000000000000000000000000000000000000","-18205626340526009999999999999999999999999999999999999999999564635897/10000000000000000000000000000000000000000000000000000000000000000000000","4600639781090795000000000000000000000000000000000000000000124320213/2500000000000000000000000000000000000000000000000000000000000000000000","-27061600571653231999999999999999999999999999999999999999999286190231/10000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["305515538193107181304447387881573925846097076030025348935195723834421/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-11720622580569940999999999999999999999999999999999999999999945622039/5000000000000000000000000000000000000000000000000000000000000000000000","-934436510652329850000000000000000000000000000000000000000021612239/2500000000000000000000000000000000000000000000000000000000000000000000","-2297634427200973350000000000000000000000000000000000000000115457757/2500000000000000000000000000000000000000000000000000000000000000000000","246740109995983965470862274996903778382842485181019765660322157526997/312500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","722158878243336023643365633020753570238170638680233565236141420604179/10000000000000000000000000000000000000000000000000000000000000000000000","0","198232088495578954618760168684189765334217417340810957259575629679919/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","722158878243336023643365633020753570238170638680233565236141420604179/10000000000000000000000000000000000000000000000000000000000000000000000","0","198232088495578954618760168684189765334217417340810957259575629679919/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","6306360220009183127128244740627220437894110624636366715801286158653773/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","6306360220009183127128244740627220437894110624636366715801286158653773/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","8786045148386384669288921873064861489276553238137353537706799689899/312500000000000000000000000000000000000000000000000000000000000000000","-135711291747295640000000000000000000000000000000000000000014746131447/2000000000000000000000000000000000000000000000000000000000000000000000","-7651079720762782000000000000000000000000000000000000000000445389797/10000000000000000000000000000000000000000000000000000000000000000000000","-2703809799316822701944479307469657090418181575228199137948531931768523/10000000000000000000000000000000000000000000000000000000000000000000000","-109554587657604479999999999999999999999999999999999999999988808767169/5000000000000000000000000000000000000000000000000000000000000000000000","-786141509399167406046364042688790007469873583893082158905154038947583/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","29385491116814559999999999999999999999999999999999999999998290312119/10000000000000000000000000000000000000000000000000000000000000000000000","0","-52541615469311460000000000000000000000000000000000000000002031705543/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","6730760583211177999999999999999999999999999999999999999999517634274543/10000000000000000000000000000000000000000000000000000000000000000000000","0","-50334721781098587999999999999999999999999999999999999999996282229711/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","372131725833433699999999999999999999999999999999999999999967655994889/10000000000000000000000000000000000000000000000000000000000000000000000","161376920831185620000000000000000000000000000000000000000018582680679/10000000000000000000000000000000000000000000000000000000000000000000000","219518767039299450000000000000000000000000000000000000000019097926913/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","1374300955980375199999999999999999999999999999999999999999848760764547/10000000000000000000000000000000000000000000000000000000000000000000000","14737210683767262000000000000000000000000000000000000000000578050787/1000000000000000000000000000000000000000000000000000000000000000000000","512513028584279674999999999999999999999999999999999999999991770231/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","29385491116814559999999999999999999999999999999999999999998290312119/10000000000000000000000000000000000000000000000000000000000000000000000","0","-52541615469311460000000000000000000000000000000000000000002031705543/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","6730760583211177999999999999999999999999999999999999999999517634274543/10000000000000000000000000000000000000000000000000000000000000000000000","0","-50334721781098587999999999999999999999999999999999999999996282229711/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","372131725833433699999999999999999999999999999999999999999967655994889/10000000000000000000000000000000000000000000000000000000000000000000000","161376920831185620000000000000000000000000000000000000000018582680679/10000000000000000000000000000000000000000000000000000000000000000000000","219518767039299450000000000000000000000000000000000000000019097926913/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","1374300955980375199999999999999999999999999999999999999999848760764547/10000000000000000000000000000000000000000000000000000000000000000000000","14737210683767262000000000000000000000000000000000000000000578050787/1000000000000000000000000000000000000000000000000000000000000000000000","512513028584279674999999999999999999999999999999999999999991770231/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","142308571861002688000000000000000000000000000000000000000003093/40000000000000000000000000000000000000000000000000000000000000000000","0","145403482012847629999999999999999999999999999999999999999996133948127/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-50334721781098587999999999999999999999999999999999999999996282229711/2000000000000000000000000000000000000000000000000000000000000000000000","0","2911597758903529200000000000000000000000000000000000000000183329930149/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","46261919765838760000000000000000000000000000000000000000003502671049/10000000000000000000000000000000000000000000000000000000000000000000000","5098573120679991999999999999999999999999999999999999999999669160689/200000000000000000000000000000000000000000000000000000000000000000000","-58626237453914646000000000000000000000000000000000000000001837949347/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","54249155240985675999999999999999999999999999999999999999997543825443/2000000000000000000000000000000000000000000000000000000000000000000000","2719843074325524799999999999999999999999999999999999999999965712789653/10000000000000000000000000000000000000000000000000000000000000000000000","-14882957100773132500000000000000000000000000000000000000000921217403/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","142308571861002688000000000000000000000000000000000000000003093/40000000000000000000000000000000000000000000000000000000000000000000","0","145403482012847629999999999999999999999999999999999999999996133948127/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-50334721781098587999999999999999999999999999999999999999996282229711/2000000000000000000000000000000000000000000000000000000000000000000000","0","2911597758903529200000000000000000000000000000000000000000183329930149/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","46261919765838760000000000000000000000000000000000000000003502671049/10000000000000000000000000000000000000000000000000000000000000000000000","5098573120679991999999999999999999999999999999999999999999669160689/200000000000000000000000000000000000000000000000000000000000000000000","-58626237453914646000000000000000000000000000000000000000001837949347/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","54249155240985675999999999999999999999999999999999999999997543825443/2000000000000000000000000000000000000000000000000000000000000000000000","2719843074325524799999999999999999999999999999999999999999965712789653/10000000000000000000000000000000000000000000000000000000000000000000000","-14882957100773132500000000000000000000000000000000000000000921217403/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["23441245161139881999999999999999999999999999999999999999999891244077/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","59926061690657369999999999999999999999999999999999999999997969776097/5000000000000000000000000000000000000000000000000000000000000000000000","15945248244981470000000000000000000000000000000000000000001216874017/2500000000000000000000000000000000000000000000000000000000000000000000","855792791178689874999999999999999999999999999999999999999935640287/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","9307297509592630000000000000000000000000000000000000000000049393903669/10000000000000000000000000000000000000000000000000000000000000000000000","339278229368239100000000000000000000000000000000000000000036865328617/5000000000000000000000000000000000000000000000000000000000000000000000","1912769930190695500000000000000000000000000000000000000000111347449/2500000000000000000000000000000000000000000000000000000000000000000000","-37213172583343369999999999999999999999999999999999999999996765599489/1000000000000000000000000000000000000000000000000000000000000000000000","0","-1420562875746213959999999999999999999999999999999999999999852263435597/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-37213172583343369999999999999999999999999999999999999999996765599489/1000000000000000000000000000000000000000000000000000000000000000000000","0","-1420562875746213959999999999999999999999999999999999999999852263435597/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-16952861012808023749999999999999999999999999999999999999999232445451/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-16952861012808023749999999999999999999999999999999999999999232445451/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","319391069575395079999999999999999999999999999999999999999989418445429/10000000000000000000000000000000000000000000000000000000000000000000000","134155223128319000000000000000000000000000000000000000000004627857397/1250000000000000000000000000000000000000000000000000000000000000000000","116780308771111500000000000000000000000000000000000000000007455469573/2500000000000000000000000000000000000000000000000000000000000000000000","1341938120066327100000000000000000000000000000000000000000193646843867/10000000000000000000000000000000000000000000000000000000000000000000000","333713381546557060000000000000000000000000000000000000000024973231857/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["-6483552450105089198508052988024637613887712250713385460478226141101/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-49066382040082404000000000000000000000000000000000000000005108713147/10000000000000000000000000000000000000000000000000000000000000000000000","188837996921404459999999999999999999999999999999999999999990360807447/2000000000000000000000000000000000000000000000000000000000000000000000","-38081432576734676000000000000000000000000000000000000000002744416267/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","339278229368239100000000000000000000000000000000000000000036865328617/5000000000000000000000000000000000000000000000000000000000000000000000","19095301299716694000000000000000000000000000000000000000000234534498973/10000000000000000000000000000000000000000000000000000000000000000000000","219109175315208959999999999999999999999999999999999999999977617534337/10000000000000000000000000000000000000000000000000000000000000000000000","-4034423020779640500000000000000000000000000000000000000000464567017/250000000000000000000000000000000000000000000000000000000000000000000","0","-402300762871672219999999999999999999999999999999999999999989238542321/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-4034423020779640500000000000000000000000000000000000000000464567017/250000000000000000000000000000000000000000000000000000000000000000000","0","-402300762871672219999999999999999999999999999999999999999989238542321/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1359921537162762399999999999999999999999999999999999999999982856394827/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1359921537162762399999999999999999999999999999999999999999982856394827/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-31939106957539507999999999999999999999999999999999999999998941844543/1000000000000000000000000000000000000000000000000000000000000000000000","-467121235084446000000000000000000000000000000000000000000029821878293/10000000000000000000000000000000000000000000000000000000000000000000000","-142496555262364640000000000000000000000000000000000000000019199751979/2000000000000000000000000000000000000000000000000000000000000000000000","0","-513188613585044080000000000000000000000000000000000000000030903126107/10000000000000000000000000000000000000000000000000000000000000000000000","263536493161586230000000000000000000000000000000000000000021057288669/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["9190537708803893400000000000000000000000000000000000000000461831027/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-29138820782530463999999999999999999999999999999999999999997240938693/10000000000000000000000000000000000000000000000000000000000000000000000","27758320576780373999999999999999999999999999999999999999998868806439/10000000000000000000000000000000000000000000000000000000000000000000000","276522888112884199999999999999999999999999999999999999999987314462627/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","1912769930190695500000000000000000000000000000000000000000111347449/2500000000000000000000000000000000000000000000000000000000000000000000","219109175315208959999999999999999999999999999999999999999977617534337/10000000000000000000000000000000000000000000000000000000000000000000000","9689389170649072000000000000000000000000000000000000000000017915007643/10000000000000000000000000000000000000000000000000000000000000000000000","-878075068157197800000000000000000000000000000000000000000076391707653/10000000000000000000000000000000000000000000000000000000000000000000000","0","54526133225240408600000000000000000000000000000000000000001903787497/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-878075068157197800000000000000000000000000000000000000000076391707653/10000000000000000000000000000000000000000000000000000000000000000000000","0","54526133225240408600000000000000000000000000000000000000001903787497/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","119063656806185060000000000000000000000000000000000000000007369739223/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","119063656806185060000000000000000000000000000000000000000007369739223/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1073241785026552000000000000000000000000000000000000000000037022859177/10000000000000000000000000000000000000000000000000000000000000000000000","-314727671877251950000000000000000000000000000000000000000048824041987/5000000000000000000000000000000000000000000000000000000000000000000000","-166856690773278530000000000000000000000000000000000000000012486615929/5000000000000000000000000000000000000000000000000000000000000000000000","256594306792522040000000000000000000000000000000000000000015451563053/5000000000000000000000000000000000000000000000000000000000000000000000","-527072986323172460000000000000000000000000000000000000000042114577339/10000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["705323343212699427582532703256983111380698210368335509420463139461/200000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-16944219624053842434476824692788555475452013552908218469198034774043/10000000000000000000000000000000000000000000000000000000000000000000000","-9610511858716458807473762275625520269355765848173911602860235564011/10000000000000000000000000000000000000000000000000000000000000000000000","-6738740919633030141576230611482932708643015828859687909798642353519/2000000000000000000000000000000000000000000000000000000000000000000000","722158878243336023643365633020753570238170638680233565236141420604179/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-37213172583343369999999999999999999999999999999999999999996765599489/1000000000000000000000000000000000000000000000000000000000000000000000","-4034423020779640500000000000000000000000000000000000000000464567017/250000000000000000000000000000000000000000000000000000000000000000000","-878075068157197800000000000000000000000000000000000000000076391707653/10000000000000000000000000000000000000000000000000000000000000000000000","139697409913181576109569233070293116112690875783917314670745717310241/5000000000000000000000000000000000000000000000000000000000000000000000","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","279364187324733667759138466140586232225381751567834629341491436265827/10000000000000000000000000000000000000000000000000000000000000000000000","0","144763590010531044381520337368379530668434834681621914519169848853857/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","1775161353403371993791617573747053099881321737523967779908054664951031/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1775158880599704955504017573747053099881321737523967779908054664848659/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","46673887919004837993018333057908229644060816507996377311962598161649/10000000000000000000000000000000000000000000000000000000000000000000000","2506956111342375751619425946878462690611752697302531724666608118279/625000000000000000000000000000000000000000000000000000000000000000000","-68047986450702888000000000000000000000000000000000000000000550484961/10000000000000000000000000000000000000000000000000000000000000000000000","-34107703943136573368706474349824428430970462340598073844153581658273/10000000000000000000000000000000000000000000000000000000000000000000000","-26449716974125268611372382628759005319346272877350627554035819436861/5000000000000000000000000000000000000000000000000000000000000000000000","-317067843741730126354171825832959679924521517109731152163037639539/19531250000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","61265003258968919999999999999999999999999999999999999999996709309/10000000000000000000000000000000000000000000000000000000000000000000000","0","1079123005356994239999999999999999999999999999999999999999974297/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1079123005356994239999999999999999999999999999999999999999974297/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","618200916759571900000000000000000000000000000000000000000025593/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["102350695437525641460096212507751663998620579277547957291825571989/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-11028296151962266940000000000000000000000000000000000000000020099043/5000000000000000000000000000000000000000000000000000000000000000000000","-16134240879254168099999999999999999999999999999999999999999815355799/5000000000000000000000000000000000000000000000000000000000000000000000","164993660498659912499999999999999999999999999999999999999988118843/156250000000000000000000000000000000000000000000000000000000000000000","198232088495578954618760168684189765334217417340810957259575629679919/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1420562875746213959999999999999999999999999999999999999999852263435597/10000000000000000000000000000000000000000000000000000000000000000000000","-402300762871672219999999999999999999999999999999999999999989238542321/10000000000000000000000000000000000000000000000000000000000000000000000","54526133225240408600000000000000000000000000000000000000001903787497/10000000000000000000000000000000000000000000000000000000000000000000000","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","640163913107365780952991999999999999999999999999999999999942481232809/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","144763590010531044381520337368379530668434834681621914519169848853857/10000000000000000000000000000000000000000000000000000000000000000000000","0","128013495782179930584198399999999999999999999999999999999988496877829/80000000000000000000000000000000000000000000000000000000000000000000","0","0","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","144572306240915616037520337368379530668434834681621914519169841233769/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-13215797124306071345309957828952558666445645664797260685106383033601/1250000000000000000000000000000000000000000000000000000000000000000000","494271350039241851999999999999999999999999999999999999999999969527663/10000000000000000000000000000000000000000000000000000000000000000000000","267307479262892439999999999999999999999999999999999999999964987898443/5000000000000000000000000000000000000000000000000000000000000000000000","-441798699012007690762479662631620469331565165318378085480845889554513/10000000000000000000000000000000000000000000000000000000000000000000000","59269282347383960749999999999999999999999999999999999999998593937237/1250000000000000000000000000000000000000000000000000000000000000000000","-32268232294341935381239831315810234665782582659189042740422722722147/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1079123005356994239999999999999999999999999999999999999999974297/400000000000000000000000000000000000000000000000000000000000000000000","0","16004102773291478600399999999999999999999999999999999999998562031024969/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1600169191837982539959999999999999999999999999999999999999856210993337/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","218261844749353200000000000000000000000000000000000000000006977513/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["0","-1028159647204683200000000000000000000000000000000000000000103283857/400000000000000000000000000000000000000000000000000000000000000000000","0","10481425456860080000000000000000000000000000000000000000000023460759/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","372131725833433699999999999999999999999999999999999999999967655994889/10000000000000000000000000000000000000000000000000000000000000000000000","0","46261919765838760000000000000000000000000000000000000000003502671049/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","1079983961603112599999999999999999999999999999999999999999922396889683/5000000000000000000000000000000000000000000000000000000000000000000000","-132417331405263774999999999999999999999999999999999999999995678100553/2500000000000000000000000000000000000000000000000000000000000000000000","425299915316893050000000000000000000000000000000000000000003440531/62500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","3914327266876774062500000000000000000000000000000000000000326757513/156250000000000000000000000000000000000000000000000000000000000000000","44262480461871787999999999999999999999999999999999999999998842739007/10000000000000000000000000000000000000000000000000000000000000000000000","-182536635639436399999999999999999999999999999999999999999978954720261/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","-315079263753024799999999999999999999999999999999999999999979463297/5000000000000000000000000000000000000000000000000000000000000000000000","0","1323720252047962159999999999999999999999999999999999999999986776167/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","161376920831185620000000000000000000000000000000000000000018582680679/10000000000000000000000000000000000000000000000000000000000000000000000","0","5098573120679991999999999999999999999999999999999999999999669160689/200000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-132417331405263774999999999999999999999999999999999999999995678100553/2500000000000000000000000000000000000000000000000000000000000000000000","1534902102231049499999999999999999999999999999999999999999950701837821/2500000000000000000000000000000000000000000000000000000000000000000000","-73317591830356760000000000000000000000000000000000000000002084848717/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-538533830501113639999999999999999999999999999999999999999998812266671/10000000000000000000000000000000000000000000000000000000000000000000000","586589267097672660000000000000000000000000000000000000000015737766537/10000000000000000000000000000000000000000000000000000000000000000000000","-27790546221488512499999999999999999999999999999999999999999473048847/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","3930678222246975999999999999999999999999999999999999999999688542363/10000000000000000000000000000000000000000000000000000000000000000000000","0","-14773175668289807999999999999999999999999999999999999999999238927639/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","219518767039299450000000000000000000000000000000000000000019097926913/2500000000000000000000000000000000000000000000000000000000000000000000","0","-58626237453914646000000000000000000000000000000000000000001837949347/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","425299915316893050000000000000000000000000000000000000000003440531/62500000000000000000000000000000000000000000000000000000000000000000","-73317591830356760000000000000000000000000000000000000000002084848717/2500000000000000000000000000000000000000000000000000000000000000000000","133155321257789940000000000000000000000000000000000000000011580367767/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","195531584031960719999999999999999999999999999999999999999985843084157/10000000000000000000000000000000000000000000000000000000000000000000000","-5901103847051097199999999999999999999999999999999999999999436543269/2000000000000000000000000000000000000000000000000000000000000000000000","104663516337174420000000000000000000000000000000000000000007646828159/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["705323343212699427582532703256983111380698210368335509420463139461/200000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-16944219624053842434476824692788555475452013552908218469198034774043/10000000000000000000000000000000000000000000000000000000000000000000000","-9610511858716458807473762275625520269355765848173911602860235564011/10000000000000000000000000000000000000000000000000000000000000000000000","-6738740919633030141576230611482932708643015828859687909798642353519/2000000000000000000000000000000000000000000000000000000000000000000000","722158878243336023643365633020753570238170638680233565236141420604179/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-37213172583343369999999999999999999999999999999999999999996765599489/1000000000000000000000000000000000000000000000000000000000000000000000","-4034423020779640500000000000000000000000000000000000000000464567017/250000000000000000000000000000000000000000000000000000000000000000000","-878075068157197800000000000000000000000000000000000000000076391707653/10000000000000000000000000000000000000000000000000000000000000000000000","279364187324733667759138466140586232225381751567834629341491436265827/10000000000000000000000000000000000000000000000000000000000000000000000","0","144763590010531044381520337368379530668434834681621914519169848853857/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","139697409913181576109569233070293116112690875783917314670745717310241/5000000000000000000000000000000000000000000000000000000000000000000000","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","1775158880599704955504017573747053099881321737523967779908054664848659/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1775161353403371993791617573747053099881321737523967779908054664951031/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","46673887919004837993018333057908229644060816507996377311962598161649/10000000000000000000000000000000000000000000000000000000000000000000000","2506956111342375751619425946878462690611752697302531724666608118279/625000000000000000000000000000000000000000000000000000000000000000000","-68047986450702888000000000000000000000000000000000000000000550484961/10000000000000000000000000000000000000000000000000000000000000000000000","-34107703943136573368706474349824428430970462340598073844153581658273/10000000000000000000000000000000000000000000000000000000000000000000000","-26449716974125268611372382628759005319346272877350627554035819436861/5000000000000000000000000000000000000000000000000000000000000000000000","-317067843741730126354171825832959679924521517109731152163037639539/19531250000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1079123005356994239999999999999999999999999999999999999999974297/400000000000000000000000000000000000000000000000000000000000000000000","0","-1600169191837982539959999999999999999999999999999999999999856210993337/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","16004102773291478600399999999999999999999999999999999999998562031024969/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","218261844749353200000000000000000000000000000000000000000006977513/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["102350695437525641460096212507751663998620579277547957291825571989/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-11028296151962266940000000000000000000000000000000000000000020099043/5000000000000000000000000000000000000000000000000000000000000000000000","-16134240879254168099999999999999999999999999999999999999999815355799/5000000000000000000000000000000000000000000000000000000000000000000000","164993660498659912499999999999999999999999999999999999999988118843/156250000000000000000000000000000000000000000000000000000000000000000","198232088495578954618760168684189765334217417340810957259575629679919/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1420562875746213959999999999999999999999999999999999999999852263435597/10000000000000000000000000000000000000000000000000000000000000000000000","-402300762871672219999999999999999999999999999999999999999989238542321/10000000000000000000000000000000000000000000000000000000000000000000000","54526133225240408600000000000000000000000000000000000000001903787497/10000000000000000000000000000000000000000000000000000000000000000000000","144763590010531044381520337368379530668434834681621914519169848853857/10000000000000000000000000000000000000000000000000000000000000000000000","0","128013495782179930584198399999999999999999999999999999999988496877829/80000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","640163913107365780952991999999999999999999999999999999999942481232809/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","144572306240915616037520337368379530668434834681621914519169841233769/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-13215797124306071345309957828952558666445645664797260685106383033601/1250000000000000000000000000000000000000000000000000000000000000000000","494271350039241851999999999999999999999999999999999999999999969527663/10000000000000000000000000000000000000000000000000000000000000000000000","267307479262892439999999999999999999999999999999999999999964987898443/5000000000000000000000000000000000000000000000000000000000000000000000","-441798699012007690762479662631620469331565165318378085480845889554513/10000000000000000000000000000000000000000000000000000000000000000000000","59269282347383960749999999999999999999999999999999999999998593937237/1250000000000000000000000000000000000000000000000000000000000000000000","-32268232294341935381239831315810234665782582659189042740422722722147/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","-1028159647204683200000000000000000000000000000000000000000103283857/400000000000000000000000000000000000000000000000000000000000000000000","0","10481425456860080000000000000000000000000000000000000000000023460759/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","372131725833433699999999999999999999999999999999999999999967655994889/10000000000000000000000000000000000000000000000000000000000000000000000","0","46261919765838760000000000000000000000000000000000000000003502671049/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","1079983961603112599999999999999999999999999999999999999999922396889683/5000000000000000000000000000000000000000000000000000000000000000000000","-132417331405263774999999999999999999999999999999999999999995678100553/2500000000000000000000000000000000000000000000000000000000000000000000","425299915316893050000000000000000000000000000000000000000003440531/62500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","3914327266876774062500000000000000000000000000000000000000326757513/156250000000000000000000000000000000000000000000000000000000000000000","44262480461871787999999999999999999999999999999999999999998842739007/10000000000000000000000000000000000000000000000000000000000000000000000","-182536635639436399999999999999999999999999999999999999999978954720261/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","-315079263753024799999999999999999999999999999999999999999979463297/5000000000000000000000000000000000000000000000000000000000000000000000","0","1323720252047962159999999999999999999999999999999999999999986776167/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","161376920831185620000000000000000000000000000000000000000018582680679/10000000000000000000000000000000000000000000000000000000000000000000000","0","5098573120679991999999999999999999999999999999999999999999669160689/200000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-132417331405263774999999999999999999999999999999999999999995678100553/2500000000000000000000000000000000000000000000000000000000000000000000","1534902102231049499999999999999999999999999999999999999999950701837821/2500000000000000000000000000000000000000000000000000000000000000000000","-73317591830356760000000000000000000000000000000000000000002084848717/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-538533830501113639999999999999999999999999999999999999999998812266671/10000000000000000000000000000000000000000000000000000000000000000000000","586589267097672660000000000000000000000000000000000000000015737766537/10000000000000000000000000000000000000000000000000000000000000000000000","-27790546221488512499999999999999999999999999999999999999999473048847/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","3930678222246975999999999999999999999999999999999999999999688542363/10000000000000000000000000000000000000000000000000000000000000000000000","0","-14773175668289807999999999999999999999999999999999999999999238927639/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","219518767039299450000000000000000000000000000000000000000019097926913/2500000000000000000000000000000000000000000000000000000000000000000000","0","-58626237453914646000000000000000000000000000000000000000001837949347/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","425299915316893050000000000000000000000000000000000000000003440531/62500000000000000000000000000000000000000000000000000000000000000000","-73317591830356760000000000000000000000000000000000000000002084848717/2500000000000000000000000000000000000000000000000000000000000000000000","133155321257789940000000000000000000000000000000000000000011580367767/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","195531584031960719999999999999999999999999999999999999999985843084157/10000000000000000000000000000000000000000000000000000000000000000000000","-5901103847051097199999999999999999999999999999999999999999436543269/2000000000000000000000000000000000000000000000000000000000000000000000","104663516337174420000000000000000000000000000000000000000007646828159/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["164797769637570722815245896249633126588621453409700244407008328288403/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-72048511214223583348679074797606797445522953926854724749742265516703/5000000000000000000000000000000000000000000000000000000000000000000000","-139280717930390296317401534019263757285820075386785421282678963905591/10000000000000000000000000000000000000000000000000000000000000000000000","-50227290696283319838835696736290712507536081417747832274029619420647/10000000000000000000000000000000000000000000000000000000000000000000000","6306360220009183127128244740627220437894110624636366715801286158653773/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-16952861012808023749999999999999999999999999999999999999999232445451/625000000000000000000000000000000000000000000000000000000000000000000","-1359921537162762399999999999999999999999999999999999999999982856394827/5000000000000000000000000000000000000000000000000000000000000000000000","119063656806185060000000000000000000000000000000000000000007369739223/10000000000000000000000000000000000000000000000000000000000000000000000","1775161353403371993791617573747053099881321737523967779908054664951031/10000000000000000000000000000000000000000000000000000000000000000000000","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1775158880599704955504017573747053099881321737523967779908054664848659/10000000000000000000000000000000000000000000000000000000000000000000000","0","144572306240915616037520337368379530668434834681621914519169841233769/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","1927502571466452535918889668135351996753726172348010093047158683418919/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2409371278216673121690112085169189995942157715435012616308948354938143/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1519594038340871458522102559335624902699999197535870472123846714671287/10000000000000000000000000000000000000000000000000000000000000000000000","-83713674870892911296308992817169413593293981832406061006261000739927/625000000000000000000000000000000000000000000000000000000000000000000","-1246693868364238000000000000000000000000000000000000000000039648132893/10000000000000000000000000000000000000000000000000000000000000000000000","100810477722928353011617263325664243922496952361553507672149785952369/1000000000000000000000000000000000000000000000000000000000000000000000","-568507456528641710555280981247788749037521264465921134605988311092657/2500000000000000000000000000000000000000000000000000000000000000000000","-1506886062402995216206836026953645473976807542913032482658408521157227/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","618200916759571900000000000000000000000000000000000000000025593/1250000000000000000000000000000000000000000000000000000000000000000000","0","218261844749353200000000000000000000000000000000000000000006977513/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","218261844749353200000000000000000000000000000000000000000006977513/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","27744465570192833999999999999999999999999999999999999999997342023/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["0","1093741390204373879999999999999999999999999999999999999999993276567/10000000000000000000000000000000000000000000000000000000000000000000000","0","-668064523165531879999999999999999999999999999999999999999996684152427/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","1374300955980375199999999999999999999999999999999999999999848760764547/10000000000000000000000000000000000000000000000000000000000000000000000","0","54249155240985675999999999999999999999999999999999999999997543825443/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","3914327266876774062500000000000000000000000000000000000000326757513/156250000000000000000000000000000000000000000000000000000000000000000","-538533830501113639999999999999999999999999999999999999999998812266671/10000000000000000000000000000000000000000000000000000000000000000000000","195531584031960719999999999999999999999999999999999999999985843084157/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","24288134670564140000000000000000000000000000000000000000002255796731001/10000000000000000000000000000000000000000000000000000000000000000000000","-4532438927952650600000000000000000000000000000000000000000279896734351/10000000000000000000000000000000000000000000000000000000000000000000000","311673467091059500000000000000000000000000000000000000000009912033223/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","-412262271345358900000000000000000000000000000000000000000019346289/5000000000000000000000000000000000000000000000000000000000000000000000","0","2677683351434462400000000000000000000000000000000000000000225997189/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","14737210683767262000000000000000000000000000000000000000000578050787/1000000000000000000000000000000000000000000000000000000000000000000000","0","2719843074325524799999999999999999999999999999999999999999965712789653/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","44262480461871787999999999999999999999999999999999999999998842739007/10000000000000000000000000000000000000000000000000000000000000000000000","586589267097672660000000000000000000000000000000000000000015737766537/10000000000000000000000000000000000000000000000000000000000000000000000","-5901103847051097199999999999999999999999999999999999999999436543269/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-4532438927952650600000000000000000000000000000000000000000279896734351/10000000000000000000000000000000000000000000000000000000000000000000000","1152540717070876000000000000000000000000000000000000000000042297136987/500000000000000000000000000000000000000000000000000000000000000000000","-1878000590022706200000000000000000000000000000000000000000057372162897/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","842716279275114719999999999999999999999999999999999999999999864337/2000000000000000000000000000000000000000000000000000000000000000000000","0","-127595295212984699999999999999999999999999999999999999999990365643039/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","512513028584279674999999999999999999999999999999999999999991770231/1250000000000000000000000000000000000000000000000000000000000000000000","0","-14882957100773132500000000000000000000000000000000000000000921217403/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-182536635639436399999999999999999999999999999999999999999978954720261/2500000000000000000000000000000000000000000000000000000000000000000000","-27790546221488512499999999999999999999999999999999999999999473048847/625000000000000000000000000000000000000000000000000000000000000000000","104663516337174420000000000000000000000000000000000000000007646828159/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","311673467091059500000000000000000000000000000000000000000009912033223/2500000000000000000000000000000000000000000000000000000000000000000000","-1878000590022706200000000000000000000000000000000000000000057372162897/10000000000000000000000000000000000000000000000000000000000000000000000","14206159639175219999999999999999999999999999999999999999999176637226619/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["164797769637570722815245896249633126588621453409700244407008328288403/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-72048511214223583348679074797606797445522953926854724749742265516703/5000000000000000000000000000000000000000000000000000000000000000000000","-139280717930390296317401534019263757285820075386785421282678963905591/10000000000000000000000000000000000000000000000000000000000000000000000","-50227290696283319838835696736290712507536081417747832274029619420647/10000000000000000000000000000000000000000000000000000000000000000000000","6306360220009183127128244740627220437894110624636366715801286158653773/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-16952861012808023749999999999999999999999999999999999999999232445451/625000000000000000000000000000000000000000000000000000000000000000000","-1359921537162762399999999999999999999999999999999999999999982856394827/5000000000000000000000000000000000000000000000000000000000000000000000","119063656806185060000000000000000000000000000000000000000007369739223/10000000000000000000000000000000000000000000000000000000000000000000000","1775158880599704955504017573747053099881321737523967779908054664848659/10000000000000000000000000000000000000000000000000000000000000000000000","0","144572306240915616037520337368379530668434834681621914519169841233769/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1775161353403371993791617573747053099881321737523967779908054664951031/10000000000000000000000000000000000000000000000000000000000000000000000","0","144790568085664969237520337368379530668434834681621914519169848211283/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","2409371278216673121690112085169189995942157715435012616308948354938143/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1927502571466452535918889668135351996753726172348010093047158683418919/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1519594038340871458522102559335624902699999197535870472123846714671287/10000000000000000000000000000000000000000000000000000000000000000000000","-83713674870892911296308992817169413593293981832406061006261000739927/625000000000000000000000000000000000000000000000000000000000000000000","-1246693868364238000000000000000000000000000000000000000000039648132893/10000000000000000000000000000000000000000000000000000000000000000000000","100810477722928353011617263325664243922496952361553507672149785952369/1000000000000000000000000000000000000000000000000000000000000000000000","-568507456528641710555280981247788749037521264465921134605988311092657/2500000000000000000000000000000000000000000000000000000000000000000000","-1506886062402995216206836026953645473976807542913032482658408521157227/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","1093741390204373879999999999999999999999999999999999999999993276567/10000000000000000000000000000000000000000000000000000000000000000000000","0","-668064523165531879999999999999999999999999999999999999999996684152427/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","1374300955980375199999999999999999999999999999999999999999848760764547/10000000000000000000000000000000000000000000000000000000000000000000000","0","54249155240985675999999999999999999999999999999999999999997543825443/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","3914327266876774062500000000000000000000000000000000000000326757513/156250000000000000000000000000000000000000000000000000000000000000000","-538533830501113639999999999999999999999999999999999999999998812266671/10000000000000000000000000000000000000000000000000000000000000000000000","195531584031960719999999999999999999999999999999999999999985843084157/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","24288134670564140000000000000000000000000000000000000000002255796731001/10000000000000000000000000000000000000000000000000000000000000000000000","-4532438927952650600000000000000000000000000000000000000000279896734351/10000000000000000000000000000000000000000000000000000000000000000000000","311673467091059500000000000000000000000000000000000000000009912033223/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","-412262271345358900000000000000000000000000000000000000000019346289/5000000000000000000000000000000000000000000000000000000000000000000000","0","2677683351434462400000000000000000000000000000000000000000225997189/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","14737210683767262000000000000000000000000000000000000000000578050787/1000000000000000000000000000000000000000000000000000000000000000000000","0","2719843074325524799999999999999999999999999999999999999999965712789653/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","44262480461871787999999999999999999999999999999999999999998842739007/10000000000000000000000000000000000000000000000000000000000000000000000","586589267097672660000000000000000000000000000000000000000015737766537/10000000000000000000000000000000000000000000000000000000000000000000000","-5901103847051097199999999999999999999999999999999999999999436543269/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-4532438927952650600000000000000000000000000000000000000000279896734351/10000000000000000000000000000000000000000000000000000000000000000000000","1152540717070876000000000000000000000000000000000000000000042297136987/500000000000000000000000000000000000000000000000000000000000000000000","-1878000590022706200000000000000000000000000000000000000000057372162897/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","842716279275114719999999999999999999999999999999999999999999864337/2000000000000000000000000000000000000000000000000000000000000000000000","0","-127595295212984699999999999999999999999999999999999999999990365643039/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","512513028584279674999999999999999999999999999999999999999991770231/1250000000000000000000000000000000000000000000000000000000000000000000","0","-14882957100773132500000000000000000000000000000000000000000921217403/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-182536635639436399999999999999999999999999999999999999999978954720261/2500000000000000000000000000000000000000000000000000000000000000000000","-27790546221488512499999999999999999999999999999999999999999473048847/625000000000000000000000000000000000000000000000000000000000000000000","104663516337174420000000000000000000000000000000000000000007646828159/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","311673467091059500000000000000000000000000000000000000000009912033223/2500000000000000000000000000000000000000000000000000000000000000000000","-1878000590022706200000000000000000000000000000000000000000057372162897/10000000000000000000000000000000000000000000000000000000000000000000000","14206159639175219999999999999999999999999999999999999999999176637226619/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["4113205714404856331527961742598370365381067251876584308450240295627/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","1036880552338624700000000000000000000000000000000000000000047654447/5000000000000000000000000000000000000000000000000000000000000000000000","-12575131693748099999999999999999999999999999999999999999999645372639/5000000000000000000000000000000000000000000000000000000000000000000000","8786045148386384669288921873064861489276553238137353537706799689899/312500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-31939106957539507999999999999999999999999999999999999999998941844543/1000000000000000000000000000000000000000000000000000000000000000000000","-1073241785026552000000000000000000000000000000000000000000037022859177/10000000000000000000000000000000000000000000000000000000000000000000000","46673887919004837993018333057908229644060816507996377311962598161649/10000000000000000000000000000000000000000000000000000000000000000000000","0","-13215797124306071345309957828952558666445645664797260685106383033601/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","46673887919004837993018333057908229644060816507996377311962598161649/10000000000000000000000000000000000000000000000000000000000000000000000","0","-13215797124306071345309957828952558666445645664797260685106383033601/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1519594038340871458522102559335624902699999197535870472123846714671287/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1519594038340871458522102559335624902699999197535870472123846714671287/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","12337005495111698273543113749845188919142124259050988283016107876347/62500000000000000000000000000000000000000000000000000000000000000000","0","0","-19855438412369587594826607432502431012291397400436325873211762778261/10000000000000000000000000000000000000000000000000000000000000000000000","35302328459449763999999999999999999999999999999999999999999508479223/500000000000000000000000000000000000000000000000000000000000000000000","14084176609630308303288657348364651936016593934680653171190583279969/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["-7357305469921737999999999999999999999999999999999999999999879391461/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-414752220935449880000000000000000000000000000000000000000019061779/2000000000000000000000000000000000000000000000000000000000000000000000","-21545375683378804000000000000000000000000000000000000000002621442683/10000000000000000000000000000000000000000000000000000000000000000000000","-2760752042028181200000000000000000000000000000000000000000227066091/2000000000000000000000000000000000000000000000000000000000000000000000","-135711291747295640000000000000000000000000000000000000000014746131447/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","319391069575395079999999999999999999999999999999999999999989418445429/10000000000000000000000000000000000000000000000000000000000000000000000","-467121235084446000000000000000000000000000000000000000000029821878293/10000000000000000000000000000000000000000000000000000000000000000000000","-314727671877251950000000000000000000000000000000000000000048824041987/5000000000000000000000000000000000000000000000000000000000000000000000","2506956111342375751619425946878462690611752697302531724666608118279/625000000000000000000000000000000000000000000000000000000000000000000","0","494271350039241851999999999999999999999999999999999999999999969527663/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2506956111342375751619425946878462690611752697302531724666608118279/625000000000000000000000000000000000000000000000000000000000000000000","0","494271350039241851999999999999999999999999999999999999999999969527663/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-83713674870892911296308992817169413593293981832406061006261000739927/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-83713674870892911296308992817169413593293981832406061006261000739927/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","3902814968627086300000000000000000000000000000000000000000333798462423/5000000000000000000000000000000000000000000000000000000000000000000000","-706046569188995279999999999999999999999999999999999999999990169584461/10000000000000000000000000000000000000000000000000000000000000000000000","0","-8513150409581701599999999999999999999999999999999999999999739020787/200000000000000000000000000000000000000000000000000000000000000000000","18050817277362211999999999999999999999999999999999999999998788776493/2000000000000000000000000000000000000000000000000000000000000000000000"],
   ["154461361236714259999999999999999999999999999999999999999982706941/100000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","25150263387496199999999999999999999999999999999999999999999290745277/10000000000000000000000000000000000000000000000000000000000000000000000","-3693981709649015000000000000000000000000000000000000000000328737917/1250000000000000000000000000000000000000000000000000000000000000000000","-18205626340526009999999999999999999999999999999999999999999564635897/10000000000000000000000000000000000000000000000000000000000000000000000","-7651079720762782000000000000000000000000000000000000000000445389797/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","134155223128319000000000000000000000000000000000000000000004627857397/1250000000000000000000000000000000000000000000000000000000000000000000","-142496555262364640000000000000000000000000000000000000000019199751979/2000000000000000000000000000000000000000000000000000000000000000000000","-166856690773278530000000000000000000000000000000000000000012486615929/5000000000000000000000000000000000000000000000000000000000000000000000","-68047986450702888000000000000000000000000000000000000000000550484961/10000000000000000000000000000000000000000000000000000000000000000000000","0","267307479262892439999999999999999999999999999999999999999964987898443/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-68047986450702888000000000000000000000000000000000000000000550484961/10000000000000000000000000000000000000000000000000000000000000000000000","0","267307479262892439999999999999999999999999999999999999999964987898443/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1246693868364238000000000000000000000000000000000000000000039648132893/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1246693868364238000000000000000000000000000000000000000000039648132893/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-706046569188995279999999999999999999999999999999999999999990169584461/10000000000000000000000000000000000000000000000000000000000000000000000","2167175157977861399999999999999999999999999999999999999999995162878971/10000000000000000000000000000000000000000000000000000000000000000000000","425657520479085079999999999999999999999999999999999999999986951039349/10000000000000000000000000000000000000000000000000000000000000000000000","-45127043193405529999999999999999999999999999999999999999996971941233/5000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["25467688895904344517883568124027763950070482909443416169018974205591/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","10772687841689402000000000000000000000000000000000000000001310721341/5000000000000000000000000000000000000000000000000000000000000000000000","0","4600639781090795000000000000000000000000000000000000000000124320213/2500000000000000000000000000000000000000000000000000000000000000000000","-2703809799316822701944479307469657090418181575228199137948531931768523/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","116780308771111500000000000000000000000000000000000000000007455469573/2500000000000000000000000000000000000000000000000000000000000000000000","0","256594306792522040000000000000000000000000000000000000000015451563053/5000000000000000000000000000000000000000000000000000000000000000000000","-34107703943136573368706474349824428430970462340598073844153581658273/10000000000000000000000000000000000000000000000000000000000000000000000","0","-441798699012007690762479662631620469331565165318378085480845889554513/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-34107703943136573368706474349824428430970462340598073844153581658273/10000000000000000000000000000000000000000000000000000000000000000000000","0","-441798699012007690762479662631620469331565165318378085480845889554513/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","100810477722928353011617263325664243922496952361553507672149785952369/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","100810477722928353011617263325664243922496952361553507672149785952369/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-19855438412369587594826607432502431012291397400436325873211762778261/10000000000000000000000000000000000000000000000000000000000000000000000","0","425657520479085079999999999999999999999999999999999999999986951039349/10000000000000000000000000000000000000000000000000000000000000000000000","5791998181211561701043448585159764910912677323750969222971268538169087/10000000000000000000000000000000000000000000000000000000000000000000000","0","1506089154041799388312769988126398772197063017217240402953271179443/2000000000000000000000000000000000000000000000000000000000000000000000"],
   ["5161555999977151000000000000000000000000000000000000000001937804913/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","43355613887333026000000000000000000000000000000000000000003765233789/10000000000000000000000000000000000000000000000000000000000000000000000","-18402559124363180000000000000000000000000000000000000000000497280853/10000000000000000000000000000000000000000000000000000000000000000000000","-27061600571653231999999999999999999999999999999999999999999286190231/10000000000000000000000000000000000000000000000000000000000000000000000","-109554587657604479999999999999999999999999999999999999999988808767169/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1341938120066327100000000000000000000000000000000000000000193646843867/10000000000000000000000000000000000000000000000000000000000000000000000","-513188613585044080000000000000000000000000000000000000000030903126107/10000000000000000000000000000000000000000000000000000000000000000000000","-527072986323172460000000000000000000000000000000000000000042114577339/10000000000000000000000000000000000000000000000000000000000000000000000","-26449716974125268611372382628759005319346272877350627554035819436861/5000000000000000000000000000000000000000000000000000000000000000000000","0","59269282347383960749999999999999999999999999999999999999998593937237/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-26449716974125268611372382628759005319346272877350627554035819436861/5000000000000000000000000000000000000000000000000000000000000000000000","0","59269282347383960749999999999999999999999999999999999999998593937237/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-568507456528641710555280981247788749037521264465921134605988311092657/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-568507456528641710555280981247788749037521264465921134605988311092657/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","35302328459449763999999999999999999999999999999999999999999508479223/500000000000000000000000000000000000000000000000000000000000000000000","-8513150409581701599999999999999999999999999999999999999999739020787/200000000000000000000000000000000000000000000000000000000000000000000","-45127043193405529999999999999999999999999999999999999999996971941233/5000000000000000000000000000000000000000000000000000000000000000000000","0","1199671984330078799999999999999999999999999999999999999999908706141233/2000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["-1222773006188026874957903042900271605769822124687235948591278824839/312500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2275703292565751249999999999999999999999999999999999999999945579487/1250000000000000000000000000000000000000000000000000000000000000000000","2706160057165323199999999999999999999999999999999999999999928619023/1000000000000000000000000000000000000000000000000000000000000000000000","0","-786141509399167406046364042688790007469873583893082158905154038947583/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","333713381546557060000000000000000000000000000000000000000024973231857/10000000000000000000000000000000000000000000000000000000000000000000000","263536493161586230000000000000000000000000000000000000000021057288669/5000000000000000000000000000000000000000000000000000000000000000000000","0","-317067843741730126354171825832959679924521517109731152163037639539/19531250000000000000000000000000000000000000000000000000000000000000","0","-32268232294341935381239831315810234665782582659189042740422722722147/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-317067843741730126354171825832959679924521517109731152163037639539/19531250000000000000000000000000000000000000000000000000000000000000","0","-32268232294341935381239831315810234665782582659189042740422722722147/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1506886062402995216206836026953645473976807542913032482658408521157227/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1506886062402995216206836026953645473976807542913032482658408521157227/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","14084176609630308303288657348364651936016593934680653171190583279969/10000000000000000000000000000000000000000000000000000000000000000000000","18050817277362211999999999999999999999999999999999999999998788776493/2000000000000000000000000000000000000000000000000000000000000000000000","0","1506089154041799388312769988126398772197063017217240402953271179443/2000000000000000000000000000000000000000000000000000000000000000000000","0","221422631979250292839679114721499076809293306421203181059400796245607/10000000000000000000000000000000000000000000000000000000000000000000000"]
  ]
 }
}
'''


def main():
    data = parse(json.loads(CERTIFICATE))
    result, reason = numeric(data, 256)
    need(result, reason)
    prior = Fraction(988195325247479364697, 5000000000000000000)
    need(data["R_star"] > prior, "the enclosure must improve the published bound")
    print(json.dumps({"interval": ["0", str(1 / data["R_star"])]}))


if __name__ == "__main__":
    main()

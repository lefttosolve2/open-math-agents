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
            'kappa1', 'kappa2', 'Qop', 'tail', 'sos', 'pressure'], ['comment'])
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
    trials = c['pressure']
    need(type(trials) is list and len(trials) == 2, 'need two sets of pressure trials')
    for trial in trials:
        need(type(trial) is list and 1 <= len(trial) <= 16, 'pressure trial degree')
        need(all(type(row) is list and len(row) == 2 for row in trial), 'pressure trial shape')
    d['pressure'] = [[[rat(v) for v in row] for row in trial] for trial in trials]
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
def legendre_poly(n):
    """Return P_n(2y), evaluated algebraically by its rational recurrence."""
    if n == 0:
        return Polynomial(1)
    previous, current = Polynomial(1), Polynomial([0, 2])
    for k in range(1, n):
        next_poly = (current.left_shift(1) * (4 * k + 2) - previous * k) * Fraction(1, k + 1)
        previous, current = current, next_poly
    return current


def g_poly(n):
    """The twice-integrated Legendre polynomial clamped at both walls."""
    p = legendre_poly(n)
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
def pressure_profiles(coefficients, alpha):
    """Build gradient profiles (i*alpha*chi, chi') of rational trial scalars."""
    modes = [
        legendre_poly(n) * ComplexInterval(0, 1)
        if n % 2 else legendre_poly(n) * ComplexInterval(1)
        for n in range(len(coefficients))
    ]
    for n in range(2, len(modes)):
        if n % 4 >= 2:
            modes[n] = -modes[n]
    trial = [
        sum((modes[n] * coefficients[n][j] for n in range(len(modes))), Polynomial())
        for j in range(2)
    ]
    return [(chi * ComplexInterval(0, alpha), chi.derivative()) for chi in trial]


def pressure_correction(L, alpha, velocity, coefficients, weight, mean):
    """Gram correction ||F-P||^2 - ||F||^2 for two arbitrary gradient trials.

    F_j is cos(2*pi*y)*swap(v_j) if mean is true. Otherwise F_j is
    i*alpha*y*v_j. The pressure profiles are orthogonal to the resolved
    velocity modes and to every divergence-free velocity remainder.
    """
    pressure = pressure_profiles(coefficients, alpha)
    moment_count = len(weight)
    plain = [
        Interval(Fraction(1, (k + 1) * 2**k)) if k % 2 == 0 else None
        for k in range(moment_count)
    ]
    def dot(left, right, weights):
        product = sum((cj(a) * b for a, b in zip(left, right)), Polynomial())
        return L * real(integ(product, weights))

    if mean:
        fields = [v[::-1] for v in velocity]
    else:
        ia = ComplexInterval(0, alpha)
        fields = [tuple((ia*p).left_shift(1) for p in v) for v in velocity]
    cross = [[dot(pressure[i], fields[j], weight) for j in range(2)] for i in range(2)]
    return [[dot(pressure[i], pressure[j], plain) - cross[i][j] - cross[j][i]
             for j in range(2)] for i in range(2)]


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

    # Divergence-free profiles are orthogonal to gradients. Using any two
    # pressure trial profiles for each bound gives a valid Gram correction.
    vel = [(-d1[j], ia*ph[j]) for j in rng]
    mean_grad = pressure_correction(L, al, vel, d['pressure'][0], COS2, mean=True)
    transport_grad = pressure_correction(L, al, vel, d['pressure'][1], MU, mean=False)
    mean_scale = 8 * pi**2 / (L * eps['eps3'])
    for i in rng:
        for j in rng:
            C[i][j] += mean_scale * mean_grad[i][j]
            removed = sum(T[i][k] * T[j][k] for k in rng)
            Gam[i][j] += transport_grad[i][j] - removed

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
 "R_star": "2029/10",
 "gamma0": "4922144475788357/100000000000000000",
 "gamma1": "1935364597393996850000000000000000000000001/500000000000000000000000000000000000000000000",
 "gamma2": "3088608098444473/10000000000000000000",
 "r": "1/10000000000",
 "eps": {
  "eps0": "1249324651554829358713306179256611468393571111/125000000000000000000000000000000000000000000",
  "eps1": "68049525408854121280907686610441601609613989/1000000000000000000000000000000000000000000000",
  "eps2": "3115813585188634911533662140864926929731487/1000000000000000000000000000000000000000000000",
  "eps3": "9833541232359063409582247058071315283679249909/500000000000000000000000000000000000000000000",
  "eps4": "22847477430624579018378459438043952576329738793/1000000000000000000000000000000000000000000000",
  "eps5": "2825224923524581185547509685473495152452583919/1000000000000000000000000000000000000000000000",
  "eps6": "12930825068138478780765002833621748466108409/62500000000000000000000000000000000000000000"
 },
 "modes": [
  [
   "-5772924703107993/781250000000000",
   "-18275298073489/1525878906250",
   "-8032539698965561/1562500000000000",
   "-4460132699179907/3125000000000000",
   "-5687913882143233/6250000000000000",
   "-3866074395163277/25000000000000000",
   "128505041986879/2000000000000000",
   "191932197361279/10000000000000000",
   "416454920617287/50000000000000000",
   "223118344112913/50000000000000000",
   "117124483319857/100000000000000000",
   "3478781200621/12500000000000000",
   "7677487670643/100000000000000000",
   "1652895173431/100000000000000000",
   "156682742959/50000000000000000",
   "62693307151/100000000000000000",
   "11238836741/100000000000000000",
   "113087197/6250000000000000",
   "58381051/20000000000000000",
   "8878413/20000000000000000",
   "194797/3125000000000000",
   "99599/12500000000000000",
   "141783/100000000000000000",
   "-587/781250000000000",
   "-891/12500000000000000",
   "-100609/100000000000000000",
   "-10271/100000000000000000",
   "-26843/100000000000000000",
   "81/50000000000000000",
   "30861/100000000000000000",
   "38937/100000000000000000",
   "15577/50000000000000000",
   "1233/5000000000000000",
   "23487/100000000000000000",
   "1643/10000000000000000",
   "71601/100000000000000000",
   "-2073/10000000000000000",
   "961/100000000000000000",
   "8197/25000000000000000"
  ],
  [
   "5298621113396993/781250000000000",
   "-7299529508106239/781250000000000",
   "-6559323829903771/390625000000000",
   "-2862800885058471/195312500000000",
   "-538112638876453/48828125000000",
   "-2355829315742347/390625000000000",
   "-4296506211419427/1562500000000000",
   "-6830312437827471/6250000000000000",
   "-37624318144333/100000000000000",
   "-5795148784064501/50000000000000000",
   "-1613768748080331/50000000000000000",
   "-409237278234803/50000000000000000",
   "-95512864609851/50000000000000000",
   "-41278435733083/100000000000000000",
   "-8306969416319/100000000000000000",
   "-782287130039/50000000000000000",
   "-138481778913/50000000000000000",
   "-46261390581/100000000000000000",
   "-1828462297/25000000000000000",
   "-1097707543/100000000000000000",
   "-156733853/100000000000000000",
   "-21848967/100000000000000000",
   "-64973/2500000000000000",
   "-521927/50000000000000000",
   "-491/25000000000000000",
   "-108061/20000000000000000",
   "24199/50000000000000000",
   "-86309/100000000000000000",
   "7547/6250000000000000",
   "41827/25000000000000000",
   "77911/100000000000000000",
   "15023/20000000000000000",
   "213437/100000000000000000",
   "20739/100000000000000000",
   "130541/100000000000000000",
   "42393/20000000000000000",
   "-507/1250000000000000",
   "-5713/12500000000000000",
   "7297/12500000000000000"
  ]
 ],
 "kappa1": "-856069609733/1000000000000",
 "kappa2": "-6215339843/50000000000",
 "Qop": {
  "bound1": "8688687354249185427198568081242369185039/1000000000000000000000000000000000000000",
  "bound2": "30264083444493214783804206918202584031363/2500000000000000000000000000000000000000"
 },
 "tail": {
  "N1": 60,
  "beta": "1000000",
  "N2": 40,
  "Kmax": 2
 },
 "pressure": [
  [
   [
    "50805285830112/1000000000000000",
    "-18057619319364/1000000000000000"
   ],
   [
    "-57689278283587/1000000000000000",
    "-53351725401810/1000000000000000"
   ],
   [
    "41061035426274/1000000000000000",
    "-85187428532734/1000000000000000"
   ],
   [
    "-1556336819174/1000000000000000",
    "-20712816669703/1000000000000000"
   ],
   [
    "-16217584193624/1000000000000000",
    "-2555832165554/1000000000000000"
   ],
   [
    "-25888210123926/1000000000000000",
    "-29350000791495/1000000000000000"
   ],
   [
    "-26798995658084/1000000000000000",
    "-11098109941181/1000000000000000"
   ],
   [
    "-22617764776461/1000000000000000",
    "-33431084020642/1000000000000000"
   ],
   [
    "-10315028766387/1000000000000000",
    "-26430097506139/1000000000000000"
   ],
   [
    "-5134032592129/1000000000000000",
    "-19706657236137/1000000000000000"
   ],
   [
    "-1950422304050/1000000000000000",
    "-12341086752586/1000000000000000"
   ],
   [
    "-534522477865/1000000000000000",
    "-5202130669499/1000000000000000"
   ],
   [
    "-172978178380/1000000000000000",
    "-2568841606110/1000000000000000"
   ]
  ],
  [
   [
    "95616186649398/1000000000000000",
    "-87760359162532/1000000000000000"
   ],
   [
    "42736392582576/1000000000000000",
    "34250485804809/1000000000000000"
   ],
   [
    "40997692146698/1000000000000000",
    "-16166075102153/1000000000000000"
   ],
   [
    "20557147242703/1000000000000000",
    "20944478940200/1000000000000000"
   ],
   [
    "16475828105777/1000000000000000",
    "1183492365135/1000000000000000"
   ],
   [
    "7024669634516/1000000000000000",
    "10049840171244/1000000000000000"
   ],
   [
    "2308429244383/1000000000000000",
    "4831876204095/1000000000000000"
   ],
   [
    "914249963617/1000000000000000",
    "2818197897798/1000000000000000"
   ],
   [
    "196447737603/1000000000000000",
    "1388146730134/1000000000000000"
   ],
   [
    "19463014618/1000000000000000",
    "509362304620/1000000000000000"
   ],
   [
    "5976556143/1000000000000000",
    "180783120912/1000000000000000"
   ],
   [
    "580563538/1000000000000000",
    "51992214995/1000000000000000"
   ],
   [
    "-411887479/1000000000000000",
    "14469415325/1000000000000000"
   ]
  ]
 ],
 "sos": {
  "basis": [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 2]],
  "mu": "1/10000000",
  "gram": [
   ["3765654597960044543933846258849990028035890414768976648655438773183/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","143655846567881051425784399133995443517413501655229772400248887968369/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1625637382914218999999999999999999999999999999999999999999892874069/625000000000000000000000000000000000000000000000000000000000000000000","15422194917199925463833641986326452474914095837409854167507661585143/10000000000000000000000000000000000000000000000000000000000000000000000","963472882894710199999999999999999999999999999999999999999949028827/2500000000000000000000000000000000000000000000000000000000000000000000","1246895437210228873476612254331406416499546084614599013963918083873/400000000000000000000000000000000000000000000000000000000000000000000","0","4015223935740989366206911748349661888209480019069701672344907902483/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1246895437210228873476612254331406416499546084614599013963918083873/400000000000000000000000000000000000000000000000000000000000000000000","0","4015223935740989366206911748349661888209480019069701672344907902483/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","149391242300511733692444237326370306565629920912117925195162641182259/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","149391242300511733692444237326370306565629920912117925195162641182259/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","61403493799771481425784399133995443517413501655229772400236742483749/10000000000000000000000000000000000000000000000000000000000000000000000","-571414285582161999999999999999999999999999999999999999997861293313/2500000000000000000000000000000000000000000000000000000000000000000000","-4255101995839024999999999999999999999999999999999999999997697980643/5000000000000000000000000000000000000000000000000000000000000000000000","196749053216581621219791091467624214178657014201450433666450085424149/10000000000000000000000000000000000000000000000000000000000000000000000","30986300098950769999999999999999999999999999999999999999999009947919/5000000000000000000000000000000000000000000000000000000000000000000000","-25594696786624935992378596577336370988390998896513485066516530216289/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","387583301180486375041116432553670796111514404684986477023281065401/10000000000000000000000000000000000000000000000000000000000000000000000","0","-258559310602571934789539521013001119440079831884010719410770622169/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","12495098784363978000000000000000000000000000000000000000000492301659/5000000000000000000000000000000000000000000000000000000000000000000000","0","481329345835655120000000000000000000000000000000000000000016684901/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-21586441427787528000000000000000000000000000000000000000002373338233/10000000000000000000000000000000000000000000000000000000000000000000000","-6906360011641285999999999999999999999999999999999999999999238037921/10000000000000000000000000000000000000000000000000000000000000000000000","3553630549992402800000000000000000000000000000000000000000017687733/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","6095223486545385999999999999999999999999999999999999999999253775467/10000000000000000000000000000000000000000000000000000000000000000000000","-1636646109441222400000000000000000000000000000000000000000013188909/10000000000000000000000000000000000000000000000000000000000000000000000","3876200202573438399999999999999999999999999999999999999999619740731/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","387583301180486375041116432553670796111514404684986477023281065401/10000000000000000000000000000000000000000000000000000000000000000000000","0","-258559310602571934789539521013001119440079831884010719410770622169/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","12495098784363978000000000000000000000000000000000000000000492301659/5000000000000000000000000000000000000000000000000000000000000000000000","0","481329345835655120000000000000000000000000000000000000000016684901/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-21586441427787528000000000000000000000000000000000000000002373338233/10000000000000000000000000000000000000000000000000000000000000000000000","-6906360011641285999999999999999999999999999999999999999999238037921/10000000000000000000000000000000000000000000000000000000000000000000000","3553630549992402800000000000000000000000000000000000000000017687733/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","6095223486545385999999999999999999999999999999999999999999253775467/10000000000000000000000000000000000000000000000000000000000000000000000","-1636646109441222400000000000000000000000000000000000000000013188909/10000000000000000000000000000000000000000000000000000000000000000000000","3876200202573438399999999999999999999999999999999999999999619740731/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","-258559310602571934789539521013001119440079831884010719410770622169/10000000000000000000000000000000000000000000000000000000000000000000000","0","34970070591334815882215626953908826521803760054576306570177871248411/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-57367375377141660000000000000000000000000000000000000000000345782051/10000000000000000000000000000000000000000000000000000000000000000000000","0","57006256526139568000000000000000000000000000000000000000001626940623/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","11404513102259054000000000000000000000000000000000000000001444781411/10000000000000000000000000000000000000000000000000000000000000000000000","47902572459514759999999999999999999999999999999999999999993871958947/10000000000000000000000000000000000000000000000000000000000000000000000","-12458368172723550000000000000000000000000000000000000000000099230841/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-283486939701448800000000000000000000000000000000000000000008886653247/5000000000000000000000000000000000000000000000000000000000000000000000","-5511177793227396499999999999999999999999999999999999999999577628697/1250000000000000000000000000000000000000000000000000000000000000000000","-233091856088948269999999999999999999999999999999999999999987411050239/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","-258559310602571934789539521013001119440079831884010719410770622169/10000000000000000000000000000000000000000000000000000000000000000000000","0","34970070591334815882215626953908826521803760054576306570177871248411/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-57367375377141660000000000000000000000000000000000000000000345782051/10000000000000000000000000000000000000000000000000000000000000000000000","0","57006256526139568000000000000000000000000000000000000000001626940623/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","11404513102259054000000000000000000000000000000000000000001444781411/10000000000000000000000000000000000000000000000000000000000000000000000","47902572459514759999999999999999999999999999999999999999993871958947/10000000000000000000000000000000000000000000000000000000000000000000000","-12458368172723550000000000000000000000000000000000000000000099230841/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-283486939701448800000000000000000000000000000000000000000008886653247/5000000000000000000000000000000000000000000000000000000000000000000000","-5511177793227396499999999999999999999999999999999999999999577628697/1250000000000000000000000000000000000000000000000000000000000000000000","-233091856088948269999999999999999999999999999999999999999987411050239/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","0","0","0","3765654597960044543933846258849990028035890414768976648655438773183/10000000000000000000000000000000000000000000000000000000000000000000000","-232280816398324964736103702357514474235324115299537151475124179773/1250000000000000000000000000000000000000000000000000000000000000000000","0","-5202039625325500799999999999999999999999999999999999999999657197021/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","82252352768109570000000000000000000000000000000000000000012145484573/10000000000000000000000000000000000000000000000000000000000000000000000","-15480635633640961500000000000000000000000000000000000000001187868177/2500000000000000000000000000000000000000000000000000000000000000000000","-19170409065002580000000000000000000000000000000000000000001549479223/10000000000000000000000000000000000000000000000000000000000000000000000","-14538160496365441759413168802621862718412639493187156880502260139201/10000000000000000000000000000000000000000000000000000000000000000000000","0","-218746707360055500000000000000000000000000000000000000000008731961/125000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-14538160496365441759413168802621862718412639493187156880502260139201/10000000000000000000000000000000000000000000000000000000000000000000000","0","-218746707360055500000000000000000000000000000000000000000008731961/125000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-71746906100571641270569341200408156376306158992731756863749631725441/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-71746906100571641270569341200408156376306158992731756863749631725441/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2861188511757468999999999999999999999999999999999999999999956102941/2500000000000000000000000000000000000000000000000000000000000000000000","1258325260532872200000000000000000000000000000000000000000084462591/2000000000000000000000000000000000000000000000000000000000000000000000","4063095481032541200000000000000000000000000000000000000000321906067/2000000000000000000000000000000000000000000000000000000000000000000000","11515269702248468799999999999999999999999999999999999999999235136569/2000000000000000000000000000000000000000000000000000000000000000000000","16930045913114759999999999999999999999999999999999999999999218278601/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","-232280816398324964736103702357514474235324115299537151475124179773/1250000000000000000000000000000000000000000000000000000000000000000000","7080575743944587971877763769299600588724329449408955536777130662649/2000000000000000000000000000000000000000000000000000000000000000000000","-656989361659211963485597516213967035685809937877505551968577532637/5000000000000000000000000000000000000000000000000000000000000000000000","-63051836910683080000000000000000000000000000000000000000004978175421/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","64208199676892493999999999999999999999999999999999999999996196645959/10000000000000000000000000000000000000000000000000000000000000000000000","37088058554812356000000000000000000000000000000000000000000917408559/500000000000000000000000000000000000000000000000000000000000000000000","-5879388222916947000000000000000000000000000000000000000000282265553/2500000000000000000000000000000000000000000000000000000000000000000000","1274231369895480742739582541650371759794678307244297545760684981437/10000000000000000000000000000000000000000000000000000000000000000000000","0","-1156648158751838439999999999999999999999999999999999999999846469251/250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1274231369895480742739582541650371759794678307244297545760684981437/10000000000000000000000000000000000000000000000000000000000000000000000","0","-1156648158751838439999999999999999999999999999999999999999846469251/250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-4598426813564714621957142243360692069288587764467116403530773331547/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-4598426813564714621957142243360692069288587764467116403530773331547/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-2288950809405975199999999999999999999999999999999999999999964882353/2000000000000000000000000000000000000000000000000000000000000000000000","-634858668911334562500000000000000000000000000000000000000050297823/312500000000000000000000000000000000000000000000000000000000000000000","-8450092430486499999999999999999999999999999999999999999999239036899/5000000000000000000000000000000000000000000000000000000000000000000000","0","-12181629802107995000000000000000000000000000000000000000001311658873/5000000000000000000000000000000000000000000000000000000000000000000000","6242341615890811999999999999999999999999999999999999999999528467967/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","-656989361659211963485597516213967035685809937877505551968577532637/5000000000000000000000000000000000000000000000000000000000000000000000","1748800376923700554678701393786032964314191305190463048031138434607/2500000000000000000000000000000000000000000000000000000000000000000000","-3853891531578840799999999999999999999999999999999999999999796115309/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","27680613056680629999999999999999999999999999999999999999996945440507/10000000000000000000000000000000000000000000000000000000000000000000000","-9613761826558437999999999999999999999999999999999999999999222708407/2500000000000000000000000000000000000000000000000000000000000000000000","243736463858691200000000000000000000000000000000000000000001341452197/10000000000000000000000000000000000000000000000000000000000000000000000","-28796097255508602802611343935514259069774985980627276960102650902853/10000000000000000000000000000000000000000000000000000000000000000000000","0","2145541992537527900000000000000000000000000000000000000000119872527/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-28796097255508602802611343935514259069774985980627276960102650902853/10000000000000000000000000000000000000000000000000000000000000000000000","0","2145541992537527900000000000000000000000000000000000000000119872527/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-11774526076108835682261639772181047196172310087160598668375329215289/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-11774526076108835682261639772181047196172310087160598668375329215289/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1572906575666090250000000000000000000000000000000000000000105578239/2500000000000000000000000000000000000000000000000000000000000000000000","-5084520456283667999999999999999999999999999999999999999999712201131/1250000000000000000000000000000000000000000000000000000000000000000000","-8465022956557379999999999999999999999999999999999999999999609139301/5000000000000000000000000000000000000000000000000000000000000000000000","4872651920843198000000000000000000000000000000000000000000524663549/2000000000000000000000000000000000000000000000000000000000000000000000","-2496936646356324799999999999999999999999999999999999999999811387187/2000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["143655846567881051425784399133995443517413501655229772400248887968369/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-5202039625325500799999999999999999999999999999999999999999657197021/2000000000000000000000000000000000000000000000000000000000000000000000","-63051836910683080000000000000000000000000000000000000000004978175421/10000000000000000000000000000000000000000000000000000000000000000000000","-3853891531578840799999999999999999999999999999999999999999796115309/10000000000000000000000000000000000000000000000000000000000000000000000","1556566489868306928549550083765583224889297097248424347191569304468367/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","375836587644097058750600980373553329894994433005049114054788342794003/5000000000000000000000000000000000000000000000000000000000000000000000","0","290170861003871937173625066397817608410171714517648620243297765031557/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","375836587644097058750600980373553329894994433005049114054788342794003/5000000000000000000000000000000000000000000000000000000000000000000000","0","290170861003871937173625066397817608410171714517648620243297765031557/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","3515914344741945196839162962573451777885940690215999484774394792272917/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","3515914344741945196839162962573451777885940690215999484774394792272917/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","870565295034762551717344011767447577779053428901326084974135573282903/10000000000000000000000000000000000000000000000000000000000000000000000","-86598866372357924999999999999999999999999999999999999999992177235863/1250000000000000000000000000000000000000000000000000000000000000000000","-16652928776359562500000000000000000000000000000000000000000660590721/625000000000000000000000000000000000000000000000000000000000000000000","3591824963981744535772674925935786645722144838937189873706183648931/80000000000000000000000000000000000000000000000000000000000000000000","406481850153387750000000000000000000000000000000000000000015429500527/5000000000000000000000000000000000000000000000000000000000000000000000","-726246646032108418595936573477690477451428599444640911452993082787009/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","12495098784363978000000000000000000000000000000000000000000492301659/5000000000000000000000000000000000000000000000000000000000000000000000","0","-57367375377141660000000000000000000000000000000000000000000345782051/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","3268483608859430499999999999999999999999999999999999999999954115415743/5000000000000000000000000000000000000000000000000000000000000000000000","0","-200372402770998099999999999999999999999999999999999999999992413063983/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","292508939346314980000000000000000000000000000000000000000002947156807/10000000000000000000000000000000000000000000000000000000000000000000000","-44595056803869800000000000000000000000000000000000000000000896392863/2000000000000000000000000000000000000000000000000000000000000000000000","954288494142074400000000000000000000000000000000000000000078309448807/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","1110199169581913999999999999999999999999999999999999999999911876056071/10000000000000000000000000000000000000000000000000000000000000000000000","454251181771413719999999999999999999999999999999999999999956667903603/10000000000000000000000000000000000000000000000000000000000000000000000","259372151545899720000000000000000000000000000000000000000015572480399/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","12495098784363978000000000000000000000000000000000000000000492301659/5000000000000000000000000000000000000000000000000000000000000000000000","0","-57367375377141660000000000000000000000000000000000000000000345782051/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","3268483608859430499999999999999999999999999999999999999999954115415743/5000000000000000000000000000000000000000000000000000000000000000000000","0","-200372402770998099999999999999999999999999999999999999999992413063983/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","292508939346314980000000000000000000000000000000000000000002947156807/10000000000000000000000000000000000000000000000000000000000000000000000","-44595056803869800000000000000000000000000000000000000000000896392863/2000000000000000000000000000000000000000000000000000000000000000000000","954288494142074400000000000000000000000000000000000000000078309448807/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","1110199169581913999999999999999999999999999999999999999999911876056071/10000000000000000000000000000000000000000000000000000000000000000000000","454251181771413719999999999999999999999999999999999999999956667903603/10000000000000000000000000000000000000000000000000000000000000000000000","259372151545899720000000000000000000000000000000000000000015572480399/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","481329345835655120000000000000000000000000000000000000000016684901/2000000000000000000000000000000000000000000000000000000000000000000000","0","57006256526139568000000000000000000000000000000000000000001626940623/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-200372402770998099999999999999999999999999999999999999999992413063983/10000000000000000000000000000000000000000000000000000000000000000000000","0","81620005129050712500000000000000000000000000000000000000006863200247/62500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-106923074337608220000000000000000000000000000000000000000000874890809/5000000000000000000000000000000000000000000000000000000000000000000000","316219272742108399999999999999999999999999999999999999999965550722109/10000000000000000000000000000000000000000000000000000000000000000000000","-8526534245065567499999999999999999999999999999999999999999887594391/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-601581722428639959999999999999999999999999999999999999999999544063729/10000000000000000000000000000000000000000000000000000000000000000000000","-1299671596278696800000000000000000000000000000000000000000106572137673/10000000000000000000000000000000000000000000000000000000000000000000000","444081305966581860000000000000000000000000000000000000000009050058957/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","0","481329345835655120000000000000000000000000000000000000000016684901/2000000000000000000000000000000000000000000000000000000000000000000000","0","57006256526139568000000000000000000000000000000000000000001626940623/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-200372402770998099999999999999999999999999999999999999999992413063983/10000000000000000000000000000000000000000000000000000000000000000000000","0","81620005129050712500000000000000000000000000000000000000006863200247/62500000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-106923074337608220000000000000000000000000000000000000000000874890809/5000000000000000000000000000000000000000000000000000000000000000000000","316219272742108399999999999999999999999999999999999999999965550722109/10000000000000000000000000000000000000000000000000000000000000000000000","-8526534245065567499999999999999999999999999999999999999999887594391/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-601581722428639959999999999999999999999999999999999999999999544063729/10000000000000000000000000000000000000000000000000000000000000000000000","-1299671596278696800000000000000000000000000000000000000000106572137673/10000000000000000000000000000000000000000000000000000000000000000000000","444081305966581860000000000000000000000000000000000000000009050058957/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["1625637382914218999999999999999999999999999999999999999999892874069/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","82252352768109570000000000000000000000000000000000000000012145484573/10000000000000000000000000000000000000000000000000000000000000000000000","64208199676892493999999999999999999999999999999999999999996196645959/10000000000000000000000000000000000000000000000000000000000000000000000","27680613056680629999999999999999999999999999999999999999996945440507/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","3993704985428696600000000000000000000000000000000000000000315049136081/5000000000000000000000000000000000000000000000000000000000000000000000","692790930978863399999999999999999999999999999999999999999937417886903/10000000000000000000000000000000000000000000000000000000000000000000000","53289372084350600000000000000000000000000000000000000000002113890307/2000000000000000000000000000000000000000000000000000000000000000000000","-36563617418289372500000000000000000000000000000000000000000368394601/1250000000000000000000000000000000000000000000000000000000000000000000","0","-448176510453348779999999999999999999999999999999999999999955063137227/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-36563617418289372500000000000000000000000000000000000000000368394601/1250000000000000000000000000000000000000000000000000000000000000000000","0","-448176510453348779999999999999999999999999999999999999999955063137227/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","37598857651789997499999999999999999999999999999999999999999971503983/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","37598857651789997499999999999999999999999999999999999999999971503983/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","233208240066694399999999999999999999999999999999999999999980792655277/5000000000000000000000000000000000000000000000000000000000000000000000","243444690880810420000000000000000000000000000000000000000022600169243/10000000000000000000000000000000000000000000000000000000000000000000000","707069806254677600000000000000000000000000000000000000000005924033741/10000000000000000000000000000000000000000000000000000000000000000000000","1095590397950967440000000000000000000000000000000000000000106684185771/5000000000000000000000000000000000000000000000000000000000000000000000","44401349782417539999999999999999999999999999999999999999997522939751/2500000000000000000000000000000000000000000000000000000000000000000000"],
   ["15422194917199925463833641986326452474914095837409854167507661585143/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-15480635633640961500000000000000000000000000000000000000001187868177/2500000000000000000000000000000000000000000000000000000000000000000000","37088058554812356000000000000000000000000000000000000000000917408559/500000000000000000000000000000000000000000000000000000000000000000000","-9613761826558437999999999999999999999999999999999999999999222708407/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","692790930978863399999999999999999999999999999999999999999937417886903/10000000000000000000000000000000000000000000000000000000000000000000000","2120575956554206250000000000000000000000000000000000000000011891500963/1250000000000000000000000000000000000000000000000000000000000000000000","-162592740061355100000000000000000000000000000000000000000006171800211/2000000000000000000000000000000000000000000000000000000000000000000000","111487642009674500000000000000000000000000000000000000000002240982157/5000000000000000000000000000000000000000000000000000000000000000000000","0","-770470454513522119999999999999999999999999999999999999999922218625713/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","111487642009674500000000000000000000000000000000000000000002240982157/5000000000000000000000000000000000000000000000000000000000000000000000","0","-770470454513522119999999999999999999999999999999999999999922218625713/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","162458949534837100000000000000000000000000000000000000000013321517209/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","162458949534837100000000000000000000000000000000000000000013321517209/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-93283296026677759999999999999999999999999999999999999999992317062111/2000000000000000000000000000000000000000000000000000000000000000000000","-353534903127338800000000000000000000000000000000000000000002962016871/5000000000000000000000000000000000000000000000000000000000000000000000","-168040074784069520000000000000000000000000000000000000000005975354197/2500000000000000000000000000000000000000000000000000000000000000000000","0","-836697720867592000000000000000000000000000000000000000000026377104357/10000000000000000000000000000000000000000000000000000000000000000000000","48777994035781709999999999999999999999999999999999999999999251406997/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["963472882894710199999999999999999999999999999999999999999949028827/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-19170409065002580000000000000000000000000000000000000000001549479223/10000000000000000000000000000000000000000000000000000000000000000000000","-5879388222916947000000000000000000000000000000000000000000282265553/2500000000000000000000000000000000000000000000000000000000000000000000","243736463858691200000000000000000000000000000000000000000001341452197/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","53289372084350600000000000000000000000000000000000000000002113890307/2000000000000000000000000000000000000000000000000000000000000000000000","-162592740061355100000000000000000000000000000000000000000006171800211/2000000000000000000000000000000000000000000000000000000000000000000000","4702694469259274000000000000000000000000000000000000000000143942780839/5000000000000000000000000000000000000000000000000000000000000000000000","-119286061767759300000000000000000000000000000000000000000009788681101/1250000000000000000000000000000000000000000000000000000000000000000000","0","-96927633222307434000000000000000000000000000000000000000006318916647/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-119286061767759300000000000000000000000000000000000000000009788681101/1250000000000000000000000000000000000000000000000000000000000000000000","0","-96927633222307434000000000000000000000000000000000000000006318916647/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-222040652983290930000000000000000000000000000000000000000004525029479/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-222040652983290930000000000000000000000000000000000000000004525029479/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-60861172720202605000000000000000000000000000000000000000005650042311/2500000000000000000000000000000000000000000000000000000000000000000000","-303804099353131360000000000000000000000000000000000000000037893390951/2000000000000000000000000000000000000000000000000000000000000000000000","-35521079825934031999999999999999999999999999999999999999998018351801/2000000000000000000000000000000000000000000000000000000000000000000000","209174430216898000000000000000000000000000000000000000000006594276089/2500000000000000000000000000000000000000000000000000000000000000000000","-19511197614312683999999999999999999999999999999999999999999700562799/2000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["1246895437210228873476612254331406416499546084614599013963918083873/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-14538160496365441759413168802621862718412639493187156880502260139201/10000000000000000000000000000000000000000000000000000000000000000000000","1274231369895480742739582541650371759794678307244297545760684981437/10000000000000000000000000000000000000000000000000000000000000000000000","-28796097255508602802611343935514259069774985980627276960102650902853/10000000000000000000000000000000000000000000000000000000000000000000000","375836587644097058750600980373553329894994433005049114054788342794003/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-36563617418289372500000000000000000000000000000000000000000368394601/1250000000000000000000000000000000000000000000000000000000000000000000","111487642009674500000000000000000000000000000000000000000002240982157/5000000000000000000000000000000000000000000000000000000000000000000000","-119286061767759300000000000000000000000000000000000000000009788681101/1250000000000000000000000000000000000000000000000000000000000000000000","2011571241825895251989480489580446836980408170141208752031408286977/78125000000000000000000000000000000000000000000000000000000000000000","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","64357886290321261164663375666574298783373061444518680065005064516967/2500000000000000000000000000000000000000000000000000000000000000000000","0","89796073375887377248425066397817608410171714517648620243305351695883/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","1601159482099984508622617467066094091115384760199975461700740182178921/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","320231856705642228554355493413218818223076952039995092340148036433531/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","3045944323769245058831822147465524524902272346772103084988053075919/400000000000000000000000000000000000000000000000000000000000000000000","96420301311644716798826101148695337006264540632690395306220450216961/10000000000000000000000000000000000000000000000000000000000000000000000","-872277011298327374999999999999999999999999999999999999999992875773/125000000000000000000000000000000000000000000000000000000000000000000","250286870813738041725035907661163866058771484635125226362882836968097/10000000000000000000000000000000000000000000000000000000000000000000000","-550792506560466524217656476256100958950296074282414366095522438543/156250000000000000000000000000000000000000000000000000000000000000000","-66685013544974015696207523019445201740372084215369469365761259723293/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","12393448107386899000000000000000000000000000000000000000000666297/1250000000000000000000000000000000000000000000000000000000000000000000","0","2384856986459925200000000000000000000000000000000000000000271691/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2384856986459925200000000000000000000000000000000000000000271691/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","99285886682925420000000000000000000000000000000000000000005633/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["4015223935740989366206911748349661888209480019069701672344907902483/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-218746707360055500000000000000000000000000000000000000000008731961/125000000000000000000000000000000000000000000000000000000000000000000","-1156648158751838439999999999999999999999999999999999999999846469251/250000000000000000000000000000000000000000000000000000000000000000000","2145541992537527900000000000000000000000000000000000000000119872527/2500000000000000000000000000000000000000000000000000000000000000000000","290170861003871937173625066397817608410171714517648620243297765031557/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-448176510453348779999999999999999999999999999999999999999955063137227/5000000000000000000000000000000000000000000000000000000000000000000000","-770470454513522119999999999999999999999999999999999999999922218625713/10000000000000000000000000000000000000000000000000000000000000000000000","-96927633222307434000000000000000000000000000000000000000006318916647/2000000000000000000000000000000000000000000000000000000000000000000000","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","8197593952514052859809159999999999999999999999999999999999494165258647/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","89796073375887377248425066397817608410171714517648620243305351695883/10000000000000000000000000000000000000000000000000000000000000000000000","0","1024677216974573301061144999999999999999999999999999999999936771148997/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","89773234348604678301625066397817608410171714517648620243305351412683/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","40070726139719884646703133299727201051271464314706077530412380476939/1250000000000000000000000000000000000000000000000000000000000000000000","-1030304782318365000000000000000000000000000000000000000004975334947/1250000000000000000000000000000000000000000000000000000000000000000000","186730477499863639999999999999999999999999999999999999999992174398967/10000000000000000000000000000000000000000000000000000000000000000000000","-14110760703911401413187466801091195794914142741175689878348844427859/5000000000000000000000000000000000000000000000000000000000000000000000","11271049978964814125000000000000000000000000000000000000000586645133/125000000000000000000000000000000000000000000000000000000000000000000","-116144309840353402826374933602182391589828285482351379756679360280451/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","2384856986459925200000000000000000000000000000000000000000271691/10000000000000000000000000000000000000000000000000000000000000000000000","0","16395188302171652451319999999999999999999999999999999999998988330539827/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-3278967173747343909735999999999999999999999999999999999999797667681297/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","25223884269158872000000000000000000000000000000000000000000554891/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["0","-21586441427787528000000000000000000000000000000000000000002373338233/10000000000000000000000000000000000000000000000000000000000000000000000","0","11404513102259054000000000000000000000000000000000000000001444781411/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","292508939346314980000000000000000000000000000000000000000002947156807/10000000000000000000000000000000000000000000000000000000000000000000000","0","-106923074337608220000000000000000000000000000000000000000000874890809/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","2050892014350636000000000000000000000000000000000000000000178805767297/10000000000000000000000000000000000000000000000000000000000000000000000","-121234369561346815000000000000000000000000000000000000000000744214759/2500000000000000000000000000000000000000000000000000000000000000000000","69782160903866189999999999999999999999999999999999999999999430061839/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-115383675442442619999999999999999999999999999999999999999996845923969/5000000000000000000000000000000000000000000000000000000000000000000000","287336379378078160000000000000000000000000000000000000000018352674313/10000000000000000000000000000000000000000000000000000000000000000000000","-5334001130452685312500000000000000000000000000000000000000035716171/156250000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","-6906360011641285999999999999999999999999999999999999999999238037921/10000000000000000000000000000000000000000000000000000000000000000000000","0","47902572459514759999999999999999999999999999999999999999993871958947/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-44595056803869800000000000000000000000000000000000000000000896392863/2000000000000000000000000000000000000000000000000000000000000000000000","0","316219272742108399999999999999999999999999999999999999999965550722109/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-121234369561346815000000000000000000000000000000000000000000744214759/2500000000000000000000000000000000000000000000000000000000000000000000","4918319410706894999999999999999999999999999999999999999999889154520199/5000000000000000000000000000000000000000000000000000000000000000000000","-239472409997433200000000000000000000000000000000000000000005031689629/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-139546970559765619999999999999999999999999999999999999999989274997369/5000000000000000000000000000000000000000000000000000000000000000000000","118019979640696640000000000000000000000000000000000000000003040823663/10000000000000000000000000000000000000000000000000000000000000000000000","-37984412144122259200000000000000000000000000000000000000001949259893/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","3553630549992402800000000000000000000000000000000000000000017687733/10000000000000000000000000000000000000000000000000000000000000000000000","0","-12458368172723550000000000000000000000000000000000000000000099230841/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","954288494142074400000000000000000000000000000000000000000078309448807/10000000000000000000000000000000000000000000000000000000000000000000000","0","-8526534245065567499999999999999999999999999999999999999999887594391/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","69782160903866189999999999999999999999999999999999999999999430061839/10000000000000000000000000000000000000000000000000000000000000000000000","-239472409997433200000000000000000000000000000000000000000005031689629/10000000000000000000000000000000000000000000000000000000000000000000000","144838109411801059999999999999999999999999999999999999999995491876291/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","6185823793964328800000000000000000000000000000000000000000404457439/400000000000000000000000000000000000000000000000000000000000000000000","11981576321467837500000000000000000000000000000000000000000449971671/2500000000000000000000000000000000000000000000000000000000000000000000","51485692018306809999999999999999999999999999999999999999996178062099/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["1246895437210228873476612254331406416499546084614599013963918083873/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-14538160496365441759413168802621862718412639493187156880502260139201/10000000000000000000000000000000000000000000000000000000000000000000000","1274231369895480742739582541650371759794678307244297545760684981437/10000000000000000000000000000000000000000000000000000000000000000000000","-28796097255508602802611343935514259069774985980627276960102650902853/10000000000000000000000000000000000000000000000000000000000000000000000","375836587644097058750600980373553329894994433005049114054788342794003/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-36563617418289372500000000000000000000000000000000000000000368394601/1250000000000000000000000000000000000000000000000000000000000000000000","111487642009674500000000000000000000000000000000000000000002240982157/5000000000000000000000000000000000000000000000000000000000000000000000","-119286061767759300000000000000000000000000000000000000000009788681101/1250000000000000000000000000000000000000000000000000000000000000000000","64357886290321261164663375666574298783373061444518680065005064516967/2500000000000000000000000000000000000000000000000000000000000000000000","0","89796073375887377248425066397817608410171714517648620243305351695883/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2011571241825895251989480489580446836980408170141208752031408286977/78125000000000000000000000000000000000000000000000000000000000000000","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","320231856705642228554355493413218818223076952039995092340148036433531/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1601159482099984508622617467066094091115384760199975461700740182178921/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","3045944323769245058831822147465524524902272346772103084988053075919/400000000000000000000000000000000000000000000000000000000000000000000","96420301311644716798826101148695337006264540632690395306220450216961/10000000000000000000000000000000000000000000000000000000000000000000000","-872277011298327374999999999999999999999999999999999999999992875773/125000000000000000000000000000000000000000000000000000000000000000000","250286870813738041725035907661163866058771484635125226362882836968097/10000000000000000000000000000000000000000000000000000000000000000000000","-550792506560466524217656476256100958950296074282414366095522438543/156250000000000000000000000000000000000000000000000000000000000000000","-66685013544974015696207523019445201740372084215369469365761259723293/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","2384856986459925200000000000000000000000000000000000000000271691/10000000000000000000000000000000000000000000000000000000000000000000000","0","-3278967173747343909735999999999999999999999999999999999999797667681297/2000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","16395188302171652451319999999999999999999999999999999999998988330539827/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","25223884269158872000000000000000000000000000000000000000000554891/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["4015223935740989366206911748349661888209480019069701672344907902483/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-218746707360055500000000000000000000000000000000000000000008731961/125000000000000000000000000000000000000000000000000000000000000000000","-1156648158751838439999999999999999999999999999999999999999846469251/250000000000000000000000000000000000000000000000000000000000000000000","2145541992537527900000000000000000000000000000000000000000119872527/2500000000000000000000000000000000000000000000000000000000000000000000","290170861003871937173625066397817608410171714517648620243297765031557/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-448176510453348779999999999999999999999999999999999999999955063137227/5000000000000000000000000000000000000000000000000000000000000000000000","-770470454513522119999999999999999999999999999999999999999922218625713/10000000000000000000000000000000000000000000000000000000000000000000000","-96927633222307434000000000000000000000000000000000000000006318916647/2000000000000000000000000000000000000000000000000000000000000000000000","89796073375887377248425066397817608410171714517648620243305351695883/10000000000000000000000000000000000000000000000000000000000000000000000","0","1024677216974573301061144999999999999999999999999999999999936771148997/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","8197593952514052859809159999999999999999999999999999999999494165258647/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","89773234348604678301625066397817608410171714517648620243305351412683/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","40070726139719884646703133299727201051271464314706077530412380476939/1250000000000000000000000000000000000000000000000000000000000000000000","-1030304782318365000000000000000000000000000000000000000004975334947/1250000000000000000000000000000000000000000000000000000000000000000000","186730477499863639999999999999999999999999999999999999999992174398967/10000000000000000000000000000000000000000000000000000000000000000000000","-14110760703911401413187466801091195794914142741175689878348844427859/5000000000000000000000000000000000000000000000000000000000000000000000","11271049978964814125000000000000000000000000000000000000000586645133/125000000000000000000000000000000000000000000000000000000000000000000","-116144309840353402826374933602182391589828285482351379756679360280451/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","-21586441427787528000000000000000000000000000000000000000002373338233/10000000000000000000000000000000000000000000000000000000000000000000000","0","11404513102259054000000000000000000000000000000000000000001444781411/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","292508939346314980000000000000000000000000000000000000000002947156807/10000000000000000000000000000000000000000000000000000000000000000000000","0","-106923074337608220000000000000000000000000000000000000000000874890809/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","2050892014350636000000000000000000000000000000000000000000178805767297/10000000000000000000000000000000000000000000000000000000000000000000000","-121234369561346815000000000000000000000000000000000000000000744214759/2500000000000000000000000000000000000000000000000000000000000000000000","69782160903866189999999999999999999999999999999999999999999430061839/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-115383675442442619999999999999999999999999999999999999999996845923969/5000000000000000000000000000000000000000000000000000000000000000000000","287336379378078160000000000000000000000000000000000000000018352674313/10000000000000000000000000000000000000000000000000000000000000000000000","-5334001130452685312500000000000000000000000000000000000000035716171/156250000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","-6906360011641285999999999999999999999999999999999999999999238037921/10000000000000000000000000000000000000000000000000000000000000000000000","0","47902572459514759999999999999999999999999999999999999999993871958947/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-44595056803869800000000000000000000000000000000000000000000896392863/2000000000000000000000000000000000000000000000000000000000000000000000","0","316219272742108399999999999999999999999999999999999999999965550722109/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-121234369561346815000000000000000000000000000000000000000000744214759/2500000000000000000000000000000000000000000000000000000000000000000000","4918319410706894999999999999999999999999999999999999999999889154520199/5000000000000000000000000000000000000000000000000000000000000000000000","-239472409997433200000000000000000000000000000000000000000005031689629/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-139546970559765619999999999999999999999999999999999999999989274997369/5000000000000000000000000000000000000000000000000000000000000000000000","118019979640696640000000000000000000000000000000000000000003040823663/10000000000000000000000000000000000000000000000000000000000000000000000","-37984412144122259200000000000000000000000000000000000000001949259893/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","3553630549992402800000000000000000000000000000000000000000017687733/10000000000000000000000000000000000000000000000000000000000000000000000","0","-12458368172723550000000000000000000000000000000000000000000099230841/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","954288494142074400000000000000000000000000000000000000000078309448807/10000000000000000000000000000000000000000000000000000000000000000000000","0","-8526534245065567499999999999999999999999999999999999999999887594391/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","69782160903866189999999999999999999999999999999999999999999430061839/10000000000000000000000000000000000000000000000000000000000000000000000","-239472409997433200000000000000000000000000000000000000000005031689629/10000000000000000000000000000000000000000000000000000000000000000000000","144838109411801059999999999999999999999999999999999999999995491876291/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","6185823793964328800000000000000000000000000000000000000000404457439/400000000000000000000000000000000000000000000000000000000000000000000","11981576321467837500000000000000000000000000000000000000000449971671/2500000000000000000000000000000000000000000000000000000000000000000000","51485692018306809999999999999999999999999999999999999999996178062099/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["149391242300511733692444237326370306565629920912117925195162641182259/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-71746906100571641270569341200408156376306158992731756863749631725441/5000000000000000000000000000000000000000000000000000000000000000000000","-4598426813564714621957142243360692069288587764467116403530773331547/2500000000000000000000000000000000000000000000000000000000000000000000","-11774526076108835682261639772181047196172310087160598668375329215289/5000000000000000000000000000000000000000000000000000000000000000000000","3515914344741945196839162962573451777885940690215999484774394792272917/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","37598857651789997499999999999999999999999999999999999999999971503983/625000000000000000000000000000000000000000000000000000000000000000000","162458949534837100000000000000000000000000000000000000000013321517209/1250000000000000000000000000000000000000000000000000000000000000000000","-222040652983290930000000000000000000000000000000000000000004525029479/5000000000000000000000000000000000000000000000000000000000000000000000","1601159482099984508622617467066094091115384760199975461700740182178921/10000000000000000000000000000000000000000000000000000000000000000000000","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","320231856705642228554355493413218818223076952039995092340148036433531/2000000000000000000000000000000000000000000000000000000000000000000000","0","89773234348604678301625066397817608410171714517648620243305351412683/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","19340025750274360144608901431465890987097277274621876203140830758783419/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","19339963082086195155064901431465890987097277274621876203140830755472943/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-354071654158204097352080481913564990895550676908796681433369554085451/10000000000000000000000000000000000000000000000000000000000000000000000","-295142250092792517239762175333300161850482842613417820668797712307751/1250000000000000000000000000000000000000000000000000000000000000000000","-1937995535111446999999999999999999999999999999999999999999995033740087/10000000000000000000000000000000000000000000000000000000000000000000000","4402925411616739817902159872060960762040663999057025967801316584122147/10000000000000000000000000000000000000000000000000000000000000000000000","-2546895928900311956313244357616708278440279433582231673480385210032203/10000000000000000000000000000000000000000000000000000000000000000000000","-136850189307380982397860542477541132456631213883699535134353747966883/1000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","99285886682925420000000000000000000000000000000000000000005633/2500000000000000000000000000000000000000000000000000000000000000000000","0","25223884269158872000000000000000000000000000000000000000000554891/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","25223884269158872000000000000000000000000000000000000000000554891/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","15667047041247386000000000000000000000000000000000000000000827619/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0"],
   ["0","6095223486545385999999999999999999999999999999999999999999253775467/10000000000000000000000000000000000000000000000000000000000000000000000","0","-283486939701448800000000000000000000000000000000000000000008886653247/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","1110199169581913999999999999999999999999999999999999999999911876056071/10000000000000000000000000000000000000000000000000000000000000000000000","0","-601581722428639959999999999999999999999999999999999999999999544063729/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-115383675442442619999999999999999999999999999999999999999996845923969/5000000000000000000000000000000000000000000000000000000000000000000000","-139546970559765619999999999999999999999999999999999999999989274997369/5000000000000000000000000000000000000000000000000000000000000000000000","6185823793964328800000000000000000000000000000000000000000404457439/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","21993877170176151999999999999999999999999999999999999999998624589468259/10000000000000000000000000000000000000000000000000000000000000000000000","-3729047370013231999999999999999999999999999999999999999999966865568951/10000000000000000000000000000000000000000000000000000000000000000000000","968997767555723499999999999999999999999999999999999999999997516870043/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","-1636646109441222400000000000000000000000000000000000000000013188909/10000000000000000000000000000000000000000000000000000000000000000000000","0","-5511177793227396499999999999999999999999999999999999999999577628697/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","454251181771413719999999999999999999999999999999999999999956667903603/10000000000000000000000000000000000000000000000000000000000000000000000","0","-1299671596278696800000000000000000000000000000000000000000106572137673/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","287336379378078160000000000000000000000000000000000000000018352674313/10000000000000000000000000000000000000000000000000000000000000000000000","118019979640696640000000000000000000000000000000000000000003040823663/10000000000000000000000000000000000000000000000000000000000000000000000","11981576321467837500000000000000000000000000000000000000000449971671/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-3729047370013231999999999999999999999999999999999999999999966865568951/10000000000000000000000000000000000000000000000000000000000000000000000","5153476592782108000000000000000000000000000000000000000000233350488439/2500000000000000000000000000000000000000000000000000000000000000000000","-1759515445444061200000000000000000000000000000000000000000191776187919/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["0","3876200202573438399999999999999999999999999999999999999999619740731/10000000000000000000000000000000000000000000000000000000000000000000000","0","-233091856088948269999999999999999999999999999999999999999987411050239/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","259372151545899720000000000000000000000000000000000000000015572480399/5000000000000000000000000000000000000000000000000000000000000000000000","0","444081305966581860000000000000000000000000000000000000000009050058957/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","-5334001130452685312500000000000000000000000000000000000000035716171/156250000000000000000000000000000000000000000000000000000000000000000","-37984412144122259200000000000000000000000000000000000000001949259893/400000000000000000000000000000000000000000000000000000000000000000000","51485692018306809999999999999999999999999999999999999999996178062099/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","968997767555723499999999999999999999999999999999999999999997516870043/5000000000000000000000000000000000000000000000000000000000000000000000","-1759515445444061200000000000000000000000000000000000000000191776187919/10000000000000000000000000000000000000000000000000000000000000000000000","13634269984846030000000000000000000000000000000000000000000334416659007/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0"],
   ["149391242300511733692444237326370306565629920912117925195162641182259/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-71746906100571641270569341200408156376306158992731756863749631725441/5000000000000000000000000000000000000000000000000000000000000000000000","-4598426813564714621957142243360692069288587764467116403530773331547/2500000000000000000000000000000000000000000000000000000000000000000000","-11774526076108835682261639772181047196172310087160598668375329215289/5000000000000000000000000000000000000000000000000000000000000000000000","3515914344741945196839162962573451777885940690215999484774394792272917/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","37598857651789997499999999999999999999999999999999999999999971503983/625000000000000000000000000000000000000000000000000000000000000000000","162458949534837100000000000000000000000000000000000000000013321517209/1250000000000000000000000000000000000000000000000000000000000000000000","-222040652983290930000000000000000000000000000000000000000004525029479/5000000000000000000000000000000000000000000000000000000000000000000000","320231856705642228554355493413218818223076952039995092340148036433531/2000000000000000000000000000000000000000000000000000000000000000000000","0","89773234348604678301625066397817608410171714517648620243305351412683/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1601159482099984508622617467066094091115384760199975461700740182178921/10000000000000000000000000000000000000000000000000000000000000000000000","0","3591938329314953486945002655912704336406868580705944809732214078703/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","19339963082086195155064901431465890987097277274621876203140830755472943/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","19340025750274360144608901431465890987097277274621876203140830758783419/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-354071654158204097352080481913564990895550676908796681433369554085451/10000000000000000000000000000000000000000000000000000000000000000000000","-295142250092792517239762175333300161850482842613417820668797712307751/1250000000000000000000000000000000000000000000000000000000000000000000","-1937995535111446999999999999999999999999999999999999999999995033740087/10000000000000000000000000000000000000000000000000000000000000000000000","4402925411616739817902159872060960762040663999057025967801316584122147/10000000000000000000000000000000000000000000000000000000000000000000000","-2546895928900311956313244357616708278440279433582231673480385210032203/10000000000000000000000000000000000000000000000000000000000000000000000","-136850189307380982397860542477541132456631213883699535134353747966883/1000000000000000000000000000000000000000000000000000000000000000000000"],
   ["0","0","6095223486545385999999999999999999999999999999999999999999253775467/10000000000000000000000000000000000000000000000000000000000000000000000","0","-283486939701448800000000000000000000000000000000000000000008886653247/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","1110199169581913999999999999999999999999999999999999999999911876056071/10000000000000000000000000000000000000000000000000000000000000000000000","0","-601581722428639959999999999999999999999999999999999999999999544063729/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-115383675442442619999999999999999999999999999999999999999996845923969/5000000000000000000000000000000000000000000000000000000000000000000000","-139546970559765619999999999999999999999999999999999999999989274997369/5000000000000000000000000000000000000000000000000000000000000000000000","6185823793964328800000000000000000000000000000000000000000404457439/400000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","21993877170176151999999999999999999999999999999999999999998624589468259/10000000000000000000000000000000000000000000000000000000000000000000000","-3729047370013231999999999999999999999999999999999999999999966865568951/10000000000000000000000000000000000000000000000000000000000000000000000","968997767555723499999999999999999999999999999999999999999997516870043/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","-1636646109441222400000000000000000000000000000000000000000013188909/10000000000000000000000000000000000000000000000000000000000000000000000","0","-5511177793227396499999999999999999999999999999999999999999577628697/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","454251181771413719999999999999999999999999999999999999999956667903603/10000000000000000000000000000000000000000000000000000000000000000000000","0","-1299671596278696800000000000000000000000000000000000000000106572137673/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","287336379378078160000000000000000000000000000000000000000018352674313/10000000000000000000000000000000000000000000000000000000000000000000000","118019979640696640000000000000000000000000000000000000000003040823663/10000000000000000000000000000000000000000000000000000000000000000000000","11981576321467837500000000000000000000000000000000000000000449971671/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","-3729047370013231999999999999999999999999999999999999999999966865568951/10000000000000000000000000000000000000000000000000000000000000000000000","5153476592782108000000000000000000000000000000000000000000233350488439/2500000000000000000000000000000000000000000000000000000000000000000000","-1759515445444061200000000000000000000000000000000000000000191776187919/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["0","0","3876200202573438399999999999999999999999999999999999999999619740731/10000000000000000000000000000000000000000000000000000000000000000000000","0","-233091856088948269999999999999999999999999999999999999999987411050239/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","259372151545899720000000000000000000000000000000000000000015572480399/5000000000000000000000000000000000000000000000000000000000000000000000","0","444081305966581860000000000000000000000000000000000000000009050058957/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","0","0","0","0","0","0","0","-5334001130452685312500000000000000000000000000000000000000035716171/156250000000000000000000000000000000000000000000000000000000000000000","-37984412144122259200000000000000000000000000000000000000001949259893/400000000000000000000000000000000000000000000000000000000000000000000","51485692018306809999999999999999999999999999999999999999996178062099/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0","968997767555723499999999999999999999999999999999999999999997516870043/5000000000000000000000000000000000000000000000000000000000000000000000","-1759515445444061200000000000000000000000000000000000000000191776187919/10000000000000000000000000000000000000000000000000000000000000000000000","13634269984846030000000000000000000000000000000000000000000334416659007/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","0"],
   ["61403493799771481425784399133995443517413501655229772400236742483749/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-2288950809405975199999999999999999999999999999999999999999964882353/2000000000000000000000000000000000000000000000000000000000000000000000","-1572906575666090250000000000000000000000000000000000000000105578239/2500000000000000000000000000000000000000000000000000000000000000000000","870565295034762551717344011767447577779053428901326084974135573282903/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","0","-93283296026677759999999999999999999999999999999999999999992317062111/2000000000000000000000000000000000000000000000000000000000000000000000","-60861172720202605000000000000000000000000000000000000000005650042311/2500000000000000000000000000000000000000000000000000000000000000000000","3045944323769245058831822147465524524902272346772103084988053075919/400000000000000000000000000000000000000000000000000000000000000000000","0","40070726139719884646703133299727201051271464314706077530412380476939/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","3045944323769245058831822147465524524902272346772103084988053075919/400000000000000000000000000000000000000000000000000000000000000000000","0","40070726139719884646703133299727201051271464314706077530412380476939/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-354071654158204097352080481913564990895550676908796681433369554085451/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-354071654158204097352080481913564990895550676908796681433369554085451/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","972854055792691830343468802353489515555810685780265216994730815292501/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","1087424771895567575941177958681504784047836047526353083226816015212581/10000000000000000000000000000000000000000000000000000000000000000000000","41309773209959819999999999999999999999999999999999999999998424366873/10000000000000000000000000000000000000000000000000000000000000000000000","4752602832516258074731403892368195176227868642912687512594209007709/2000000000000000000000000000000000000000000000000000000000000000000000"],
   ["-571414285582161999999999999999999999999999999999999999997861293313/2500000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2861188511757468999999999999999999999999999999999999999999956102941/2500000000000000000000000000000000000000000000000000000000000000000000","-634858668911334562500000000000000000000000000000000000000050297823/312500000000000000000000000000000000000000000000000000000000000000000","-5084520456283667999999999999999999999999999999999999999999712201131/1250000000000000000000000000000000000000000000000000000000000000000000","-86598866372357924999999999999999999999999999999999999999992177235863/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","233208240066694399999999999999999999999999999999999999999980792655277/5000000000000000000000000000000000000000000000000000000000000000000000","-353534903127338800000000000000000000000000000000000000000002962016871/5000000000000000000000000000000000000000000000000000000000000000000000","-303804099353131360000000000000000000000000000000000000000037893390951/2000000000000000000000000000000000000000000000000000000000000000000000","96420301311644716798826101148695337006264540632690395306220450216961/10000000000000000000000000000000000000000000000000000000000000000000000","0","-1030304782318365000000000000000000000000000000000000000004975334947/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","96420301311644716798826101148695337006264540632690395306220450216961/10000000000000000000000000000000000000000000000000000000000000000000000","0","-1030304782318365000000000000000000000000000000000000000004975334947/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-295142250092792517239762175333300161850482842613417820668797712307751/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-295142250092792517239762175333300161850482842613417820668797712307751/1250000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","2462647502970449999999999999999999999999999999999999999999961211584233/2500000000000000000000000000000000000000000000000000000000000000000000","-20654886604979909999999999999999999999999999999999999999999212183437/5000000000000000000000000000000000000000000000000000000000000000000000","0","210003982967750039999999999999999999999999999999999999999989640077343/10000000000000000000000000000000000000000000000000000000000000000000000","56100272065999585999999999999999999999999999999999999999997948503403/5000000000000000000000000000000000000000000000000000000000000000000000"],
   ["-4255101995839024999999999999999999999999999999999999999997697980643/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1258325260532872200000000000000000000000000000000000000000084462591/2000000000000000000000000000000000000000000000000000000000000000000000","-8450092430486499999999999999999999999999999999999999999999239036899/5000000000000000000000000000000000000000000000000000000000000000000000","-8465022956557379999999999999999999999999999999999999999999609139301/5000000000000000000000000000000000000000000000000000000000000000000000","-16652928776359562500000000000000000000000000000000000000000660590721/625000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","243444690880810420000000000000000000000000000000000000000022600169243/10000000000000000000000000000000000000000000000000000000000000000000000","-168040074784069520000000000000000000000000000000000000000005975354197/2500000000000000000000000000000000000000000000000000000000000000000000","-35521079825934031999999999999999999999999999999999999999998018351801/2000000000000000000000000000000000000000000000000000000000000000000000","-872277011298327374999999999999999999999999999999999999999992875773/125000000000000000000000000000000000000000000000000000000000000000000","0","186730477499863639999999999999999999999999999999999999999992174398967/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-872277011298327374999999999999999999999999999999999999999992875773/125000000000000000000000000000000000000000000000000000000000000000000","0","186730477499863639999999999999999999999999999999999999999992174398967/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-1937995535111446999999999999999999999999999999999999999999995033740087/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-1937995535111446999999999999999999999999999999999999999999995033740087/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-20654886604979909999999999999999999999999999999999999999999212183437/5000000000000000000000000000000000000000000000000000000000000000000000","206824528037301759999999999999999999999999999999999999999997473815077/1000000000000000000000000000000000000000000000000000000000000000000000","-6562624467742188749999999999999999999999999999999999999999676252417/312500000000000000000000000000000000000000000000000000000000000000000","-112200544131999171999999999999999999999999999999999999999995897006807/10000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["196749053216581621219791091467624214178657014201450433666450085424149/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","4063095481032541200000000000000000000000000000000000000000321906067/2000000000000000000000000000000000000000000000000000000000000000000000","0","4872651920843198000000000000000000000000000000000000000000524663549/2000000000000000000000000000000000000000000000000000000000000000000000","3591824963981744535772674925935786645722144838937189873706183648931/80000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","707069806254677600000000000000000000000000000000000000000005924033741/10000000000000000000000000000000000000000000000000000000000000000000000","0","209174430216898000000000000000000000000000000000000000000006594276089/2500000000000000000000000000000000000000000000000000000000000000000000","250286870813738041725035907661163866058771484635125226362882836968097/10000000000000000000000000000000000000000000000000000000000000000000000","0","-14110760703911401413187466801091195794914142741175689878348844427859/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","250286870813738041725035907661163866058771484635125226362882836968097/10000000000000000000000000000000000000000000000000000000000000000000000","0","-14110760703911401413187466801091195794914142741175689878348844427859/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","4402925411616739817902159872060960762040663999057025967801316584122147/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","4402925411616739817902159872060960762040663999057025967801316584122147/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","1087424771895567575941177958681504784047836047526353083226816015212581/10000000000000000000000000000000000000000000000000000000000000000000000","0","-6562624467742188749999999999999999999999999999999999999999676252417/312500000000000000000000000000000000000000000000000000000000000000000","5039865722043775745597709156328015268492025361746087866234397260952277/5000000000000000000000000000000000000000000000000000000000000000000000","0","-111637828958498994372102626563633271182645980819613913198322498624421/10000000000000000000000000000000000000000000000000000000000000000000000"],
   ["30986300098950769999999999999999999999999999999999999999999009947919/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","11515269702248468799999999999999999999999999999999999999999235136569/2000000000000000000000000000000000000000000000000000000000000000000000","-12181629802107995000000000000000000000000000000000000000001311658873/5000000000000000000000000000000000000000000000000000000000000000000000","-2496936646356324799999999999999999999999999999999999999999811387187/2000000000000000000000000000000000000000000000000000000000000000000000","406481850153387750000000000000000000000000000000000000000015429500527/5000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","1095590397950967440000000000000000000000000000000000000000106684185771/5000000000000000000000000000000000000000000000000000000000000000000000","-836697720867592000000000000000000000000000000000000000000026377104357/10000000000000000000000000000000000000000000000000000000000000000000000","-19511197614312683999999999999999999999999999999999999999999700562799/2000000000000000000000000000000000000000000000000000000000000000000000","-550792506560466524217656476256100958950296074282414366095522438543/156250000000000000000000000000000000000000000000000000000000000000000","0","11271049978964814125000000000000000000000000000000000000000586645133/125000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-550792506560466524217656476256100958950296074282414366095522438543/156250000000000000000000000000000000000000000000000000000000000000000","0","11271049978964814125000000000000000000000000000000000000000586645133/125000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-2546895928900311956313244357616708278440279433582231673480385210032203/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-2546895928900311956313244357616708278440279433582231673480385210032203/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","41309773209959819999999999999999999999999999999999999999998424366873/10000000000000000000000000000000000000000000000000000000000000000000000","210003982967750039999999999999999999999999999999999999999989640077343/10000000000000000000000000000000000000000000000000000000000000000000000","-112200544131999171999999999999999999999999999999999999999995897006807/10000000000000000000000000000000000000000000000000000000000000000000000","0","1047307029911734599999999999999999999999999999999999999999870853298289/1000000000000000000000000000000000000000000000000000000000000000000000","0"],
   ["-25594696786624935992378596577336370988390998896513485066516530216289/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","16930045913114759999999999999999999999999999999999999999999218278601/10000000000000000000000000000000000000000000000000000000000000000000000","6242341615890811999999999999999999999999999999999999999999528467967/5000000000000000000000000000000000000000000000000000000000000000000000","0","-726246646032108418595936573477690477451428599444640911452993082787009/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","44401349782417539999999999999999999999999999999999999999997522939751/2500000000000000000000000000000000000000000000000000000000000000000000","48777994035781709999999999999999999999999999999999999999999251406997/5000000000000000000000000000000000000000000000000000000000000000000000","0","-66685013544974015696207523019445201740372084215369469365761259723293/5000000000000000000000000000000000000000000000000000000000000000000000","0","-116144309840353402826374933602182391589828285482351379756679360280451/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-66685013544974015696207523019445201740372084215369469365761259723293/5000000000000000000000000000000000000000000000000000000000000000000000","0","-116144309840353402826374933602182391589828285482351379756679360280451/10000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","-136850189307380982397860542477541132456631213883699535134353747966883/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","0","-136850189307380982397860542477541132456631213883699535134353747966883/1000000000000000000000000000000000000000000000000000000000000000000000","0","0","0","4752602832516258074731403892368195176227868642912687512594209007709/2000000000000000000000000000000000000000000000000000000000000000000000","56100272065999585999999999999999999999999999999999999999997948503403/5000000000000000000000000000000000000000000000000000000000000000000000","0","-111637828958498994372102626563633271182645980819613913198322498624421/10000000000000000000000000000000000000000000000000000000000000000000000","0","170063197112796520060376434216702920650657314868596441136455197639891/10000000000000000000000000000000000000000000000000000000000000000000000"]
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

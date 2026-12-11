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
            'kappa1', 'kappa2', 'Qop', 'tail', 'sos', 'pressure', 'multiplier'], ['comment'])
    need('comment' not in c or type(c['comment']) is str, 'comment must be a string')
    need(c['format'] == 'couette2d-dcg-quartic-v1', 'wrong format')
    need(rat(c['L']) == LQ, 'L must be 1659/1000')
    d = {k: rat(c[k]) for k in ['R_star', 'gamma0', 'gamma1', 'gamma2', 'r', 'kappa1', 'kappa2']}
    need(d['R_star'] > 0 and d['r'] > 0, 'need R* > 0 and r > 0')
    need(d['gamma0'] >= 0 and d['gamma2'] >= 0, 'need gamma0, gamma2 >= 0')
    need(d['gamma1'] > d['gamma0'] ** 2 + d['gamma2'], 'need gamma1 > gamma0^2 + gamma2')
    d['eps'] = {k: rat(v) for k, v in obj(c['eps'], EPS).items()}
    need(all(x > 0 for x in d['eps'].values()), 'eps must be > 0')
    need(type(c['modes']) is list and len(c['modes']) == 4, 'modes must be four lists')
    z = []
    for md in c['modes']:
        need(type(md) is list and 1 <= len(md) <= 159, 'mode length must be 1..159')
        z.append([rat(x) for x in md])
    n = max(len(z[0]), len(z[1]))
    z = [zz + [Fraction(0)] * (n - len(zz)) for zz in z]           # z[j][i] multiplies i^n g_n, n = i+2
    need(any(x != 0 for x in z[0]) and any(x != 0 for x in z[1]), 'zero mode')
    p = next(i for i, x in enumerate(z[0]) if x != 0)          # rank-2 test
    need(any(z[1][i] * z[0][p] != z[0][i] * z[1][p] for i in range(n)), 'modes linearly dependent')
    d['z'], d['nmax'] = z, 2 + max(i for i in range(n) if any(mode[i] != 0 for mode in z))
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
    need(type(s['basis']) is list and 1 <= len(s['basis']) <= 90, 'basis size')
    basis = []
    for b in s['basis']:
        need(type(b) is list and len(b) == 12, 'exponent vector must have length 12')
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
    d['multiplier'] = [[rat(v) for v in row] for row in c['multiplier']]
    M = d['multiplier']
    need(len(M) == 13 and all(len(row) == 13 for row in M), 'multiplier size')
    need(all(M[i][j] == M[j][i] for i in range(13) for j in range(i)), 'multiplier symmetry')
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
    r = {(0,) * 12: Interval(1)}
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
    Gr = [[None] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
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
    a31 = Gr[0][2] * s11
    a32 = Gr[0][2] * s21 + Gr[1][2] * s22
    n3 = Gr[2][2] - a31**2 - a32**2
    if not n3 > 0:
        return False, 'Gram-Schmidt failed for third mode'
    third = (Fp[2] - ph[0] * a31 - ph[1] * a32) * (1 / n3.sqrt())
    ph.append(third)
    a41 = Gr[0][3] * s11
    a42 = Gr[0][3] * s21 + Gr[1][3] * s22
    a43 = (Gr[2][3] - a31*a41 - a32*a42) / n3.sqrt()
    n4 = Gr[3][3] - a41**2 - a42**2 - a43**2
    if not n4 > 0:
        return False, 'Gram-Schmidt failed for fourth mode'
    fourth = (Fp[3] - ph[0]*a41 - ph[1]*a42 - ph[2]*a43) * (1/n4.sqrt())
    ph.append(fourth)
    d1 = [p.derivative() for p in ph]
    d2 = [p.derivative() for p in d1]
    d4 = [p.derivative().derivative() for p in d2]
    cph, cd1 = [cj(p) for p in ph], [cj(p) for p in d1]

    MU = [Interval(Fraction(1, (k + 1) * 2 ** k)) if k % 2 == 0 else None for k in range(4 * deg + 8)]
    COS2, SIN2 = trig_moments(2 * pi, 2 * deg + 4)
    COS4, _ = trig_moments(4 * pi, 2 * deg + 4)
    I = lambda p: integ(p, MU)
    rng = range(2)

    all_modes = range(4)
    H = [[real(L * I(-ia * cph[i] * d1[j] - nu * (cj(d2[i]) * d2[j] + 2 * al2 * cd1[i] * d1[j]
                                               + al2 * al2 * cph[i] * ph[j]))) for j in all_modes] for i in all_modes]
    rho = []
    for j in all_modes:
        Rj = -ia * d1[j] - nu * (d4[j] - 2 * al2 * d2[j] + al2 * al2 * ph[j])
        for m in all_modes:
            Rj += (d2[m] - al2 * ph[m]) * ComplexInterval(H[m][j])
        rho.append((L * real(I(sq(Rj)))).nonnegative_part().sqrt() / (pi * pi + al2).sqrt())
    T, Gam, C, C_primary, Wv = ([[None] * 4 for _ in all_modes] for _ in range(5))
    for k in all_modes:
        for j in all_modes:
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
            projection = sum(C_primary[k][i] * C_primary[k][j] for k in all_modes)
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
            removed = sum(T[i][k] * T[j][k] for k in all_modes)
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

    # q1 retains its nonlinear meaning as the norm of the complement
    # of the active pair. Subtract the squares of the two resolved modes
    # from q1^2 to obtain the squared norm used by the spectral tail.
    X = [{tuple(int(i == j) for j in range(12)): Interval(1)} for i in range(12)]
    c0, x1, y1, x2, y2, q0, q1, q2, x3, y3, x4, y4 = X
    one = {(0,) * 12: Interval(1)}
    E = padd(*[pmul(x, x) for x in X[:8]])
    zcoords = [(x1,y1),(x2,y2),(x3,y3),(x4,y4)]
    def re_pair(i,j):
        a,b = zcoords[i]
        c,d = zcoords[j]
        return padd(pmul(a,c), pmul(b,d))

    extra = range(2,4)
    extra_norm = padd(*(re_pair(i,i) for i in extra))
    tail1 = padd(pmul(q1, q1), psc(-1, extra_norm))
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
    extra_energy = padd(
        *[psc(H[i][j], re_pair(i,j)) for i in extra for j in extra],
        *[psc(rho[i], re_pair(i,i)) for i in extra],
        *[psc(2 * H[i][j], re_pair(i,j)) for i in rng for j in extra],
    )
    Lam = padd(psc(lam0, pmul(c0, c0)), hform([[H[0][0] + rho[0], H[0][1]], [H[1][0], H[1][1] + rho[1]]]),
               extra_energy, psc(kap0, pmul(q0, q0)),
               psc(d['kappa1'] + sum(rho), tail1),
               psc(Interval(d['kappa2']), pmul(q2, q2)))
    mean_exact = padd(*[psc(2 * C_primary[i][j], re_pair(i,j)) for i in rng for j in extra])
    Sig0 = padd(psc(2 * lam0, pmul(E, c0)), pmul(E, hform(C)), pmul(E, mean_exact),
                pmul(E, padd(psc(tau2, pmul(q1, q1)), psc(2 * eps['eps3'], tail1),
                             psc(tau2, pmul(q2, q2)))))
    transport_exact = padd(*[psc(2 * (H[i][j] + T[i][j]), re_pair(1-i,j)) for i in rng for j in extra])
    Sig2 = padd(hform(B), transport_exact, pmul(c0, hform(D)), psc(omega, tail1),
                pmul(padd(psc(eta0, one), psc(eta1, c1s), psc(eta2, c2s)),
                     padd(psc(r2, pmul(q0, q1)), pmul(q1, q2), pmul(q2, q2))),
                *[psc(bc, pmul(qv, mv)) for bc, qv, mv in cubic])
    S = padd(psc(2, pmul(Lam, Phi)), psc(g0, Sig0), psc(g2, Sig2))
    P = padd(psc(-1, S), psc(-Interval(d['r']), pmul(E, E)))

    M = d['multiplier']
    if not gram_pd(M, Fraction(0)):
        return False, 'multiplier Gram not positive definite'
    basis_m = [next(iter(p)) for p in [one, *X]]
    product = {}
    for i, a in enumerate(basis_m):
        for j, b in enumerate(basis_m):
            monomial = tuple(x+y for x,y in zip(a,b))
            product[monomial] = product.get(monomial, Fraction(0)) + M[i][j]
    P = padd(P, psc(-1, pmul(tail1, product)))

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
{"format": "couette2d-dcg-quartic-v1", "L": "1659/1000", "R_star": "1017/5", "gamma0": "2435571635998309/50000000000000000", "gamma1": "377293425510771/100000000000000000", "gamma2": "5949666629368487/20000000000000000000", "r": "1/10000000000", "eps": {"eps0": "358619577026343/50000000000000", "eps1": "7082293646307897/100000000000000000", "eps2": "281352675792821/100000000000000000", "eps3": "2594174770037993/50000000000000", "eps4": "11877470406016073/500000000000000", "eps5": "11226685202515963/2000000000000000", "eps6": "3152085699725151/10000000000000000"}, "modes": [["-721227926979429/97656250000000", "-1170489698314467/97656250000000", "-8044976728293697/1562500000000000", "-4457732427878649/3125000000000000", "-1422922855020659/1562500000000000", "-1938865611444631/12500000000000000", "1616835078730263/25000000000000000", "48360956335613/2500000000000000", "417987752856909/50000000000000000", "44860949698659/10000000000000000", "11785043955933/10000000000000000", "27976665274397/100000000000000000", "1931118152909/25000000000000000", "832216308037/50000000000000000", "315462934787/100000000000000000", "63145674131/100000000000000000", "11328680999/100000000000000000", "455978317/25000000000000000", "294381209/100000000000000000", "44844539/100000000000000000", "6310573/100000000000000000", "431311/50000000000000000", "53387/50000000000000000", "-20021/100000000000000000", "-2661/100000000000000000", "-623/2000000000000000", "9847/50000000000000000", "-3583/100000000000000000", "15271/50000000000000000", "-239/100000000000000000", "10741/50000000000000000", "1933/5000000000000000", "37703/100000000000000000", "-41523/100000000000000000", "1727/100000000000000000", "-2843/20000000000000000", "-9347/25000000000000000", "-49487/100000000000000000", "-59851/100000000000000000"], ["1060089659995487/156250000000000", "-7274271812297631/781250000000000", "-3284884766660101/195312500000000", "-2867314870982429/195312500000000", "-33707605083121/3051757812500", "-4725910301121099/781250000000000", "-8621855291877827/3125000000000000", "-6856977944861777/6250000000000000", "-188942367884719/500000000000000", "-291142398344991/2500000000000000", "-3244428606903263/100000000000000000", "-823099752511161/100000000000000000", "-192185289339851/100000000000000000", "-20773120868399/50000000000000000", "-4182131951017/50000000000000000", "-1576005401587/100000000000000000", "-279099582297/100000000000000000", "-46636587963/100000000000000000", "-73759701/1000000000000000", "-221476581/20000000000000000", "-79092389/50000000000000000", "-2713689/12500000000000000", "-2861047/100000000000000000", "-264409/50000000000000000", "-37723/100000000000000000", "-45377/50000000000000000", "125097/100000000000000000", "-31479/100000000000000000", "170599/100000000000000000", "62831/100000000000000000", "4019/2500000000000000", "91/40000000000000", "108069/50000000000000000", "-105167/100000000000000000", "14999/20000000000000000", "799/100000000000000000", "-108937/100000000000000000", "-65623/50000000000000000", "-70239/50000000000000000"], ["884509715121861/1562500000000000", "-5530759444034483/390625000000000", "1895516234284009/97656250000000", "2474891870789381/390625000000000", "56591047642181/3125000000000", "57483624864997/6250000000000", "5377569792310467/781250000000000", "2371900594022939/781250000000000", "2216094592776741/1562500000000000", "6476575847857571/12500000000000000", "1143125402193641/6250000000000000", "2799254487349879/50000000000000000", "100989254318797/6250000000000000", "211475738240541/50000000000000000", "52020833922083/50000000000000000", "741814598963/3125000000000000", "638271399741/12500000000000000", "206385440923/20000000000000000", "1234748797/625000000000000", "17915792187/50000000000000000", "6186060413/100000000000000000", "254426819/25000000000000000", "159858921/100000000000000000", "1204467/5000000000000000", "3300471/100000000000000000", "34643/12500000000000000", "-14401/50000000000000000", "-143961/100000000000000000", "-56437/20000000000000000", "-213023/100000000000000000", "-243219/100000000000000000", "-2583/50000000000000000", "-15739/10000000000000000", "6697/4000000000000000", "-152371/100000000000000000", "142429/50000000000000000", "90633/100000000000000000", "1773/2500000000000000", "1163/12500000000000000"], ["789298961126573/312500000000000", "-5921612597416717/781250000000000", "-1564882338852133/97656250000000", "5948335212952097/195312500000000", "26795082784657/12500000000000", "3225301337612581/97656250000000", "1523458218532991/156250000000000", "5212880135270481/390625000000000", "832399942948347/195312500000000", "292809937813993/97656250000000", "5736124272725237/6250000000000000", "5463507486443633/12500000000000000", "6185271944478899/50000000000000000", "2249906300274843/50000000000000000", "1163245345494583/100000000000000000", "43203749352169/12500000000000000", "4069032206151/5000000000000000", "10297043122161/50000000000000000", "4423385522423/100000000000000000", "980322858921/100000000000000000", "192769156787/100000000000000000", "38155299691/100000000000000000", "6899602343/100000000000000000", "1237941839/100000000000000000", "41326309/20000000000000000", "34427481/100000000000000000", "247103/5000000000000000", "273947/25000000000000000", "265109/100000000000000000", "-14893/10000000000000000", "38813/10000000000000000", "-407841/100000000000000000", "61121/100000000000000000", "-37627/12500000000000000", "-14939/25000000000000000", "-7727/5000000000000000", "41291/100000000000000000", "31211/100000000000000000", "-6463/12500000000000000"]], "kappa1": "-3518135194744279/2000000000000000", "kappa2": "-123106766817/1000000000000", "Qop": {"bound1": "8693899207103857061342945541844887974101/1000000000000000000000000000000000000000", "bound2": "60559933324394822398799122931822319467911/5000000000000000000000000000000000000000"}, "tail": {"N1": 60, "N2": 40, "Kmax": 2, "beta": "1000000"}, "pressure": [[["253958726683121/5000000000000000", "-72140205368583/4000000000000000"], ["-28865563076866517/500000000000000000", "-26606410861818853/500000000000000000"], ["1025489443437639/25000000000000000", "-4263581323317933/50000000000000000"], ["-7778492954520587/5000000000000000000", "-10376323371171437/500000000000000000"], ["-810614030024637/50000000000000000", "-25853727494261967/10000000000000000000"], ["-25907051148352053/1000000000000000000", "-586083062891557/20000000000000000"], ["-13399955399291433/500000000000000000", "-222860969002431/20000000000000000"], ["-11316373760485849/500000000000000000", "-3340413008824081/100000000000000000"], ["-10323251147869/1000000000000000", "-26482968957101307/1000000000000000000"], ["-5136415323377001/1000000000000000000", "-197285902182187/10000000000000000"], ["-9761523110244897/5000000000000000000", "-12368288581558647/1000000000000000000"], ["-5347681794742957/10000000000000000000", "-2606702429671261/500000000000000000"], ["-3460451963521321/20000000000000000000", "-2575579612767587/1000000000000000000"]], [["9556482043938251/100000000000000000", "-1755812452233361/20000000000000000"], ["21384039736421237/500000000000000000", "1706846537475721/50000000000000000"], ["4098612249292293/100000000000000000", "-1615027149294711/100000000000000000"], ["411436379650337/20000000000000000", "2089895516954519/100000000000000000"], ["65897190784413/4000000000000000", "1201393596636551/1000000000000000000"], ["7029378713910693/1000000000000000000", "10040581022317797/1000000000000000000"], ["23098321104984077/10000000000000000000", "60525340339843/12500000000000000"], ["4573721203772979/5000000000000000000", "28205688300471563/10000000000000000000"], ["4918004650536711/25000000000000000000", "1391066807967779/1000000000000000000"], ["778190337292979/40000000000000000000", "2553126327063743/5000000000000000000"], ["1492268172402341/250000000000000000000", "2266061013295831/12500000000000000000"], ["116315526110507/200000000000000000000", "3260412873598589/62500000000000000000"], ["-41402257720006603/100000000000000000000000", "14522576326453779/1000000000000000000000"]]], "multiplier": [["8900244031126023/1000000000000000000", "15945047547797733/100000000000000000", "0", "0", "0", "0", "-2431921335826923/100000000000000000", "22364031867735517/100000000000000000000", "-661221391139233/10000000000000000", "0", "0", "0", "0"], ["15945047547797733/100000000000000000", "1431585887116707/500000000000000", "0", "0", "0", "0", "-8532010342481977/20000000000000000", "15544764503500473/1000000000000000000", "-11862260268674647/10000000000000000", "0", "0", "0", "0"], ["0", "0", "4941108980379927/5000000000000000", "0", "2463729697459547/10000000000000000", "0", "0", "0", "0", "-322589064647509/2000000000000000", "0", "-2992912106184423/25000000000000000", "0"], ["0", "0", "0", "4941108980379927/5000000000000000", "0", "2463729697459547/10000000000000000", "0", "0", "0", "0", "-322589064647509/2000000000000000", "0", "-2992912106184423/25000000000000000"], ["0", "0", "2463729697459547/10000000000000000", "0", "1679654705903959/25000000000000000", "0", "0", "0", "0", "-1716273058748851/12500000000000000", "0", "-10303472668545137/1000000000000000000", "0"], ["0", "0", "0", "2463729697459547/10000000000000000", "0", "1679654705903959/25000000000000000", "0", "0", "0", "0", "-1716273058748851/12500000000000000", "0", "-10303472668545137/1000000000000000000"], ["-2431921335826923/100000000000000000", "-8532010342481977/20000000000000000", "0", "0", "0", "0", "5151851520597043/10000000000000000", "-305746189149161/250000000000000000", "3535483203907373/100000000000000000", "0", "0", "0", "0"], ["22364031867735517/100000000000000000000", "15544764503500473/1000000000000000000", "0", "0", "0", "0", "-305746189149161/250000000000000000", "165273280445947/7812500000000000", "8097655001364261/10000000000000000000", "0", "0", "0", "0"], ["-661221391139233/10000000000000000", "-11862260268674647/10000000000000000", "0", "0", "0", "0", "3535483203907373/100000000000000000", "8097655001364261/10000000000000000000", "2700182135803757/5000000000000000", "0", "0", "0", "0"], ["0", "0", "-322589064647509/2000000000000000", "0", "-1716273058748851/12500000000000000", "0", "0", "0", "0", "17280560438555623/10000000000000000", "0", "3217509339677693/500000000000000000", "0"], ["0", "0", "0", "-322589064647509/2000000000000000", "0", "-1716273058748851/12500000000000000", "0", "0", "0", "0", "17280560438555623/10000000000000000", "0", "3217509339677693/500000000000000000"], ["0", "0", "-2992912106184423/25000000000000000", "0", "-10303472668545137/1000000000000000000", "0", "0", "0", "0", "3217509339677693/500000000000000000", "0", "1821629139285913/1000000000000000", "0"], ["0", "0", "0", "-2992912106184423/25000000000000000", "0", "-10303472668545137/1000000000000000000", "0", "0", "0", "0", "3217509339677693/500000000000000000", "0", "1821629139285913/1000000000000000"]], "sos": {"basis": [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]], "gram": [["7322982994896601/5000000000000000000", "0", "0", "0", "0", "-26916257489026483/500000000000000000000000000000", "-1739443571750329/1000000000000000000000000000000", "17705447632420743/100000000000000000000000000000", "0", "0", "0", "0", "2836357349595023/100000000000000000", "0", "0", "0", "0", "10052481487509383/10000000000000000000", "-140315542891531/100000000000000000", "1029407004083851/250000000000000000", "0", "0", "0", "0", "2570559126977909/1000000000000000000", "0", "-349274598738983/1562500000000000000", "0", "0", "0", "0", "-8457787125750701/500000000000000000", "0", "-15207254298185771/1000000000000000000", "0", "2570559126977909/1000000000000000000", "0", "-349274598738983/1562500000000000000", "0", "0", "0", "0", "-8457787125750701/500000000000000000", "0", "-15207254298185771/1000000000000000000", "13478669844834293/500000000000000000", "0", "0", "0", "0", "-5110367894888597/5000000000000000000", "0", "-235435930437289/1250000000000000000", "0", "13478669844834293/500000000000000000", "0", "0", "0", "0", "-5110367894888597/5000000000000000000", "0", "-235435930437289/1250000000000000000", "7246325447838169/1000000000000000000", "1031436779751193/200000000000000000", "3897435702347921/2000000000000000000", "0", "0", "0", "0", "-15607101988153977/2000000000000000000", "9030119477690631/2500000000000000000", "0", "0", "0", "0", "-12537165041721287/10000000000000000000", "0", "0", "0", "0", "1108063619181617/250000000000000000", "0", "-1085522675942971/2000000000000000000", "0", "1108063619181617/250000000000000000", "0", "-1085522675942971/2000000000000000000", "1742810892083541/100000000000000000", "0", "1742810892083541/100000000000000000"], ["0", "7804871035252601/200000000000000000000", "0", "-5401317312084947/200000000000000000000", "0", "0", "0", "0", "411022258115361/2500000000000000000", "0", "6986214864957633/100000000000000000000", "0", "0", "2894402756030837/1000000000000000000", "0", "-18412226366539/400000000000000000", "0", "0", "0", "0", "13285129513480201/5000000000000000000", "0", "45183419910629/62500000000000000", "0", "0", "0", "0", "0", "-21479315320957373/10000000000000000000", "-31230005991276453/100000000000000000000", "3549614473787389/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "21362884064663837/50000000000000000000", "5073450880811207/50000000000000000000", "32391359895428027/100000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-6663443103813773/5000000000000000000", "0", "-1765449814419237/25000000000000000000", "0", "0", "0", "-640276129422997/6250000000000000000", "0", "-9380336825089731/100000000000000000000", "0", "0", "-1631076069822383/625000000000000000", "0", "-431386249263881/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "7804871035252601/200000000000000000000", "0", "-5401317312084947/200000000000000000000", "0", "0", "0", "0", "411022258115361/2500000000000000000", "0", "6986214864957633/100000000000000000000", "0", "0", "2894402756030837/1000000000000000000", "0", "-18412226366539/400000000000000000", "0", "0", "0", "0", "13285129513480201/5000000000000000000", "0", "45183419910629/62500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-21479315320957373/10000000000000000000", "-31230005991276453/100000000000000000000", "3549614473787389/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "21362884064663837/50000000000000000000", "5073450880811207/50000000000000000000", "32391359895428027/100000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-6663443103813773/5000000000000000000", "0", "-1765449814419237/25000000000000000000", "0", "0", "0", "-640276129422997/6250000000000000000", "0", "-9380336825089731/100000000000000000000", "0", "0", "-1631076069822383/625000000000000000", "0", "-431386249263881/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "-5401317312084947/200000000000000000000", "0", "1701654841089409/500000000000000000", "0", "0", "0", "0", "2759839650788937/250000000000000000000", "0", "-19168190232762123/1000000000000000000000", "0", "0", "-54506889860733/12500000000000000", "0", "3068615995173677/100000000000000000", "0", "0", "0", "0", "-19541167938654327/10000000000000000000", "0", "-6156804810044051/10000000000000000000", "0", "0", "0", "0", "0", "2598700524555179/1000000000000000000", "-11491985741085879/100000000000000000000", "-9274202170900029/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-29694873940115177/500000000000000000", "1640639648492721/250000000000000000", "-1057835640173231/25000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "1740980752147301/5000000000000000000", "0", "-1751383578164131/5000000000000000000", "0", "0", "0", "-886740282165241/2500000000000000000", "0", "-3203932952362961/25000000000000000000", "0", "0", "1004917873817989/2000000000000000000", "0", "-1151695862356711/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-5401317312084947/200000000000000000000", "0", "1701654841089409/500000000000000000", "0", "0", "0", "0", "2759839650788937/250000000000000000000", "0", "-19168190232762123/1000000000000000000000", "0", "0", "-54506889860733/12500000000000000", "0", "3068615995173677/100000000000000000", "0", "0", "0", "0", "-19541167938654327/10000000000000000000", "0", "-6156804810044051/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "2598700524555179/1000000000000000000", "-11491985741085879/100000000000000000000", "-9274202170900029/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-29694873940115177/500000000000000000", "1640639648492721/250000000000000000", "-1057835640173231/25000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "1740980752147301/5000000000000000000", "0", "-1751383578164131/5000000000000000000", "0", "0", "0", "-886740282165241/2500000000000000000", "0", "-3203932952362961/25000000000000000000", "0", "0", "1004917873817989/2000000000000000000", "0", "-1151695862356711/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["-26916257489026483/500000000000000000000000000000", "0", "0", "0", "0", "732298299781861/2000000000000000000", "-4639676203023169/25000000000000000000", "-8627070877466241/1000000000000000000000000000000", "0", "0", "0", "0", "-100524814875099/100000000000000000", "0", "0", "0", "0", "3467730650068031/500000000000000000", "-5764317200544427/1000000000000000000", "-1173219189394111/5000000000000000000", "0", "0", "0", "0", "-664342915929401/500000000000000000", "0", "-945611939327633/312500000000000000", "0", "0", "0", "0", "1736010281061693/400000000000000000", "0", "157495991832299/25000000000000000", "0", "-664342915929401/500000000000000000", "0", "-945611939327633/312500000000000000", "0", "0", "0", "0", "1736010281061693/400000000000000000", "0", "157495991832299/25000000000000000", "-2340121394358377/200000000000000000", "0", "0", "0", "0", "-3768062585958269/10000000000000000000", "0", "-1791463923460703/40000000000000000000", "0", "-2340121394358377/200000000000000000", "0", "0", "0", "0", "-3768062585958269/10000000000000000000", "0", "-1791463923460703/40000000000000000000", "3145804043455167/2000000000000000000000000000000", "-239596486829841/200000000000000000", "7247548903387129/20000000000000000000", "0", "0", "0", "0", "-8328869294694491/10000000000000000000", "-15133557978184657/10000000000000000000", "0", "0", "0", "0", "5003203862320527/2500000000000000000", "0", "0", "0", "0", "845898944297749/500000000000000000", "0", "-552140400071381/2000000000000000000", "0", "845898944297749/500000000000000000", "0", "-552140400071381/2000000000000000000", "-1012976854655187/2500000000000000000", "0", "-1012976854655187/2500000000000000000"], ["-1739443571750329/1000000000000000000000000000000", "0", "0", "0", "0", "-4639676203023169/25000000000000000000", "895912770444221/400000000000000000", "-410093313288573/3125000000000000000", "0", "0", "0", "0", "-7599057456002113/1000000000000000000", "0", "0", "0", "0", "607133301788367/1000000000000000000", "1167240232593023/40000000000000000", "-696539836601551/125000000000000000", "0", "0", "0", "0", "48825728468051/1250000000000000000", "0", "6725419897324183/500000000000000000000", "0", "0", "0", "0", "-19729289971112747/5000000000000000000", "0", "-1143765127756493/250000000000000000", "0", "48825728468051/1250000000000000000", "0", "6725419897324183/500000000000000000000", "0", "0", "0", "0", "-19729289971112747/5000000000000000000", "0", "-1143765127756493/250000000000000000", "-328543928242901/31250000000000000", "0", "0", "0", "0", "4469278621783319/10000000000000000000", "0", "-3497526977669699/50000000000000000000", "0", "-328543928242901/31250000000000000", "0", "0", "0", "0", "4469278621783319/10000000000000000000", "0", "-3497526977669699/50000000000000000000", "5989912170746757/5000000000000000000", "6288025071934683/250000000000000000", "-368515574100439/50000000000000000000", "0", "0", "0", "0", "-447280637354743/2000000000000000000", "21821162629543967/500000000000000000", "0", "0", "0", "0", "-4028300083860331/10000000000000000000", "0", "0", "0", "0", "-21511826609498133/10000000000000000000", "0", "-5511674107029813/25000000000000000000", "0", "-21511826609498133/10000000000000000000", "0", "-5511674107029813/25000000000000000000", "-4487219689301709/1000000000000000000", "0", "-4487219689301709/1000000000000000000"], ["17705447632420743/100000000000000000000000000000", "0", "0", "0", "0", "-8627070877466241/1000000000000000000000000000000", "-410093313288573/3125000000000000000", "833109691823219/1250000000000000000", "0", "0", "0", "0", "-4117628016338583/1000000000000000000", "0", "0", "0", "0", "-17140740132881277/10000000000000000000", "4900677254346097/2500000000000000000", "11350827490598273/500000000000000000", "0", "0", "0", "0", "-13924171399524643/5000000000000000000", "0", "1508766545341411/2500000000000000000", "0", "0", "0", "0", "3997100640168727/2000000000000000000", "0", "-3543708985747991/2000000000000000000", "0", "-13924171399524643/5000000000000000000", "0", "1508766545341411/2500000000000000000", "0", "0", "0", "0", "3997100640168727/2000000000000000000", "0", "-3543708985747991/2000000000000000000", "-3341572226318861/500000000000000000", "0", "0", "0", "0", "-200856881605283/312500000000000000", "0", "151201766066947/250000000000000000", "0", "-3341572226318861/500000000000000000", "0", "0", "0", "0", "-200856881605283/312500000000000000", "0", "151201766066947/250000000000000000", "-3623774451694021/10000000000000000000", "475226909156187/312500000000000000", "-1000640772470423/500000000000000000", "0", "0", "0", "0", "2247981385483517/100000000000000000", "2014150041918949/5000000000000000000", "0", "0", "0", "0", "-8195204385584881/100000000000000000000000000000", "0", "0", "0", "0", "-114593945400291/12500000000000000", "0", "-505850409270949/1250000000000000000", "0", "-114593945400291/12500000000000000", "0", "-505850409270949/1250000000000000000", "-12776656210207/2000000000000000", "0", "-12776656210207/2000000000000000"], ["0", "411022258115361/2500000000000000000", "0", "2759839650788937/250000000000000000000", "0", "0", "0", "0", "525961293841631/125000000000000000", "0", "-4658957861801661/5000000000000000000000000000000", "0", "0", "14258548348799069/1000000000000000000", "0", "29761903728358833/10000000000000000000", "0", "0", "0", "0", "3344327756433979/50000000000000000", "0", "8310557035503983/5000000000000000000", "0", "0", "0", "0", "0", "-15036685409459069/5000000000000000000", "2024151087465101/500000000000000000", "3055856958158963/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "5722021633273551/200000000000000000000", "-2305793732805889/25000000000000000000", "280566168455807/2000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-26011011246864713/1000000000000000000", "0", "-994992574913623/5000000000000000000", "0", "0", "0", "23748229796271697/10000000000000000000", "0", "35459791082751/97656250000000000", "0", "0", "-2847731174095001/50000000000000000", "0", "-14526267007401237/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "411022258115361/2500000000000000000", "0", "2759839650788937/250000000000000000000", "0", "0", "0", "0", "525961293841631/125000000000000000", "0", "-4658957861801661/5000000000000000000000000000000", "0", "0", "14258548348799069/1000000000000000000", "0", "29761903728358833/10000000000000000000", "0", "0", "0", "0", "3344327756433979/50000000000000000", "0", "8310557035503983/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-15036685409459069/5000000000000000000", "2024151087465101/500000000000000000", "3055856958158963/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "5722021633273551/200000000000000000000", "-2305793732805889/25000000000000000000", "280566168455807/2000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-26011011246864713/1000000000000000000", "0", "-994992574913623/5000000000000000000", "0", "0", "0", "23748229796271697/10000000000000000000", "0", "35459791082751/97656250000000000", "0", "0", "-2847731174095001/50000000000000000", "0", "-14526267007401237/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "6986214864957633/100000000000000000000", "0", "-19168190232762123/1000000000000000000000", "0", "0", "0", "0", "-4658957861801661/5000000000000000000000000000000", "0", "35927837171832867/5000000000000000000", "0", "0", "3621079894900079/250000000000000000", "0", "50251826580069/62500000000000000", "0", "0", "0", "0", "-699593793218671/625000000000000000", "0", "2308433610927233/25000000000000000", "0", "0", "0", "0", "0", "-6229221680715281/1000000000000000000", "4668863879276843/1000000000000000000", "2203240742136489/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "246914571074591/625000000000000000", "247634822059891/1250000000000000000", "-1872339458982149/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "593835893773017/1250000000000000000", "0", "-11957011308203579/500000000000000000", "0", "0", "0", "-14264129640617767/100000000000000000000", "0", "588857500997383/125000000000000000", "0", "0", "1160816892598059/625000000000000000", "0", "-2389352440352793/40000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "6986214864957633/100000000000000000000", "0", "-19168190232762123/1000000000000000000000", "0", "0", "0", "0", "-4658957861801661/5000000000000000000000000000000", "0", "35927837171832867/5000000000000000000", "0", "0", "3621079894900079/250000000000000000", "0", "50251826580069/62500000000000000", "0", "0", "0", "0", "-699593793218671/625000000000000000", "0", "2308433610927233/25000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-6229221680715281/1000000000000000000", "4668863879276843/1000000000000000000", "2203240742136489/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "246914571074591/625000000000000000", "247634822059891/1250000000000000000", "-1872339458982149/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "593835893773017/1250000000000000000", "0", "-11957011308203579/500000000000000000", "0", "0", "0", "-14264129640617767/100000000000000000000", "0", "588857500997383/125000000000000000", "0", "0", "1160816892598059/625000000000000000", "0", "-2389352440352793/40000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["2836357349595023/100000000000000000", "0", "0", "0", "0", "-100524814875099/100000000000000000", "-7599057456002113/1000000000000000000", "-4117628016338583/1000000000000000000", "0", "0", "0", "0", "485231288093319/625000000000000", "0", "0", "0", "0", "5388951760047631/1000000000000000000000000000000000", "1034088104829069/250000000000000000000000000000000", "112495990332869/2500000000000000000000000000000", "0", "0", "0", "0", "7286866860292379/100000000000000000", "0", "4788107685190013/125000000000000000", "0", "0", "0", "0", "-5432429974894809/20000000000000000", "0", "-23252563192042297/100000000000000000", "0", "7286866860292379/100000000000000000", "0", "4788107685190013/125000000000000000", "0", "0", "0", "0", "-5432429974894809/20000000000000000", "0", "-23252563192042297/100000000000000000", "2823476665935727/5000000000000000", "0", "0", "0", "0", "-2782084441744043/125000000000000000", "0", "-84668380509697/20000000000000000", "0", "2823476665935727/5000000000000000", "0", "0", "0", "0", "-2782084441744043/125000000000000000", "0", "-84668380509697/20000000000000000", "7037646365400421/50000000000000000", "1179434704251833/100000000000000000", "11019054590150161/100000000000000000", "0", "0", "0", "0", "-734550578060099/1250000000000000", "-3562231832501797/50000000000000000", "0", "0", "0", "0", "-6609286643788799/200000000000000000", "0", "0", "0", "0", "2950573817278729/10000000000000000", "0", "-5082067315356649/1000000000000000000", "0", "2950573817278729/10000000000000000", "0", "-5082067315356649/1000000000000000000", "4655719419579417/10000000000000000", "0", "4655719419579417/10000000000000000"], ["0", "2894402756030837/1000000000000000000", "0", "-54506889860733/12500000000000000", "0", "0", "0", "0", "14258548348799069/1000000000000000000", "0", "3621079894900079/250000000000000000", "0", "0", "6553471548537547/10000000000000000", "0", "-118036093088873/4000000000000000", "0", "0", "0", "0", "172735217698481/625000000000000", "0", "4089481919375157/25000000000000000", "0", "0", "0", "0", "0", "1860010373575773/4000000000000000000", "4161300398766351/2500000000000000000", "8827650285037697/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "286916783107697/2000000000000000", "16738444810443017/10000000000000000000", "-13633098358397079/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-13424983094118903/100000000000000000", "0", "-16826557969747/400000000000000", "0", "0", "0", "-7079405770916463/500000000000000000", "0", "8996515176374991/2000000000000000000", "0", "0", "-9588211546679193/100000000000000000", "0", "-3013374775973161/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "2894402756030837/1000000000000000000", "0", "-54506889860733/12500000000000000", "0", "0", "0", "0", "14258548348799069/1000000000000000000", "0", "3621079894900079/250000000000000000", "0", "0", "6553471548537547/10000000000000000", "0", "-118036093088873/4000000000000000", "0", "0", "0", "0", "172735217698481/625000000000000", "0", "4089481919375157/25000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "1860010373575773/4000000000000000000", "4161300398766351/2500000000000000000", "8827650285037697/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "286916783107697/2000000000000000", "16738444810443017/10000000000000000000", "-13633098358397079/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-13424983094118903/100000000000000000", "0", "-16826557969747/400000000000000", "0", "0", "0", "-7079405770916463/500000000000000000", "0", "8996515176374991/2000000000000000000", "0", "0", "-9588211546679193/100000000000000000", "0", "-3013374775973161/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "-18412226366539/400000000000000000", "0", "3068615995173677/100000000000000000", "0", "0", "0", "0", "29761903728358833/10000000000000000000", "0", "50251826580069/62500000000000000", "0", "0", "-118036093088873/4000000000000000", "0", "15872761072279233/10000000000000000", "0", "0", "0", "0", "-2456413355736379/25000000000000000", "0", "23745462265051913/10000000000000000000", "0", "0", "0", "0", "0", "975794356752177/100000000000000000", "-5833183267650963/1250000000000000000", "-3585375439935533/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-11562448876331803/50000000000000000", "6205224084946293/100000000000000000", "771480412174407/4000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-16181783202731243/500000000000000000", "0", "-720028761857537/50000000000000000", "0", "0", "0", "-10575516100344343/5000000000000000000", "0", "-772133637362023/1000000000000000000", "0", "0", "-3703463886287147/50000000000000000", "0", "-157638185252399/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-18412226366539/400000000000000000", "0", "3068615995173677/100000000000000000", "0", "0", "0", "0", "29761903728358833/10000000000000000000", "0", "50251826580069/62500000000000000", "0", "0", "-118036093088873/4000000000000000", "0", "15872761072279233/10000000000000000", "0", "0", "0", "0", "-2456413355736379/25000000000000000", "0", "23745462265051913/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "975794356752177/100000000000000000", "-5833183267650963/1250000000000000000", "-3585375439935533/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-11562448876331803/50000000000000000", "6205224084946293/100000000000000000", "771480412174407/4000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-16181783202731243/500000000000000000", "0", "-720028761857537/50000000000000000", "0", "0", "0", "-10575516100344343/5000000000000000000", "0", "-772133637362023/1000000000000000000", "0", "0", "-3703463886287147/50000000000000000", "0", "-157638185252399/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["10052481487509383/10000000000000000000", "0", "0", "0", "0", "3467730650068031/500000000000000000", "607133301788367/1000000000000000000", "-17140740132881277/10000000000000000000", "0", "0", "0", "0", "5388951760047631/1000000000000000000000000000000000", "0", "0", "0", "0", "688956721495621/1000000000000000", "-1179434704251833/100000000000000000", "-2754763647537541/25000000000000000", "0", "0", "0", "0", "-46500259339386953/100000000000000000000", "0", "-3830408378034257/25000000000000000", "0", "0", "0", "0", "4695889465511651/25000000000000000", "0", "1327829893907841/12500000000000000", "0", "-46500259339386953/100000000000000000000", "0", "-3830408378034257/25000000000000000", "0", "0", "0", "0", "4695889465511651/25000000000000000", "0", "1327829893907841/12500000000000000", "11562448876331803/50000000000000000", "0", "0", "0", "0", "-732120588968609/40000000000000000", "0", "-1803790544095567/500000000000000000", "0", "11562448876331803/50000000000000000", "0", "0", "0", "0", "-732120588968609/40000000000000000", "0", "-1803790544095567/500000000000000000", "-3220892607987593/500000000000000000000000000000000", "9917835215145611/500000000000000000", "-5421713708651011/1000000000000000000", "0", "0", "0", "0", "6695778275776719/100000000000000000", "9276730687852177/5000000000000000000", "0", "0", "0", "0", "767035015132401/50000000000000000", "0", "0", "0", "0", "-1195324234045113/12500000000000000", "0", "-5872978626049017/1000000000000000000", "0", "-1195324234045113/12500000000000000", "0", "-5872978626049017/1000000000000000000", "575544513574411/12500000000000000", "0", "575544513574411/12500000000000000"], ["-140315542891531/100000000000000000", "0", "0", "0", "0", "-5764317200544427/1000000000000000000", "1167240232593023/40000000000000000", "4900677254346097/2500000000000000000", "0", "0", "0", "0", "1034088104829069/250000000000000000000000000000000", "0", "0", "0", "0", "-1179434704251833/100000000000000000", "2974328944140011/5000000000000000", "7124463665003593/100000000000000000", "0", "0", "0", "0", "-16645201595065207/10000000000000000000", "0", "5985404266152937/2000000000000000000", "0", "0", "0", "0", "9304584308467767/200000000000000000", "0", "366950941374269/100000000000000000", "0", "-16645201595065207/10000000000000000000", "0", "5985404266152937/2000000000000000000", "0", "0", "0", "0", "9304584308467767/200000000000000000", "0", "366950941374269/100000000000000000", "-6205224084946293/100000000000000000", "0", "0", "0", "0", "-7703195443052493/5000000000000000000", "0", "-3229917893315121/2500000000000000000", "0", "-6205224084946293/100000000000000000", "0", "0", "0", "0", "-7703195443052493/5000000000000000000", "0", "-3229917893315121/2500000000000000000", "-9917835215145611/500000000000000000", "7192854687326633/20000000000000000", "-12751477195141341/1000000000000000000", "0", "0", "0", "0", "-15544764503500471/1000000000000000000", "73166448748147/125000000000000", "0", "0", "0", "0", "-625805526845649/20000000000000000", "0", "0", "0", "0", "14755666564536873/1000000000000000000", "0", "-4613864903321979/5000000000000000000", "0", "14755666564536873/1000000000000000000", "0", "-4613864903321979/5000000000000000000", "3126678011244791/250000000000000000", "0", "3126678011244791/250000000000000000"], ["1029407004083851/250000000000000000", "0", "0", "0", "0", "-1173219189394111/5000000000000000000", "-696539836601551/125000000000000000", "11350827490598273/500000000000000000", "0", "0", "0", "0", "112495990332869/2500000000000000000000000000000", "0", "0", "0", "0", "-2754763647537541/25000000000000000", "7124463665003593/100000000000000000", "8596449748430619/10000000000000000", "0", "0", "0", "0", "-8827650285037597/100000000000000000", "0", "86092368991663/5000000000000000", "0", "0", "0", "0", "962992424304217/12500000000000000", "0", "-3677102072923091/100000000000000000", "0", "-8827650285037597/100000000000000000", "0", "86092368991663/5000000000000000", "0", "0", "0", "0", "962992424304217/12500000000000000", "0", "-3677102072923091/100000000000000000", "-771480412174407/4000000000000000", "0", "0", "0", "0", "6153115507314029/1000000000000000000", "0", "18749330078135517/1000000000000000000", "0", "-771480412174407/4000000000000000", "0", "0", "0", "0", "6153115507314029/1000000000000000000", "0", "18749330078135517/1000000000000000000", "542171370865103/100000000000000000", "5448065528785461/500000000000000000", "-7670350151323919/500000000000000000", "0", "0", "0", "0", "751118046102861/1250000000000000", "391128454278531/12500000000000000", "0", "0", "0", "0", "126867822561531/125000000000000000000000000000", "0", "0", "0", "0", "-3634216647923437/10000000000000000", "0", "-6888704026841279/250000000000000000", "0", "-3634216647923437/10000000000000000", "0", "-6888704026841279/250000000000000000", "-2573918351066917/10000000000000000", "0", "-2573918351066917/10000000000000000"], ["0", "13285129513480201/5000000000000000000", "0", "-19541167938654327/10000000000000000000", "0", "0", "0", "0", "3344327756433979/50000000000000000", "0", "-699593793218671/625000000000000000", "0", "0", "172735217698481/625000000000000", "0", "-2456413355736379/25000000000000000", "0", "0", "0", "0", "37091750170530773/10000000000000000", "0", "317629207183409/62500000000000000", "0", "0", "0", "0", "0", "-26792873839638503/500000000000000000", "-3236411000050591/100000000000000000", "942136076122729/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "1266664528241943/25000000000000000", "456967788584921/125000000000000000", "679161622184289/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-33097457840048977/100000000000000000", "0", "38968440046307/5000000000000000", "0", "0", "0", "3945489694817997/5000000000000000000", "0", "17633936372443877/50000000000000000000", "0", "0", "-822804362075121/1000000000000000", "0", "8172323602735017/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "13285129513480201/5000000000000000000", "0", "-19541167938654327/10000000000000000000", "0", "0", "0", "0", "3344327756433979/50000000000000000", "0", "-699593793218671/625000000000000000", "0", "0", "172735217698481/625000000000000", "0", "-2456413355736379/25000000000000000", "0", "0", "0", "0", "37091750170530773/10000000000000000", "0", "317629207183409/62500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-26792873839638503/500000000000000000", "-3236411000050591/100000000000000000", "942136076122729/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "1266664528241943/25000000000000000", "456967788584921/125000000000000000", "679161622184289/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-33097457840048977/100000000000000000", "0", "38968440046307/5000000000000000", "0", "0", "0", "3945489694817997/5000000000000000000", "0", "17633936372443877/50000000000000000000", "0", "0", "-822804362075121/1000000000000000", "0", "8172323602735017/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "45183419910629/62500000000000000", "0", "-6156804810044051/10000000000000000000", "0", "0", "0", "0", "8310557035503983/5000000000000000000", "0", "2308433610927233/25000000000000000", "0", "0", "4089481919375157/25000000000000000", "0", "23745462265051913/10000000000000000000", "0", "0", "0", "0", "317629207183409/62500000000000000", "0", "4946692927781367/1000000000000000", "0", "0", "0", "0", "0", "-801999957353247/12500000000000000", "-1633553400386037/200000000000000000", "2139888514058863/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "1125509770333867/62500000000000000", "2064100794688071/1000000000000000000", "-1492755776447809/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-1920709383212383/1000000000000000000", "0", "-47264407821005167/100000000000000000", "0", "0", "0", "5700942532155183/10000000000000000000", "0", "94939139328791/31250000000000000", "0", "0", "2802542225473771/250000000000000000", "0", "-2322085479401933/2500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "45183419910629/62500000000000000", "0", "-6156804810044051/10000000000000000000", "0", "0", "0", "0", "8310557035503983/5000000000000000000", "0", "2308433610927233/25000000000000000", "0", "0", "4089481919375157/25000000000000000", "0", "23745462265051913/10000000000000000000", "0", "0", "0", "0", "317629207183409/62500000000000000", "0", "4946692927781367/1000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-801999957353247/12500000000000000", "-1633553400386037/200000000000000000", "2139888514058863/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "1125509770333867/62500000000000000", "2064100794688071/1000000000000000000", "-1492755776447809/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-1920709383212383/1000000000000000000", "0", "-47264407821005167/100000000000000000", "0", "0", "0", "5700942532155183/10000000000000000000", "0", "94939139328791/31250000000000000", "0", "0", "2802542225473771/250000000000000000", "0", "-2322085479401933/2500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["2570559126977909/1000000000000000000", "0", "0", "0", "0", "-664342915929401/500000000000000000", "48825728468051/1250000000000000000", "-13924171399524643/5000000000000000000", "0", "0", "0", "0", "7286866860292379/100000000000000000", "0", "0", "0", "0", "-46500259339386953/100000000000000000000", "-16645201595065207/10000000000000000000", "-8827650285037597/100000000000000000", "0", "0", "0", "0", "24714431110290007/1000000000000000000", "0", "1099479776162737/125000000000000000", "0", "0", "0", "0", "237742478641457/50000000000000000", "0", "-34473177572708397/500000000000000000", "0", "23292045785950333/1000000000000000000", "0", "184930678268079/40000000000000000", "0", "0", "0", "0", "-18026463591150307/500000000000000000", "0", "-6529610683472733/500000000000000000", "413018994883353411/2500000000000000000", "0", "0", "0", "0", "435518513676467/100000000000000000", "0", "-133856456010147289/50000000000000000000", "0", "411736424542246589/2500000000000000000", "0", "0", "0", "0", "597321623834767/250000000000000000", "0", "-151511835186044511/50000000000000000000", "3514648346834401/500000000000000000", "-12578325236349221/2000000000000000000", "-4067188134014953/5000000000000000000", "0", "0", "0", "0", "-1131583656015627/12500000000000000", "-13362661033504471/1000000000000000000", "0", "0", "0", "0", "-11470855916356751/1000000000000000000", "0", "0", "0", "0", "317668711093284543/10000000000000000000", "0", "4870935710858437/5000000000000000000", "0", "338365677921579657/10000000000000000000", "0", "1570106618940407/625000000000000000", "306878460743517801/5000000000000000000", "0", "313291329983939249/5000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "711192662169837/250000000000000000", "0", "4172571252599921/1000000000000000000", "0", "0", "0", "0", "20403888377564877/500000000000000000", "0", "-1746472930577229/31250000000000000", "0", "4172571252599921/1000000000000000000", "0", "0", "0", "0", "20403888377564877/500000000000000000", "0", "-1746472930577229/31250000000000000", "0", "0", "641285170553411/625000000000000000", "0", "0", "0", "0", "982949320712801/500000000000000000", "0", "8827689587948611/25000000000000000000", "0", "0", "0", "0", "982949320712801/500000000000000000", "0", "8827689587948611/25000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-10348483414147557/2500000000000000000", "0", "-7689917240664819/5000000000000000000", "0", "-7689917240664819/5000000000000000000", "0", "0", "-801608655052681/312500000000000000", "0"], ["-349274598738983/1562500000000000000", "0", "0", "0", "0", "-945611939327633/312500000000000000", "6725419897324183/500000000000000000000", "1508766545341411/2500000000000000000", "0", "0", "0", "0", "4788107685190013/125000000000000000", "0", "0", "0", "0", "-3830408378034257/25000000000000000", "5985404266152937/2000000000000000000", "86092368991663/5000000000000000", "0", "0", "0", "0", "1099479776162737/125000000000000000", "0", "16345959478565131/10000000000000000", "0", "0", "0", "0", "-24973678980034427/200000000000000000", "0", "40912816061163/50000000000000000", "0", "184930678268079/40000000000000000", "0", "1099712914547021/2000000000000000", "0", "0", "0", "0", "-6795637597624609/40000000000000000", "0", "-23649860756443757/50000000000000000", "1759167641860369/200000000000000000", "0", "0", "0", "0", "9726848247180997/50000000000000000", "0", "3542014647202613/25000000000000000", "0", "-14919271550535589/200000000000000000", "0", "0", "0", "0", "-961733607330299/50000000000000000", "0", "-501381806582411/50000000000000000", "15800538482186387/1000000000000000000", "-1849042793713641/500000000000000000", "153083273298367/3125000000000000", "0", "0", "0", "0", "-3682212509261603/25000000000000000", "11013242607063893/10000000000000000000", "0", "0", "0", "0", "516281989077081/1000000000000000000", "0", "0", "0", "0", "41930538929290019/200000000000000000", "0", "5376325256692217/1000000000000000000", "0", "58660958192955513/200000000000000000", "0", "-4709986447454563/200000000000000000", "17843504661771697/100000000000000000", "0", "23595534063243351/100000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "4172571252599921/1000000000000000000", "0", "16356220041293983/10000000000000000", "0", "0", "0", "0", "-24580499251749307/200000000000000000", "0", "29284097618531/25000000000000000", "0", "-5508825135463957/10000000000000000", "0", "0", "0", "0", "1343400330393517/8000000000000000", "0", "11816102688633929/25000000000000000", "0", "0", "8339219596197979/100000000000000000", "0", "0", "0", "0", "1091730096742989/100000000000000000", "0", "-1899350792456203/100000000000000000", "0", "0", "0", "0", "20285433612279603/100000000000000000", "0", "17070172994431477/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-8365209631832747/100000000000000000", "0", "743127370266019/250000000000000000", "0", "6488437003225239/250000000000000000", "0", "0", "-2876014700735827/50000000000000000", "0"], ["0", "-21479315320957373/10000000000000000000", "0", "2598700524555179/1000000000000000000", "0", "0", "0", "0", "-15036685409459069/5000000000000000000", "0", "-6229221680715281/1000000000000000000", "0", "0", "1860010373575773/4000000000000000000", "0", "975794356752177/100000000000000000", "0", "0", "0", "0", "-26792873839638503/500000000000000000", "0", "-801999957353247/12500000000000000", "0", "0", "0", "0", "0", "10237417644264117/50000000000000000", "-2968486743036269/100000000000000000", "4067188134011483/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-7004700272884541/1000000000000000000", "33654949179745953/10000000000000000000", "-1726332222895269/25000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "6101926243553371/100000000000000000", "0", "-482750827408417/25000000000000000", "0", "0", "0", "635102641510081/100000000000000000", "0", "4710239313389127/1000000000000000000", "0", "0", "6062603372505429/50000000000000000", "0", "12063155639872723/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "-31230005991276453/100000000000000000000", "0", "-11491985741085879/100000000000000000000", "0", "0", "0", "0", "2024151087465101/500000000000000000", "0", "4668863879276843/1000000000000000000", "0", "0", "4161300398766351/2500000000000000000", "0", "-5833183267650963/1250000000000000000", "0", "0", "0", "0", "-3236411000050591/100000000000000000", "0", "-1633553400386037/200000000000000000", "0", "0", "0", "0", "0", "-2968486743036269/100000000000000000", "113114468314493/156250000000000", "-6037409780212503/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "831476673631717/2500000000000000000", "-4514431558309437/50000000000000000", "-4750554268416487/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-514327056126339/200000000000000000", "0", "9827561654820651/500000000000000000", "0", "0", "0", "14201599649936279/250000000000000000", "0", "193688281163221/5000000000000000", "0", "0", "1258692993457393/50000000000000000", "0", "2266785148189987/40000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "3549614473787389/10000000000000000000", "0", "-9274202170900029/10000000000000000000", "0", "0", "0", "0", "3055856958158963/5000000000000000000", "0", "2203240742136489/1000000000000000000", "0", "0", "8827650285037697/100000000000000000", "0", "-3585375439935533/1000000000000000000", "0", "0", "0", "0", "942136076122729/50000000000000000", "0", "2139888514058863/50000000000000000", "0", "0", "0", "0", "0", "4067188134011483/5000000000000000000", "-6037409780212503/500000000000000000", "1745403651375093/125000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "2006664146033333/100000000000000000", "-15121340702309023/100000000000000000000", "8279556220224823/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-2246227250824549/125000000000000000", "0", "-529848130788249/50000000000000000", "0", "0", "0", "-869894032787299/250000000000000000", "0", "-6586685738850409/2500000000000000000", "0", "0", "13454708308428431/1000000000000000000", "0", "-3217530629829241/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["-8457787125750701/500000000000000000", "0", "0", "0", "0", "1736010281061693/400000000000000000", "-19729289971112747/5000000000000000000", "3997100640168727/2000000000000000000", "0", "0", "0", "0", "-5432429974894809/20000000000000000", "0", "0", "0", "0", "4695889465511651/25000000000000000", "9304584308467767/200000000000000000", "962992424304217/12500000000000000", "0", "0", "0", "0", "237742478641457/50000000000000000", "0", "-24973678980034427/200000000000000000", "0", "0", "0", "0", "23608060601327371/10000000000000000", "0", "-9741871425939/10000000000000000", "0", "-18026463591150307/500000000000000000", "0", "-6795637597624609/40000000000000000", "0", "0", "0", "0", "11821953769781373/10000000000000000", "0", "16487348069097301/10000000000000000", "-18978211537079081/100000000000000000", "0", "0", "0", "0", "36720275099504611/1000000000000000000", "0", "-115443973073088417/10000000000000000000", "0", "-19809948654996691/100000000000000000", "0", "0", "0", "0", "-10345744965323781/1000000000000000000", "0", "-155916646164836283/10000000000000000000", "-5626441286270459/100000000000000000", "-755878226893823/200000000000000000", "-5164112472175609/50000000000000000", "0", "0", "0", "0", "682768645605241/6250000000000000", "-1084714186899933/50000000000000000", "0", "0", "0", "0", "-2174964683899811/250000000000000000", "0", "0", "0", "0", "-3225890646475091/20000000000000000", "0", "-17581758658024917/500000000000000000", "0", "-2779333405255821/20000000000000000", "0", "14849087175785957/500000000000000000", "-243265236343376677/1000000000000000000", "0", "-205649001532414923/1000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "20403888377564877/500000000000000000", "0", "-24580499251749307/200000000000000000", "0", "0", "0", "0", "23566666667670783/10000000000000000", "0", "-25121705907267/10000000000000000", "0", "1343400330393517/8000000000000000", "0", "0", "0", "0", "-2356111967224957/2000000000000000", "0", "-16471968234615973/10000000000000000", "0", "0", "83173711791761/10000000000000000", "0", "0", "0", "0", "-23465910609411427/500000000000000000", "0", "-33721005732074847/10000000000000000000", "0", "0", "0", "0", "46998920641825623/500000000000000000", "0", "74193678823822713/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-44655724121927/2000000000000000", "0", "-1941422863165251/25000000000000000", "0", "3198805714747073/250000000000000000", "0", "0", "-18808117405480877/500000000000000000", "0"], ["-15207254298185771/1000000000000000000", "0", "0", "0", "0", "157495991832299/25000000000000000", "-1143765127756493/250000000000000000", "-3543708985747991/2000000000000000000", "0", "0", "0", "0", "-23252563192042297/100000000000000000", "0", "0", "0", "0", "1327829893907841/12500000000000000", "366950941374269/100000000000000000", "-3677102072923091/100000000000000000", "0", "0", "0", "0", "-34473177572708397/500000000000000000", "0", "40912816061163/50000000000000000", "0", "0", "0", "0", "-9741871425939/10000000000000000", "0", "38801354492424141/10000000000000000", "0", "-6529610683472733/500000000000000000", "0", "-23649860756443757/50000000000000000", "0", "0", "0", "0", "16487348069097301/10000000000000000", "0", "13006313739682459/10000000000000000", "-105313470516760609/500000000000000000", "0", "0", "0", "0", "3084036025308311/500000000000000000", "0", "212306009775743/3125000000000000", "0", "-119824042544865741/500000000000000000", "0", "0", "0", "0", "-16686557947641609/500000000000000000", "0", "-177571984016603/6250000000000000", "-9927264409816007/200000000000000000", "-12182681311515217/500000000000000000", "-2750864844574057/25000000000000000", "0", "0", "0", "0", "1203247286931603/100000000000000000", "-5403495440920951/100000000000000000", "0", "0", "0", "0", "-919148509766393/200000000000000000", "0", "0", "0", "0", "-21138241732831779/250000000000000000", "0", "40985352009811077/500000000000000000", "0", "-16563963388295653/125000000000000000", "0", "-8348064212953707/500000000000000000", "-598582421236884687/5000000000000000000", "0", "-587739132810662913/5000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-1746472930577229/31250000000000000", "0", "29284097618531/25000000000000000", "0", "0", "0", "0", "-25121705907267/10000000000000000", "0", "38775703015462457/10000000000000000", "0", "11816102688633929/25000000000000000", "0", "0", "0", "0", "-16471968234615973/10000000000000000", "0", "-519226490508831/400000000000000", "0", "0", "3627643007026283/125000000000000000", "0", "0", "0", "0", "53844065620960589/2000000000000000000", "0", "2604407278380311/250000000000000000", "0", "0", "0", "0", "25238310270839091/2000000000000000000", "0", "21482952864343249/250000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "11989685043759527/250000000000000000", "0", "88708938417320801/2000000000000000000", "0", "21724945294747667/400000000000000000", "0", "0", "-5421644213110887/2500000000000000000", "0"], ["2570559126977909/1000000000000000000", "0", "0", "0", "0", "-664342915929401/500000000000000000", "48825728468051/1250000000000000000", "-13924171399524643/5000000000000000000", "0", "0", "0", "0", "7286866860292379/100000000000000000", "0", "0", "0", "0", "-46500259339386953/100000000000000000000", "-16645201595065207/10000000000000000000", "-8827650285037597/100000000000000000", "0", "0", "0", "0", "23292045785950333/1000000000000000000", "0", "184930678268079/40000000000000000", "0", "0", "0", "0", "-18026463591150307/500000000000000000", "0", "-6529610683472733/500000000000000000", "0", "24714431110290007/1000000000000000000", "0", "1099479776162737/125000000000000000", "0", "0", "0", "0", "237742478641457/50000000000000000", "0", "-34473177572708397/500000000000000000", "411736424542246589/2500000000000000000", "0", "0", "0", "0", "597321623834767/250000000000000000", "0", "-151511835186044511/50000000000000000000", "0", "413018994883353411/2500000000000000000", "0", "0", "0", "0", "435518513676467/100000000000000000", "0", "-133856456010147289/50000000000000000000", "3514648346834401/500000000000000000", "-12578325236349221/2000000000000000000", "-4067188134014953/5000000000000000000", "0", "0", "0", "0", "-1131583656015627/12500000000000000", "-13362661033504471/1000000000000000000", "0", "0", "0", "0", "-11470855916356751/1000000000000000000", "0", "0", "0", "0", "338365677921579657/10000000000000000000", "0", "1570106618940407/625000000000000000", "0", "317668711093284543/10000000000000000000", "0", "4870935710858437/5000000000000000000", "313291329983939249/5000000000000000000", "0", "306878460743517801/5000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "4172571252599921/1000000000000000000", "0", "-5508825135463957/10000000000000000", "0", "0", "0", "0", "1343400330393517/8000000000000000", "0", "11816102688633929/25000000000000000", "0", "16356220041293983/10000000000000000", "0", "0", "0", "0", "-24580499251749307/200000000000000000", "0", "29284097618531/25000000000000000", "0", "0", "8339219596197979/100000000000000000", "0", "0", "0", "0", "20285433612279603/100000000000000000", "0", "17070172994431477/100000000000000000", "0", "0", "0", "0", "1091730096742989/100000000000000000", "0", "-1899350792456203/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-8365209631832747/100000000000000000", "0", "6488437003225239/250000000000000000", "0", "743127370266019/250000000000000000", "0", "0", "-2876014700735827/50000000000000000", "0"], ["-349274598738983/1562500000000000000", "0", "0", "0", "0", "-945611939327633/312500000000000000", "6725419897324183/500000000000000000000", "1508766545341411/2500000000000000000", "0", "0", "0", "0", "4788107685190013/125000000000000000", "0", "0", "0", "0", "-3830408378034257/25000000000000000", "5985404266152937/2000000000000000000", "86092368991663/5000000000000000", "0", "0", "0", "0", "184930678268079/40000000000000000", "0", "1099712914547021/2000000000000000", "0", "0", "0", "0", "-6795637597624609/40000000000000000", "0", "-23649860756443757/50000000000000000", "0", "1099479776162737/125000000000000000", "0", "16345959478565131/10000000000000000", "0", "0", "0", "0", "-24973678980034427/200000000000000000", "0", "40912816061163/50000000000000000", "-14919271550535589/200000000000000000", "0", "0", "0", "0", "-961733607330299/50000000000000000", "0", "-501381806582411/50000000000000000", "0", "1759167641860369/200000000000000000", "0", "0", "0", "0", "9726848247180997/50000000000000000", "0", "3542014647202613/25000000000000000", "15800538482186387/1000000000000000000", "-1849042793713641/500000000000000000", "153083273298367/3125000000000000", "0", "0", "0", "0", "-3682212509261603/25000000000000000", "11013242607063893/10000000000000000000", "0", "0", "0", "0", "516281989077081/1000000000000000000", "0", "0", "0", "0", "58660958192955513/200000000000000000", "0", "-4709986447454563/200000000000000000", "0", "41930538929290019/200000000000000000", "0", "5376325256692217/1000000000000000000", "23595534063243351/100000000000000000", "0", "17843504661771697/100000000000000000"], ["0", "0", "-21479315320957373/10000000000000000000", "0", "2598700524555179/1000000000000000000", "0", "0", "0", "0", "-15036685409459069/5000000000000000000", "0", "-6229221680715281/1000000000000000000", "0", "0", "1860010373575773/4000000000000000000", "0", "975794356752177/100000000000000000", "0", "0", "0", "0", "-26792873839638503/500000000000000000", "0", "-801999957353247/12500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "10237417644264117/50000000000000000", "-2968486743036269/100000000000000000", "4067188134011483/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-7004700272884541/1000000000000000000", "33654949179745953/10000000000000000000", "-1726332222895269/25000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "6101926243553371/100000000000000000", "0", "-482750827408417/25000000000000000", "0", "0", "0", "635102641510081/100000000000000000", "0", "4710239313389127/1000000000000000000", "0", "0", "6062603372505429/50000000000000000", "0", "12063155639872723/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-31230005991276453/100000000000000000000", "0", "-11491985741085879/100000000000000000000", "0", "0", "0", "0", "2024151087465101/500000000000000000", "0", "4668863879276843/1000000000000000000", "0", "0", "4161300398766351/2500000000000000000", "0", "-5833183267650963/1250000000000000000", "0", "0", "0", "0", "-3236411000050591/100000000000000000", "0", "-1633553400386037/200000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-2968486743036269/100000000000000000", "113114468314493/156250000000000", "-6037409780212503/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "831476673631717/2500000000000000000", "-4514431558309437/50000000000000000", "-4750554268416487/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-514327056126339/200000000000000000", "0", "9827561654820651/500000000000000000", "0", "0", "0", "14201599649936279/250000000000000000", "0", "193688281163221/5000000000000000", "0", "0", "1258692993457393/50000000000000000", "0", "2266785148189987/40000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "3549614473787389/10000000000000000000", "0", "-9274202170900029/10000000000000000000", "0", "0", "0", "0", "3055856958158963/5000000000000000000", "0", "2203240742136489/1000000000000000000", "0", "0", "8827650285037697/100000000000000000", "0", "-3585375439935533/1000000000000000000", "0", "0", "0", "0", "942136076122729/50000000000000000", "0", "2139888514058863/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "4067188134011483/5000000000000000000", "-6037409780212503/500000000000000000", "1745403651375093/125000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "2006664146033333/100000000000000000", "-15121340702309023/100000000000000000000", "8279556220224823/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-2246227250824549/125000000000000000", "0", "-529848130788249/50000000000000000", "0", "0", "0", "-869894032787299/250000000000000000", "0", "-6586685738850409/2500000000000000000", "0", "0", "13454708308428431/1000000000000000000", "0", "-3217530629829241/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "20403888377564877/500000000000000000", "0", "1343400330393517/8000000000000000", "0", "0", "0", "0", "-2356111967224957/2000000000000000", "0", "-16471968234615973/10000000000000000", "0", "-24580499251749307/200000000000000000", "0", "0", "0", "0", "23566666667670783/10000000000000000", "0", "-25121705907267/10000000000000000", "0", "0", "83173711791761/10000000000000000", "0", "0", "0", "0", "46998920641825623/500000000000000000", "0", "74193678823822713/10000000000000000000", "0", "0", "0", "0", "-23465910609411427/500000000000000000", "0", "-33721005732074847/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-44655724121927/2000000000000000", "0", "3198805714747073/250000000000000000", "0", "-1941422863165251/25000000000000000", "0", "0", "-18808117405480877/500000000000000000", "0"], ["-8457787125750701/500000000000000000", "0", "0", "0", "0", "1736010281061693/400000000000000000", "-19729289971112747/5000000000000000000", "3997100640168727/2000000000000000000", "0", "0", "0", "0", "-5432429974894809/20000000000000000", "0", "0", "0", "0", "4695889465511651/25000000000000000", "9304584308467767/200000000000000000", "962992424304217/12500000000000000", "0", "0", "0", "0", "-18026463591150307/500000000000000000", "0", "-6795637597624609/40000000000000000", "0", "0", "0", "0", "11821953769781373/10000000000000000", "0", "16487348069097301/10000000000000000", "0", "237742478641457/50000000000000000", "0", "-24973678980034427/200000000000000000", "0", "0", "0", "0", "23608060601327371/10000000000000000", "0", "-9741871425939/10000000000000000", "-19809948654996691/100000000000000000", "0", "0", "0", "0", "-10345744965323781/1000000000000000000", "0", "-155916646164836283/10000000000000000000", "0", "-18978211537079081/100000000000000000", "0", "0", "0", "0", "36720275099504611/1000000000000000000", "0", "-115443973073088417/10000000000000000000", "-5626441286270459/100000000000000000", "-755878226893823/200000000000000000", "-5164112472175609/50000000000000000", "0", "0", "0", "0", "682768645605241/6250000000000000", "-1084714186899933/50000000000000000", "0", "0", "0", "0", "-2174964683899811/250000000000000000", "0", "0", "0", "0", "-2779333405255821/20000000000000000", "0", "14849087175785957/500000000000000000", "0", "-3225890646475091/20000000000000000", "0", "-17581758658024917/500000000000000000", "-205649001532414923/1000000000000000000", "0", "-243265236343376677/1000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-1746472930577229/31250000000000000", "0", "11816102688633929/25000000000000000", "0", "0", "0", "0", "-16471968234615973/10000000000000000", "0", "-519226490508831/400000000000000", "0", "29284097618531/25000000000000000", "0", "0", "0", "0", "-25121705907267/10000000000000000", "0", "38775703015462457/10000000000000000", "0", "0", "3627643007026283/125000000000000000", "0", "0", "0", "0", "25238310270839091/2000000000000000000", "0", "21482952864343249/250000000000000000", "0", "0", "0", "0", "53844065620960589/2000000000000000000", "0", "2604407278380311/250000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "11989685043759527/250000000000000000", "0", "21724945294747667/400000000000000000", "0", "88708938417320801/2000000000000000000", "0", "0", "-5421644213110887/2500000000000000000", "0"], ["-15207254298185771/1000000000000000000", "0", "0", "0", "0", "157495991832299/25000000000000000", "-1143765127756493/250000000000000000", "-3543708985747991/2000000000000000000", "0", "0", "0", "0", "-23252563192042297/100000000000000000", "0", "0", "0", "0", "1327829893907841/12500000000000000", "366950941374269/100000000000000000", "-3677102072923091/100000000000000000", "0", "0", "0", "0", "-6529610683472733/500000000000000000", "0", "-23649860756443757/50000000000000000", "0", "0", "0", "0", "16487348069097301/10000000000000000", "0", "13006313739682459/10000000000000000", "0", "-34473177572708397/500000000000000000", "0", "40912816061163/50000000000000000", "0", "0", "0", "0", "-9741871425939/10000000000000000", "0", "38801354492424141/10000000000000000", "-119824042544865741/500000000000000000", "0", "0", "0", "0", "-16686557947641609/500000000000000000", "0", "-177571984016603/6250000000000000", "0", "-105313470516760609/500000000000000000", "0", "0", "0", "0", "3084036025308311/500000000000000000", "0", "212306009775743/3125000000000000", "-9927264409816007/200000000000000000", "-12182681311515217/500000000000000000", "-2750864844574057/25000000000000000", "0", "0", "0", "0", "1203247286931603/100000000000000000", "-5403495440920951/100000000000000000", "0", "0", "0", "0", "-919148509766393/200000000000000000", "0", "0", "0", "0", "-16563963388295653/125000000000000000", "0", "-8348064212953707/500000000000000000", "0", "-21138241732831779/250000000000000000", "0", "40985352009811077/500000000000000000", "-587739132810662913/5000000000000000000", "0", "-598582421236884687/5000000000000000000"], ["13478669844834293/500000000000000000", "0", "0", "0", "0", "-2340121394358377/200000000000000000", "-328543928242901/31250000000000000", "-3341572226318861/500000000000000000", "0", "0", "0", "0", "2823476665935727/5000000000000000", "0", "0", "0", "0", "11562448876331803/50000000000000000", "-6205224084946293/100000000000000000", "-771480412174407/4000000000000000", "0", "0", "0", "0", "413018994883353411/2500000000000000000", "0", "1759167641860369/200000000000000000", "0", "0", "0", "0", "-18978211537079081/100000000000000000", "0", "-105313470516760609/500000000000000000", "0", "411736424542246589/2500000000000000000", "0", "-14919271550535589/200000000000000000", "0", "0", "0", "0", "-19809948654996691/100000000000000000", "0", "-119824042544865741/500000000000000000", "970148356326451527/500000000000000000", "0", "0", "0", "0", "-48205283905363/400000000000000", "0", "-9294363994898293/5000000000000000000", "0", "961493159435785973/500000000000000000", "0", "0", "0", "0", "-694454008431867/50000000000000000", "0", "-67680799566315303/5000000000000000000", "-25168529538356993/1000000000000000000", "-1951662207654897/12500000000000000", "-8978136723560967/50000000000000000", "0", "0", "0", "0", "3175290981102371/50000000000000000", "-13148905713023093/50000000000000000", "0", "0", "0", "0", "-23948776350513/195312500000000", "0", "0", "0", "0", "-69963176871336233/500000000000000000", "0", "-794618225339949/2000000000000000000", "0", "-65229708902555727/500000000000000000", "0", "-28322888053187261/10000000000000000000", "81346776913443789/200000000000000000", "0", "82873641820550531/200000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "641285170553411/625000000000000000", "0", "8339219596197979/100000000000000000", "0", "0", "0", "0", "83173711791761/10000000000000000", "0", "3627643007026283/125000000000000000", "0", "8339219596197979/100000000000000000", "0", "0", "0", "0", "83173711791761/10000000000000000", "0", "3627643007026283/125000000000000000", "0", "0", "4327598445332777/125000000000000000", "0", "0", "0", "0", "-1332801619934627/12500000000000000", "0", "5838643557141701/500000000000000000", "0", "0", "0", "0", "-1332801619934627/12500000000000000", "0", "5838643557141701/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-2366733984390253/125000000000000000", "0", "6087449231621879/2500000000000000000", "0", "6087449231621879/2500000000000000000", "0", "0", "-763432453553371/50000000000000000", "0"], ["0", "21362884064663837/50000000000000000000", "0", "-29694873940115177/500000000000000000", "0", "0", "0", "0", "5722021633273551/200000000000000000000", "0", "246914571074591/625000000000000000", "0", "0", "286916783107697/2000000000000000", "0", "-11562448876331803/50000000000000000", "0", "0", "0", "0", "1266664528241943/25000000000000000", "0", "1125509770333867/62500000000000000", "0", "0", "0", "0", "0", "-7004700272884541/1000000000000000000", "831476673631717/2500000000000000000", "2006664146033333/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "21847262868919457/10000000000000000", "-4938637800828491/10000000000000000", "8978136723560967/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-10635224841258333/100000000000000000", "0", "2127583874257231/2000000000000000000", "0", "0", "0", "-15026737729481019/2000000000000000000", "0", "103925915758271/400000000000000000", "0", "0", "5179925818736431/1000000000000000000", "0", "31630476533527187/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "5073450880811207/50000000000000000000", "0", "1640639648492721/250000000000000000", "0", "0", "0", "0", "-2305793732805889/25000000000000000000", "0", "247634822059891/1250000000000000000", "0", "0", "16738444810443017/10000000000000000000", "0", "6205224084946293/100000000000000000", "0", "0", "0", "0", "456967788584921/125000000000000000", "0", "2064100794688071/1000000000000000000", "0", "0", "0", "0", "0", "33654949179745953/10000000000000000000", "-4514431558309437/50000000000000000", "-15121340702309023/100000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-4938637800828491/10000000000000000", "3252485462388599/1000000000000000", "-1966390001480053/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "2535019917538121/250000000000000000", "0", "12667479564726649/10000000000000000000", "0", "0", "0", "1062820432957641/50000000000000000", "0", "1371522531873077/250000000000000000", "0", "0", "2554025945826311/200000000000000000", "0", "1483183662489733/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "32391359895428027/100000000000000000000", "0", "-1057835640173231/25000000000000000", "0", "0", "0", "0", "280566168455807/2000000000000000000", "0", "-1872339458982149/5000000000000000000", "0", "0", "-13633098358397079/1000000000000000000", "0", "771480412174407/4000000000000000", "0", "0", "0", "0", "679161622184289/10000000000000000", "0", "-1492755776447809/500000000000000000", "0", "0", "0", "0", "0", "-1726332222895269/25000000000000000", "-4750554268416487/5000000000000000000", "8279556220224823/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "8978136723560967/50000000000000000", "-1966390001480053/10000000000000000", "12834800011210863/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-435523058082521/31250000000000000", "0", "-1554631002096001/1000000000000000000", "0", "0", "0", "-7156270214186591/2500000000000000000", "0", "6759502772873471/10000000000000000000", "0", "0", "-12506432827910857/100000000000000000", "0", "-26006092896375707/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["-5110367894888597/5000000000000000000", "0", "0", "0", "0", "-3768062585958269/10000000000000000000", "4469278621783319/10000000000000000000", "-200856881605283/312500000000000000", "0", "0", "0", "0", "-2782084441744043/125000000000000000", "0", "0", "0", "0", "-732120588968609/40000000000000000", "-7703195443052493/5000000000000000000", "6153115507314029/1000000000000000000", "0", "0", "0", "0", "435518513676467/100000000000000000", "0", "9726848247180997/50000000000000000", "0", "0", "0", "0", "36720275099504611/1000000000000000000", "0", "3084036025308311/500000000000000000", "0", "597321623834767/250000000000000000", "0", "-961733607330299/50000000000000000", "0", "0", "0", "0", "-10345744965323781/1000000000000000000", "0", "-16686557947641609/500000000000000000", "-48205283905363/400000000000000", "0", "0", "0", "0", "17831569019969123/10000000000000000", "0", "39730911224787/100000000000000000", "0", "-694454008431867/50000000000000000", "0", "0", "0", "0", "119501067438993/400000000000000", "0", "-3768145088181713/625000000000000000", "-14160961350824161/1000000000000000000", "-1641694253382483/625000000000000000", "8756812039904237/1000000000000000000", "0", "0", "0", "0", "-1116943430663059/250000000000000000", "-4953810821728459/500000000000000000", "0", "0", "0", "0", "2275559257850537/500000000000000000", "0", "0", "0", "0", "-13730184469990809/100000000000000000", "0", "-49462671273688103/10000000000000000000", "0", "-460496674802187/20000000000000000", "0", "-25037667958463573/10000000000000000000", "-377474166481384439/5000000000000000000", "0", "-391714936274011561/5000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "982949320712801/500000000000000000", "0", "1091730096742989/100000000000000000", "0", "0", "0", "0", "-23465910609411427/500000000000000000", "0", "53844065620960589/2000000000000000000", "0", "20285433612279603/100000000000000000", "0", "0", "0", "0", "46998920641825623/500000000000000000", "0", "25238310270839091/2000000000000000000", "0", "0", "-1332801619934627/12500000000000000", "0", "0", "0", "0", "17642230301217901/10000000000000000", "0", "14161444024483109/5000000000000000000", "0", "0", "0", "0", "-2798187967223603/10000000000000000", "0", "3594052448441989/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-5713850547989937/50000000000000000", "0", "5092376036990081/10000000000000000000", "0", "-29517379352214611/10000000000000000000", "0", "0", "7120384896313561/2500000000000000000", "0"], ["-235435930437289/1250000000000000000", "0", "0", "0", "0", "-1791463923460703/40000000000000000000", "-3497526977669699/50000000000000000000", "151201766066947/250000000000000000", "0", "0", "0", "0", "-84668380509697/20000000000000000", "0", "0", "0", "0", "-1803790544095567/500000000000000000", "-3229917893315121/2500000000000000000", "18749330078135517/1000000000000000000", "0", "0", "0", "0", "-133856456010147289/50000000000000000000", "0", "3542014647202613/25000000000000000", "0", "0", "0", "0", "-115443973073088417/10000000000000000000", "0", "212306009775743/3125000000000000", "0", "-151511835186044511/50000000000000000000", "0", "-501381806582411/50000000000000000", "0", "0", "0", "0", "-155916646164836283/10000000000000000000", "0", "-177571984016603/6250000000000000", "-9294363994898293/5000000000000000000", "0", "0", "0", "0", "39730911224787/100000000000000000", "0", "22683834565655563/10000000000000000", "0", "-67680799566315303/5000000000000000000", "0", "0", "0", "0", "-3768145088181713/625000000000000000", "0", "4574058342580683/10000000000000000", "-7306661840270687/2500000000000000000", "-15265627458683423/10000000000000000000", "-804208325628359/500000000000000000", "0", "0", "0", "0", "2958509742073169/1000000000000000000", "-53978348494427/25000000000000000", "0", "0", "0", "0", "1854341226644781/2500000000000000000", "0", "0", "0", "0", "-5357205541176327/1000000000000000000", "0", "-12361402280726239/200000000000000000", "0", "-294069389332947/40000000000000000", "0", "35695916522157/8000000000000000", "-20606945337090273/2000000000000000000", "0", "-5951987219158011/2000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "8827689587948611/25000000000000000000", "0", "-1899350792456203/100000000000000000", "0", "0", "0", "0", "-33721005732074847/10000000000000000000", "0", "2604407278380311/250000000000000000", "0", "17070172994431477/100000000000000000", "0", "0", "0", "0", "74193678823822713/10000000000000000000", "0", "21482952864343249/250000000000000000", "0", "0", "5838643557141701/500000000000000000", "0", "0", "0", "0", "14161444024483109/5000000000000000000", "0", "22531148074944889/10000000000000000", "0", "0", "0", "0", "3594052448441989/1000000000000000000", "0", "-4421371851870009/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "498632298036837/250000000000000000", "0", "-29479428722552887/500000000000000000", "0", "-3655071761897523/500000000000000000", "0", "0", "-7327479058966131/1000000000000000000", "0"], ["13478669844834293/500000000000000000", "0", "0", "0", "0", "-2340121394358377/200000000000000000", "-328543928242901/31250000000000000", "-3341572226318861/500000000000000000", "0", "0", "0", "0", "2823476665935727/5000000000000000", "0", "0", "0", "0", "11562448876331803/50000000000000000", "-6205224084946293/100000000000000000", "-771480412174407/4000000000000000", "0", "0", "0", "0", "411736424542246589/2500000000000000000", "0", "-14919271550535589/200000000000000000", "0", "0", "0", "0", "-19809948654996691/100000000000000000", "0", "-119824042544865741/500000000000000000", "0", "413018994883353411/2500000000000000000", "0", "1759167641860369/200000000000000000", "0", "0", "0", "0", "-18978211537079081/100000000000000000", "0", "-105313470516760609/500000000000000000", "961493159435785973/500000000000000000", "0", "0", "0", "0", "-694454008431867/50000000000000000", "0", "-67680799566315303/5000000000000000000", "0", "970148356326451527/500000000000000000", "0", "0", "0", "0", "-48205283905363/400000000000000", "0", "-9294363994898293/5000000000000000000", "-25168529538356993/1000000000000000000", "-1951662207654897/12500000000000000", "-8978136723560967/50000000000000000", "0", "0", "0", "0", "3175290981102371/50000000000000000", "-13148905713023093/50000000000000000", "0", "0", "0", "0", "-23948776350513/195312500000000", "0", "0", "0", "0", "-65229708902555727/500000000000000000", "0", "-28322888053187261/10000000000000000000", "0", "-69963176871336233/500000000000000000", "0", "-794618225339949/2000000000000000000", "82873641820550531/200000000000000000", "0", "81346776913443789/200000000000000000"], ["0", "0", "21362884064663837/50000000000000000000", "0", "-29694873940115177/500000000000000000", "0", "0", "0", "0", "5722021633273551/200000000000000000000", "0", "246914571074591/625000000000000000", "0", "0", "286916783107697/2000000000000000", "0", "-11562448876331803/50000000000000000", "0", "0", "0", "0", "1266664528241943/25000000000000000", "0", "1125509770333867/62500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-7004700272884541/1000000000000000000", "831476673631717/2500000000000000000", "2006664146033333/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "21847262868919457/10000000000000000", "-4938637800828491/10000000000000000", "8978136723560967/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-10635224841258333/100000000000000000", "0", "2127583874257231/2000000000000000000", "0", "0", "0", "-15026737729481019/2000000000000000000", "0", "103925915758271/400000000000000000", "0", "0", "5179925818736431/1000000000000000000", "0", "31630476533527187/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "5073450880811207/50000000000000000000", "0", "1640639648492721/250000000000000000", "0", "0", "0", "0", "-2305793732805889/25000000000000000000", "0", "247634822059891/1250000000000000000", "0", "0", "16738444810443017/10000000000000000000", "0", "6205224084946293/100000000000000000", "0", "0", "0", "0", "456967788584921/125000000000000000", "0", "2064100794688071/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "33654949179745953/10000000000000000000", "-4514431558309437/50000000000000000", "-15121340702309023/100000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-4938637800828491/10000000000000000", "3252485462388599/1000000000000000", "-1966390001480053/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "2535019917538121/250000000000000000", "0", "12667479564726649/10000000000000000000", "0", "0", "0", "1062820432957641/50000000000000000", "0", "1371522531873077/250000000000000000", "0", "0", "2554025945826311/200000000000000000", "0", "1483183662489733/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "32391359895428027/100000000000000000000", "0", "-1057835640173231/25000000000000000", "0", "0", "0", "0", "280566168455807/2000000000000000000", "0", "-1872339458982149/5000000000000000000", "0", "0", "-13633098358397079/1000000000000000000", "0", "771480412174407/4000000000000000", "0", "0", "0", "0", "679161622184289/10000000000000000", "0", "-1492755776447809/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-1726332222895269/25000000000000000", "-4750554268416487/5000000000000000000", "8279556220224823/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "8978136723560967/50000000000000000", "-1966390001480053/10000000000000000", "12834800011210863/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-435523058082521/31250000000000000", "0", "-1554631002096001/1000000000000000000", "0", "0", "0", "-7156270214186591/2500000000000000000", "0", "6759502772873471/10000000000000000000", "0", "0", "-12506432827910857/100000000000000000", "0", "-26006092896375707/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "982949320712801/500000000000000000", "0", "20285433612279603/100000000000000000", "0", "0", "0", "0", "46998920641825623/500000000000000000", "0", "25238310270839091/2000000000000000000", "0", "1091730096742989/100000000000000000", "0", "0", "0", "0", "-23465910609411427/500000000000000000", "0", "53844065620960589/2000000000000000000", "0", "0", "-1332801619934627/12500000000000000", "0", "0", "0", "0", "-2798187967223603/10000000000000000", "0", "3594052448441989/1000000000000000000", "0", "0", "0", "0", "17642230301217901/10000000000000000", "0", "14161444024483109/5000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-5713850547989937/50000000000000000", "0", "-29517379352214611/10000000000000000000", "0", "5092376036990081/10000000000000000000", "0", "0", "7120384896313561/2500000000000000000", "0"], ["-5110367894888597/5000000000000000000", "0", "0", "0", "0", "-3768062585958269/10000000000000000000", "4469278621783319/10000000000000000000", "-200856881605283/312500000000000000", "0", "0", "0", "0", "-2782084441744043/125000000000000000", "0", "0", "0", "0", "-732120588968609/40000000000000000", "-7703195443052493/5000000000000000000", "6153115507314029/1000000000000000000", "0", "0", "0", "0", "597321623834767/250000000000000000", "0", "-961733607330299/50000000000000000", "0", "0", "0", "0", "-10345744965323781/1000000000000000000", "0", "-16686557947641609/500000000000000000", "0", "435518513676467/100000000000000000", "0", "9726848247180997/50000000000000000", "0", "0", "0", "0", "36720275099504611/1000000000000000000", "0", "3084036025308311/500000000000000000", "-694454008431867/50000000000000000", "0", "0", "0", "0", "119501067438993/400000000000000", "0", "-3768145088181713/625000000000000000", "0", "-48205283905363/400000000000000", "0", "0", "0", "0", "17831569019969123/10000000000000000", "0", "39730911224787/100000000000000000", "-14160961350824161/1000000000000000000", "-1641694253382483/625000000000000000", "8756812039904237/1000000000000000000", "0", "0", "0", "0", "-1116943430663059/250000000000000000", "-4953810821728459/500000000000000000", "0", "0", "0", "0", "2275559257850537/500000000000000000", "0", "0", "0", "0", "-460496674802187/20000000000000000", "0", "-25037667958463573/10000000000000000000", "0", "-13730184469990809/100000000000000000", "0", "-49462671273688103/10000000000000000000", "-391714936274011561/5000000000000000000", "0", "-377474166481384439/5000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "8827689587948611/25000000000000000000", "0", "17070172994431477/100000000000000000", "0", "0", "0", "0", "74193678823822713/10000000000000000000", "0", "21482952864343249/250000000000000000", "0", "-1899350792456203/100000000000000000", "0", "0", "0", "0", "-33721005732074847/10000000000000000000", "0", "2604407278380311/250000000000000000", "0", "0", "5838643557141701/500000000000000000", "0", "0", "0", "0", "3594052448441989/1000000000000000000", "0", "-4421371851870009/10000000000000000", "0", "0", "0", "0", "14161444024483109/5000000000000000000", "0", "22531148074944889/10000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "498632298036837/250000000000000000", "0", "-3655071761897523/500000000000000000", "0", "-29479428722552887/500000000000000000", "0", "0", "-7327479058966131/1000000000000000000", "0"], ["-235435930437289/1250000000000000000", "0", "0", "0", "0", "-1791463923460703/40000000000000000000", "-3497526977669699/50000000000000000000", "151201766066947/250000000000000000", "0", "0", "0", "0", "-84668380509697/20000000000000000", "0", "0", "0", "0", "-1803790544095567/500000000000000000", "-3229917893315121/2500000000000000000", "18749330078135517/1000000000000000000", "0", "0", "0", "0", "-151511835186044511/50000000000000000000", "0", "-501381806582411/50000000000000000", "0", "0", "0", "0", "-155916646164836283/10000000000000000000", "0", "-177571984016603/6250000000000000", "0", "-133856456010147289/50000000000000000000", "0", "3542014647202613/25000000000000000", "0", "0", "0", "0", "-115443973073088417/10000000000000000000", "0", "212306009775743/3125000000000000", "-67680799566315303/5000000000000000000", "0", "0", "0", "0", "-3768145088181713/625000000000000000", "0", "4574058342580683/10000000000000000", "0", "-9294363994898293/5000000000000000000", "0", "0", "0", "0", "39730911224787/100000000000000000", "0", "22683834565655563/10000000000000000", "-7306661840270687/2500000000000000000", "-15265627458683423/10000000000000000000", "-804208325628359/500000000000000000", "0", "0", "0", "0", "2958509742073169/1000000000000000000", "-53978348494427/25000000000000000", "0", "0", "0", "0", "1854341226644781/2500000000000000000", "0", "0", "0", "0", "-294069389332947/40000000000000000", "0", "35695916522157/8000000000000000", "0", "-5357205541176327/1000000000000000000", "0", "-12361402280726239/200000000000000000", "-5951987219158011/2000000000000000000", "0", "-20606945337090273/2000000000000000000"], ["7246325447838169/1000000000000000000", "0", "0", "0", "0", "3145804043455167/2000000000000000000000000000000", "5989912170746757/5000000000000000000", "-3623774451694021/10000000000000000000", "0", "0", "0", "0", "7037646365400421/50000000000000000", "0", "0", "0", "0", "-3220892607987593/500000000000000000000000000000000", "-9917835215145611/500000000000000000", "542171370865103/100000000000000000", "0", "0", "0", "0", "3514648346834401/500000000000000000", "0", "15800538482186387/1000000000000000000", "0", "0", "0", "0", "-5626441286270459/100000000000000000", "0", "-9927264409816007/200000000000000000", "0", "3514648346834401/500000000000000000", "0", "15800538482186387/1000000000000000000", "0", "0", "0", "0", "-5626441286270459/100000000000000000", "0", "-9927264409816007/200000000000000000", "-25168529538356993/1000000000000000000", "0", "0", "0", "0", "-14160961350824161/1000000000000000000", "0", "-7306661840270687/2500000000000000000", "0", "-25168529538356993/1000000000000000000", "0", "0", "0", "0", "-14160961350824161/1000000000000000000", "0", "-7306661840270687/2500000000000000000", "4852312879058191/25000000000000000", "1584695379776829/1000000000000000000000000000000000", "-79291622715647/781250000000000000000000000000000", "0", "0", "0", "0", "-2633936073622543/25000000000000000", "2332014721591649/50000000000000000", "0", "0", "0", "0", "1285354976832771/250000000000000000", "0", "0", "0", "0", "2162407596675331/50000000000000000", "0", "-2459547748248843/1000000000000000000", "0", "2162407596675331/50000000000000000", "0", "-2459547748248843/1000000000000000000", "10343274509974079/100000000000000000", "0", "10343274509974079/100000000000000000"], ["1031436779751193/200000000000000000", "0", "0", "0", "0", "-239596486829841/200000000000000000", "6288025071934683/250000000000000000", "475226909156187/312500000000000000", "0", "0", "0", "0", "1179434704251833/100000000000000000", "0", "0", "0", "0", "9917835215145611/500000000000000000", "7192854687326633/20000000000000000", "5448065528785461/500000000000000000", "0", "0", "0", "0", "-12578325236349221/2000000000000000000", "0", "-1849042793713641/500000000000000000", "0", "0", "0", "0", "-755878226893823/200000000000000000", "0", "-12182681311515217/500000000000000000", "0", "-12578325236349221/2000000000000000000", "0", "-1849042793713641/500000000000000000", "0", "0", "0", "0", "-755878226893823/200000000000000000", "0", "-12182681311515217/500000000000000000", "-1951662207654897/12500000000000000", "0", "0", "0", "0", "-1641694253382483/625000000000000000", "0", "-15265627458683423/10000000000000000000", "0", "-1951662207654897/12500000000000000", "0", "0", "0", "0", "-1641694253382483/625000000000000000", "0", "-15265627458683423/10000000000000000000", "1584695379776829/1000000000000000000000000000000000", "2792017652416749/2000000000000000", "-4664029443183299/100000000000000000", "0", "0", "0", "0", "305746189149161/250000000000000000", "11598796330043201/50000000000000000", "0", "0", "0", "0", "-30680208317715187/10000000000000000000", "0", "0", "0", "0", "7002497190607703/500000000000000000", "0", "-15341307523396807/100000000000000000000", "0", "7002497190607703/500000000000000000", "0", "-15341307523396807/100000000000000000000", "-2034567189448317/125000000000000000", "0", "-2034567189448317/125000000000000000"], ["3897435702347921/2000000000000000000", "0", "0", "0", "0", "7247548903387129/20000000000000000000", "-368515574100439/50000000000000000000", "-1000640772470423/500000000000000000", "0", "0", "0", "0", "11019054590150161/100000000000000000", "0", "0", "0", "0", "-5421713708651011/1000000000000000000", "-12751477195141341/1000000000000000000", "-7670350151323919/500000000000000000", "0", "0", "0", "0", "-4067188134014953/5000000000000000000", "0", "153083273298367/3125000000000000", "0", "0", "0", "0", "-5164112472175609/50000000000000000", "0", "-2750864844574057/25000000000000000", "0", "-4067188134014953/5000000000000000000", "0", "153083273298367/3125000000000000", "0", "0", "0", "0", "-5164112472175609/50000000000000000", "0", "-2750864844574057/25000000000000000", "-8978136723560967/50000000000000000", "0", "0", "0", "0", "8756812039904237/1000000000000000000", "0", "-804208325628359/500000000000000000", "0", "-8978136723560967/50000000000000000", "0", "0", "0", "0", "8756812039904237/1000000000000000000", "0", "-804208325628359/500000000000000000", "-79291622715647/781250000000000000000000000000000", "-4664029443183299/100000000000000000", "200991722803529/1000000000000000", "0", "0", "0", "0", "-2673307586399377/10000000000000000", "59922281870537/19531250000000000", "0", "0", "0", "0", "-547407993096681/625000000000000000000000000000", "0", "0", "0", "0", "2541890963620121/62500000000000000", "0", "-162395190221293/40000000000000000", "0", "2541890963620121/62500000000000000", "0", "-162395190221293/40000000000000000", "6273883812790493/500000000000000000", "0", "6273883812790493/500000000000000000"], ["0", "-6663443103813773/5000000000000000000", "0", "1740980752147301/5000000000000000000", "0", "0", "0", "0", "-26011011246864713/1000000000000000000", "0", "593835893773017/1250000000000000000", "0", "0", "-13424983094118903/100000000000000000", "0", "-16181783202731243/500000000000000000", "0", "0", "0", "0", "-33097457840048977/100000000000000000", "0", "-1920709383212383/1000000000000000000", "0", "0", "0", "0", "0", "6101926243553371/100000000000000000", "-514327056126339/200000000000000000", "-2246227250824549/125000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-10635224841258333/100000000000000000", "2535019917538121/250000000000000000", "-435523058082521/31250000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "9324034272340501/5000000000000000", "0", "24595477478267383/10000000000000000000", "0", "0", "0", "-15227979137812047/1000000000000000000", "0", "572496279426613/2500000000000000000", "0", "0", "-5315423378848207/1000000000000000000", "0", "-548558000572843/312500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-6663443103813773/5000000000000000000", "0", "1740980752147301/5000000000000000000", "0", "0", "0", "0", "-26011011246864713/1000000000000000000", "0", "593835893773017/1250000000000000000", "0", "0", "-13424983094118903/100000000000000000", "0", "-16181783202731243/500000000000000000", "0", "0", "0", "0", "-33097457840048977/100000000000000000", "0", "-1920709383212383/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "6101926243553371/100000000000000000", "-514327056126339/200000000000000000", "-2246227250824549/125000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-10635224841258333/100000000000000000", "2535019917538121/250000000000000000", "-435523058082521/31250000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "9324034272340501/5000000000000000", "0", "24595477478267383/10000000000000000000", "0", "0", "0", "-15227979137812047/1000000000000000000", "0", "572496279426613/2500000000000000000", "0", "0", "-5315423378848207/1000000000000000000", "0", "-548558000572843/312500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "-1765449814419237/25000000000000000000", "0", "-1751383578164131/5000000000000000000", "0", "0", "0", "0", "-994992574913623/5000000000000000000", "0", "-11957011308203579/500000000000000000", "0", "0", "-16826557969747/400000000000000", "0", "-720028761857537/50000000000000000", "0", "0", "0", "0", "38968440046307/5000000000000000", "0", "-47264407821005167/100000000000000000", "0", "0", "0", "0", "0", "-482750827408417/25000000000000000", "9827561654820651/500000000000000000", "-529848130788249/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "2127583874257231/2000000000000000000", "12667479564726649/10000000000000000000", "-1554631002096001/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "24595477478267383/10000000000000000000", "0", "16614923496620293/5000000000000000", "0", "0", "0", "-7558543653667717/100000000000000000000", "0", "15053552758989891/1000000000000000000", "0", "0", "232610614294617/40000000000000000", "0", "4561412882698549/200000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-1765449814419237/25000000000000000000", "0", "-1751383578164131/5000000000000000000", "0", "0", "0", "0", "-994992574913623/5000000000000000000", "0", "-11957011308203579/500000000000000000", "0", "0", "-16826557969747/400000000000000", "0", "-720028761857537/50000000000000000", "0", "0", "0", "0", "38968440046307/5000000000000000", "0", "-47264407821005167/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-482750827408417/25000000000000000", "9827561654820651/500000000000000000", "-529848130788249/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "2127583874257231/2000000000000000000", "12667479564726649/10000000000000000000", "-1554631002096001/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "24595477478267383/10000000000000000000", "0", "16614923496620293/5000000000000000", "0", "0", "0", "-7558543653667717/100000000000000000000", "0", "15053552758989891/1000000000000000000", "0", "0", "232610614294617/40000000000000000", "0", "4561412882698549/200000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["-15607101988153977/2000000000000000000", "0", "0", "0", "0", "-8328869294694491/10000000000000000000", "-447280637354743/2000000000000000000", "2247981385483517/100000000000000000", "0", "0", "0", "0", "-734550578060099/1250000000000000", "0", "0", "0", "0", "6695778275776719/100000000000000000", "-15544764503500471/1000000000000000000", "751118046102861/1250000000000000", "0", "0", "0", "0", "-1131583656015627/12500000000000000", "0", "-3682212509261603/25000000000000000", "0", "0", "0", "0", "682768645605241/6250000000000000", "0", "1203247286931603/100000000000000000", "0", "-1131583656015627/12500000000000000", "0", "-3682212509261603/25000000000000000", "0", "0", "0", "0", "682768645605241/6250000000000000", "0", "1203247286931603/100000000000000000", "3175290981102371/50000000000000000", "0", "0", "0", "0", "-1116943430663059/250000000000000000", "0", "2958509742073169/1000000000000000000", "0", "3175290981102371/50000000000000000", "0", "0", "0", "0", "-1116943430663059/250000000000000000", "0", "2958509742073169/1000000000000000000", "-2633936073622543/25000000000000000", "305746189149161/250000000000000000", "-2673307586399377/10000000000000000", "0", "0", "0", "0", "7426157986594333/5000000000000000", "-1012206875170533/1250000000000000000", "0", "0", "0", "0", "-6089789969308853/500000000000000000", "0", "0", "0", "0", "-101131364667983/156250000000000", "0", "-387764771756437/31250000000000000", "0", "-101131364667983/156250000000000", "0", "-387764771756437/31250000000000000", "-200352032547701/625000000000000", "0", "-200352032547701/625000000000000"], ["9030119477690631/2500000000000000000", "0", "0", "0", "0", "-15133557978184657/10000000000000000000", "21821162629543967/500000000000000000", "2014150041918949/5000000000000000000", "0", "0", "0", "0", "-3562231832501797/50000000000000000", "0", "0", "0", "0", "9276730687852177/5000000000000000000", "73166448748147/125000000000000", "391128454278531/12500000000000000", "0", "0", "0", "0", "-13362661033504471/1000000000000000000", "0", "11013242607063893/10000000000000000000", "0", "0", "0", "0", "-1084714186899933/50000000000000000", "0", "-5403495440920951/100000000000000000", "0", "-13362661033504471/1000000000000000000", "0", "11013242607063893/10000000000000000000", "0", "0", "0", "0", "-1084714186899933/50000000000000000", "0", "-5403495440920951/100000000000000000", "-13148905713023093/50000000000000000", "0", "0", "0", "0", "-4953810821728459/500000000000000000", "0", "-53978348494427/25000000000000000", "0", "-13148905713023093/50000000000000000", "0", "0", "0", "0", "-4953810821728459/500000000000000000", "0", "-53978348494427/25000000000000000", "2332014721591649/50000000000000000", "11598796330043201/50000000000000000", "59922281870537/19531250000000000", "0", "0", "0", "0", "-1012206875170533/1250000000000000000", "10078913573882957/10000000000000000", "0", "0", "0", "0", "-14219884735860697/100000000000000000000000000000000", "0", "0", "0", "0", "-44564024509949/20000000000000000", "0", "-21249339709249/15625000000000000", "0", "-44564024509949/20000000000000000", "0", "-21249339709249/15625000000000000", "-985926214129663/20000000000000000", "0", "-985926214129663/20000000000000000"], ["0", "-640276129422997/6250000000000000000", "0", "-886740282165241/2500000000000000000", "0", "0", "0", "0", "23748229796271697/10000000000000000000", "0", "-14264129640617767/100000000000000000000", "0", "0", "-7079405770916463/500000000000000000", "0", "-10575516100344343/5000000000000000000", "0", "0", "0", "0", "3945489694817997/5000000000000000000", "0", "5700942532155183/10000000000000000000", "0", "0", "0", "0", "0", "635102641510081/100000000000000000", "14201599649936279/250000000000000000", "-869894032787299/250000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-15026737729481019/2000000000000000000", "1062820432957641/50000000000000000", "-7156270214186591/2500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-15227979137812047/1000000000000000000", "0", "-7558543653667717/100000000000000000000", "0", "0", "0", "10236984101671107/10000000000000000", "0", "7466817520535617/1250000000000000000", "0", "0", "7594916814084691/2500000000000000000", "0", "-5336686977277079/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-640276129422997/6250000000000000000", "0", "-886740282165241/2500000000000000000", "0", "0", "0", "0", "23748229796271697/10000000000000000000", "0", "-14264129640617767/100000000000000000000", "0", "0", "-7079405770916463/500000000000000000", "0", "-10575516100344343/5000000000000000000", "0", "0", "0", "0", "3945489694817997/5000000000000000000", "0", "5700942532155183/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "635102641510081/100000000000000000", "14201599649936279/250000000000000000", "-869894032787299/250000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-15026737729481019/2000000000000000000", "1062820432957641/50000000000000000", "-7156270214186591/2500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-15227979137812047/1000000000000000000", "0", "-7558543653667717/100000000000000000000", "0", "0", "0", "10236984101671107/10000000000000000", "0", "7466817520535617/1250000000000000000", "0", "0", "7594916814084691/2500000000000000000", "0", "-5336686977277079/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "-9380336825089731/100000000000000000000", "0", "-3203932952362961/25000000000000000000", "0", "0", "0", "0", "35459791082751/97656250000000000", "0", "588857500997383/125000000000000000", "0", "0", "8996515176374991/2000000000000000000", "0", "-772133637362023/1000000000000000000", "0", "0", "0", "0", "17633936372443877/50000000000000000000", "0", "94939139328791/31250000000000000", "0", "0", "0", "0", "0", "4710239313389127/1000000000000000000", "193688281163221/5000000000000000", "-6586685738850409/2500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "103925915758271/400000000000000000", "1371522531873077/250000000000000000", "6759502772873471/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "572496279426613/2500000000000000000", "0", "15053552758989891/1000000000000000000", "0", "0", "0", "7466817520535617/1250000000000000000", "0", "57978668197739/31250000000000", "0", "0", "18936264391196441/10000000000000000000", "0", "2505303810330979/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-9380336825089731/100000000000000000000", "0", "-3203932952362961/25000000000000000000", "0", "0", "0", "0", "35459791082751/97656250000000000", "0", "588857500997383/125000000000000000", "0", "0", "8996515176374991/2000000000000000000", "0", "-772133637362023/1000000000000000000", "0", "0", "0", "0", "17633936372443877/50000000000000000000", "0", "94939139328791/31250000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "4710239313389127/1000000000000000000", "193688281163221/5000000000000000", "-6586685738850409/2500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "103925915758271/400000000000000000", "1371522531873077/250000000000000000", "6759502772873471/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "572496279426613/2500000000000000000", "0", "15053552758989891/1000000000000000000", "0", "0", "0", "7466817520535617/1250000000000000000", "0", "57978668197739/31250000000000", "0", "0", "18936264391196441/10000000000000000000", "0", "2505303810330979/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["-12537165041721287/10000000000000000000", "0", "0", "0", "0", "5003203862320527/2500000000000000000", "-4028300083860331/10000000000000000000", "-8195204385584881/100000000000000000000000000000", "0", "0", "0", "0", "-6609286643788799/200000000000000000", "0", "0", "0", "0", "767035015132401/50000000000000000", "-625805526845649/20000000000000000", "126867822561531/125000000000000000000000000000", "0", "0", "0", "0", "-11470855916356751/1000000000000000000", "0", "516281989077081/1000000000000000000", "0", "0", "0", "0", "-2174964683899811/250000000000000000", "0", "-919148509766393/200000000000000000", "0", "-11470855916356751/1000000000000000000", "0", "516281989077081/1000000000000000000", "0", "0", "0", "0", "-2174964683899811/250000000000000000", "0", "-919148509766393/200000000000000000", "-23948776350513/195312500000000", "0", "0", "0", "0", "2275559257850537/500000000000000000", "0", "1854341226644781/2500000000000000000", "0", "-23948776350513/195312500000000", "0", "0", "0", "0", "2275559257850537/500000000000000000", "0", "1854341226644781/2500000000000000000", "1285354976832771/250000000000000000", "-30680208317715187/10000000000000000000", "-547407993096681/625000000000000000000000000000", "0", "0", "0", "0", "-6089789969308853/500000000000000000", "-14219884735860697/100000000000000000000000000000000", "0", "0", "0", "0", "3436409491171847/200000000000000000", "0", "0", "0", "0", "949428377640671/250000000000000000", "0", "-29992611210879/7812500000000000", "0", "949428377640671/250000000000000000", "0", "-29992611210879/7812500000000000", "-8194714384159271/250000000000000000", "0", "-8194714384159271/250000000000000000"], ["0", "-1631076069822383/625000000000000000", "0", "1004917873817989/2000000000000000000", "0", "0", "0", "0", "-2847731174095001/50000000000000000", "0", "1160816892598059/625000000000000000", "0", "0", "-9588211546679193/100000000000000000", "0", "-3703463886287147/50000000000000000", "0", "0", "0", "0", "-822804362075121/1000000000000000", "0", "2802542225473771/250000000000000000", "0", "0", "0", "0", "0", "6062603372505429/50000000000000000", "1258692993457393/50000000000000000", "13454708308428431/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "5179925818736431/1000000000000000000", "2554025945826311/200000000000000000", "-12506432827910857/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-5315423378848207/1000000000000000000", "0", "232610614294617/40000000000000000", "0", "0", "0", "7594916814084691/2500000000000000000", "0", "18936264391196441/10000000000000000000", "0", "0", "4921397516037589/2500000000000000", "0", "479881779321301/125000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-1631076069822383/625000000000000000", "0", "1004917873817989/2000000000000000000", "0", "0", "0", "0", "-2847731174095001/50000000000000000", "0", "1160816892598059/625000000000000000", "0", "0", "-9588211546679193/100000000000000000", "0", "-3703463886287147/50000000000000000", "0", "0", "0", "0", "-822804362075121/1000000000000000", "0", "2802542225473771/250000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "6062603372505429/50000000000000000", "1258692993457393/50000000000000000", "13454708308428431/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "5179925818736431/1000000000000000000", "2554025945826311/200000000000000000", "-12506432827910857/100000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-5315423378848207/1000000000000000000", "0", "232610614294617/40000000000000000", "0", "0", "0", "7594916814084691/2500000000000000000", "0", "18936264391196441/10000000000000000000", "0", "0", "4921397516037589/2500000000000000", "0", "479881779321301/125000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "-431386249263881/1000000000000000000", "0", "-1151695862356711/5000000000000000000", "0", "0", "0", "0", "-14526267007401237/10000000000000000000", "0", "-2389352440352793/40000000000000000", "0", "0", "-3013374775973161/500000000000000000", "0", "-157638185252399/10000000000000000", "0", "0", "0", "0", "8172323602735017/500000000000000000", "0", "-2322085479401933/2500000000000000", "0", "0", "0", "0", "0", "12063155639872723/100000000000000000", "2266785148189987/40000000000000000", "-3217530629829241/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "31630476533527187/10000000000000000000", "1483183662489733/1000000000000000000", "-26006092896375707/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-548558000572843/312500000000000000", "0", "4561412882698549/200000000000000000", "0", "0", "0", "-5336686977277079/10000000000000000000", "0", "2505303810330979/50000000000000000", "0", "0", "479881779321301/125000000000000000", "0", "1810129589848931/500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["0", "0", "-431386249263881/1000000000000000000", "0", "-1151695862356711/5000000000000000000", "0", "0", "0", "0", "-14526267007401237/10000000000000000000", "0", "-2389352440352793/40000000000000000", "0", "0", "-3013374775973161/500000000000000000", "0", "-157638185252399/10000000000000000", "0", "0", "0", "0", "8172323602735017/500000000000000000", "0", "-2322085479401933/2500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "12063155639872723/100000000000000000", "2266785148189987/40000000000000000", "-3217530629829241/50000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "31630476533527187/10000000000000000000", "1483183662489733/1000000000000000000", "-26006092896375707/10000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "-548558000572843/312500000000000000", "0", "4561412882698549/200000000000000000", "0", "0", "0", "-5336686977277079/10000000000000000000", "0", "2505303810330979/50000000000000000", "0", "0", "479881779321301/125000000000000000", "0", "1810129589848931/500000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"], ["1108063619181617/250000000000000000", "0", "0", "0", "0", "845898944297749/500000000000000000", "-21511826609498133/10000000000000000000", "-114593945400291/12500000000000000", "0", "0", "0", "0", "2950573817278729/10000000000000000", "0", "0", "0", "0", "-1195324234045113/12500000000000000", "14755666564536873/1000000000000000000", "-3634216647923437/10000000000000000", "0", "0", "0", "0", "317668711093284543/10000000000000000000", "0", "41930538929290019/200000000000000000", "0", "0", "0", "0", "-3225890646475091/20000000000000000", "0", "-21138241732831779/250000000000000000", "0", "338365677921579657/10000000000000000000", "0", "58660958192955513/200000000000000000", "0", "0", "0", "0", "-2779333405255821/20000000000000000", "0", "-16563963388295653/125000000000000000", "-69963176871336233/500000000000000000", "0", "0", "0", "0", "-13730184469990809/100000000000000000", "0", "-5357205541176327/1000000000000000000", "0", "-65229708902555727/500000000000000000", "0", "0", "0", "0", "-460496674802187/20000000000000000", "0", "-294069389332947/40000000000000000", "2162407596675331/50000000000000000", "7002497190607703/500000000000000000", "2541890963620121/62500000000000000", "0", "0", "0", "0", "-101131364667983/156250000000000", "-44564024509949/20000000000000000", "0", "0", "0", "0", "949428377640671/250000000000000000", "0", "0", "0", "0", "17280560437555623/10000000000000000", "0", "804377334919423/125000000000000000", "0", "4438692007877863/10000000000000000", "0", "105662828522313/10000000000000000", "342750495741746027/1000000000000000000", "0", "325885242398096873/1000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-10348483414147557/2500000000000000000", "0", "-8365209631832747/100000000000000000", "0", "0", "0", "0", "-44655724121927/2000000000000000", "0", "11989685043759527/250000000000000000", "0", "-8365209631832747/100000000000000000", "0", "0", "0", "0", "-44655724121927/2000000000000000", "0", "11989685043759527/250000000000000000", "0", "0", "-2366733984390253/125000000000000000", "0", "0", "0", "0", "-5713850547989937/50000000000000000", "0", "498632298036837/250000000000000000", "0", "0", "0", "0", "-5713850547989937/50000000000000000", "0", "498632298036837/250000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "40130838842743/15625000000000", "0", "-1032816043218979/250000000000000000", "0", "-1032816043218979/250000000000000000", "0", "0", "8432626671824577/250000000000000000", "0"], ["-1085522675942971/2000000000000000000", "0", "0", "0", "0", "-552140400071381/2000000000000000000", "-5511674107029813/25000000000000000000", "-505850409270949/1250000000000000000", "0", "0", "0", "0", "-5082067315356649/1000000000000000000", "0", "0", "0", "0", "-5872978626049017/1000000000000000000", "-4613864903321979/5000000000000000000", "-6888704026841279/250000000000000000", "0", "0", "0", "0", "4870935710858437/5000000000000000000", "0", "5376325256692217/1000000000000000000", "0", "0", "0", "0", "-17581758658024917/500000000000000000", "0", "40985352009811077/500000000000000000", "0", "1570106618940407/625000000000000000", "0", "-4709986447454563/200000000000000000", "0", "0", "0", "0", "14849087175785957/500000000000000000", "0", "-8348064212953707/500000000000000000", "-794618225339949/2000000000000000000", "0", "0", "0", "0", "-49462671273688103/10000000000000000000", "0", "-12361402280726239/200000000000000000", "0", "-28322888053187261/10000000000000000000", "0", "0", "0", "0", "-25037667958463573/10000000000000000000", "0", "35695916522157/8000000000000000", "-2459547748248843/1000000000000000000", "-15341307523396807/100000000000000000000", "-162395190221293/40000000000000000", "0", "0", "0", "0", "-387764771756437/31250000000000000", "-21249339709249/15625000000000000", "0", "0", "0", "0", "-29992611210879/7812500000000000", "0", "0", "0", "0", "804377334919423/125000000000000000", "0", "28641841914579827/10000000000000000", "0", "105662828522313/10000000000000000", "0", "841922792313339/10000000000000000", "804377334919423/125000000000000000", "0", "421532641221/100000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-7689917240664819/5000000000000000000", "0", "743127370266019/250000000000000000", "0", "0", "0", "0", "-1941422863165251/25000000000000000", "0", "88708938417320801/2000000000000000000", "0", "6488437003225239/250000000000000000", "0", "0", "0", "0", "3198805714747073/250000000000000000", "0", "21724945294747667/400000000000000000", "0", "0", "6087449231621879/2500000000000000000", "0", "0", "0", "0", "5092376036990081/10000000000000000000", "0", "-29479428722552887/500000000000000000", "0", "0", "0", "0", "-29517379352214611/10000000000000000000", "0", "-3655071761897523/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-1032816043218979/250000000000000000", "0", "3622393372681601/1250000000000000", "0", "-14740348239829/125000000000000", "0", "0", "3215401676471587/500000000000000000", "0"], ["1108063619181617/250000000000000000", "0", "0", "0", "0", "845898944297749/500000000000000000", "-21511826609498133/10000000000000000000", "-114593945400291/12500000000000000", "0", "0", "0", "0", "2950573817278729/10000000000000000", "0", "0", "0", "0", "-1195324234045113/12500000000000000", "14755666564536873/1000000000000000000", "-3634216647923437/10000000000000000", "0", "0", "0", "0", "338365677921579657/10000000000000000000", "0", "58660958192955513/200000000000000000", "0", "0", "0", "0", "-2779333405255821/20000000000000000", "0", "-16563963388295653/125000000000000000", "0", "317668711093284543/10000000000000000000", "0", "41930538929290019/200000000000000000", "0", "0", "0", "0", "-3225890646475091/20000000000000000", "0", "-21138241732831779/250000000000000000", "-65229708902555727/500000000000000000", "0", "0", "0", "0", "-460496674802187/20000000000000000", "0", "-294069389332947/40000000000000000", "0", "-69963176871336233/500000000000000000", "0", "0", "0", "0", "-13730184469990809/100000000000000000", "0", "-5357205541176327/1000000000000000000", "2162407596675331/50000000000000000", "7002497190607703/500000000000000000", "2541890963620121/62500000000000000", "0", "0", "0", "0", "-101131364667983/156250000000000", "-44564024509949/20000000000000000", "0", "0", "0", "0", "949428377640671/250000000000000000", "0", "0", "0", "0", "4438692007877863/10000000000000000", "0", "105662828522313/10000000000000000", "0", "17280560437555623/10000000000000000", "0", "804377334919423/125000000000000000", "325885242398096873/1000000000000000000", "0", "342750495741746027/1000000000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-7689917240664819/5000000000000000000", "0", "6488437003225239/250000000000000000", "0", "0", "0", "0", "3198805714747073/250000000000000000", "0", "21724945294747667/400000000000000000", "0", "743127370266019/250000000000000000", "0", "0", "0", "0", "-1941422863165251/25000000000000000", "0", "88708938417320801/2000000000000000000", "0", "0", "6087449231621879/2500000000000000000", "0", "0", "0", "0", "-29517379352214611/10000000000000000000", "0", "-3655071761897523/500000000000000000", "0", "0", "0", "0", "5092376036990081/10000000000000000000", "0", "-29479428722552887/500000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-1032816043218979/250000000000000000", "0", "-14740348239829/125000000000000", "0", "3622393372681601/1250000000000000", "0", "0", "3215401676471587/500000000000000000", "0"], ["-1085522675942971/2000000000000000000", "0", "0", "0", "0", "-552140400071381/2000000000000000000", "-5511674107029813/25000000000000000000", "-505850409270949/1250000000000000000", "0", "0", "0", "0", "-5082067315356649/1000000000000000000", "0", "0", "0", "0", "-5872978626049017/1000000000000000000", "-4613864903321979/5000000000000000000", "-6888704026841279/250000000000000000", "0", "0", "0", "0", "1570106618940407/625000000000000000", "0", "-4709986447454563/200000000000000000", "0", "0", "0", "0", "14849087175785957/500000000000000000", "0", "-8348064212953707/500000000000000000", "0", "4870935710858437/5000000000000000000", "0", "5376325256692217/1000000000000000000", "0", "0", "0", "0", "-17581758658024917/500000000000000000", "0", "40985352009811077/500000000000000000", "-28322888053187261/10000000000000000000", "0", "0", "0", "0", "-25037667958463573/10000000000000000000", "0", "35695916522157/8000000000000000", "0", "-794618225339949/2000000000000000000", "0", "0", "0", "0", "-49462671273688103/10000000000000000000", "0", "-12361402280726239/200000000000000000", "-2459547748248843/1000000000000000000", "-15341307523396807/100000000000000000000", "-162395190221293/40000000000000000", "0", "0", "0", "0", "-387764771756437/31250000000000000", "-21249339709249/15625000000000000", "0", "0", "0", "0", "-29992611210879/7812500000000000", "0", "0", "0", "0", "105662828522313/10000000000000000", "0", "841922792313339/10000000000000000", "0", "804377334919423/125000000000000000", "0", "28641841914579827/10000000000000000", "421532641221/100000000000000000", "0", "804377334919423/125000000000000000"], ["1742810892083541/100000000000000000", "0", "0", "0", "0", "-1012976854655187/2500000000000000000", "-4487219689301709/1000000000000000000", "-12776656210207/2000000000000000", "0", "0", "0", "0", "4655719419579417/10000000000000000", "0", "0", "0", "0", "575544513574411/12500000000000000", "3126678011244791/250000000000000000", "-2573918351066917/10000000000000000", "0", "0", "0", "0", "306878460743517801/5000000000000000000", "0", "17843504661771697/100000000000000000", "0", "0", "0", "0", "-243265236343376677/1000000000000000000", "0", "-598582421236884687/5000000000000000000", "0", "313291329983939249/5000000000000000000", "0", "23595534063243351/100000000000000000", "0", "0", "0", "0", "-205649001532414923/1000000000000000000", "0", "-587739132810662913/5000000000000000000", "81346776913443789/200000000000000000", "0", "0", "0", "0", "-377474166481384439/5000000000000000000", "0", "-20606945337090273/2000000000000000000", "0", "82873641820550531/200000000000000000", "0", "0", "0", "0", "-391714936274011561/5000000000000000000", "0", "-5951987219158011/2000000000000000000", "10343274509974079/100000000000000000", "-2034567189448317/125000000000000000", "6273883812790493/500000000000000000", "0", "0", "0", "0", "-200352032547701/625000000000000", "-985926214129663/20000000000000000", "0", "0", "0", "0", "-8194714384159271/250000000000000000", "0", "0", "0", "0", "342750495741746027/1000000000000000000", "0", "804377334919423/125000000000000000", "0", "325885242398096873/1000000000000000000", "0", "421532641221/100000000000000000", "18216291391859127/10000000000000000", "0", "296463637676737/400000000000000"], ["0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-801608655052681/312500000000000000", "0", "-2876014700735827/50000000000000000", "0", "0", "0", "0", "-18808117405480877/500000000000000000", "0", "-5421644213110887/2500000000000000000", "0", "-2876014700735827/50000000000000000", "0", "0", "0", "0", "-18808117405480877/500000000000000000", "0", "-5421644213110887/2500000000000000000", "0", "0", "-763432453553371/50000000000000000", "0", "0", "0", "0", "7120384896313561/2500000000000000000", "0", "-7327479058966131/1000000000000000000", "0", "0", "0", "0", "7120384896313561/2500000000000000000", "0", "-7327479058966131/1000000000000000000", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "8432626671824577/250000000000000000", "0", "3215401676471587/500000000000000000", "0", "3215401676471587/500000000000000000", "0", "0", "5402350224970351/2500000000000000", "0"], ["1742810892083541/100000000000000000", "0", "0", "0", "0", "-1012976854655187/2500000000000000000", "-4487219689301709/1000000000000000000", "-12776656210207/2000000000000000", "0", "0", "0", "0", "4655719419579417/10000000000000000", "0", "0", "0", "0", "575544513574411/12500000000000000", "3126678011244791/250000000000000000", "-2573918351066917/10000000000000000", "0", "0", "0", "0", "313291329983939249/5000000000000000000", "0", "23595534063243351/100000000000000000", "0", "0", "0", "0", "-205649001532414923/1000000000000000000", "0", "-587739132810662913/5000000000000000000", "0", "306878460743517801/5000000000000000000", "0", "17843504661771697/100000000000000000", "0", "0", "0", "0", "-243265236343376677/1000000000000000000", "0", "-598582421236884687/5000000000000000000", "82873641820550531/200000000000000000", "0", "0", "0", "0", "-391714936274011561/5000000000000000000", "0", "-5951987219158011/2000000000000000000", "0", "81346776913443789/200000000000000000", "0", "0", "0", "0", "-377474166481384439/5000000000000000000", "0", "-20606945337090273/2000000000000000000", "10343274509974079/100000000000000000", "-2034567189448317/125000000000000000", "6273883812790493/500000000000000000", "0", "0", "0", "0", "-200352032547701/625000000000000", "-985926214129663/20000000000000000", "0", "0", "0", "0", "-8194714384159271/250000000000000000", "0", "0", "0", "0", "325885242398096873/1000000000000000000", "0", "421532641221/100000000000000000", "0", "342750495741746027/1000000000000000000", "0", "804377334919423/125000000000000000", "296463637676737/400000000000000", "0", "18216291391859127/10000000000000000"]], "mu": "1/10000000"}}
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

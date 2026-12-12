"""Rational enclosure for the nearest-neighbor simple cubic Ising model.

Both verifiers precede the witness data. See README.md for the two proofs.
"""
import json
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import product, permutations, combinations
from math import comb, factorial, lcm, isqrt

import numpy as np


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Poly:
    """Sparse integer polynomials in r,s,z in that order."""

    def __init__(self, value):
        if isinstance(value, int):
            value = {(0, 0, 0): value}
        self.t = {i: a for i, a in value.items() if a}

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly(other)
        out = self.t.copy()
        for i, a in other.t.items():
            out[i] = out.get(i, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({i: other*a for i, a in self.t.items()})
        out = defaultdict(int)
        for (i, j, k), a in self.t.items():
            for (p, q, h), b in other.t.items():
                out[i+p, j+q, k+h] += a*b
        return Poly(out)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)

    def __rsub__(self, other):
        return other + self*(-1)

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out = out*self
        return out

    def quotient(self):
        """Exact division by s-r, canceling in descending powers of s."""
        out = defaultdict(int)
        for (i, j, k), a in self.t.items():
            for h in range(j):
                out[i+h, j-h-1, k] += a
        q = Poly(out)
        require(not (q*(s-r)-self).t, "nonzero remainder")
        return q

    def table(self):
        require(all(k % 2 == 0 for i, j, k in self.t), "transverse symmetry")
        a, b, c = [max(u) for u in zip(*self.t)]
        out = np.zeros((a+1, b+1, c//2+1), dtype=object)
        for (i, j, k), v in self.t.items():
            out[i, j, k//2] = v
        return out


r = Poly({(1, 0, 0): 1})
s = Poly({(0, 1, 0): 1})
z = Poly({(0, 0, 1): 1})


@cache
def transform_numerator(i):
    # Q(r)=r^i. Clear the denominators of the tangent-line test and
    # cancel the double root at s=r exactly.
    deriv = i*r**(i-1) if i else Poly(0)
    a = s*(1+s)*(1-r)*r**i - (1+r)*s*(1-s)*s**i
    b = (1-r*r)*deriv - 2*r**i
    p = (1-r*r)*(1+r)*a + r*(s-r)*(1-r*s)*(1+s)*b
    return p.quotient().quotient()


def chebyshev(x, d):
    # Entries are (4r)^j times T_j(x/(4r)).
    u = [Poly(1), x]
    for _ in range(2, d+1):
        u.append(2*x*u[-1] - (4*r)**2*u[-2])
    return u


def polynomial(coefficients, small):
    d = max(j+k for i, j, k in coefficients)
    mid = 6*r - 1 - r*r
    half = (1-r)**2 if small else 10*r - 1 - r*r
    left = chebyshev(mid + half*z, d)
    right = chebyshev(mid - half*z, d)
    by_order = defaultdict(lambda: Poly(0))
    for (i, j, k), a in coefficients.items():
        by_order[i] += a * (4*r)**(d-j-k)*left[j]*right[k]
    return sum(transform_numerator(i)*q for i, q in by_order.items()).table()


def bernstein_axis(p, axis, a=0, b=1, den=1):
    """Power to Bernstein basis on [a/den,b/den], up to a positive factor."""
    q = np.moveaxis(p, axis, 0)
    n = len(q)-1
    common = lcm(*(comb(n, i) for i in range(n+1)))
    matrix = np.zeros((n+1, n+1), dtype=object)
    for i, j in product(range(n+1), repeat=2):
        v = sum(comb(j, k)*comb(n-j, i-k)*a**(j-k)*b**k
                for k in range(min(i, j)+1))
        matrix[i, j] = v*den**(n-j)*(common // comb(n, i))
    return np.moveaxis((matrix @ q.reshape(n+1, -1)).reshape(q.shape), 0, axis)


def halves(p, axis):
    """Midpoint subdivision, scaled by a positive power of two."""
    a = np.moveaxis(p, axis, 0)
    left, right = np.empty_like(a), np.empty_like(a)
    for j in range(len(a)):
        scale = 1 << (len(a)-1)
        left[j] = a[0]*scale
        right[-1-j] = a[-1]*scale
        a = a[1:] + a[:-1]
    return np.moveaxis(left, 0, axis), np.moveaxis(right, 0, axis)


def splits(p):
    stack = [(p, 0)]
    count, depth = 0, 0
    while stack:
        q, level = stack.pop()
        index = tuple(map(int, np.unravel_index(q.argmin(), q.shape)))
        if q[index] > 0:
            count += 1
            depth = max(depth, level)
            continue
        scores = []
        for j, k in enumerate(index):
            n = q.shape[j]-1
            if k in (0, n):
                continue
            left, right = list(index), list(index)
            left[j] -= 1
            right[j] += 1
            diff = q[tuple(left)] + q[tuple(right)] - 2*q[index]
            scores.append((k*(n-k)*diff, j))
        require(scores and level < 80, "failed polynomial bound")
        for child in halves(q, max(scores)[1]):
            stack.append((child, level+1))
    return count, depth


def nonnegative(coefficients):
    den = 10**12
    lo = 5*den - isqrt(24*den**2) - 1
    mid = 3*den - isqrt(8*den**2)
    for small, a, b in [(False, lo, mid), (True, mid-1, den)]:
        q = polynomial(coefficients, small)
        q = bernstein_axis(q, 0, a, b, den)
        q = bernstein_axis(bernstein_axis(q, 1), 2)
        print("Positive Bernstein boxes and maximum depth", *splits(q), flush=True)


# Lattice Green integrals. The two parts meet at T=98.
T = 98
M = 384
B = 18
GRID = 10**17


def times(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i+j] += x*y
    return out


@cache
def negative_exp(n):
    # Bounds for exp(-n) with integer n >= 1.
    m = 4*n + 160
    d = factorial(m)
    power = d
    total = d
    for j in range(1, m+1):
        power = (power*n)//j
        total += power
    require(2*n < m+1, "exponential tail")
    return Fraction(d, total + power), Fraction(d, total)


def pi32():
    def atan_bounds(q):
        a = sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(24))
        return a, a + Fraction(1, 49*q**49)
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    size = 10**28
    r = isqrt(int(lo**3 * size**2))
    t = isqrt(int(hi**3 * size**2))
    return Fraction(r, size), Fraction(t+1, size)


@cache
def series_terms(n):
    # Coefficient in units (t/2)^k/k!.
    return [comb(k, (k-n)//2) if k >= n and (k-n) % 2 == 0 else 0
            for k in range(M+1)]


@cache
def short_product(d):
    if len(d) == 1:
        return series_terms(d[0])
    x, y = short_product(d[:-1]), series_terms(d[-1])
    out = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[i+j] += a*b*comb(i+j, i)
    return out


@cache
def integration_data():
    m = 3*M
    den = factorial(m)
    value = term = den
    E = [den]
    for k in range(1, m+1):
        term = (term*(3*T))//k
        value += term
        E.append(value)
    return den, E


def short_time(d):
    den, E = integration_data()
    a = b = 0
    table = short_product(d)
    for c, e in zip(table, E):
        a = 6*a+c
        b = 6*b+c*e
    u, v = negative_exp(3*T)
    scale = 3 * 6**(len(table)-1)
    # I_n(t) <= exp(t) and its omitted series is bounded by the
    # tail of the ordinary exponential on [0,T].
    require(2*T < M+1, "series length")
    error = 6*T*Fraction(T**M, factorial(M))
    return (a-v*b/den)/scale, (a-u*b/den)/scale + error


@cache
def large_coeff(n):
    # T_n(1-u) from the Chebyshev recurrence.
    a, b = [1], [1, -1]
    for _ in range(n):
        c = times([2, -2], b)
        for i, w in enumerate(a):
            c[i] -= w
        a, b = b, c
    half = [Fraction(comb(2*j, j), 8**j) for j in range(B)]
    poly = times(a, half)

    def moment(j):
        return Fraction(factorial(2*j), 4**j*factorial(j))
    v = [w * moment(j) for j, w in enumerate(poly)]
    # Uniform bound on the error in sqrt(2*pi*t) exp(-t) I_n(t).
    x = 2*moment(B)/(2*T)**B
    y = 3*T*negative_exp(T)[1]
    z = 2*negative_exp(T//2)[1] * sum(abs(w)*Fraction(2, T)**j for j, w in enumerate(v))
    return v, x+y+z


def long_time(d):
    coeff = [1]
    norm, err = 1, 0
    for n in d:
        v, e = large_coeff(n)
        coeff = times(coeff, v)
        upper = sum(abs(w)/T**j for j, w in enumerate(v))
        err = err*(upper+e) + norm*e
        norm *= upper
    u = sum(w/((2*j+1)*T**j) for j, w in enumerate(coeff))
    lo, hi = pi32()
    require(u > err and 2*T == 14**2, "large time integral")
    return (u-err)/(14*hi), (u+err)/(14*lo)


def green(d):
    a, b = short_time(tuple(sorted(d)))
    c, e = long_time(d)
    i = ((a+c)*GRID)//1
    j = -((-(b+e)*GRID)//1)
    require(0 < i < j <= i+3, "Green function enclosure")
    return i, j


# Finite spin calculations. Bits 0 to 6 refer to the central star.
SCALE = 10**12
GRAM_SCALE = 1024
CORE = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (-1, 0, 0), (0, -1, 0), (0, 0, -1)]
SHELL = [v for v in product(range(-2, 3), repeat=3) if sum(map(abs, v)) == 2]
SITES = CORE + SHELL


def select(x, indices):
    return sum(((x >> i) & 1) << j for j, i in enumerate(indices))


def place(x, indices):
    return sum(((x >> j) & 1) << i for j, i in enumerate(indices))


def parity(x, mask):
    return 1-2*((x & mask).bit_count() & 1)


def group():
    for order in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            yield [SITES.index(tuple(x[j]*s for j, s in zip(order, signs)))
                   for x in SITES]


def front(diag):
    def height(v):
        x, y, z = v
        return x-y if diag else x

    def reflect(v):
        x, y, z = v
        return (y, x, z) if diag else (-x, y, z)

    require(set(map(reflect, CORE)) == set(CORE), "core symmetry")
    left = [i for i, v in enumerate(SHELL) if height(v) > 0]
    right = [SHELL.index(reflect(SHELL[i])) for i in left]
    fixed = [i for i, v in enumerate(SHELL) if not height(v)]
    require(sorted(left+right+fixed) == list(range(18)), "reflected shell")
    return left, right, fixed


def gram_indices(left, right, fixed, h):
    # Index the independent entries of a symmetric matrix invariant under
    # the signed symmetries preserving the prescribed plane assignment.
    n = 1 << len(left)
    transforms = set()
    for p in group():
        g = [i-7 for i in p[7:]]
        if set(g[i] for i in left) != set(left) or set(g[i] for i in fixed) != set(fixed):
            continue
        perm = [left.index(g[i]) for i in left]
        if [right.index(g[i]) for i in right] != perm:
            continue
        t = select(h, [fixed.index(g[i]) for i in fixed])
        for flip in (0, 1):
            if t ^ (flip*((1 << len(fixed))-1)) == h:
                transforms.add(tuple(select(i, perm) ^ (flip*(n-1)) for i in range(n)))
    ind = [[-1]*n for _ in range(n)]
    count = 0
    for i in range(n):
        for j in range(i+1):
            if ind[i][j] < 0:
                for p in transforms:
                    a, b = p[i], p[j]
                    ind[a][b] = ind[b][a] = count
                count += 1
    require(all(0 <= j < count for row in ind for j in row), "matrix indexing")
    return ind, count


def positive(matrix):
    # Verify a slightly smaller Schur complement at each step.
    n = len(matrix)
    require(all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i)),
            "matrix symmetry")
    a = [[x*10**24 for x in row] for row in matrix]
    for k in range(n):
        pivot = a[k][k]
        require(pivot > 0, "positive pivot")
        for i in range(k+1, n):
            row = a[i]
            w = row[k]
            for j in range(k+1, i+1):
                row[j] -= (w*a[j][k])//pivot
            row[i] -= n-k-1


def reflection_table():
    out = [0]*(1 << 18)
    for diag, h, encoded in GRAMS:
        require(diag in (0, 1), "reflection label")
        left, right, fixed = front(diag)
        require(0 <= h < 1 << len(fixed), "fixed plane assignment")
        ind, count = gram_indices(left, right, fixed, h)
        values = [int(a, 36) for a in encoded.split()]
        require(len(values) == count, "matrix length")
        matrix = [[values[i] for i in row] for row in ind]
        positive(matrix)
        base = place(h, fixed)
        rows = [place(i, left) for i in range(len(matrix))]
        cols = [place(j, right) for j in range(len(matrix))]
        for i, row in enumerate(matrix):
            for j, v in enumerate(row):
                out[base | rows[i] | cols[j]] += v
    print("Positive Gram matrices", len(GRAMS), flush=True)
    return out


def difference(i, j):
    return tuple(sorted((abs(a-b) for a, b in zip(SITES[i], SITES[j])), reverse=True))


@cache
def congruence(mask):
    pins = [v for i, v in enumerate(SITES) if mask >> i & 1]
    require(pins and mask < 1 << len(SITES), "congruence indices")
    patterns = []
    for axes in permutations(range(3)):
        for signs in product([-1, 1], repeat=3):
            t = [tuple(s*p[j] for s, j in zip(signs, axes)) for p in pins]
            lo = tuple(map(min, zip(*t)))
            patterns.append(sorted(tuple(p-q for p, q in zip(v, lo)) for v in t))
    return min(patterns)


def fourier():
    coeff = {(i, j, k): c for i, j, k, c in FREQUENCIES}
    require(len(coeff) == len(FREQUENCIES) and
            all(min(v) >= 0 for v in coeff), "frequency indices")
    nonnegative(coeff)
    net = defaultdict(int)
    for indices, w in coeff.items():
        net[tuple(sorted(indices, reverse=True))] += w
    den = sum(net.values())
    require(den > 0, "positive normalization")
    local = [0]*len(PAIRS)
    total = 0
    for d, w in sorted(net.items()):
        if not w:
            continue
        if d != (0, 0, 0):
            j = [difference(*v) for v in PAIRS].index(d)
            local[j] = w
        a, b = green(d)
        total += max(w*a, w*b)
    return Fraction(net[0, 0, 0], den), [Fraction(t, den) for t in local], Fraction(total, den*GRID)


def form():
    bound = Fraction(UPPER)
    ratio = Fraction(RATIO)
    require(bound > 0 and 1 < ratio <
            sum((2*bound)**j / factorial(j) for j in range(34)), "coupling")
    constant, coeff, integr = fourier()
    constant -= integr*(ratio**2+1)/(ratio**2-1)
    pairs = [(0, 1, integr)] + [(i, j, w) for (i, j), w in zip(PAIRS, coeff)]

    den = lcm(SCALE, GRAM_SCALE, constant.denominator, *(w.denominator for _, _, w in pairs))
    obj = defaultdict(int)
    obj[0] = int(den*constant)
    for i, j, w in pairs:
        require(0 <= i < j < len(SITES), "pair")
        obj[(1 << i) | (1 << j)] += int(den*w)
    for i, j, w in EQUALITIES:
        require(0 < i < 1 << 25 and 0 < j < 1 << 25 and congruence(i) == congruence(j)
                and i.bit_count() % 2 == 0, "equal correlations")
        obj[i] += w*(den//SCALE)
        obj[j] -= w*(den//SCALE)

    # Symmetrize before conditioning on a representative of each orbit.
    signed = defaultdict(int)
    for order in group():
        for mask, w in obj.items():
            signed[select(mask, order)] += w
    den *= 48
    rows = defaultdict(list)
    for mask, w in signed.items():
        rows[mask % 128].append((mask >> 7, w))
    return bound, ratio, den, rows


def core_transform(h, powers, neighborhoods):
    # For each of the six leaves of the star, count its positive shell neighbors.
    pos = [(h & mask).bit_count() for mask in neighborhoods]
    values = []
    for state in range(128):
        center = state & 1
        k = 0
        for i, z in enumerate(pos, 1):
            v = (state >> i) & 1
            k += (z if v else 5-z) + (v == center)
        values.append(powers[k])
    for i in range(7):
        bit = 1 << i
        for h in range(0, 128, 2*bit):
            for a in range(h, h+bit):
                b = a+bit
                values[a], values[b] = values[a]+values[b], values[a]-values[b]
    return values


def upper():
    bound, ratio, den, rows = form()
    gram = reflection_table()
    neighborhoods = [sum(1 << j for j in range(18) if sum(difference(i, j+7)) == 1)
                     for i in range(1, 7)]
    require(all(v.bit_count() == 5 for v in neighborhoods), "star edges")
    R, S = ratio.numerator, ratio.denominator
    powers = [R**i*S**(36-i) for i in range(37)]
    orders = [[i-7 for i in order[7:]] for order in group()]
    require(len(orders) == 48 and all(sorted(p) == list(range(18)) for p in orders),
            "octahedral group")
    visited = bytearray(1 << 18)
    bounds = []
    for h in range(len(visited)):
        if visited[h]:
            continue
        images = {select(h, order) for order in orders}
        orbit = images | {i ^ ((1 << 18)-1) for i in images}
        require(h in orbit and all(not visited[i] for i in orbit), "disjoint shell orbits")
        for i in orbit:
            visited[i] = 1
        tr = core_transform(h, powers, neighborhoods)
        q = sum(tr[a]*sum(w*parity(h, v) for v, w in row) for a, row in rows.items())
        correction = sum(gram[i] for i in orbit) * S**36 * (den//GRAM_SCALE)
        bounds.append(Fraction(q*len(orbit)-correction, tr[0]*len(orbit)*den))

    print("Shell orbit count and minimum residual in units of 10^-12",
          len(bounds), (min(bounds)*SCALE)//1, flush=True)
    require(len(bounds) == 3236 and min(bounds) > 0, "spectral contradiction")
    return bound


# Positive tensor contractions in the comparison models.
# A table (A,e) stands for A * 2^e / ONE entrywise.
ONE = 1 << 60
HALF_MASK = np.uint64((1 << 30)-1)


def normalize(a, e, up):
    # Precondition: each entry is between 0 and 2*ONE.
    top = int(a.max())
    require(0 < top <= 2*ONE, "table normalization")
    if top > ONE:
        return (a+np.uint64(up)) >> 1, e+1
    shift = max(0, 60-top.bit_length())
    return a << shift, e-shift


def multiply(x, y, up):
    a, e = x
    b, f = y
    u, v = a >> 30, b >> 30
    cross = (a & HALF_MASK)*v + u*(b & HALF_MASK)
    p = u*v + (cross >> 30)
    # The discarded part of the cross term and the low product are each below 1.
    if up:
        p = np.minimum(p+np.uint64(2), np.uint64(ONE))
    return p, e+f


def reverse_bond(x, y, tag):
    if not tag:
        return False
    i, j, s, t = tag
    return min(x[i], y[i]) == s-1 and max(x[i], y[i]) == s and x[j] >= t


class Contraction:
    def __init__(self, nodes, tag, ratio, up):
        self.up = up
        self.nodes = nodes
        require(all(len(x) == 3 and all(isinstance(t, int) for t in x) for x in nodes)
                and len(set(nodes)) == len(nodes) and not set(nodes).intersection(CORE),
                "exterior graph")
        v = ONE/ratio
        require(0 < v < ONE and v.denominator == 1, "dyadic edge")
        w = np.array([[ONE, int(v)], [int(v), ONE]], dtype=np.uint64)
        self.edge = {-1: (w, 0), -2: (w[::-1], 0)}

        # An elimination bucket holds all factors involving a site as
        # their first remaining argument. Negative indices name bonds.
        self.plan = []
        self.dependencies = []
        self.base = []
        self.cache = {}
        self.space = 1 << 24
        buckets = [[] for _ in range(len(nodes)+1)]
        for i, x in enumerate(nodes):
            for j in range(i+1, len(nodes)):
                y = nodes[j]
                if sum(abs(a-b) for a, b in zip(x, y)) == 1:
                    label = -2 if reverse_bond(x, y, tag) else -1
                    buckets[i].append((label, (i, j)))
        for i, pending in enumerate(buckets[:-1]):
            idx = sorted({j for _, sites in pending for j in sites})
            require(idx and idx[0] == i and len(idx) <= 23, "elimination width")
            plan = []
            deps = {i}
            for label, sites in pending:
                require(tuple(sorted(sites)) == sites, "factor order")
                if label >= 0:
                    deps.update(self.dependencies[label])
                plan.append((label, sites, tuple(j in sites for j in idx)))
            self.plan.append(sorted(plan, key=lambda a: len(a[1])))
            self.dependencies.append(frozenset(deps))
            dest = idx[1] if len(idx) > 1 else len(nodes)
            buckets[dest].append((i, tuple(idx[1:])))
            self.base.append(self.eliminate(i, frozenset()))
        require(len(buckets[-1]) == 1, "connected comparison graph")

    def eliminate(self, i, pins):
        value = None
        for label, sites, axes in self.plan[i]:
            if label < 0:
                a, e = self.edge[label]
            else:
                q = self.dependencies[label] & pins
                if not q:
                    a, e = self.base[label]
                else:
                    key = (label, q)
                    if key in self.cache:
                        a, e = self.cache[key]
                    else:
                        a, e = self.eliminate(label, q)
                        if a.size <= min(self.space, 1 << 18):
                            self.cache[key] = (a, e)
                            self.space -= a.size
            if pins:
                a = a[tuple(slice(1) if j in pins else slice(None) for j in sites)]
            sizes = iter(a.shape)
            shape = tuple(next(sizes) if flag else 1 for flag in axes)
            factor = a.reshape(shape), e
            value = factor if value is None else multiply(value, factor, self.up)
        a, e = value
        return normalize(a[0] if i in pins else a[0]+a[1], e, self.up)

    def partition(self, pins):
        if pins:
            a, e = self.eliminate(len(self.nodes)-1, frozenset(pins))
        else:
            a, e = self.base[-1]
        return Fraction(int(a), ONE) * Fraction(2)**e


def nonempty_even(pins):
    for k in range(2, len(pins)+1, 2):
        yield from combinations(pins, k)


def comparison(nodes, tag, ratio, subsets):
    lo = Contraction(nodes, tag, ratio, 0)
    hi = Contraction(nodes, tag, ratio, 1)
    zmin = lo.partition(set())
    zmax = hi.partition(set())
    require(0 < zmin <= zmax, "comparison partition")
    bounds = {}
    for block in sorted(subsets, key=len):
        if any(SHELL[i] not in nodes for i in block):
            bounds[block] = (Fraction(0), Fraction(0))
            continue
        pins = {nodes.index(SHELL[i]) for i in block}
        require(len(pins) == len(block), "distinct pins")
        factor = 1 << len(block)
        a = factor*lo.partition(pins)/zmax-1
        b = factor*hi.partition(pins)/zmin-1
        for part in nonempty_even(block):
            if part != block:
                x, y = bounds[part]
                a -= y
                b -= x
        require(a <= b and b-a < Fraction(1, 10**8), "correlation enclosure")
        bounds[block] = (a, b)
    return bounds


def odd_polynomial(ratio):
    # Combine and average the odd congruences, then integrate the seven centers.
    signed = defaultdict(int)
    for i, j, w in ODD:
        require(0 < i < 1 << 25 and 0 < j < 1 << 25 and congruence(i) == congruence(j)
                and i.bit_count() % 2 == 1, "odd congruence")
        signed[i] += w
        signed[j] -= w
    sym = defaultdict(int)
    for p in group():
        for i, w in signed.items():
            sym[select(i, p)] += w
    rows = defaultdict(list)
    for mask, w in sym.items():
        rows[mask % 128].append((mask >> 7, w))

    neighborhoods = [sum(1 << j for j in range(18) if sum(difference(i, j+7)) == 1)
                     for i in range(1, 7)]
    require(all(v.bit_count() == 5 for v in neighborhoods), "star edges")
    R, S = ratio.numerator, ratio.denominator
    powers = [R**i*S**(36-i) for i in range(37)]
    orders = [[i-7 for i in order[7:]] for order in group()]
    table = [None]*(1 << 18)
    den = 0
    for h in range(len(table)):
        if table[h] is not None:
            continue
        tr = core_transform(h, powers, neighborhoods)
        q = sum(tr[a]*sum(w*parity(h, v) for v, w in row) for a, row in rows.items())
        for p in orders:
            i = select(h, p)
            for j, t in [(i, q), (i ^ ((1 << 18)-1), -q)]:
                if table[j] is None:
                    table[j] = t
                    den += tr[0]
                else:
                    require(table[j] == t, "odd symmetry")

    # Convert the polynomial into spin moments by the full unnormalized Walsh transform.
    for i in range(18):
        bit = 1 << i
        for h in range(0, len(table), 2*bit):
            for a in range(h, h+bit):
                b = a+bit
                table[a], table[b] = table[a]+table[b], table[a]-table[b]
    require(all(not v or i.bit_count() % 2 == 1 for i, v in enumerate(table)), "odd transform")

    canonical = [-1]*len(table)
    coeff = {}
    for h in range(len(table)):
        if h.bit_count() % 2 and canonical[h] == -1:
            orbit = {select(h, p) for p in orders}
            require(h in orbit and all(canonical[i] == -1 for i in orbit), "moment orbits")
            for i in orbit:
                canonical[i] = h
            coeff[h] = Fraction(sum(table[i] for i in orbit), 48*den)
    return coeff, canonical


def lower():
    bound, ratio = Fraction(LOWER), Fraction(LOW_RATIO)
    t = 2*bound
    require(0 < t < 1 and
            sum(t**j/factorial(j) for j in range(33))+2*t**33/factorial(33) < ratio,
            "lower coupling")
    coeff, canonical = odd_polynomial(ratio)
    count = 0
    for index, tag, terms in TESTS:
        blocks = set()
        for mask, pins, weight in terms:
            sites = [i for i, s in pins]
            require(0 < mask < 1 << 18 and mask.bit_count() % 2 == 1
                    and weight > 0 and 2 <= len(pins) <= 6
                    and len(set(sites)) == len(sites) and sites == sorted(sites)
                    and all(0 <= i < 18 and s in (-1, 1) for i, s in pins), "comparison test")
            blocks.update(nonempty_even(sites))
        bounds = comparison(DOMAINS[index], tag, ratio, blocks)
        count += len(bounds)
        for mask, pins, weight in terms:
            # Subtract a nonnegative interaction with the second copy.
            coeff[canonical[mask]] -= weight
            for part in nonempty_even(pins):
                block = tuple(i for i, s in part)
                a, b = bounds[block]
                key, v = mask, -weight
                for i, s in part:
                    key ^= 1 << i
                    v *= s
                coeff[canonical[key]] += min(v*a, v*b)
    print("Comparison correlations, odd moment orbits and minimum in units of 10^-12",
          count, len(coeff), min(coeff.values())//1, flush=True)
    require(len(coeff) == 3220 and min(coeff.values()) > 0, "odd moment contradiction")
    return bound


# Upper witness. The Fourier coefficients are normalized by their sum.
UPPER = '0.22435'


RATIO = '15662747042987/10000000000000'


FREQUENCIES = [(0, 0, 0, -967331599802), (0, 0, 1, 1375725929501), (0, 0, 2, -451521573583),
 (0, 0, 3, -2311585665294), (0, 0, 4, 544658726942), (0, 0, 5, -559947133088),
 (0, 0, 6, -1301627203524), (0, 0, 7, 313931743172), (0, 0, 8, -170382873959),
 (0, 0, 9, -46412188459), (0, 0, 10, -15741387473), (0, 0, 11, -81035060938),
 (0, 0, 12, -75611802448), (0, 0, 13, -13380861987), (0, 0, 14, 3512083905),
 (0, 0, 15, -1177779693), (0, 1, 0, 1375725929501), (0, 1, 1, -2005580413558),
 (0, 1, 2, -2357526967395), (0, 1, 3, 334554593282), (0, 1, 4, -2411412284535),
 (0, 1, 5, -875363433818), (0, 1, 6, -214208056456), (0, 1, 7, -888089428609),
 (0, 1, 8, 55618670782), (0, 1, 9, 230686670966), (0, 1, 10, -341713424193),
 (0, 1, 11, -223963491410), (0, 1, 12, -79158401445), (0, 1, 13, -4598711104),
 (0, 1, 14, -6448354623), (0, 2, 0, -451521573583), (0, 2, 1, -2357526967395),
 (0, 2, 2, -2164141568158), (0, 2, 3, -69224664703), (0, 2, 4, -1492256962615),
 (0, 2, 5, -197033874407), (0, 2, 6, -167798307280), (0, 2, 7, -409174218609),
 (0, 2, 8, 74305141296), (0, 2, 9, -187919572307), (0, 2, 10, -289538151329),
 (0, 2, 11, -197577638053), (0, 2, 12, -47005155633), (0, 2, 13, -11891239833),
 (0, 3, 0, -2311585665294), (0, 3, 1, 334554593282), (0, 3, 2, -69224664703),
 (0, 3, 3, -3447086324650), (0, 3, 4, 1020079655335), (0, 3, 5, -813724742982),
 (0, 3, 6, -1265043183941), (0, 3, 7, 546980826363), (0, 3, 8, -376816932920),
 (0, 3, 9, -322925202450), (0, 3, 10, -252432288841), (0, 3, 11, -83982216010),
 (0, 3, 12, -20334881575), (0, 4, 0, 544658726942), (0, 4, 1, -2411412284535),
 (0, 4, 2, -1492256962615), (0, 4, 3, 1020079655335), (0, 4, 4, -1859189754160),
 (0, 4, 5, -842315488861), (0, 4, 6, 419116226092), (0, 4, 7, -758285168890),
 (0, 4, 8, -237005241096), (0, 4, 9, -246169377009), (0, 4, 10, -89561718958),
 (0, 4, 11, -26573973096), (0, 5, 0, -559947133088), (0, 5, 1, -875363433818),
 (0, 5, 2, -197033874407), (0, 5, 3, -813724742982), (0, 5, 4, -842315488861),
 (0, 5, 5, -145038332550), (0, 5, 6, -295827731436), (0, 5, 7, -60556673581),
 (0, 5, 8, -222853112154), (0, 5, 9, -91841191089), (0, 5, 10, -28254206185),
 (0, 6, 0, -1301627203524), (0, 6, 1, -214208056456), (0, 6, 2, -167798307280),
 (0, 6, 3, -1265043183941), (0, 6, 4, 419116226092), (0, 6, 5, -295827731436),
 (0, 6, 6, 57195297774), (0, 6, 7, -55013765632), (0, 6, 8, -50697382937), (0, 6, 9, -26048647912),
 (0, 7, 0, 313931743172), (0, 7, 1, -888089428609), (0, 7, 2, -409174218609),
 (0, 7, 3, 546980826363), (0, 7, 4, -758285168890), (0, 7, 5, -60556673581),
 (0, 7, 6, -55013765632), (0, 7, 7, -965551012), (0, 7, 8, -24880273672), (0, 8, 0, -170382873959),
 (0, 8, 1, 55618670782), (0, 8, 2, 74305141296), (0, 8, 3, -376816932920), (0, 8, 4, -237005241096),
 (0, 8, 5, -222853112154), (0, 8, 6, -50697382937), (0, 8, 7, -24880273672),
 (0, 9, 0, -46412188459), (0, 9, 1, 230686670966), (0, 9, 2, -187919572307),
 (0, 9, 3, -322925202450), (0, 9, 4, -246169377009), (0, 9, 5, -91841191089),
 (0, 9, 6, -26048647912), (0, 10, 0, -15741387473), (0, 10, 1, -341713424193),
 (0, 10, 2, -289538151329), (0, 10, 3, -252432288841), (0, 10, 4, -89561718958),
 (0, 10, 5, -28254206185), (0, 11, 0, -81035060938), (0, 11, 1, -223963491410),
 (0, 11, 2, -197577638053), (0, 11, 3, -83982216010), (0, 11, 4, -26573973096),
 (0, 12, 0, -75611802448), (0, 12, 1, -79158401445), (0, 12, 2, -47005155633),
 (0, 12, 3, -20334881575), (0, 13, 0, -13380861987), (0, 13, 1, -4598711104),
 (0, 13, 2, -11891239833), (0, 14, 0, 3512083905), (0, 14, 1, -6448354623), (0, 15, 0, -1177779693),
 (1, 0, 0, 12357272107520), (1, 0, 1, -30201667422124), (1, 0, 2, -2858996119140),
 (1, 0, 3, 26283308130913), (1, 0, 4, -23265497864400), (1, 0, 5, 7194185903726),
 (1, 0, 6, 14968995702769), (1, 0, 7, -12564114157459), (1, 0, 8, 4154633143470),
 (1, 0, 9, -726281012536), (1, 0, 10, -1348266676439), (1, 0, 11, 567420289468),
 (1, 0, 12, 655524939850), (1, 0, 13, -34968517905), (1, 0, 14, -22296617164),
 (1, 1, 0, -30201667422124), (1, 1, 1, 18776466889902), (1, 1, 2, 9443200006208),
 (1, 1, 3, -27720692252875), (1, 1, 4, 28136924451240), (1, 1, 5, -3077863948638),
 (1, 1, 6, -9220454216110), (1, 1, 7, 12886590110617), (1, 1, 8, -5043719218005),
 (1, 1, 9, -5577322232857), (1, 1, 10, 3668505578597), (1, 1, 11, 1183549974244),
 (1, 1, 12, 4637798270), (1, 1, 13, -52949862521), (1, 2, 0, -2858996119140),
 (1, 2, 1, 9443200006208), (1, 2, 2, 7844827860776), (1, 2, 3, -15131710014498),
 (1, 2, 4, 13731336864088), (1, 2, 5, -10216686942189), (1, 2, 6, 37206840600),
 (1, 2, 7, 3301426672307), (1, 2, 8, -5718456675458), (1, 2, 9, 1284256782769),
 (1, 2, 10, 1886743791881), (1, 2, 11, 974306637489), (1, 2, 12, 92119786333),
 (1, 3, 0, 26283308130913), (1, 3, 1, -27720692252875), (1, 3, 2, -15131710014498),
 (1, 3, 3, 42735086825090), (1, 3, 4, -34489486087031), (1, 3, 5, 11622424465476),
 (1, 3, 6, 12974503034892), (1, 3, 7, -14917631513320), (1, 3, 8, 5731686743514),
 (1, 3, 9, 2243312877970), (1, 3, 10, 1386980291343), (1, 3, 11, 248099977923),
 (1, 4, 0, -23265497864400), (1, 4, 1, 28136924451240), (1, 4, 2, 13731336864088),
 (1, 4, 3, -34489486087031), (1, 4, 4, 24505265595216), (1, 4, 5, 4674946011659),
 (1, 4, 6, -12579422454297), (1, 4, 7, 10670289869115), (1, 4, 8, 145526912911),
 (1, 4, 9, 1433842745802), (1, 4, 10, 288357338087), (1, 5, 0, 7194185903726),
 (1, 5, 1, -3077863948638), (1, 5, 2, -10216686942189), (1, 5, 3, 11622424465476),
 (1, 5, 4, 4674946011659), (1, 5, 5, -6214776715186), (1, 5, 6, 4501069724296),
 (1, 5, 7, -1412872462707), (1, 5, 8, 1688839376919), (1, 5, 9, 353120543460),
 (1, 6, 0, 14968995702769), (1, 6, 1, -9220454216110), (1, 6, 2, 37206840600),
 (1, 6, 3, 12974503034892), (1, 6, 4, -12579422454297), (1, 6, 5, 4501069724296),
 (1, 6, 6, -1766799656814), (1, 6, 7, 334536447112), (1, 6, 8, 230754222723),
 (1, 7, 0, -12564114157459), (1, 7, 1, 12886590110617), (1, 7, 2, 3301426672307),
 (1, 7, 3, -14917631513320), (1, 7, 4, 10670289869115), (1, 7, 5, -1412872462707),
 (1, 7, 6, 334536447112), (1, 7, 7, 43811687500), (1, 8, 0, 4154633143470),
 (1, 8, 1, -5043719218005), (1, 8, 2, -5718456675458), (1, 8, 3, 5731686743514),
 (1, 8, 4, 145526912911), (1, 8, 5, 1688839376919), (1, 8, 6, 230754222723),
 (1, 9, 0, -726281012536), (1, 9, 1, -5577322232857), (1, 9, 2, 1284256782769),
 (1, 9, 3, 2243312877970), (1, 9, 4, 1433842745802), (1, 9, 5, 353120543460),
 (1, 10, 0, -1348266676439), (1, 10, 1, 3668505578597), (1, 10, 2, 1886743791881),
 (1, 10, 3, 1386980291343), (1, 10, 4, 288357338087), (1, 11, 0, 567420289468),
 (1, 11, 1, 1183549974244), (1, 11, 2, 974306637489), (1, 11, 3, 248099977923),
 (1, 12, 0, 655524939850), (1, 12, 1, 4637798270), (1, 12, 2, 92119786333),
 (1, 13, 0, -34968517905), (1, 13, 1, -52949862521), (1, 14, 0, -22296617164),
 (2, 0, 0, -31906303583318), (2, 0, 1, 121933896493478), (2, 0, 2, -4422842890354),
 (2, 0, 3, -107453673103022), (2, 0, 4, 158348498883543), (2, 0, 5, -87274186942891),
 (2, 0, 6, -71934266625402), (2, 0, 7, 108976737199309), (2, 0, 8, -55410062017856),
 (2, 0, 9, 16612177061110), (2, 0, 10, 8499081372662), (2, 0, 11, -5554069482369),
 (2, 0, 12, -2207929624075), (2, 0, 13, 364477444493), (2, 1, 0, 121933896493478),
 (2, 1, 1, -102061365585466), (2, 1, 2, -3922413930388), (2, 1, 3, 128723137420805),
 (2, 1, 4, -165999488438022), (2, 1, 5, 72050615126880), (2, 1, 6, 67877516694024),
 (2, 1, 7, -112964729825847), (2, 1, 8, 49721396430364), (2, 1, 9, 25269669906293),
 (2, 1, 10, -22945136007004), (2, 1, 11, -1654695891936), (2, 1, 12, 1083216501552),
 (2, 2, 0, -4422842890354), (2, 2, 1, -3922413930388), (2, 2, 3, 52866263901940),
 (2, 2, 4, -73225914138128), (2, 2, 5, 97332664143727), (2, 2, 6, -52102257962569),
 (2, 2, 7, -1494315415800), (2, 2, 8, 46252332909558), (2, 2, 9, -12223426718066),
 (2, 2, 10, -7112273989592), (2, 2, 11, -1965871680220), (2, 3, 0, -107453673103022),
 (2, 3, 1, 128723137420805), (2, 3, 2, 52866263901940), (2, 3, 3, -181728396556560),
 (2, 3, 4, 211232115840689), (2, 3, 5, -124457893119974), (2, 3, 6, -21639776704350),
 (2, 3, 7, 83491224269127), (2, 3, 8, -45677440967522), (2, 3, 9, -6004779974312),
 (2, 3, 10, -3071217193394), (2, 4, 0, 158348498883543), (2, 4, 1, -165999488438022),
 (2, 4, 2, -73225914138128), (2, 4, 3, 211232115840689), (2, 4, 4, -145621643150998),
 (2, 4, 5, -2770376208826), (2, 4, 6, 60412233933114), (2, 4, 7, -56574168352380),
 (2, 4, 8, 4987519063600), (2, 4, 9, -3897072423226), (2, 5, 0, -87274186942891),
 (2, 5, 1, 72050615126880), (2, 5, 2, 97332664143727), (2, 5, 3, -124457893119974),
 (2, 5, 4, -2770376208826), (2, 5, 5, 60302004860802), (2, 5, 6, -33483828548141),
 (2, 5, 7, 10240741533306), (2, 5, 8, -6268584884111), (2, 6, 0, -71934266625402),
 (2, 6, 1, 67877516694024), (2, 6, 2, -52102257962569), (2, 6, 3, -21639776704350),
 (2, 6, 4, 60412233933114), (2, 6, 5, -33483828548141), (2, 6, 6, 14085539454358),
 (2, 6, 7, -2117059716879), (2, 7, 0, 108976737199309), (2, 7, 1, -112964729825847),
 (2, 7, 2, -1494315415800), (2, 7, 3, 83491224269127), (2, 7, 4, -56574168352380),
 (2, 7, 5, 10240741533306), (2, 7, 6, -2117059716879), (2, 8, 0, -55410062017856),
 (2, 8, 1, 49721396430364), (2, 8, 2, 46252332909558), (2, 8, 3, -45677440967522),
 (2, 8, 4, 4987519063600), (2, 8, 5, -6268584884111), (2, 9, 0, 16612177061110),
 (2, 9, 1, 25269669906293), (2, 9, 2, -12223426718066), (2, 9, 3, -6004779974312),
 (2, 9, 4, -3897072423226), (2, 10, 0, 8499081372662), (2, 10, 1, -22945136007004),
 (2, 10, 2, -7112273989592), (2, 10, 3, -3071217193394), (2, 11, 0, -5554069482369),
 (2, 11, 1, -1654695891936), (2, 11, 2, -1965871680220), (2, 12, 0, -2207929624075),
 (2, 12, 1, 1083216501552), (2, 13, 0, 364477444493), (3, 0, 0, -129635779265816),
 (3, 0, 1, -13493963068832), (3, 0, 2, 107522897767725), (3, 0, 3, 1723543162325),
 (3, 0, 4, -316317675318584), (3, 0, 5, 352135329944016), (3, 0, 6, 180868610428671),
 (3, 0, 7, -486969791361106), (3, 0, 8, 324391890058436), (3, 0, 9, -129932076536523),
 (3, 0, 10, 2599723602095), (3, 0, 11, 20846873100274), (3, 0, 12, -182404953858),
 (3, 1, 0, -13493963068832), (3, 1, 1, 55441384505750), (3, 1, 2, -113591427406307),
 (3, 1, 3, -21367543412545), (3, 1, 4, 318308189627120), (3, 1, 5, -325100318420150),
 (3, 1, 6, -228743399467017), (3, 1, 7, 537162958580503), (3, 1, 8, -269176145027535),
 (3, 1, 9, -4860857405828), (3, 1, 10, 53123899007792), (3, 1, 11, -5515642750475),
 (3, 2, 0, 107522897767725), (3, 2, 1, -113591427406307), (3, 2, 2, -105732527803880),
 (3, 2, 3, 90864198278280), (3, 2, 4, 100910260464813), (3, 2, 5, -344279873513782),
 (3, 2, 6, 420431008562930), (3, 2, 7, -187427480051505), (3, 2, 8, -106553203303995),
 (3, 2, 9, 42689010962540), (3, 2, 10, 12049072765957), (3, 3, 0, 1723543162325),
 (3, 3, 1, -21367543412545), (3, 3, 2, 90864198278280), (3, 3, 4, -334948180130245),
 (3, 3, 5, 508366000225730), (3, 3, 6, -243543619707882), (3, 3, 7, -77092538036679),
 (3, 3, 8, 115680582933154), (3, 3, 9, 1335684222069), (3, 4, 0, -316317675318584),
 (3, 4, 1, 318308189627120), (3, 4, 2, 100910260464813), (3, 4, 3, -334948180130245),
 (3, 4, 4, 269485604717262), (3, 4, 5, -101844653561184), (3, 4, 6, -127329659300),
 (3, 4, 7, 66100916260283), (3, 4, 8, -2004188796423), (3, 5, 0, 352135329944016),
 (3, 5, 1, -325100318420150), (3, 5, 2, -344279873513782), (3, 5, 3, 508366000225730),
 (3, 5, 4, -101844653561184), (3, 5, 5, -145602429553294), (3, 5, 6, 57275815956270),
 (3, 5, 7, -5498520833547), (3, 6, 0, 180868610428671), (3, 6, 1, -228743399467017),
 (3, 6, 2, 420431008562930), (3, 6, 3, -243543619707882), (3, 6, 4, -127329659300),
 (3, 6, 5, 57275815956270), (3, 6, 6, -33349630483874), (3, 7, 0, -486969791361106),
 (3, 7, 1, 537162958580503), (3, 7, 2, -187427480051505), (3, 7, 3, -77092538036679),
 (3, 7, 4, 66100916260283), (3, 7, 5, -5498520833547), (3, 8, 0, 324391890058436),
 (3, 8, 1, -269176145027535), (3, 8, 2, -106553203303995), (3, 8, 3, 115680582933154),
 (3, 8, 4, -2004188796423), (3, 9, 0, -129932076536523), (3, 9, 1, -4860857405828),
 (3, 9, 2, 42689010962540), (3, 9, 3, 1335684222069), (3, 10, 0, 2599723602095),
 (3, 10, 1, 53123899007792), (3, 10, 2, 12049072765957), (3, 11, 0, 20846873100274),
 (3, 11, 1, -5515642750475), (3, 12, 0, -182404953858), (4, 0, 0, 31972282671492),
 (4, 0, 1, 25676910148935), (4, 0, 2, -156856241920928), (4, 0, 3, 315297595663249),
 (4, 0, 4, 929594877080), (4, 0, 5, -230833647899840), (4, 0, 6, -750548835034153),
 (4, 0, 7, 1516323528938968), (4, 0, 8, -967183428462129), (4, 0, 9, 371766621681301),
 (4, 0, 10, -91486906817975), (4, 0, 11, -6685569765545), (4, 1, 0, 25676910148935),
 (4, 1, 1, -56273848902480), (4, 1, 2, 152268151573934), (4, 1, 3, -283818703540089),
 (4, 1, 4, -12252632797608), (4, 1, 5, 254981144917391), (4, 1, 6, 907160811112725),
 (4, 1, 7, -1680944914674279), (4, 1, 8, 828656538358681), (4, 1, 9, -143644618930649),
 (4, 1, 10, -19623306197063), (4, 2, 0, -156856241920928), (4, 2, 1, 152268151573934),
 (4, 2, 2, 146451828276256), (4, 2, 3, -312142376305502), (4, 2, 4, 72810821575499),
 (4, 2, 5, 424550559981127), (4, 2, 6, -1025563760686891), (4, 2, 7, 799095283877787),
 (4, 2, 8, -66257350319229), (4, 2, 9, -24405758782876), (4, 3, 0, 315297595663249),
 (4, 3, 1, -283818703540089), (4, 3, 2, -312142376305502), (4, 3, 3, 669896360260490),
 (4, 3, 4, -134742802358631), (4, 3, 5, -639483241867170), (4, 3, 6, 639676709813142),
 (4, 3, 7, -181069908426295), (4, 3, 8, -43220288290645), (4, 4, 0, 929594877080),
 (4, 4, 1, -12252632797608), (4, 4, 2, 72810821575499), (4, 4, 3, -134742802358631),
 (4, 4, 5, 288887829698815), (4, 4, 6, -213526554259326), (4, 4, 7, -7950237644947),
 (4, 5, 0, -230833647899840), (4, 5, 1, 254981144917391), (4, 5, 2, 424550559981127),
 (4, 5, 3, -639483241867170), (4, 5, 4, 288887829698815), (4, 5, 5, -41658020956412),
 (4, 5, 6, 40999245002070), (4, 6, 0, -750548835034153), (4, 6, 1, 907160811112725),
 (4, 6, 2, -1025563760686891), (4, 6, 3, 639676709813142), (4, 6, 4, -213526554259326),
 (4, 6, 5, 40999245002070), (4, 7, 0, 1516323528938968), (4, 7, 1, -1680944914674279),
 (4, 7, 2, 799095283877787), (4, 7, 3, -181069908426295), (4, 7, 4, -7950237644947),
 (4, 8, 0, -967183428462129), (4, 8, 1, 828656538358681), (4, 8, 2, -66257350319229),
 (4, 8, 3, -43220288290645), (4, 9, 0, 371766621681301), (4, 9, 1, -143644618930649),
 (4, 9, 2, -24405758782876), (4, 10, 0, -91486906817975), (4, 10, 1, -19623306197063),
 (4, 11, 0, -6685569765545), (5, 0, 0, 1119894266176), (5, 0, 1, -6318822469908),
 (5, 0, 2, 87471220817298), (5, 0, 3, -351321605201034), (5, 0, 4, 231675963388701),
 (5, 0, 5, 72519166275), (5, 0, 6, 1417564589803568), (5, 0, 7, -2493913980450566),
 (5, 0, 8, 1291287050777991), (5, 0, 9, -302426677376386), (5, 0, 10, 64996387430366),
 (5, 1, 0, -6318822469908), (5, 1, 1, 6155727897276), (5, 1, 2, -61833928184691),
 (5, 1, 3, 313477893954674), (5, 1, 4, -259656090929050), (5, 1, 5, 3107388357593),
 (5, 1, 6, -1635737598867100), (5, 1, 7, 2584842467618246), (5, 1, 8, -1019776429860260),
 (5, 1, 9, 121442402765590), (5, 2, 0, 87471220817298), (5, 2, 1, -61833928184691),
 (5, 2, 2, -194665328287454), (5, 2, 3, 468737766633756), (5, 2, 4, -421780183772301),
 (5, 2, 5, -30151002430401), (5, 2, 6, 918719425071948), (5, 2, 7, -839466687961035),
 (5, 2, 8, 102006832558198), (5, 3, 0, -351321605201034), (5, 3, 1, 313477893954674),
 (5, 3, 2, 468737766633756), (5, 3, 3, -1016732000451460), (5, 3, 4, 741327895428354),
 (5, 3, 5, 72801214776647), (5, 3, 6, -398891675224926), (5, 3, 7, 154605541828354),
 (5, 4, 0, 231675963388701), (5, 4, 1, -259656090929050), (5, 4, 2, -421780183772301),
 (5, 4, 3, 741327895428354), (5, 4, 4, -577775659397630), (5, 4, 5, 20829010478206),
 (5, 4, 6, 117448508915216), (5, 5, 0, 72519166275), (5, 5, 1, 3107388357593),
 (5, 5, 2, -30151002430401), (5, 5, 3, 72801214776647), (5, 5, 4, 20829010478206),
 (5, 6, 0, 1417564589803568), (5, 6, 1, -1635737598867100), (5, 6, 2, 918719425071948),
 (5, 6, 3, -398891675224926), (5, 6, 4, 117448508915216), (5, 7, 0, -2493913980450566),
 (5, 7, 1, 2584842467618246), (5, 7, 2, -839466687961035), (5, 7, 3, 154605541828354),
 (5, 8, 0, 1291287050777991), (5, 8, 1, -1019776429860260), (5, 8, 2, 102006832558198),
 (5, 9, 0, -302426677376386), (5, 9, 1, 121442402765590), (5, 10, 0, 64996387430366),
 (6, 0, 0, 2603254407048), (6, 0, 1, -14754787646313), (6, 0, 2, 72102064932682),
 (6, 0, 3, -179603567244730), (6, 0, 4, 750129718808061), (6, 0, 5, -1417268762072132),
 (6, 0, 6, -28597648887), (6, 0, 7, 1444305599129948), (6, 0, 8, -662151505079059),
 (6, 0, 9, 50935453568178), (6, 1, 0, -14754787646313), (6, 1, 1, 18440908432220),
 (6, 1, 2, -67914723534624), (6, 1, 3, 215768896432125), (6, 1, 4, -894581388658428),
 (6, 1, 5, 1631236529142804), (6, 1, 6, 883399828407), (6, 1, 7, -1346367729937717),
 (6, 1, 8, 416507367687629), (6, 2, 0, 72102064932682), (6, 2, 1, -67914723534624),
 (6, 2, 2, 104204515925138), (6, 2, 3, -398791231858580), (6, 2, 4, 965151526753777),
 (6, 2, 5, -885235596523807), (6, 2, 6, -7042769727179), (6, 2, 7, 241935563621835),
 (6, 3, 0, -179603567244730), (6, 3, 1, 215768896432125), (6, 3, 2, -398791231858580),
 (6, 3, 3, 487087239415764), (6, 3, 4, -639549380153842), (6, 3, 5, 341615859268656),
 (6, 3, 6, 16674815241937), (6, 4, 0, 750129718808061), (6, 4, 1, -894581388658428),
 (6, 4, 2, 965151526753777), (6, 4, 3, -639549380153842), (6, 4, 4, 427053108518652),
 (6, 4, 5, -158447753917286), (6, 5, 0, -1417268762072132), (6, 5, 1, 1631236529142804),
 (6, 5, 2, -885235596523807), (6, 5, 3, 341615859268656), (6, 5, 4, -158447753917286),
 (6, 6, 0, -28597648887), (6, 6, 1, 883399828407), (6, 6, 2, -7042769727179),
 (6, 6, 3, 16674815241937), (6, 7, 0, 1444305599129948), (6, 7, 1, -1346367729937717),
 (6, 7, 2, 241935563621835), (6, 8, 0, -662151505079059), (6, 8, 1, 416507367687629),
 (6, 9, 0, 50935453568178), (7, 0, 0, -627863486344), (7, 0, 1, 13452203586068),
 (7, 0, 2, -108567562980700), (7, 0, 3, 486422810534743), (7, 0, 4, -1515565243770078),
 (7, 0, 5, 2493974537124147), (7, 0, 6, -1444250585364316), (7, 0, 7, 482775506),
 (7, 0, 8, 63651898827683), (7, 1, 0, 13452203586068), (7, 1, 1, -25773180221234),
 (7, 1, 2, 109663303153540), (7, 1, 3, -522245327067183), (7, 1, 4, 1670274624805164),
 (7, 1, 5, -2583429595155539), (7, 1, 6, 1346033193490605), (7, 1, 7, -21905843750),
 (7, 2, 0, -108567562980700), (7, 2, 1, 109663303153540), (7, 2, 2, 2988630831600),
 (7, 2, 3, 103936255782378), (7, 2, 4, -742521115525407), (7, 2, 5, 829225946427729),
 (7, 2, 6, -239818503904956), (7, 3, 0, 486422810534743), (7, 3, 1, -522245327067183),
 (7, 3, 2, 103936255782378), (7, 3, 3, 154185076073358), (7, 3, 4, 114968992166012),
 (7, 3, 5, -149107020994807), (7, 4, 0, -1515565243770078), (7, 4, 1, 1670274624805164),
 (7, 4, 2, -742521115525407), (7, 4, 3, 114968992166012), (7, 4, 4, 15900475289894),
 (7, 5, 0, 2493974537124147), (7, 5, 1, -2583429595155539), (7, 5, 2, 829225946427729),
 (7, 5, 3, -149107020994807), (7, 6, 0, -1444250585364316), (7, 6, 1, 1346033193490605),
 (7, 6, 2, -239818503904956), (7, 7, 0, 482775506), (7, 7, 1, -21905843750),
 (7, 8, 0, 63651898827683), (8, 0, 0, 340765747918), (8, 0, 1, -4210251814252),
 (8, 0, 2, 55335756876560), (8, 0, 3, -324015073125516), (8, 0, 4, 967420433703225),
 (8, 0, 5, -1291064197665837), (8, 0, 6, 662202202461996), (8, 0, 7, -63627018554011),
 (8, 1, 0, -4210251814252), (8, 1, 1, 10087438436010), (8, 1, 2, -44002939754906),
 (8, 1, 3, 263444458284021), (8, 1, 4, -828802065271592), (8, 1, 5, 1018087590483341),
 (8, 1, 6, -416738121910352), (8, 2, 0, 55335756876560), (8, 2, 1, -44002939754906),
 (8, 2, 2, -92504665819116), (8, 2, 3, 152230644271517), (8, 2, 4, 61269831255629),
 (8, 2, 5, -95738247674087), (8, 3, 0, -324015073125516), (8, 3, 1, 263444458284021),
 (8, 3, 2, 152230644271517), (8, 3, 3, -231361165866308), (8, 3, 4, 45224477087068),
 (8, 4, 0, 967420433703225), (8, 4, 1, -828802065271592), (8, 4, 2, 61269831255629),
 (8, 4, 3, 45224477087068), (8, 5, 0, -1291064197665837), (8, 5, 1, 1018087590483341),
 (8, 5, 2, -95738247674087), (8, 6, 0, 662202202461996), (8, 6, 1, -416738121910352),
 (8, 7, 0, -63627018554011), (9, 0, 0, 92824376918), (9, 0, 1, 495594341570),
 (9, 0, 2, -16424257488803), (9, 0, 3, 130255001738973), (9, 0, 4, -371520452304292),
 (9, 0, 5, 302518518567475), (9, 0, 6, -50909404920266), (9, 1, 0, 495594341570),
 (9, 1, 1, 11154644465714), (9, 1, 2, -26553926689062), (9, 1, 3, 2617544527858),
 (9, 1, 4, 142210776184847), (9, 1, 5, -121795523309050), (9, 2, 0, -16424257488803),
 (9, 2, 1, -26553926689062), (9, 2, 2, 24446853436132), (9, 2, 3, -36684230988228),
 (9, 2, 4, 28302831206102), (9, 3, 0, 130255001738973), (9, 3, 1, 2617544527858),
 (9, 3, 2, -36684230988228), (9, 3, 3, -2671368444138), (9, 4, 0, -371520452304292),
 (9, 4, 1, 142210776184847), (9, 4, 2, 28302831206102), (9, 5, 0, 302518518567475),
 (9, 5, 1, -121795523309050), (9, 6, 0, -50909404920266), (10, 0, 0, 31482774946),
 (10, 0, 1, 1689980100632), (10, 0, 2, -8209543221333), (10, 0, 3, -2347291313254),
 (10, 0, 4, 91576468536933), (10, 0, 5, -64968133224181), (10, 1, 0, 1689980100632),
 (10, 1, 1, -7337011157194), (10, 1, 2, 21058392215123), (10, 1, 3, -54510879299135),
 (10, 1, 4, 19334948858976), (10, 2, 0, -8209543221333), (10, 2, 1, 21058392215123),
 (10, 2, 2, 14224547979184), (10, 2, 3, -8977855572563), (10, 3, 0, -2347291313254),
 (10, 3, 1, -54510879299135), (10, 3, 2, -8977855572563), (10, 4, 0, 91576468536933),
 (10, 4, 1, 19334948858976), (10, 5, 0, -64968133224181), (11, 0, 0, 162070121876),
 (11, 0, 1, -343456798058), (11, 0, 2, 5751647120422), (11, 0, 3, -20762890884264),
 (11, 0, 4, 6712143738641), (11, 1, 0, -343456798058), (11, 1, 1, -2367099948488),
 (11, 1, 2, 680389254447), (11, 1, 3, 5267542772552), (11, 2, 0, 5751647120422),
 (11, 2, 1, 680389254447), (11, 2, 2, 3931743360440), (11, 3, 0, -20762890884264),
 (11, 3, 1, 5267542772552), (11, 4, 0, 6712143738641), (12, 0, 0, 151223604896),
 (12, 0, 1, -576366538405), (12, 0, 2, 2254934779708), (12, 0, 3, 202739835433),
 (12, 1, 0, -576366538405), (12, 1, 1, -9275596540), (12, 1, 2, -1175336287885),
 (12, 2, 0, 2254934779708), (12, 2, 1, -1175336287885), (12, 3, 0, 202739835433),
 (13, 0, 0, 26761723974), (13, 0, 1, 39567229009), (13, 0, 2, -352586204660),
 (13, 1, 0, 39567229009), (13, 1, 1, 105899725042), (13, 2, 0, -352586204660),
 (14, 0, 0, -7024167810), (14, 0, 1, 28744971787), (14, 1, 0, 28744971787), (15, 0, 0, 2355559386)]


PAIRS = [[0, 1], [0, 7], [0, 8], [1, 7], [1, 8], [1, 13], [7, 24], [7, 20], [7, 12], [7, 13]]


EQUALITIES = [(4224, 147456, 11450886534374), (30336, 1076736, 430250418102), (54, 3840, 81789107424),
 (5760, 1052160, -3327416731748), (4608, 9216, 52159837087083), (13440, 1059840, -485132707112),
 (12928, 148224, 579246643597), (7680, 30720, -2271099280190), (18, 1536, 20644998705924),
 (26241, 28416, 909793457929), (6, 384, -13705978587818), (5633, 26880, 510570371020),
 (9088, 9473, 677886001345), (8064, 1052289, 753868963211), (32640, 1076865, 249187789306),
 (31104, 1056257, 1294096665994), (6528, 151553, 526094183854), (26496, 28161, -1558811605432),
 (5888, 26625, 3682180379686), (32385, 1077120, 616837167818), (6273, 159744, -5691611272645),
 (30849, 1056512, 618461223593), (16000, 1060480, -2616679873856), (6784, 151808, 715281062856),
 (13824, 27136, 49918837092), (31360, 1064448, -886323245991), (7809, 1052544, 3273413453311),
 (14464, 152064, -1673733568787), (30, 1920, 7270038794134), (11649, 12160, 1449719011954),
 (6, 768, 6049405869507), (15489, 1060224, 3822848075042), (9600, 11265, -433755570571),
 (4737, 155904, 9827170440444), (14977, 160512, 1223030782381), (6912, 14337, 531485460049),
 (16128, 31233, -1395109894069), (4992, 147713, -178607014497), (13953, 1060608, 2068490750582),
 (15744, 1059969, 2011874499457), (15873, 31488, 1383137912777), (6657, 14592, -6887437391855),
 (15232, 152321, 1381831551836), (14208, 1060353, 481971656546), (4865, 9984, 1031247512564),
 (9345, 11520, 4704046880706), (27265, 27520, 332332385272), (184577, 192768, 1625618453825),
 (1064577, 1064832, 1010051522833), (9345, 9856, 5163995558985), (238, 3970, -4423815206581),
 (4481, 155649, 2819162771261), (30593, 1076993, -260884704536), (166, 1666, 4999405791221),
 (6017, 1052417, 2870668419527), (270, 900, -13429107188289), (13185, 156417, -3752709384142),
 (13697, 1060097, -4482697348351), (7937, 30977, -6063557224344), (172, 1794, -2001784765467),
 (142, 898, 11041320684475), (14081, 27393, -123262985709), (7041, 160001, -6491935791424),
 (16257, 1060737, -981692841210), (31617, 1064705, -2480724399604), (4865, 9729, -1977614927204),
 (14721, 160257, -2184387369004), (10113, 12033, 11784416201874), (456, 1542, -15048218292802),
 (330, 1668, -17766092955184), (1614, 1992, 2900946943241), (492, 3846, 13530716105953),
 (424, 802, -23301294999143), (1582, 1956, 210531278885), (462, 1926, 9836200708946),
 (1644, 3876, 7522704680464), (396, 774, -17164098420019), (1774, 4006, -2288040732506),
 (1708, 1830, 1296085575405), (804, 1548, -5359990452278), (490, 1954, 11422854788453),
 (430, 1930, -15958319947289), (1740, 1866, 4676339077014), (814, 1932, -12272642471474),
 (1902, 4012, -9378728906801), (934, 1678, 15101026575636), (876, 3852, -45141393185396),
 (940, 1806, -47349336996800), (996, 1834, 8779209811247), (1006, 3982, 6555317799995),
 (2028, 3886, -5647078414438)]


GRAMS = [
    (0, 0, """
2VHV617 2FKJUBU 47JB5SKB -1IU3QZA5 69LYBHS P0SP85C NUIVT6T -JQHWA1H -AN42VXU EWKVVZB 5YICRKQ
-1HSL3LZH 1OFA5C2O BA4JJTW 2LLLSTBO 6W1L1CC -184BA5A8 VZCSG60 8WPWKMJ NLVOR5K 1IOXZDOK JG6NT6I
-1PR7J3LS -3Y00GM5 5YMVYSV QV8OKYG B4ZEZ7K GEA12RQ 2SUYDNJ FZOLJTT DP1GAQR -1MH75JA MZ2G9VT 1KAQKA6O
-N48MXF7 -V34DFI3 -1KLTEGR3 -16D4N165 -1WHS3A8V -1VOGQ6ON 685HDS1C -99N8AH8 KL3Q13Y -13V2FN5R
-MTUGH5E -1GZ3QA0H -10EXQOXM 6RN4F3U JXU6FIU -NBV1YM8 -J3F0H0B -12OQAPZE -TN3GFYU 2JXZIGG8 1PXT3LKN
G47BAJV -ZWO10O -I8ID1L8 -A5JIGI5 BDGR3BB -4H2AOSC 2DCLNQT -3HKLVKF 17EX2XH -CYRDULS -BVUTWNU
GEBBKG8 5N93YHP B7IWEQA 1L3JWIVA 8SO5GXD 5XMOY8Q -38JDSSJ -14V68TX5 1A09PK3H -2SMZOA8 X9VVF45
DH2XEFM -1POCH9Y1 -7YYYP35 IUIXNWN 8QCQ2MJ -DDF62WN HWDT6FR -8GTMLU5 1TRXYAJ7 3I15BQ2 -1MIZPX8P
UGIJ142 1HZG207 NMCOKB7 U38428G AN60Z1B -8ABPGFO DRO9AVL -44L81YN B280TWA 4FQAS6U -T65M389 -NRS45PF
-44I91B7 5J8I0KK 9OMCWLO 12JOWOBA -EUFSWXY -OWI8K8R -INPERLK NQHHS6 -73W40SU -E9QOCGC 7LUT7WZ
37TJUYN 51UNRZ9 8T322VP 3N7M38E C2YPKP8 CQ11QMF -XH5GNXO -DY5G97W -50NAG8I 39U9CAM 3QDILA9 6G0EHP5
"""),
    (0, 1, """
QR9LH6A -CKDYBZV 2122B4KG FMJTI72 -2RW8YX1O 7K587RT3 RNB9R3B 4L4O55F 66UWLIS 1CKXCS0O JZZW8CS
-SMYOE9E 17RQKX0I 18W3YVTK -2LRZBCTO 49H9KTA5 NBS6KR2 90X4XRPR 11GDPDGQ -2M2CAD16 3JOK2JQW 56IHO8W
1JHM0JUJ 7PMZ8J1S 1S10508 30DGH2H6 -4FLNZAQJ 11RCNXNF -5YYD4KW3 -2RCXF5A 8Y3U3EIU -F1BSOA 27GB7CJO
-3YR9DCJA FI9R8LT -77886WO3 -DB7FZYK 5VXTHP5Q 8AK5PNN0 UMEK4A6 -BDORYWG 7VVCZ9D 1506NWKH 5NXYR2J
14P57Q1Y I208DA4 1UFI9K6F 1I4IX0VO L2O96VU 1NSNRI89 1FHZMT78 PQI1EZ5 -23GZANSX 1V6HDYNO 2YZJ43O
260JW58V 69ZE0MJ TVXF5OM 2S5WULOS 25BEVW5H 1LA1HLAT 4X8B2ZAQ 1NRYFECY 1LYWNQDQ 48TRBIWA 10O67NK5
-1QZ78GUJ 2FZYL3SC MVMHQ7E 1KWUBQM4 4OUFVL3E -JTZHZNH -A05Y3RU 17S1N8TI 1TC2ZEBV 3MZHWJAT EJK5IUV
-7950H5K 1E24YV5 160M04SP -149D4D2W 2HKCB8M1 39QWTXA6 LU6GKKO 1YDBGOUU 177D97SB 1E8TQSQ4 47H5O6V6
-3J7GD2TN 1O6FYY3R -24GT7OKS -3YX7QWQP -4R9LMXI3 -7ANGUGPM -35PECVB0 -4Z34I3F -55XH0IJI -73QN6JH4
-5UPD2IMF -4ZTPY4X4 JL3IK4KC -1I9LW4X5 132WA0SD -1Z6FDPGN -1FEYMAPF -4UQ0W0SN -2JGTW59K OYUNFQ7
2LBOHQM8 -1CKNIQW8 -2XXZVK7U -2KZFSRJH -PUCN3FW 7JPC6DYK 4XGJMNNK -W878ZT7 -LNQ87TU 2G8JU920
-YXZR4QG HCRNLM6 -18QGSFI1 2M9OY4BY -27E1EXXF -42RZ46IG -4CQGXXLS -1XYJA7AQ -2O13UF75 -1YL069NN
-21Z8HFEY -16S8NFQP -1XDO17E1 5EML6GUJ 5AIGZSG 4HGX3ZMR 39BO7DL 9NTED9B -19V50YET -F1P1MOO NFA1SI2
-5H59BL9 QWWLE2B -J28E6SN -CDZGUHU -1PVLF3O -81N4VWV 133FSIG -7FOFFUX -KGXGH96 -NZ4JNS4 -1BVQ2AQH
FB21ZX1 -3EN6PXG -E7NAFWX 1A36SD1T 3XJKC2GI 59KXZL3 R1Q1LM5 -D5DIGNM -1QS235AD 2P1KX98X -19JCPH1U
238E8XKR 2JE6I6J4 -2Z6L3X7Q -3AWLR14W -CVB613B -2P1SYD79 RIPRNUH -53SL2DD 167A1FN9 87BQR0C 1C9A775H
6MD0VE5 3JZPSXJ8 H3BHMR0 -2HH185IX 3ENLX1JA E08T2GA 3FAEGCKI 2BAF28CQ -3Z6EQ6FR -34UWLJA7 E2UPPHR
-7R17OHV 27JNFICB QMTU5GM -28UA27UT -1PNUQVBZ 1E857GCR -11MA5MJM 19I8LNSC 40J8TMCQ -1C3Q3KKH OWW6QN0
-1BV8O6DK -192VFS8D -2BRC04EV -3YI6YJOS -1UQDOTJ9 9ZRM60 -1DFYRTL7 -3M3D2OXV -3HKMAGPZ -1HVFVGYX
7Q48APK3 4RO8NUW3 18H6VYW7 CEZ06CP 117FQJFF -15NU1GM8 6S2ZG0DJ -151WI52A A2PPI0H -86LYQVC -13CD7Q8S
-1VQKLCQS -6WPKBWS 11Z5FHFH -50HNDXA -Z67D1MM -1ZG1LTL8 -QP28EF1 MJYEWRN 46E2UMX1 1G1L0OPB 1AF6ITP6
-LO8G0QO L62XJXW -96DL07L 3KMID5P 2XPQ5NN8 -1DBRLZX H05W6RD -UGAOHXE -456075D -EFXRKMY -1XJZTFK
AKR2ZQ8 -1OGFVTCF -MZ9LSPR 4G99TVR -IZ4EPO1 38QFPGR -IU1PI7V -1QKN70R -X84KRZP -1FKXTMRU 1EQG3MEU
7BH4DVV DGGDCYZ M1ALU8Z HYHABYG HMWTC14 -L6XV5BW -M98LLSR NY0KTAX -IW8UZ5V P5FFHRK 4138AUF 1366EIYI
-3ASANFA9 -41OZTGT PCZ26S1 FV38ZZU -U4PP3ZQ -97ODJTJ 2CY1G5KM 15FSYHWT 3O0PPTZ 1QIJDA81 4XPNVEM
HO4S787 -7IEH9SA 1C11M12 -XQV70LW -KDET7FD -1BXD6B7T XR659JS -7EK9X9A -5UU67P6 -UB51DBM -1NFKO928
-182EP3J8 3080V6B 9FYQU05 2BLZ9QIQ O4TZ7O5 AH0CQY 17DN5V8 KQ4Z94F -1E0VNZHI 1KZH1PTG -3NK5PYT
12C7WSL5 2NMAVM4K -1HZTV4ED T70KSSO DIVUB3G 7B2ZGP3 1R63WOLG -Q2GAQFR -2069FUQ9 -VRAO91D -10BSC8R0
EJXEBO7 G3EI91H 15ECCVAR -1JQU9MTK -OCFV88E -ZYN16E -FFSU9T5 2OUND4L3 73LIUOV 7FY4LIU -CWON4ZX
QSK32RM 43Z7M7W -UQT2H0S AB9Y1R5 -CIW68TO J1T88O4 NX7IUA2 -96TVQ51 Z15F1L4 -17ZBRVKN -33U8LM8
-4E9H40Q -GR5JRDY -JTKVTUO D0325F6 N7ZHXW8 -L08ASL1 -363UTU2 -8XBUTKO -YQS4AAV ZF78F3P
"""),
    (0, 2, """
CC8HBK3 6Q6SDHU 3FSCKGE9 YTI46G2 CXZ5N4Q CRE26T MFVQIME 6LQYWU7 -3JOHFH8A QJMRRII KDZA0F3 6KVCGETT
GEVPLVI -Q0NC70R -G452R0B KB9QUYB 10KRIKGS 19C54SUQ L7UBRD9 -22IJZPYW 2Y3ZLK6L R53JV9L 4IP50UAD
V1CVZKP 6CT4BDOX H1IP1BT -1BG13I06 -16JHXII8 RTYDN67 2QS7LE13 11W5SN3X X73T1CT 31CJ4OVS -2VZ0N5EU
UZ8BIEC -3V94GCU8 1AI1ZXQS LR1DRIA -4431YBLN KH6J1PP NF6XT0W 1MULJDVR 1ZBLNC5U GEYJ9DF -OJRIWX2
PQECOVN 1HH8D70C 12FGPFPU RSEU8GP 1X7XCHI0 1J4S1GKG GAACUUA XXFZ3BA QUSTF7A PC9CABZ -K90OXUM 4VCCFO5
13GHMR7N FGTEENY 10G0MR86 UPXIM19 O4JNW1Y LVXFFBX N1XG5Z5 20V1KQXS 9MN24GW 4ZV27AZ -10ZX86DR GORDCQY
1ZN3VA6O TC31MVW 6W0AZMI 29K89LQN 1PFT26A6 DWPYZDY 2RG8NRWA -211X4BNR -17RJEBOK -2ETFKS59 -1X2IAHIP
-2SK2Y633 -3LHBEPSD -3OGGWC7I -3G19IPSE -38H3JC7T -2C6MGD31 D9KCORVN -UEZ7WGE PFLTEEZ -1R2MVIRL
-198IHKQ2 -2O38MHZL -1IWMYQD2 -46U4Y41K -1HXOZPRP 7JKRNON X3VLPL4 -VW5FFWL -2B6F3IJP -1RT83XMF
-1X9HQODQ -1I1OBMC9 -1L4TKBI4 63Q2AAAB 4URXEPMR 1F74P3JF 18S8VI8 1928DFS -7K6HV3T -F9289HR -B0SQEK
-2JYXKMZ -C7FWRKI -APXUG24 -AR869IK -LOHGKMY CWPF6LL HRQ8V9X C5384I5 -WE4P0RJ -3329XJGG -8EG6QV1
-164CRER8 18TUD3PL -SZ8KFAN 1G0M5DBJ -19ULIB7G -1WBKEZJG -4ZTJF1IT -TY33ISG -SZIWIO8 -18EGDECS
-1738ATMV -2U6YGI3K -SBHM2TO 6AL4ZQ9Y 16VLP669 52YPPYQF E47NZ4P 6IB48REU -3GS1DTP SNIKO6S Q98WJMR
-FHISSUU -1HKNI13D -ENMLO24 -CXBSYF0 -1L3TFJQG -15UVBMPN -3831EWT -OYDPIOA -18VUOO72 -12T6GXJB
-G1DM77L -7I2QNAX -1M4KPHQJ 1GOSV5YG ZI8NUT0 156O1B7V G1W3VLM F0MUGCN 14V4A2QG -BWU8BQL -DQXZ8A0
1JB211UF -7HZT8A6 24VW0OT1 -P33C9AE 1HQN7W0H 3KPQRZ1 -27VP6111 -2EWCSRJ2 -KQN5C3F -NSZK0E0 -6HAB401
-79QSK58 IQ9RZTI NLG4JVT ZLB94TJ -MXGNDNU LNOH826 -FU2UUC0 I7JZFSU -E3D912H 2NVI1CPQ 4HN8641
-G50OL63 -3HWT1KB G8QZNHT 1G87A8BS EHHFUPL K3891CJ X1HT9E1 -236GLZY 6FXFD8L 9HIGYH7 HHTCX6W LBLX604
25IN8N2 U0N87AO OKJA7H2 -17I8RWB9 -QENAT6Z -Z7PMFFW -C01DDYU -XJQS9CC -LBF76MG 73ATYRX X6FLKG8
104G3JI5 LH8Q67B -Y2TAIDI -B3OFO2D -85WDX6Z -33BB5D9 MJ126T Z2PEAIR -K0NHRPV 1LVMR97 140HDF3
-68AIWHS -8ZN4A6X -M5YK7C8 B98V2U -30L7CDV -L7V9V5N -IXCKUBK -I7RAHWK -15CNULDE V6AKGOT VV54GOA
ID1XJUR TIK2A9A PKON3C5 -VB2Y5UU -FA6XKOP WK7GLOY B0SDDE0 1OK947A9 1UOPHI0X 9730EGY -1Z4TGP02
-7NP21SL 168C9WWS -1CGIH3OB 3HIZVG9 5Z5ETWC -8ZVO3HT -3SK8EE0 -AC0I5LK 1S1QG1OX 3TPC2ED -Q0KWP32
-1XTI86JB -1RTAC14X -65ZL8D -TGZKAM -GOSWJL5 KF0N9BF 9BTMCW1 -XTF6F6L -3302USNQ CWVAYE0 EN8HJPW
TJYXGZE -6BZM6N8 3JIO3H5J -I0015JI DYKXC9F -8Y45AXN EDDXGIR LK7N1DW PV7KIVE LEIS0YQ Z9MYFL5 SQZAVL2
COY5HEQ LCU9VYE -2DFERG7O -Z89IRFN 1G1XGV2 -S7713KA -CHBSF5I -GIUWLZP 6CZ6NI1 LSGCIX -12U1ZYL
KVJQ7R6
"""),
    (0, 3, """
183FHCVR -X1HZMLU 2C8YNJX1 -8MB9CLQ -DCV7D1P 1KD7RLQW 1INXVKT1 -1Y0F4E2J 1MJ1DS8 2QDZWT9C 2XM2H3T
-2OGEXQZD 2AKSWDTE 1NU9GERS 7JROFX6E 1DVGSEFJ -1R9Z9VN7 5LC25KZ 1NVIR0DS 151UA4KT 2OWO0LUI 1LPDDBMF
-1DS8H5XE 1IVUZ5VQ 374E1XX6 5LZG8EI4 12C0QNWQ C93SDC3Q 1LLG5SWJ -3Q0MMEDC -GAEMM8D 3HGF7A0A 2ZCX6X1L
21O66R5G IYN86NR 8N9DDS7L 4UNJKN1 4YUNAID -1L7VP174 E6GYWPY -4737FRQ4 -AZFBQ7L -5SIPBMFV 32TZC24H
874EYIBA OW2LPFI -GNN0H0T -SZQCVEM GOQ24BV -453WMDLM 15B4177G -74DSGVVN 3243FU3Z 7ATFIIOF 93V2JIQB
199ZB8GU -293H0BE7 -1BXAAVAZ 266M7YMV 1IAYNHZ2 1ERRM6PB 1T3ZLSRC 4R7M1S8Z 81K2FN0 -OEQ1LN1 51U0JGX3
1E6UZ17G CFXL5ZT -5T5R2OX SS062WT -27SSNH9C 24P2968S 48Q0DYY -24D7GWP 3DC3HN4V 444CVKPB -11OF6LJS
87IG5OEV UW5CX2M -1041J5ZL -10TYU1VK 14FC4XKQ -PMEIU64 13A5T6QA -I9PI6AC 2HC3ZFS6 1YQPLBF5 1P2TS83K
2ECKHPJ7 197BMNAV 1VIBQL7J 1YPS8CME -1GE3XBK9 1CVCW8R 2QPXNYTL SIFDPXH 20FLZR7K 3JUTVJLA 3AHN6B2V
1AMOUY5G 1MIOPHBW 1OLZOA2F 3UYMNBLT 1ER49BIO 4CNGWD35 UKU3CRS -1FAP4WRA EDQYGWR 23HYLNWD 15A8X95P
LMXZW3B C7HXX00 47C15V4Z 2MY7O3NE 2ZXX88UT 6OL8AHF R6RQCDD 1K83CE9 2959XGAJ 4XWEQAHD ORRZGNZ
-2BG0VB3R ID516AZ 1VWVNDEJ 2CRQZZ1L 1OQLWFQ8 -FDD2CBJ 4JD2I6BA 1SIQMFB3 2HT77DNX 17V3IAMC K44PTQU
PPL1VHG 1O9ZEKZE 37ZLKKAE 3Y0JVG6X -3PXBRB6P 3WFTDOCZ -7WVHYX4 -5P6JIPQG -2HJWVAC3 -4GLS4Q84
-5N6A1CV4 -7HL5IAGL -2CV8XEWK -3KQCGRZK -3QO1N65S -5F9O7FJP -2Q5K9D11 -7C9SXVCB -501KGY0C -4CQ1PMZ5
E34MXIX3 -2DOO0SB4 18BR1FCF -TPTKU11 -2Q28LHFB -1EXNE1AT -32VS3CP8 -4W2KVNZM -2CAQY5X8 -J17QHSN
-1RVQ12OE -AYRCMTS -77OIMV01 -XCTTQAC -5SZ9S81R -2IIOGKZ6 -1ZO3EOVI 93BWPKQ5 9RID9192 -16PV1IXK
3G3B3E0T 4UOWPX1 -3H9JAGUK -2I0FZ9MO -OCUCGG3 -14XUDJKZ -731FXA9J -1TWMWV4C -1R1G9IF2 -4BI9LZE9
453SFW8D -1UNLO4ET -1GI46NRX -3B8U5PLM -2U5PY52I 57P7NJQ9 -220Q9Y9T AXS77A8V -6CJPOGX KNA0ODY
-7W1CFQM -MR9V896 -WVX44FI -OBOZK54 -ECCY5DB -197TA9V0 -19WXGB3R -VUAVGAP -2J5TQO8 -1TYTF5Q6
-BLI64A5 -12W3WWXK -13YHNW44 -1G39EDFI 1ZF7LT8L 1XWMQ5QJ -HQF3PRX 199C3TI1 -1F4CM5Z5 1GPU494L
JIW7DTZ -27GMDZJS 1E31ZMVD -1IYHBBLN 17Y6CJHF -3O96JC8Y -4K6A2HQ2 -54MJMXU1 -1BMU1YRS -2RLMKAJV
-1XFCMHYJ -2KLWIA70 -2MAZCC75 -1MIT4DOF 5TN2J2SR 223IYO6C 49VP53QO NI11NED 5OY1V95N UVDZY8 20CQBZ7M
-JXB38IU -1EIMHOQL -3C9E59OQ -JWD8SVS -UP5OJZB -3X5H3W5Q -10687HXS -72VQHR4 -1QVWMDLN XES476G
-N1FUB9Z -R6ME1UQ -1UC1RDSV -2W5NCQKN 2AQ0XVRJ 98JL5MC 33WC7O8M 19ZKOJV4 L5BK4I0 3F5G1LKU -15LFKJFT
-AR0ALS7 1G0O4A1D -U1GRY8Q 3M0P7Z5E -Y4JS7P8 16DMIH59 7MRCNIJ -1LT9PXUF -26XK8LTN -BCOLTI5 -1F1MHSQ5
-UBEW9RM -YNVV38J -K4VR43G 3XW1E4O 22CD2UNG R5MTQ0D 3OKMXL7 -BM6VWV5 1NF4CJ4X -1LKBFJV4 3OM72JG8
K0NL3E -11BCZR71 Z72GGJ9 152FVY63 2FGJQQWA ASF0D34 2279FGTK 13VF816U -DBMT48T -OZVYE7E -7JQFR0A
-T1SMWWQ -HA22K5E CUDV5SR 1K5L2N9G 1KY3GVDI -1LP00K75 -9018OTC -1RO88M3S -R927IR9 -E7XQO6I -1QJ6JI0R
LZOKMAZ 20AIE743 -1YUEQ9SA 1Y89Z04Z -VNZRDDV -2RRHJ988 -2SAA9Z6N -33P3GXVY -4P19BFZD -3LPCMWQK
-18GMZY1I -1JBXP1MO -1HRC5LXF -6X6D8JAI -1OF8SNR6 -5KRHVTQM -1T6A7HFW -2N0L5FFD 8T23FRCM 91163CYJ
-15SUJQ6P 2JJU6YOX 22WH8PG3 1Y92BD8H -OQ8C4UH -N92O51E A11AV7SJ -1R8329VJ 1RY7CQNF -I07LX9I
-2H4VAI2H -22HSZCQY -1O6PG0HQ -579JKFY2 -1ABMY94Q 3U2U5YXH 2FJS0WGC -26XMV8L4 1WCVUWY8 -DUN6XJ3
-1NMS3D0S -2BULZ2Y CWJLUXY 43W2QAAQ XCVQKFV 4DW80TTZ -1CE35FGX 162NZNDV -NH2N5SU 12DGQQYI -J0KP4QQ
-4T693NK 6L72DQRJ OI91HC6 -16Z5SFAS KFRU9CU 167YXE37 2G27V15W 9DAP60G 4I0ZWJK1 -JMYRP13 -6OS6J4WU
-5CB2OTF4 1SA1B8TB -6NB3WPGI -VO5AN5S -1AGB0QQP -1C6YGQGV -19VE83V6 RHMQDT4 3J5AGZGQ -4NEC1T2R
2OAAO5N0 1Z9S887N YP7IJ2K -PZCAUDP KNIL2D3 4UJM569M -75XD5W1C BDMDVEB9 -5C05QGV T7TQQ79 -7D4VBHV
-KF5P14A -1CNNHUSJ -5GR3OJC -18EQ1AFM -ESGH4R0 2FPEJLSM 1Y9Q8202 -WEQQCII 3CAKQPXF DD6HOE4 UWHDWFA
27DOYIK -5L73IFU -FEBZP9O -22A6MEJE 2GZNYCU5 -WOG103U -S57L79H 7ASQTQ2 9TN37KG -LYBEUIH -2FKC1A4T
2LF7XRFE -4M6NC4ZG 24MQ6AGA -B02N7EQ 19GP5UNH -WA6SJY2 -1BJFZO4F -2W9IG00N -ALJKEBF -2B6KVQS6
-30SYLK7T -F692ZEH -1ADTE5P -U1HH22L -KO6Y830 -6GBAQ3S -1W9B6TIQ -21STJZYF -20T38KH8 34GY7XQT
2IG87P9U 1OF735DX 11D0V6BV AAZOQ9C 28ZLRTBF -1MWLVLQH -12S01RDM 3B2TABGF -8EUSRM8 18310C42 -EJGX3SL
2OSPD65J JSDMGEK 1ED11ZWS 1MJCUHA -A1EXJ3M -1VCRK36Y BTC3DE 1UAQZR4E -2DWI8YNN -1FGUBK6 3SVYTP5
-165E13X7 3RLWBGT7 3RZOK33 1SAH3DRL -1AXGZPXM -1Z226IFR -13PKDD4W -3HZVHRNK 38DNLS9J 39GUCS5 -KYNXUG
2182JM7K -GIHUALD -19TXQ42B -2VCS6KT7 -2GI7INE -1NTYKZE4 1LFSJ18E 28K1NA3 3TMJQUDU -48W8RW3
-10KYNOJ0 1F7NDE85 16O4QQJB 28UZQ5AZ -7LRVO2T 1NN7CF21 YRDM1RF 8F82SK 3SWMNF5 -W66191J -1R728Z7V
-T1J12WX -28ZSEDE 21M434MR 16G8GJLT -1EK2P8AT YO4JFWI -3RF3P890 -6LY7V6S -1R2LDF7J -1E6SHY36 RNNODQA
2B5N96HX VMWVAG6 -1MGQDR4Z 1PLUGYH0 -10LRCXXG -SKBCO2D -1IC5KG1Q 41G5GOVI HWFZSVS -XQZ3UV4 -HIC6A5Z
NP9E12A ZY2T0DN SK9NLIE VZWZ2BH 1M949KWY -YNIRFOS -10UGSH64 249587QS -PAY98AD SB4VYMA FLFSO99
-C6GRZDE F5CEAFC -11KO9SW7 -5MDT6VV -1065JVS6 383NCLM BQ5WZYV -J26TO5S -1D3KS1M -AC23IR3 -IBVPQ5V
-11GIOCR2 1B87HP4Q -M3RFN4Q -6ZG43TD -KL79NB6 -WVU8WLW 15NKIH2K
"""),
    (0, 6, """
O5KLPZR -380PEZP EFUPDX5 -9S927II BAA2QN9 1JF51JR5 I9B215Z -9LFYFSM 3QQS8GH 2G4SIM3O WJHYEZI YXKJQ12
XUXOC6T P1RH52 OC9R5U4 YAXUGHV E71VA3Y 1S25YL4G JI4Z6FJ 7W52R1V -XIUR4DW -YQGB2BT -9PKFZ59 1YKJRORZ
6VEB291 -HE15LXR -WHGZSJ3 -HFKG3S9 -1DON12QS MVR8V0L 1YEXZKCD 1IKEPUWL -4VMX4JY -1S1KRFSX -XWXMZOF
-1AWNWKZY 3CTKPK31 2M7Q31YZ 7ZG1GUIJ SH1SN49 -577Q9EO -T3GFL7J N9UZKI7 -M5XLPT8 G4XHQDH -2BA9HU0
P8CQQ17 DXMXO7P 1SMHPU5A 1F0PSYJ0 TYTJR0V -81LRDPO -RGER252 -LWXSJPG -14TIEVGI 33B72XO -SAQIOJK
1ELUJRWR 23771MME 4IQ1L40T 14SGS2QU 3JFX1LEA 1CGR3XCO 17I5C70A 37PRAEF9 KXVQPZY -38OEM41 10LQVZW8
1WEPUJFH P3H22YY -WN1F5TF -12D53914 -13GH3PV8 AHKA44O -UIF8J9U 2QUTNQMF -86G3R4Y -5PXCJ63 12FEG166
L8IH39A 450Q3AD -18D9E0LH GJRSNJX -QTWRYGK -W0NN1A3 GW29U0W KBNOBM5 2QB5MFFT -20BJ4BQ2 3TD2241
-EGS49L6 -29M9IJPB -Q0V3Q0N -T89CT9P -BD6ETEI -3YDO5WB4 -1TRYUR34 -2JQUS81G -2XKOWCXJ -13PV4914
7PIT98NY -16SNTDJG -D2MRPMA -N7Q6T27 -1DB2MIEL -1CQLV0QM -GVX3070 BWMCO2G -227NKU0Z -16M8UOCN
-1JMHQW1W -1R8CAQIH -PMGP4IS 4WVGHKUB 3UIMZ3TD -1C17KK79 -AKXJXFA 8YK4RJF -11KVV9PL 5V1U8ZA -HFKR70A
-OY2IVXI -1JHCM82U -EDXWOR3 -3S6LE3Y2 -1OLT2F1J -1ZJPG7NV -1QSSA3JH -2AJXLFXV -14HWWC67 MZF7S03
4CJ8VJG2 31WVBMPP 4CFP8BDC 3TF6ETA 8AOHFZ0 -C5L8486 -KAJ1CSQ -H3U64MM -KCIEX03 4EALPIN W8D8R73
-KDPKTRJ H6HTWCA 374Z7BU -JY4NAYS 61BMOK1 -IWRJGAD -AEQATSS -1D1MQAH7 I4J2FX8 BSPFT00 -8VOUL6X
14T5NBLQ 3QFX0IA5 -BXH830 ZSR9YRF -NKKZJVF HLOKY6 3QMC2VE -H7ORQMI -3M8XX6K -QE848PV 8KYKFWD
-1A7FUQFO -INMYHCD -23HA1TM -129JYAD7 MUYAHM4 1W58GL6O SB1TYRM 1HP4XPLC -JILBC0B 1H5U1EAZ 2WFT5VM
-1F35H6U WRKJ62I 16J7IUSH J2I4ZCD -10N1J2B0 -9Y8J1QT -14J09F5R -1C3BH3L -A6XPG0Y 1HF6HRO3 10B8A7JX
-1COR1JPL -VTAQLD2 -ONL9RDC -TSOGP6Z -AVEIG64 1JJNO7IL -NVNL3Z1 -4C4KRJ5 -EX3R90S -14TG2UZS -ZJROSU2
3DC75G9 -7CQLCC -OKUGOYP -V0WFXY0 -XKGNMMU -13DJ477W -L1AHUCY 2QFG6D5T 21D62GLO 2450XEXR MCH30O6
NHHZFUB -18SHYWHF 288OB3CJ 8D9KMN9 -HQVG07D -UUAW61C 51BL0Y5 -XCB9TMJ 5W5BDJ7 13U4YOM8 11XACDCQ
Q979R82 ZK3Q2J5 -EVA5YFQ -CSZRKMY -4HFGQF HIP3VI2 -E26KBCG -BU3ZHG5 -2AK2EOK 219IIYL -CYV7H8Y
19BU6M0Z -5QPL4A1 5XFOOOE BR1PBEO -V0JLJO 2PLZ8X5 -176W6JS I3NVQKU -2TBT0BN -ZK0EBQL -1DAVQ8H6
-F9MGQNU -1HEZOF0D -A1DL4OX -1FDTYD5W B7OJF5Z -MT3ZGQ0 U1W6RQG O6A3XWQ 7U46LP7 RBG8PD6 NRLN1OV
I14TVLV -MKR54HK I5LRW9 1WUD6D5 -C42IDX3 1FUZG7GC 5LZS1J4 4NC38X3 -CM5CO5D -AJI84TA 1YW6UMD -MZRNAID
-3RADG3S KWS16ZM 103U5HBT 22456PN9 B9NMM3D 1RLD283K 5DZA3HO 1VTK5B99 -TBV5NJ6 Q7SP6DE -WP6XQOJ
-ZALG9K7 -N2ZTMBD -KINZPW5 -V6BF7DZ -D26DN7A MHL2DS2 -9SSS15U -811KY6L 1LXTBN1 -1BXXF906 1Q1KDI4A
YNE0G38 -Y6BQ7R9 1C1RQ29O 9IGYIFE LKBKUI4 11SKOAZD XQAHKHU 1I5POTK6 -12K05TE -1XOCMLJL -1BZE9W2W
4JNX4WU -1UDHR35G 27E1OCTH -145R6OM0 -19D1HW5F -12BV0HRX -1OOAP1Q8 Q7OUYHW -1LP9VMAP 18JCFPZD
-ZQ1KXGU -SGWL48F 1B13S0WX -1EY3TGQW 49VSB8DN -VCM34F -63NJYHI -4M4SF55 A1JMRP6 -20F0X4X -E7A66DN
-DR5YT4I -10OGKVDA 23EI7BU -N5E129A 5BOUHOE -90W52KI EXP5RQ9 CHYG6MH PN7O7I1 53O9WLV 4EA9CXI
-7FW845C B151FID NF0YGX 8CUKDS7 -GUWJ4U8 -7HBTUPV H2U84TA
"""),
    (0, 7, """
GKT5J87 -JFY89SI 12PMYSA7 -6LNL9BM -2SR05O7 18U820ZA G3RUPW6 -13ZZT6MX PHF0LIG 2EO46RCJ 18SUDT5U
O0WD4EC V55S4R6 HXGO1P BOONO16 1APEXNSW EMSGIGQ 31BVP0UI KVPQIPJ -HHSB4DZ -PUHR09T -478KGL6 -CQD0DK4
1FJFPAUX O2MSL3T -PB4L0CT -1WRZIMV8 -NHUCDSH -2AMMBCET 2C9K425A 5TZH6K8C QM6N57J -XWYQ1IP -ZYZP9NF
-11EPROU -1E1NWKUB 1XYB2AOG 4CJ3CD5S 3WTCN3G5 GZ0NXPH -KOUVVQW -MRNBX0C -1KR1OC9 -LZ19QOW SOBC208
-G8QS4XJ RCWS53Y 1JK9U9X3 10U6BMCX 14Y7W5VZ S6ZSDAH -ZJKSMBD -5TDFZ0H GX309YD -5RL4YOL IT2MNHR
LD74HRL 1TSQUYDE 2FUQKWB8 28HJX0KG XWJFK7I 3OEKNBHT OGVKHE6 WVHXAX8 3OC9EBT4 105U29V -CTRC636
-FTKJYYA 75RYC2R -1LTBNAF0 -2SHG8P7 SD1QB1M LB6P6XH 76FM4Y5 -V0QJU3F 16QXAJJ2 F9K6G5A -H0ZOWX8
-C1VI26J -3VO2QXO -8TV7UJN 1ADL9X52 33LPVTGD 32F0N1EI IHVPAEC 1PAF2TD6 19ZFYR3 32PNH1T4 -13S8QNIX
1BPCX7XT KOKZQXZ -SA2W6NZ DFHAQ97 -1SYG1MWO -33FXS5SN -38PBRD87 -156JRSM6 -29HDXZL1 -A9YE84V
-2KBU56QD 3LL7EBBE -LXG1GFA Z487J5B -1IP1F4GA -1ITXB5G7 -2U23IK10 -PHZ87U5 EV1B4N9 -NR5DSPZ -8C2KUX7
-2YF20UOK 1IOPCHHI -1BE2NX9B 1MSGLP00 51JQEOQJ -VFUM6SX VJAFPNA YI3JJM4 -19HLTJEE ZY3DD99 9HG45H7
K9GJD8H -1K6I8922 -31KGFWYV -2DU4OXXQ -12HSV9QV -1BLJ57EH -1WG0WK40 -1DGUEARZ -JW97PEX -1K8LPC37
2K7PT4W5 KEXYHOX 4A9OLQ5H -146KXNX I895F3G -BRKXYH2 1G9WWG1 -CQYFWPW -ZY69JPS 3RNWZ88 -6O0XC3N
-NELLHJF -Q3OXRQU -D772NWG -14OD7QLE 76DF3RT -13EKJZ22 2USDPD7 -PYVL8NB FNQTLYP 158S1H51 -RL8GKRT
1CW4QU40 2RUC0663 9FT4CX4 NP711R3 -RI58WPX KYAZ0BP 1861BF0L -3S9ZPPD 1B6H6RHR -ULQW6PU -1JARU06H
-1DBUHCYE -TLUBXXO 98CE2XQ -WHE5HTI -I13DNK2 1W4OUT52 -1I3JSYCA 1PFJCBKL -UG7J5KC 32A9CY4Q -34QZOBX
-1XOBZN1 -6PLU54L A7EF97 -P035C1M -5FJUANO J8ZCOHX DEVQLVG 2V23RLH -IBMNP93 I9AC9ON CATCYEB -3R6LRR9
ONCKTM0 -76OX5V4 -2PNJUCZ -8C9A5XV DK0M5JZ -JGPIZGA WBXI5A3 -WTAOAWQ -17SWJSIL -1RJAMPY2 -Q56M0UD
-OIY5EAC -1AQHOXHH -HFWRUS6 -29W1H2QC VIY8HLD -1SFJ5VIQ 1U986OGR 3PV5JZ3J 14S24Q4R ZP8GNMY -U46NSW8
7R1JHZK 36L9Q85I -M0SZZMA XKMWA2H -SKVS9O0 -1HL14J4Y -17SQ2LGV -1WITE1B 1XX70C39 1173ZNWM -5UHIGO7
-RJEROJZ D9YUT11 1BXE927I CT3BVRP 1SYUXRGC 4V6US3B -42EYVGE AQML2SE OEELI7P PY9MAJV 2ZDVZQ2W 2FT276D
9310T1M -BS2WNY1 J3UWJNY -COLMENP -F9X3QR5 -CKO52HW -PB7PNQ3 -1M9OELW8 -1EVWM251 -BH2LLJO -2F5K2L43
79AH2IU -2DZGH2VJ QN30VLU -1L77XR3G MZI31HI 25NEH28W -UOCGY5B 1UWPSBDQ 3D3W1CK 17QZ7SGU -1T3SYSFQ
3RZMD39 1QJKYZSU -RE6GS3B 3FYDVDZT -BFS63X 52SFDN -3VK8ZK3 -ZHTKY7W -2OS55HG 9QIA84S 43D2IGM O36C0F5
19DFR6AJ WPMYGHW GROLC9L 1LGXG752 -7VGJE1M 1JXJN3HX -IGDBCIC U013MV8 -D17YRDZ -ZZQGWDQ MZDPQ8F
-14HMVRNN -LSQIRYQ -A0TX92W W0SHPHY -6BA1K1A -QRH4W9X GSFZHPI -24ORFGHU 1MZKRG91 2UNXRL28 -1COHABEX
M55LJ7F -ETW386H Y6FBJ6P -4WPA9UA -J8YF91F -G16N1B -15DVV1CB -1BB6G5B9 -18IKHLO4 -EK4XAPK -36JSQALG
P0HA6AB -LTZP1U8 YTBTV12 2920ITM2 -BS6RY81 1I8ELW1A -110D3XJ0 IY2SRXT 1ECH6CUP XW120CT 2NLR0VQ5
-1MR6GKZY 41LJE9SF 8822BER -RMONNVS 18UW8YX4 1IEZNAEA 1C8DVKSL -JESKU88 -2F4TGI7N -1F2N3SBD -7GFD4DF
J4I2TSQ -IP86170 -186UYB4I CYCIREA -20YK4SOW XFV8RS4 -GIKGGF5 SRQ6OQ1 -HRN0PCI -ZTO7DBC -2B73YRVU
-3FGSQ7Z -7BHLGIC -18PTRXDP 2H74KOOO
"""),
    (0, 9, """
MMWBJL7 -A5RRXGU U2SK9AH -IYEBCTJ L9OFGPH -DMX6JVN 11U86X0C NRRAAX5 -25CFKCP3 1DTQWFLK ZQDX282
5XFLLK02 ROBKOFG -OWFFX7C -3OXOQ9E Y0FJAFO 1T1TZUYW 1IADM2RD 3C62PUT -1T2E4W5Y 1SP6JVL1 -4CCLPAX
3TPIPKR5 KZ1DRHX 9CQNVZMK 1A2RI1HT -T1HNFUJ -5XUL8XY UD1T2QA 1UHFOUDC 12RN2YMA 2OYJRV17 55UJK1YR
-3IW50ODY B69U7B6 -4EF73HH0 SMP66VQ -QDXELD5 -8I0WB4ED -2LP567H2 NV4Z15P 1WOFO5MV 15J9IZ6P YGWR9X6
-F3DVYBH VGRUJ87 14AU4AKV 18JZ2LLU -1V8SL0G 24SREK2A 1MEO6N4Y Y0ASWNV -8WTS5IU -O98XJ7Z 11TXX6IV
YO80GBK 1AK9R9UI -1K0ZTZGT VZ5H3S7 1HVZ0AVB 1JOIOPTD 162RB55O 2YXKV5UB 1EU7K6NQ 2ETDKONY V829W6L
ITE41ZZ -EZGF95X 19QLXJOA 1KXB6BNQ 16XXYI0D -Q97OSEF Z59YUIT 13GVHFRE 15RTYDCE 2MZUUYTW -2M4KQSYD
1A0D6HM9 -2Z54XRIT -3H7W9W9I -3KV6R2PS BABS31R -5DM6ND36 -49N1Y0AO -46ZRJ360 -3Q5R1HNK C4S28ECH
-16K89H7D 22GRC65P -VIY39NK -1CUE78Q8 -58YXLLAJ -2SLYAG9C -4DSQ99S3 -25SHW7WL 265L5SWB 4B067JDE
-DHVSHSD -2GPEMRZJ -1SEKRBOF -1ON7NGVY -287A888K -1JX8WGCA 584476CW 6VRHI24T -1Y1LYMFP -8PKMT1
XW9EI6 -4JHHPS2 -7VJHMD4 -40CJHIQ 7JN86EK -2RFGF8J -3PVATU9 -3EL9Q6J -G0WCCQ4 E2UM04G 3LJHJKS
3XH2TQO -13EK14QP -3E8B8VA 133SMWC2 -YA9SM75 LG7P9N9 -974J8P3 -DTJBH50 -44I202EZ -2WME1MSF -8M3GAYM
-2CYQGK1U -EASHXEM -1KREGZKX -ZOTNO37 -2GBTS3RX -URNJIDM 4B1HWPHP -FBWWJMU 4TTUKM5N -1N1UEK2
5GAJH7S6 -44K8IGF CGFTUV 4EZM8TP -77KXIOZ -A77MZOI -7F153HI GCKXIDS -DUWDIID -I6MSQZ3 458JT4N
-BK7F7FK -G00W69Z -BX95VYA -D2I4SND -77GRPFN -NQMYMHQ YO5PZ0U 4NCQKQK HXIPU15 5LJU7OX 81OYSV2
9ZFGO0O -Y6LEATP 99LXFYQ FCZWT35 -KEXAZTG -AGNL20S -X9G5MGV 247E7BY -1NPTI8BW -NJ4JLY4 -11GZH26Y
-WGOQ1GK -258GU4V5 -1C5RTBHZ -1A6TSH9X -11UL9OIO 9IP99JV 3A1C2X4U 1AGKUGZG 1KO8ES0C -6W35G0Y
1CN7TRSS -3EW1WL5 22WF5ALD 6YLRIX1 -OX0SI8S H5WYRKH 9QF01F1 1T5NYA0T 9HJ9PN8 218XUC2N 19ROPQ83
-16WVKSTT -243PP06H B575HIK -J67SBTH AUU5I3A E48GM PA50TWG D5T0Q29 -XWTMHEF -18L8IEMY DAKOHD9
-1H6MWQM -ONBX2QV -2MRJ7AG -16C540F W9DPNLP -WNEIGPP 1GCFPN4 1NHIZNNY -HDILMQ -3NNY9H3 1ZXVZZCI
-BW1WM2E 8FBTY9V -39EB06W -Q8TWF5Q -8M6CD8A 6L0MXN2 -LM4L7AH -PB6JO93 -J0NXDZA DJZ7FUQ -FX7624W
-HX0V9J1 -JOY3L4V -14WJ2Y3M 1RED0G5O NFOWHCG 7TM0XIA 8W2EGLQ BDZNEQ0 -16U7E5T -5WBW08W KS1CBO0
G74LVKA 9K6YGKB -JA8Z196 406ANVP -18726KYJ NTFSYV1 5SQ8QIA 7CVWWH2 19XB4EDX R2UU79C -ITJJJS 1KPY2IC7
JEZ1ECK JCXK4UA FZ2U5OI -K1RUUZR -15NY41YT -WF4JQR6 -CI0IQ7I 7AK6TBI -7135ARZ 8YYU46D -16F7AJHG
-OZMNJZW -1IMT3DBV -120VPN1W 51ZUVZX SM2QFV6 9FWKNTR 24RB20L8 -NGD6BYK -4QJHCJB 1BENIIC HKBFJG
N4Y2GE -2KEVQT8 -7E5H2DS -9TWKSI4 -4DNO2NV -5MX2ZD5 8GQJA8G 7RXXEBR 7RPU9TV -38P56FG DK0KZH3
-3EH4OYA AVQRIXH -H7DDYJ -5Q5H009 -9JQ27ZK 4WWVIS7
"""),
    (0, 11, """
124SKGR5 -LV6LM0Y RXA93HH 1JGCXI8 15KT0A8Q -Q71AAVJ 1F38I6CW 6GT5G9N -SBN6LF3 M11HYVK 9PI1DCJ
398I734B UYYVQZQ -12UBN4WA -D3OII2M 19Q2LXI2 SHHCPCA 2UMM5E3D AIOIGLY 63TWZ1M -648QE6W 3GBEKMN
G7QM93H -GZCMFP7 2FMGRMJX 1COCGD3Q -LD3JGS9 -QTIYRGF 1AWRD33G -1XMG7A7 -ZOSDRO2 RQXDC9B 56ZMD6EV
-2XN61GA3 -JO1I1PN -32OO5NV NZL997N -SHO5XOW -AQL67QO 1FFDOR0J MK5N0Q5 1XD45B49 -MAK1P4G AAGWXAU
-CTUDLFK G9KF5PF -2AG3R62 W4AWHML -EGW7Z52 2S3PMRI QMA8GH6 TRXRO1L -EQIS9BH -AOQO7GH S8931G5 2YVH7D5
FC9AOEZ BDTWVN4 GR1VSQD 9CLRUJI OXTYMPO -GRHCOS 21AP3ZG5 -6VO0S8Y 1W4EKGQG 2H2EC9J TYZGDF5 -CCOLVXU
M2UKOGJ 2MUYX0D -366NBRP USEIII8 1KM71C8W -3P6X79E YNFZIZ8 1CNMUUN2 -2QR4S6KA 1J4ZRZCK -30QNVD7Z
-KLAUN05 -23RB8FKC -WZ8TNY6 -3LJ6TKTB -JXAVGSC -28RHAFOH -263PZPRB 77JG17XX -129BBP9I P8CTVVV
F09JJRR -18NAH71Z -1WS7SWS1 -1V997SN3 -711DJ73 13D2UU53 18GJO55U -LI7HTGC ABL8EPW -3V12BUFM -XZHA4L
-1NJ1JQGM -93KJX5U -QJ7V1OY 2WK59G0I 4S26KY92 -25CI2CKF -8B3M91G 5PHM7Q2 -5Y787CC Z77OKV -2PBFPL8
-99XQO2Z -I4MPI0F -88IPUIC -4ETHMSS -F7T5YNF IX4YUUV 1UY1AO5 B1IKCT3 -YT2RKQH 46SWDU0 12ABIA1G
-15L6K0FD 1G5724WX -GSZHUQ -15OYZL3I -33AE565Q -25CTHR7G -4HZYVRK -1MN6HUW8 2TKJJK2 -D0VGRN6 IMZ5RZC
-1N4ZNW93 -OIX4YYD 2LH0USMM -1HX3ZPXK 3M4AHV12 BQO8I06 4C2H98XV -1045BB5 CXM2WY4 -FQXS4AG 7F4N26M
-JS2ZD64 QM2VLC5 -1CF3P137 -1TE9A89O GVANBCX -NQE7LDY NX1620G 1EA72DC 17H227O -33JLNII -5RHL7RG
-T0B3GOV 3PM7RKS -1H5T2YR3 16VQARUR K2AJ9QD V1KBFTA 30XM88D2 -14XQNGVN EW6ZGME WG0KKIF -1KY1IH17
-SW833N9 -1K65ZHNH 5HYWLND 30I1045 -2N8ULWI 9IZKITU -1EH9H5P5 -1VDZLNME -3LPAL3A -166LALY9 -G7ZZTXH
-1SV7XJL 34T9W096 37MR9JAV FUCG97 -DIMI46L 2B75DQE -28EL530W 415MOBC4 -15NCRJ8 -3PPQ084 5H1LWY5
-1K6T8YI O89ZD4E 28YB3VF VCN1JTT 3CNRRPB -K2DZETM -DD1J2JX -CTHHP28 8KB5ZF1 -OSYQK2 -40YXQ8H 1GZWEKE
2WWEOS9 1HVERMU 3ZCLJHY -2U7UP5E -3DU61LT -76VH8M2 -UGI5X37 C2X4YZH J6K2RKR -1AMLRPMM 7JG7ANK
22NJXB7H -7G4831H -E1MF5ZQ 1W82YMO1 31XD555 8JUB5PP 3Q3V7TC -ASGRNVX -D2TB3BA 2YFSQXE -6WVDRL2
-2PAAVF0 ESIKBUP -NY5B6TQ -Y2690Q7 AEBSJ86 -OYDJKJM -XDYBK5X 11B8FBSG E3G6ILR 98O3SXB 7Z35YBH
QEOXW8Y -BI3BK44 -3FOGWJA WML86LJ 2STTXOF -KUGYW6 -1FMSKP2 96MZOHW -R9HW0CF R6CKOHQ -Q0TFFC3
-1GVK84Q5 19U3FDS4 12DVA2QI -GKILCHV 1QKM6PNA -57ZSWKY 11C4OLSF -ZX9KOCP -83DUGXQ -DSM3WHV -1M1FHY44
UM34UCJ 6ERLJVN NMTRXMY ZBC9O0W -19MGDZBV -HX1RFF1 -1KTGOP4G -B85JYSK -OMAS1ZU O4NWOS7 6N0BEHR
2TLSS47Z -1POV3Z1X 2UFR674 -3N6CSV0 41FRDDV -3137PV4 AYG1HBS -AVLOA7C -48E7IK7 7N3DCTT -KDF12Z
-1WQ00CC -4242L54 ZPDLDK -HYUOWC 4EPL35J 8MTRC36 -21XXFKO -3FYYQNT 36YOG9V -6564B36 55NQM29
"""),
    (0, 12, """
XTCTLUJ LSCKGU 1GXG6OMD BABSTAX 5U8BHI8 1906KBQF 15G2RUNN -WHK47MP 1136AP1K 2MPRBMII -AFKLO3E
8XB12WQ ZKJ4EJ9 E7BBVFL 5BM1FCFE 134W7AW9 BA6HLE LVV81QN 1N91KIUI GCYN6VK 1LVLDM1W 10VR8DVN -VVX6DSA
JX2VTJG 26QFMSS2 -NL799GU 169UROJ6 3F2TBQVD 1K98PEPQ CX3RGOO -GA04D9M POKO08K -3M9Y51F9 W4LJCEH
NLLUF4N 7ZDELB22 -1YWPWEM E27EETM -2DIN5A4O -1KCS7FEF -2F5LWYBG -CCVB61X -MDE4ZUQ 2AFJBZPS 66FV67LV
G2BUICJ 20HTVULY -7ZQU04S -134MN8XU 2O3SSA0L N0QYCZO -2IQMEYQO 135GT7Z4 1CTN8XEP 6ONF1BR6 W2CGHAR
A4UJXYC L7BMY8X 108FHPLJ EEFWT9U 156KXNBB KM1MRKC 1IZSVHWB -QY7YNNM YTGKD4X 19IMF718 K69Y0IB
-B07CHHI -2ZWMFE6 17BJHGCM 4R91IX15 1J7ZRTFU WZI8TI1 -2APY67CA KHKMNPH 2VOMF2GB UO78U80 7LCGH9QB
1KEZ55FE -XHRPZXH -27EUROB 1YHQYAFE -206NN8MR 1KQK7YOO 20JZYVX2 3XK03209 D2U7SRG -12041CE0 1KWN100M
433Y90I 4G9XBRGY QRKUMD5 -54ZZBSP -1I7EOGS 1GVHEX6S 2GBIO2CZ 1FLO0CWW 1XXRK0B8 -I5D34VZ 1KDH8FCQ
1D4C8Y1I HD4BTIX 5872W3LA 7LJI22K 55DL5H9L 22BI6IJX HCQZKMS 1J9S546O 34DOUOG8 -1C0S2Q1V 2MG2HTBT
2GMR1ITJ 4CZXEO2E -B2C751P 7MHPISI 1URMT55K -HW4330U 2MGOQNB3 1UQYH1GP 7RJ5TUE6 TWWO3CO -QP49PW
-ZKLVU0K Q1KLF5F 75FDPCO 1RTL2E8O KBW4OHK -773S1GO 3ICH614H 1CMUII6S OYSCDES 3VAJ2TNN 1MHNXBAA
32TE8X91 13QW8HMX 6A9QGUFM -3PVB7KZB -1K336AWX -16CMS9YE -3TRB971H -2ASHN6DA -4Z6YD5PG -2NRNFNQ2
-44C6ANMF -TQ9YU6U -69NJ8XN2 -3X9G03IN -6EFNRMLS -4BQNR296 -5K6NYYLS -7LIOE8GZ -5WGUUSZ2 JH43JEB8
-1XUJ9SRU T3AHSUX -NCEOHGY -3F443J3Y -2N7PA7QQ -2SHLC72L -3F0Z534P -85R0TEB 6JTG1PQ -1BY7CU20
-1KEAY9VV -5Z7VTWAW -2DFGP0N6 -5BJVKRW6 -3ESRK110 -3BFD3UHW 9Q1WQ362 886P3CM7 -1WRTEDPJ -2D3TPTSX
-1I8OBWI2 -1ISGV5WE R4XVJNT -2DL4S0EG -110EJOZ9 -4V61BV64 -ATE1MTY -2YAR2IY1 -2A64WXKK HUABN32
-1KUUCS3B -1JJP8Z04 -7DL9GAAB -139TSNVC 90MJS22N 1ZEHW1DC 9REU2MU7 -BTQE4LT 6T0P6S4 -KOQ5AHJ
-110DNJTZ -2FKAA5SS -126YJ122 -4DUTRD2 INYT6AL TLMBIYK -107TUC8P -Y4P17FO -34HVKRNX -KVDTA4H
-1VCEFF27 -ROCT07W -1PLMSNSJ 2UX6O8LT 248V6VVD T1ZWPBG 2FX9JXWL -21HH1RSC -RK1XC0Z -8VPLYMV
-1VV2454O 1GYS9RHU -256KRL4M -1Z2RARAM -7089E5BI -2AHKX2E0 -1UBT26VL -25MRN75X -100XLNGJ -3MW6Y4DV
-2V3FUERX -6H3Y0O4D -1THKULRV 8510IHCR 3EBJKRE9 7CI5Y8F8 19D39VWL 92VYCHZ0 AM301CS -14CVHGY2
-2HDSV8H TPFT2ZC -1ZWBOKCV -5L2K7C2 1AMMZX3W 1B651OXZ -HXF94XB -2FPU5DEA -6T6LLP3 -1XYB7VTL 1H825T08
-13JUBPEQ G4HTP5M -1D0KGA9P 1LK04RD2 X4D00X 16MLZ4KN 15H7F4NY 1GPD55D 20CW9WEF -13PX4QYT VHR29M8
-99PBLMU -1PGMH4AS 1T5K63YN -RDZRQYG -1E2BU5JW -34BTIREM HCKPGYT RDG13I9 -KYNZ8XH 1GTN0VGM -2CGJ4L85
HRXQYUZ -2L5GZ74G 11KUZIO9 246PCSGT 1KBTKM0G ZD7FD29 -TWNP8WZ 219YXM9H -20HQPAS4 3A03HYID 80Z2S3C
HO3R847 JUDWK2V EXGM00O GZOBOZ5 HF2HMYG -4TG67R3 SN4BKOY -6JRHYO6 T203LIW ET211NQ 57NIGY9 -7NRHXM9
MMRKARO 1WXESNE9 2RGJ37X -1GIVUGZB -9Y0EU8A -2CKZ5MV8 -O7CSCL1 -1R0SHQDR -LXYUTUG 2CXYOFV YB3N1ZO
-H9YCSQN 8G3CDE5 -1HXJ97DA -1O0TNWTP -6DB2909U -1EGM5JOK -I7O5MXQ 2V59L07F 3V2XJXJH -2R0I4FJG
-1JY4RW8C -6JN1F153 3GB4HSZ -38PJ20CC QZGX2CL -I9CKNSM 59K8DXSH 4YA0B64O -GNARGK9 3MQPNO4R -800U7T9
1PNQY2D5 -14Y28NBE -C4NGL7K 9A4NP8SW -YGNRQUJ 7K641UE -Z21YL0J -1JT70AI2 G21AH8X -USWX4NC -1VXNHGS8
-282S8A54 1UL0REAG 113AMYTY -158YBUD8 GQ9AH43 -21NANAKQ -3E28L33 -2F1GQWAQ 19R2IP0F 29GFYWB9
1H3MLLTM 256G8VBJ 9L3CTKC 2JM892ZK -10I290JT 1JZTZ2MJ -9TQ3F0X ZY6QSG9 2EDDUUEF 46U2J6M 733DCB3
VBYEWZ5 6Y8AJ2S -I7N8W4Q -8PXGDO7 -K0DN7L QOJTJE8 -2D5FYLGO -HEWYFTT A3HPE31 -2D5KGTEX 45JM950
-21MBQOAD IFR5KYA -2TKW8X3W ZHR8WL4 19K1FDW0 -MWADU7Q TXNFXLD EOUR3EC UJ5KD81 -13EB8GNH 8PM56M
93ZP6XX -165YUY46 1UY0TLMP -45N4BAL 56LKTEQ -IVWQ5G0 -C8F1L8Y 2NX7FMWZ DT1H1E2 -56T1JSD -1NSRC935
14D95L8L 1S9BJ4RO B4V0CJV 4FW11Q9K -9ND9F13 2PDOV1BT -1OQ407OZ 2P8I96CS -2D28X755 -26OZJPLA VDE44N5
-1WTUOBF4 -58CUHI7 -1P1ZQ9II 223UXOLG -3P234JY -3IVA5WIK S4MRH89 -1SVO3NVJ 3CTZT1M7 -33X8AAU
-RV08833 DR8Q5B4 9PYJV3Z AGT53ZI -FXYKF25 44JQF40 LQBEOVM -26U6AR7R -10RTOJF8 AIKMM5G -O5C33EK
WIXYKQR -1DUI9KR2 -138XUA9Z -2BZ6JAV8 2191AND8 MBL97YQ 1NHW522N -5FJ2GLD KHFXCSS ZTY3XKT -TZXMZ19
-F6KIVW6 -1GI76VI6 -17GQEYE8 16ZLUEQD -GOO6HMJ 26PESKSM -8LH7CVR X05V9YS 8YK6R5A -LLCE2WI 2HGXV5PL
66IUBZ -2SPHS5L -2OD9BRR5 -KFH6PKE 1ONUZX6C -48K77U 2GPN32I3 -1P7A645F 1GF3BYLW -1FO5CZX4 EMQ9HY1
-1M1HVC4Z -17TF74G6 2WWG26S -GY9A6H8 1C3PJC52 -1EX8JWP1 1S25QNMZ -51XE3EB -2ONWC8YU GWKQF5F -DMU0LRL
1RK4C6GX -K7EMAKO 2IIGZGRY 8P734BA 1X2ERAIQ 1IF3ARNP -6PPN2V7 -3D7ARQX 1HJKSBC -11MRKQU5 1RWZJNS4
-1WLIEPHV 23I9NYY8 HACJLX2 -32BJNVCP -1KZA8G6R -1IYAK0GW 36VC9JLR -39EMURU6 -188AEHII 1T6VN0E9
-4ZPB0PZ7 WOT1QJB -1R1IOL1D -HVBHME3 -Q6JMLTQ 1I37EYXK 12A3UI11 -WLSM4ZS 24AOYZYW -2HHGZWWC -9UIBC4R
123ZFMY 5ZDYRF8O 7GS1OIM -UIE0TR7 -58E1XT6 KPWERHT -113XNFH1 2W6Z3RQ GVW7LN3 SIOL88N -5RU2HOM
-19E2WD7R 1GJ890U -R30UEXV 18KSXJND -ORDBYDQ 3V4VAWT -4KCVU6U NLONPJO -1RZH440 ZZFKRVS 8DLIXXX
261QHJ4 11NWPNHJ -13NX6SNK -D75DF52 OIRL9II -E5RPSWM 8GAM6JL -OH5K8TJ MZREANY -12L2SKTA -VFX5GHW
RNBH2VR
"""),
    (0, 13, """
13VDHNX8 -JU6KEGK 1H4RRCYN AETZ96Q -U2AHPXI 1769U4P8 BTIK1PJ -YG5SOB0 4205YOU 196EK3BU -BB44CE9
-JOQB8LB Z83S376 8EMVLII 329IHEAD 17WPVYBZ -23DJO5OZ 1CTPVHYI 1OG7RI20 1YA7OHPU 5U35G262 11TIUCJT
-RBH1S65 1D0S87XH -1OQEPJ1 112WK4E3 3B3WDTUL 3ZKHR2T6 16E7W13Y -I4UX5WT -YO4TLGG Y45TIB5 1B92TJFD
3HJPASP3 1G32ZECC 9GDRM8NU -5FXXC9T SWKDKUV -1DPH2Z42 3UIBK29 -O034RLH K7MTRKM -7YIIBVZ 3H3COIIN
3U0R2USO S0ITUWH XPLLRV3 -LEB98N0 -1BQU89CU -MES3J65 -1N47KMKZ -J59EHH0 1SOLHSTU 19CZE7FV 5YVD73NY
Q7KR23P -E3CPFDY -KU6KXW0 QH4GEZ2 -G2AN9WP JK0HUK6 -O99T7VH 288WB3A2 EHAIPHV GUJQQZK 1PEKFW90
XENKF3M -1NHYPUZ8 1ZEL21Y9 B96GFGI 2OJMMUZR 3O0DW9IV 3G6PAR4J 29YO1U5L -1JU5H8RR -OKP405M -E38NYS8
5HTU9VVZ 1VOGW7IO -1F4M3AMO -FD6Z8VD 1C4JJI5J -1DVMK4FB 2CE0PECT LNIF0MZ 4FCT2J8K WMBJ2X9 N6SJBYG
2M80YGI9 SLF1QF7 5T1V4U72 T28MJU5 -3U4NS7E KUZ4M1Q -F2EARUN 1KGS9REI VBQFTRL 1RLJ57NP 3HLM83FP
5C3H1BJ 29IXWVQO -6DJ05HJ 3HWHOPVB H29VUX4 5FVNIMLV X64IZ1C 1ABGWG2 -OFTECGT 103OZFP5 PPWH8LI
30IIKDAS 19UU6P1Q 5EMFKENY 3KJS5CXD 1TJLO8H0 VS0V435 AMYJFWE 1NBK3Q4O 23ESZQBC 6IHTHU4U GRQJMU4
DWBSC5S QEZ8LVL -U1BXQBF 2WJEV0GO 2RF09AAN 2W46U5X7 3K08TTZY 1E6U8LOE 2F654C8R -GZHJQ48 2ZC06SLN
-VL3HLF4 2PTS47PL 34PNR7WY 6YYD71TN -3T12MPF4 1B1MXT33 -11LQ71LV -VQO1OPN 2SKVH88 -56JBPWVH
-4IO1YD6B -4UITPZP3 -R1FHNM9 -3J3ZCJ7V -224CAD2N -3FGW5TQB -5B1P38U1 -3F5CSNTD -5CHA6QDL -4KQ0PGAG
F2BL6MH1 -1Q7O210A 1GORUJ6I -20MMBOHH -6PRVO1C -3L11Z62T -5R6MVEZ4 -5GYL64II -5SCD9Z84 -BOBJJLZ
-1IRO5OYN AWM129S -6QJ6SLPL -1DQ6K8OA -5JWADOE8 -45UVX01H -6O3V27XZ 7X6XC0FP B9ZSPBDW -YHFHFET
-JY5ZO0R 1H7DPF0F -MIBAOB9 CURI9WO -24MICV77 -SCLAVW0 -6CZX71D7 -4BFCNZY5 -213YSCS6 -1L4U68CH
LH1EO27 -2YAVCO6X -1GRLMGHE -5S5ZQMS5 -2S92DBWD 52SZCFMA 2S66E5J4 6NA1I74J -68PUL5C VF1BYJT -E2CQ7IR
-QQ9T203 -2EKG5XL1 -2M163E0B -PRFATSC -3TA2CT7D -R2GHK9F -8B0V417 -KN95X22 -2GA7M2AH -UCMRIT2
-20MS44CQ -263ZOHL4 -2OTU4AZ8 1DW2J4IO 3V5NU3ZW 1P6UTWQY 32BUEC4B -VH204RX 1CKNP4E7 W8MU5HE
-2FZ305IU -15BEKMQY -5RJLN10Q -1HSBVABZ -89J853OZ -3VJE4HES 1VUD8H94 -2I1I9VVW -110U95XA -4QWUB58C
J1CLDTO -5N9PNVSV -2A72GS96 3XROWE4W 3QMFEZYH 6G46HDXU 3ICTDXW4 BZSN1XBJ EIOWDFN CILE93X -FEJRQW2
4B7LGD -1XYDMGVM -1ZJBXLGU -1E04OAB7 -2TJILECJ -1CG8S6JD 45W2BGC Q4AVERD -2EO8UQUA J4RB2L9 -250XFZQ4
-1LTQIUVO -2PGBKDM5 -GOQS7AD 3SSSIP2I 19JTCEWV 2AEH6JX0 277EDITD 34R2R7Q2 -1F5HBRFC HDRFLWA DWLBRY4
-VDSYU66 WZ0CIF8 -B2RD42W CE4OMSH -1WBCF2Q1 DCPVA4V -YWB1U0T -1WDYE8RA 37H2ZC1 -345RCQPJ -YCXQ5SB
-1A76DYM6 17DQIZ7O 46XTNLGK 78M8XBL 1HSQKL6P 1BE0QD7 18FDRRWL -1MOWATJP 3DO9BLG6 -9357EHW -UQBG73
-6ROMUMJ G9LAMHW 1EIZTAA7 1GKSAWTG B1M3O8S 2KYS75SK 1EKKNZTD -ASAI1PI 4T2T3YH QYJL8BU -3NWMX2X
XFAAFTL 25G6JGPP 1TT6SC1I -4PKN8WY -1WMWXZ3S -1X9PAN71 -1SCT1JP1 -2X1QPCAB -1NNIWTXV EI1RDB7
1K39X6NB -RG2M4IZ 1G23SX1R -1LQ8ABAO A37A4KG -2Q6VXA7Z -1G2L35TE -173219FD -2BUUU93Z 20QIWC0V
-2IZ61B5K -5HYBWOZ -4P36BPFJ -S8I0N4Y -4A5A4NSG IR105GG -2RMOLSXR 28YX5SRB 5KLTAO09 -1EKXIJFZ
2VQ0FYKY -1CITMR0Y 20C3NMVW H0C5IUO -C74J6FC 7HMLN65F -W1II19C R6SKP6Z 2WOSRHI -1A31SGXA -7BXAF7Y
-2V89K0HL -1950HZ82 -2TCCFVU1 -XD6A9OH 1F9U01VF -18B2LTNS -QEPL7HA -2FZN506N A7XQ0UB -2A0KWG0G
-M9PSSOB 3GB1BHEH 1R35AX6I 2IH2RWWI YVQNI99 4S0H4KT9 4G607IM 1BX9VTW7 -U34QQOO -1306UXV4 2LUJ5UMU
-1SP0SF1 A20UCCO -10XI79N2 BCTV1D3 -2ATLJBQP -1WVO6KFS -1SYE3N6I -XQU95JQ 8VR9KHF -MN32I0V PW8DZHZ
-2DHHMQNL 19L0NY4P -1C3XJXUE -Z3KUSUN -3N1R67AN 1JJUFRYH 41PPW77W 2YKX38S 1NQ8F2P4 JYYFZQZ 1NO6IQDW
-15GJAGMJ -WHHXFGJ 2BEXJ3DZ COVFZZ 2I4OMVJ2 CSLTY7B 7928DFR 5L2W9WN -IOA4H37 TU57DUB II1PE8 6M5I7MQ
14WQPFQZ 5GW0GBT 2HQF2XYF 5EGSBOS R0F34KS -2ZN9IYR 1KD45U9W X8XD79U 29MPKNOI -21BLPQM1 -1ZP1R9OH
-PW9FCDV -Y25KRUB KSNAWVR -HJ6O4RX -92847C6 AFVQ2A0 -27850YZP HXNTDHY -14WOBF1Z 1I40UTQ9 -3TX30J0
-17HEUAE9 KOH47FC 1DWVJA2T 188K7BAM 1C5EQWY3 -L9BOAYM -147H9O48 -2IYPM1WW -3RH6R71Q 12JUUB3I GIN7ME6
KRK0TKT -2MVPDF9T -23MBHYZE -1L38AMJQ 1FH0W5QH 1JI95QQM 2958DOTA -GAL5VB7 -1Y2TYPDU 1C01I70E
-RVOBWQ9 -2VBJY1W BDRMGJP -1H6PIZFM 2CCBW73 -1304NPIO 5P9OKQW8 2CJZCJ9 -GWI3SZ1 SRYMS3L -SLGCXND
-1LT3IIII -KJG8ACX 11NZEPH1 -2ONWAWSA -LD7K0XJ E8A84ZN -1FI9AT9T KMSRPO1 -7PNLPVP -CPLIBN -28HVXPF4
-1GVU3EW8 T1RS1IX 8SSER4L 27FYWF2W 1O55SXB9 3HMQ5ZLA -79B7QKM 1EH8R92C -1IWQAYTP -GZANDXF 1M3FFVBD
I6IAWF2 -HJA0ATN -2G8S8P7Y 4P8RD91V -2CMB8SD 1CSYJDS9 -1DERCEEG 46VVSH7 -2C06HJ0 -4RYFNMD -OY7N9RS
1ZCOZNA7 2AFE14XM SPIMAHG U0OTQFZ -2D7603VR -57NQ27N -XC6AITM 35MQPJ6K 1NZVLVMR -1HOKCMNS OJZGT96
-3IYBNW3W -77V46R9 -32PM5IWA J4UV1YR -NP54L8M 142BGCL2 2X15UU2K -1CMCYD6H -2CIRZK0 CGD8GKG Y4VBEA
-388DAHCY 44LI1XVG 12RGT6S -SIDM7GQ 9FZ78TV PR9NTGX -73E4HBB BY3WQRZ -B7P61EF -P8TL0A1 -11PI4XCK
-1QDEQHU5 AU0JS6O 9HE70FF Q21M7NM -ONL0UV3 -15GE6BWD -20BXQRHO 10HEOZHT 10IH0IHL 19B1HFB5 6T5FNU6
-70SEFEO HXKMWP9 -HPCWHBY -D64C8DW 2P0XV5W -CEY26D3 R4FJHXA -UXB8G9E 1LOXRF1K 7YNKPDJ -11ZCRR5Q
11ON1QBK
"""),
    (0, 14, """
14891H40 3CVGSML 1FWSMBWF -12SP494Y -C66H6BS 4BZWTHN3 16MBMW9A -DBL7UP3 -2INQDY06 4208MYRE -H08NYDX
-JIR9A5P 2PZZZJTX QURVB3 3MVX6364 JLEGW21 -2IE04TCJ RPWPD9N 1TQ5DENA 1T5O32Y2 7A5K6BZX -6SPP1YU
1GU0PARE 1I1MPLRG -223ML8RW D0QNWNC -28G08DVQ 41H5ICY9 Q7R1WD9 2MCBSA17 -384BIPQM FBMP8ZN -3J9VGC4J
-6Q7M5Y8W 1ZXHCNX 9Y91257R PFSP76D 5SWJGU1 -5EYZ7V94 2775HLMW -41Z8MD7K -1E6209PB -2EGO72XK 4I2E26AB
8PHNLLIZ 2AUI0G5M 31BR2YD7 -2W7MLNVS -GKVQ0CQ -2U9QRIYT -5JEGXRNN 2NZIWC01 86S8AD4C 41B4X1GU
F8QHTGL3 116PXZ9X -J9UG15U -3ETJ8F1K 3X8A0S2Z -PELLKJN 1O7YZ5UT -2RHIEVPZ RQG95PX 319VCBG5 -1BJJK5CF
51BM0N1O 1EYPS7B6 E1OT4HX -1ZXR43ZG -FD8PTK7 -14WMKIQ0 5VUQPTT 1Q9WWZCS F8QFX6R 3YYB87MB 8DBAO2IG
-10MOZCIM AGIASY31 1AAL99H4 B5BVTGH -2N3SO6YS 2KIC51Q8 -19G2609D QXEAYY6 -1NSBAE7V 2CU6675E 2KJSNBSI
24YT9HF5 31YU19S9 F1UZMIZ 370Y747U OOHGQ4Z SKYC8EF -1FLPG7FR -8DJ371X 421DL5H -2TPP1F5O 26UTHAWH
198L6Q3O 2LQ7KRVW 6VY9CFXB -ZL63EJB 7C1IXN2D -1A5QOPQC 9GS7JF90 LTSYFZP -PG5H89S EQPV052 26JY4RUW
1B61W1JR 34XKKIG9 -1FHN7M1Z -1FGY3Z5T -LMYPM3Q -1JGLQ5CQ 14ALZAXY -ICWPMSL 18HM126Y -1TQJ9VBO
3KE67D9I 5RDVS8I -ZN7HM9B WNMZZZI -2E5M5LDS EX306XT 1AA9ONV8 GY9B2V1 -1U350FJS -67ZYA6Z 26YGE9X8
-1P43Z530 5CQK6XAW -10PI7JXQ 2RR64G01 -11WT0YFL 7B1K4V26 -3IY4F5QN -8MT7M9C 2MMDITKP -4JJ7UR66
-7UIYJOQ -1Y1BRJ8K 11F6DNOB -26JU186W -1FIIP3SW -7GC4G1AF -37SCJZDB -4BCMXPWI -419GXT86 -2SOCQOUF
-34MTOE7G -662L3I7 CXFZSOL9 -25S6ONWI -S3HO6C2 19ZFPI7W -1BCLNC8B -Z8230PM -2DV9AR3Z -1Z6OXAC5
214YCYON -AV65YP4 -6S0YD6F4 -MOWLVCH -7Q8OOEFX -1PZFK0A2 -56VELBBQ -SFLVEGY -26V8O279 6Z575T69
C051NGUV -15CIQ4HH -1I3XJN0W 378XI6Y8 -2Z3QF9AO 24W4WYTJ 2417901K 96W9KV1 -587WGD98 -3WDKS3I7
-44XVVOA1 -2BV2LHEW -L4NK31T -2R7846KI -GVSVX4L -1IMAWIII 3JHIKEL5 3U77DK1G DL66DLF 618PH7Z8 9I7JSTL
5D09AEE -128YSAS7 TOK8JOZ -1LJQXVA2 3A34JNK -IM85MKZ MI4U1MN RJN2C6Z -11R16IDZ YOKD47W -2D2TT77H
UUNFHSW -2AB9NSHX JHQH4H -367JLZWV 85LLHZZ VJ7ZY0U -1D6AXAW0 2LV6CZ8J -1V8YYLAZ -1Q3HN38F 49JDYTLU
-37TKNLMN 2YFYMMI6 1580E5A2 2GIE3R9 -5C9F0O3C -4O2SV86S -5T6VQ9YE -38OAGWPQ -2HH3W1IG -4625DPMJ
-3GQ11CZ -1IQIS7R8 27K386GA 57K8TJ4U 34MGXCQU 6C74RX0D -1FXPCDKP 8HVS2O3Q 122U3N6G -KTLODZB -TGQFTTJ
NVYNVPI -ST6W1J8 3EZN6HR1 22DHNMT -3BGHIMC5 -RR55DA5 -1B62IHX5 1FOK3X3O 9QQJQ0V 151LXKR2 -1N3X1QK3
1AF00SD -FB0W64U -19AXY1FN -4BBR2S30 ZN15FT5 28Y7N8ZR -1378APPO 6GJH716S -1V0TRLER -DQDV7G6 2K1QU7OJ
-277D7WD9 1XFEUTIL -QNB6RV9 38XVXWV -1WGZ66L6 -2HINATWA -3ZZON0G4 -1U7J6V65 -2IMJ93WZ -2JHQKH9N
-EUPZY0M -11GCJWQZ IVVBCO8 5GV4Z00E 2WZK0W3E 33N3IQYQ -14S6PO0W 4H8LF4LB -1RJOWKZR 415AX3J7 -7NK7HG8
4KBVRN3 PEJ5QS1 D9SD3TM S7G3BRE -290E2QG B3AKZ4I BDTSCCC -HJBYU1W -C87BJRT -ETCIYUB -9AE50C5
-5E3TPAU -DGKL4JQ 177OHI2U -7Q5J1ET -DH4CASS 1CAOHUYL -ZD94XMB -TQQHG2Q -DVPOJFJ -29I6TLR4 -MQR77Z
1MZDL6TE -H51S2LU -HL097I9 -2INASC6N -1CHT804 -3RJBKN1U -WRNHT5L -1P3DA6GI 1GSX8XBI 4BTG30YG
-1TRPTIBD WGQ1SAC -1SEC24H7 6QQ71LW -1N7OC8XH -1S9BGS1B -2E89TA6R 3IOMOM7H 3XEGYU4L -U8HGC96
2Z74RFF2 -DCQSQFF 1BQR6A9I -K45X9SH -1DH15LCA 6YG01COJ -JKZCC5S 1B8EH8SN -67PNU1P -28TC3KIY -W3O7CMS
-36OTU3YF 1T3OQ9U8 30VZGNFH 1GOOXNM0 49S0YBA4 -1S6HKBP5 3FC79IBL -G304QQB 29V9Q53K -1RATXBFN
33L2YQ3F 1ZWT3BZV -9RAD26F -6I0JKL9 -21ILVTS7 -YW2F27A -2L7HV332 NL8631C L2N851J -18NWV3ZX 4RD7IG93
-1BUHVLH -FR4OSK6 15O6A93B HOSF5F4 -4VBG8GG ST3DAI9 -OK45QE6 -HOR3L8G -2C4CVIGG -3PI7L972 SSDB0Z
-568J8GI3 -3KKE9KB -49WTBWGS 16K9ZBNQ -3E8QZABX F7NGILB 3P6LXWO5 -I556ZTW 2AXT31UL HWNQXX7 13DLALO9
-8RIVAWM 4TIULRC 1PHG72J4 -35V6VT9H 4DMVMFGZ CP8DEKK AEX7WHJ -L2W2YQ8 BL04WS0 162BM0D6 -BUV02F5
9S6Q267 10MEVFZ TMWX156 3296TTJX ECABD8M 3NN8LIV3 7DMTUR6 3YP85KX2 -CZ1LQ0R 263FLZ4N -21I905DV
-3YCQDTY1 GK5Q2GH -1Z4DIT92 -QBUWVC -QO5GZ9D AXNRRW1 -7Y8Q3N1 -2K5BIRFN 1I3JOTLL -37ZRNL1Y 360G619S
DQS54DS -CS8RT3J JGGP77N 11SV393N CBAPJTG UB74WZH -LDQ8JBM 8G52AXL -2AMM33K1 -2SZXB30E 1FK94GC3
-3TZ8V28G UY1RXNI -3NU4KJ50 1947BRD6 -RJU2BOZ -10M8IL4V 30UN6XZ9 -O3EML18 I8D7JG6 -TFWOWXZ 9VW3U17
-L2MKVR4 Q6E12MM -X4Y2C5Y -19YT69E5 2MDZVVKT -1VJIHB6E 48XO1TRL GL9UWYT JLEA1MI -HZMBIWG G7RGX0Y
U32VDQU -K3KD2OK CIZCZMM 833L6ZZ 149O8B61 3ZYEDDAY -FB5O1XM 3FFXNDK2 23U4SSG 42G1GATZ -3NZFJFA
JHKKFW -2QHEHFIN -4IGZTIUX -7430PKQ -R1KH984 1YVZ77G -E82R94R -826BYDT -F2E4P3K -16YW25JM 6EIKF20
-27QCZWI4 2KNMLXHD -39XCX0YM 428AIEDZ -7ZNVDD6 1OUZU4GL 24YIBV86 CY3T5D8 JXELSCC -195JDNUQ 23Y3OQSP
1INY8PB3 -4FT7UCDO -1U8N607D -ZF2JCS1 -6CP6WZR7 EH3QHLM -5T8UL2OU 1O6OFZEU -5VU6P3DS AJXZYGR
324FSC5C -2RRFF518 2DKTQUW6 -22OSU33H -3ZJOP6M -SBP1QZK 1QKR739Z -OS9KDU0 -1MYABME1 4M8TOC03
-3MNGJ4MT 3A6TIDUD -2ADIJ3F1 ARY2SNLQ -9DP8FZK -RZLIMM2 -JKUK2LM 5DRVTM7 -L8MZITL X5KHUMP -16LMKH6H
-11XPDLJM R5IHKD8 -2HVJYS9K V3JD5I2 -169WT0X0 -20E5RYG -1002NXHD -ENRY7TV -8ZPH0D1 1L78CUF4 18I6BESR
SSOD070 SO9R0UU TORU8MT 16DXMQNC FG6V48V -STJOFYU 1YXHTUAV -10GQEZVV LDVQU13 -NGCYD3V 3W1YUGB
-QW61FDQ -16KNR8TH 13XR00R2
"""),
    (0, 15, """
OEX1REM -78T5CUN G3L8UZ2 -B8XYJGZ -6T20H0F URS2F1X 9XSI70R -ESHAG7B -AQUSCK4 108IOH0F -6WMPNSX
-KGAV4X7 106J0RWU 8M7UJ2G 2D8YO643 8TQSULQ -UDHWRQ4 GUYWI9A 13I0EZCL 1TZQD4MM 3KN7383T -KTNZGWJ
X1AEWT0 -6Q70WI0 -WPMORT4 -IY1HBDE -OTE5NP3 4I2IN7HA MCJCEF2 250QBW5 -1NYH39IQ 1DCWN7BP -WC18KRU
-7C3FC5S O9L6WWM 6HKQK2FK BAKJ4PN 6UO2G61 -1E5EOVO9 RYG9U1H -1Z3TS7G3 -ZM4U59Z -H31IOU7 2EJABIIA
3FND1CWV B6BG7XG KL097V7 -FUZ1BB9 -16DG637F -1ELYTQUE -28TXK5EC 1NPD6E0J 5MPWVNN S7MOQPD 3V3UWMZ6
RRVLMTG -CQU9ARN -XWHWM64 177ED47S -6OFBDB4 Q2N9YV9 -1Z8BAZOI 2LG8ESED 1ITRNRZ3 -127MVGGX 2VAPLTCQ
GXZHX04 -4P16IMN -2IMUSN0 -9DZ59G3 NU9BZP5 XXPOU19 1NCUPHWS -5ISHVTQ -LJFRKJC 1FN80FD0 -KPEX3T6
3DEBAGI8 LBTVAHG -AIUTNVK -111LI2WB 16HPIBTZ -16D8O3S7 1WLMHOV -1FPTCLE3 23P8M503 2DUNJFYG -KVEEA51
1Y7X23EM -SJO62DU 2S69HHV1 S0C2T1L -GT6SMX -DC1LWH2 -FYNW0PW BJ7DDDA -F177ZRE ZZI4ACS AJJPV85
-97LMWA1 215NKH2G -4S8OJZA 3FUASS8C -JY303ZG 4YSFDAY1 CRWC5XP -5I8V8B7 -ZSKI21I 121QFYR7 -RU4QX2V
Y5JU9P0 3XZ4Y2M 30RGNM17 1U5INHUC -AH0V589 1A66UPT2 6T9IDFZ 1A4D8YGW -6F948LC 337RNHVO DA9KRUT
CPOPH7V -M5ACM5Q -FVBO0V8 -GECI8HE -2D6ZHOL 2ZVELJF9 1JWXXVXE O25E7RI 31PCNYTB -LX213W8 2Z4FDWE5
-OYRYW89 2JPL2OGV YQA6ZGQ 4WAY3ASD -1I0NZYBL M0MSPV4 142AKKYD -1JN8B64E EB37MH9 -17ENTKJ7 1HG2VK6Z
-3IVMLB36 -1V4W1ITG 30R5Q2S -2RTXB529 -H2FWLWE -279RN0PN -RB8T91E -25NQZ7EM -14RL61P8 -U1IRINS
6O1366I 436GW5N -4KKOABQ -1F12Z6JD -2LY1SUTY -1W1VF0DG -D0SGOB3 11MWGZB6 -QG6ZRM4 -9FCCQG8 -3X3E7HMN
ZPH7VZY -3E6OLA2Q -PK1P0FX -LDH6XWG 7QLHNXR 17PM3JZS -1F60H6FC XLA71ZO -8KZ8NIF IEAH9OD -2LQKKJP4
8YSSE2C -21PLXC6F F3VJJR6 -2HDU4J5O 8GMVSV9 -2D0AANTJ 7G2X4LL NXMWZE -3SNPU6C 5TQFFJD -I46MK10
-FN1JOG6 -18Y0YF6K CZCTPRQ -KD8TJOD O2164MX OEFLWCC -14YSZC48 -84V3M3C -P0CZNN1 -2V1DCV9 1L4R7Q1D
1WN97JPX 6IGOP12 38T3PJY -3DK1M48D -K1S8TTZ -1WECM7JG -2Y4ZAOQV 5WEV0IY -2HPMVLJ6 OH876Y4 -HA31NI
447Z85G -P6U2JZ3 -9ZQUUP6 -1IUZMKZ6 -3PTQLPO FC5QSA0 TF6RNP 9SWAA1U -Z4ZJNHD -1ABD6JN9 34OPIDR
YEQ7YMB 1HBXAG82 1MIACS6H -1TB3OK3D -IY2MREQ -1R9HNYMO -1VOIY9QU -KXOI6SF -BM70RWI 47CV4YT -2GST12R
-45SNVNX SE5TYZ4 CH0AR09 -DWBPUUC -2O2PXYC AIBYL5C -D3J13TC NE8RHK -1AP1G3Q6 -QF1EHQL CY930VY
-F8WLYJE 5X0AHOB HBBT9ON -13UPJPEZ -KP7XSY -XIJXOHB 1ZO7PKFU H0JFZPZ -1S82G9JO -16MGJE1J 4NBSO83
AH8LUNG -198VKZ2 67SXB1 DRR0IX7 142BKKJV FHBKRPB -5DLMOF0 617TT8J 2U97M4I -2CFC5VC -2KZFZHE -3XL1UPP
8C14SA8 WWRFKXR P0KB886 -405C69 -9N7BMHU -QGW3G83 1LKZE07 -3ZUJR6Q
"""),
    (0, 24, """
G5GJC2Q 3HT1HBZ GOFIRUG -F0OYCOQ -RCHE5IH 1QIC21Y6 D5HCZR2 -4H8O3GZ 5WS3KI GCCCJV9 1BGN4SMR -3AP18YI
DH03Z53 -6ALMMNO -OV1GPZG V50CMQI 3IFB35N 2DBRCM6E EOADZ5R -QO83PD4 14JEGSQK OBY72NT KKU5UZH
2GHVUARO GOFIRTF -4H8O3GZ -QO83PD4 CDYJ6MA 135JDIDT -1O2N8WCY -4RVUUKY -2X2LI4U8 -1AWF55IM 439HU8FN
GCCCJU8 DH03Z53 OBY72NT DMF6DX2 2LD7410 -GR349WN 81E5QOJ -AMQRJ6I DS7FXB5 H8SKWEK DNRKZBW -N77KC5T
1AVMOAVA ZBKZIRK 2GHVUAQN 8SYR30A -I948TE2 M13FKIX K5LUJ8H R2QWZNZ 16F2HZKW -1GLY3EDM M81AVS2
1TT5R438 -1BDOY3YM 82WKV8T DCVC7A3 -1AQZG0AG -1LDMGXS -2A8OHP8D HPUHHD -10B98DZ9 -1DMDS2HS 4J1GGJYE
2RU9PL2 KHY6WOX -Z7APJPZ -2VC6L9E -11HMH9J4 -159INRL1 KHY6WOX 1G0INLSW -2VC6L9E 5OOAS6S -159INRL1
-40M7HET H9V6UH7 1A3G7TFU -BT61QRJ -22IATAQ -F0YNRGT -H34OXND JBSOSJL -83ZXR29 YK7418E -ROF5IQS
-RQM9JBT -4QMJFI9 -KYHF3YE -MBX36SE 128FDFRK -FZ11ERH 2B8FJPTO 1MR5A3B BXZ68Y5 -DTWN3T0 -4Y7GSZP
-M12I64T -4GGDGPX -NJF7SUX -ILON5MX BXZ68Y5 11AKZDWP -4Y7GSZP -7DH9QP1 -4GGDGPX -90HGASR -ILON5MX
-MEU7QKZ 6YWL6F0 9MRYKEO -6NTGJY5 FYEHCKD 48QR4JO ATRHGH5 8RC4WI7 -33TCY57 G9Q1QXU -JM8S5FW -7YX7UHE
-162KH0NQ -SZ0Y8QC 1ECFCF52 -3MM2RFZ -D2O5AY0 RP6ATW5 WGGT30P -H05J0HQ AACHDIQ V082IHC -AQF1ITK
-DAYIX8F RMNNA7E -3FRV4FM HGFII4J D2J1XRC -DAYIX8F -W6TTGM0 -3FRV4FM -7CMSP8L D2J1XRC A2HAT2E
IKZHDXC -E03FYRF 36XKLRZ -9PE5C2E -7CK7ZUJ FAEWTIH 1A3G7TET 9MRYKEO -E03FYRF -8KVQ31R NKY0JZS
-SZRUKQG -M11JYCB -SCEPVUK -1H6SSWOH 1E8NYFBU -HS4NTXV -1H17A5NA 1EQRPR9C B87RX3V OUDNFV3 NVIBPGM
G6OQI13 -E50NXQL 1UMWCUTL FYEHCJC 8RC4WI7 -9PE5C2E -EDLPR1 8DP8JU3 -GK5OZYB -2DNAINF -ATNQY5B
-6KBU7PY -D5XZBKI -ID0ZXRI OMOHZ2X -A9U8A4V -13HQV2M -IVMVYWE BYLB684 8SFRVAA 9E0RK52 3E8H5VM
-UWERBS CU21PUO 7OK9JAK -66VTA6P F9TWXEC FLPT7T6 -16YEBOY FAEWTHG 8S4LBHM 1WI1O9L -8H2FYVB 7GM43MQ
-3OQWCZI 79WLDQE 6VR6ALY 7S4TCP4 68YWYN1 -PH4Q4EK 358EWIF -7CD8YS6 GMBAU4 -UZ3NKH -5QMM2AF -66CZUQH
-B3M59K 4WLZK5B
"""),
    (0, 25, """
W0WLH1I -IFW14Q5 10J3I421 -7C7FLTM -NXOFNFF 15SO8Z5W 93XGTXU -WXOB8E0 VSAZHUT 1M7JOEG5 12MYAGHP
V0LYLFW 1JVF0KFG 3XXFTCG -R4D40DZ 167QBY14 19YREDGM 2XXE6SQE LCJIYRR -15PA347Q 18VRPKZS 21KC9IKH
1G61VJ7W 4JUJEF0F -7YETUBD BWM9XBU -MKBDMCW K9DI494 -105L63JN 999VPC0 2WY57OXI SAYJ6R5 14N87LEK
-2JRYN1JD -2MWGUKY2 -33E8TV6G -48I4BY2W 3RB75ZF 7LXTD2F9 FKGXVWZ -J27CU0D FZO6CQN PQJ3UFR FWUCQ7O
NQSG1NW C7U35EC 25OS35FD -5I7QKP0 -1GQG4R0U 18CM2BYD 13Y6XOXH -103ZXV76 -81O4K2F 6E0PUXZ -550VBGK
CBR4850 HL2UWR1 -7J8G4RF -AOV02TO 1IRAGHP5 3YIGL8 364C0AI0 16JAZXHQ 4ZEJFEC 2QQ3M7FI XV3FPRW
-1HHHKDZY YYTW3MF 26Z0D4GJ 1A9T2PPX 35D3E9S0 N5T4V20 -2PVS4OKU 1850D70V N8K1C84 3SH5PI4B X53EWWY
-1FRR16QR VB8A5SW 1RRHMFEU ZRW5S7P 2Z1Z047U BG13NH2 -29IRT8RD 1E72VENZ 12Q54B4I 2YZ8DF04 2S7IYABY
-1ZGLCV2X 1LMIZFKE -3SJ1UIU -1N4V9KSG -IUPNBTN -38FB2XGI -AT4MO29 GB29PSN -1R4J2MX1 -1YSB391W
-3K9G3G3U -3B6GK4I5 5NTAREG6 -LNXTAC5 1SPCM9UL -1WWW9GI1 -2YE5G5DN -3XHUA618 -3C2L6M7G 8KGYUKZ
544WLS52 -WC588K1 -VYLW6S8 -41D8ZE32 -2ZQTR8MT 2MC6FZVK 73Y0Y4PI -JPMCH3O GBRNMSN -CCFJLBS -13VLPHZ7
-24PPBGC -Y7DVK01 -F7R2YVO -2DMRDWJJ -U5PP3T1 1BTWC36S -16FFHXF5 155D9BU -13904MS5 -G05TZ79
-1V54OHU8 -1OMOUTEI 226TK81E 1M67UX97 2DKOSKY5 3BU8RX4 IW6VT5R -B4SFZHF -HKP6MY0 -HPK32S4 -KM5K4WP
-CAYCGC -HWA98DB -K7OYJM8 WDOM70I -72ZQ06J -SFBBFR0 -8KFOVJB -IVG2XFY -EPFSRWZ -PU6K1VC 9K6V5SP
DMVWKY2 -6FW6FCM 16OWGYK0 1BTRJZLG GYFW60C S1A9DY4 -4L0WR0L HEWCKJK -IN1RGPH -OKOF8QF -12KG724R
-SNEOYRJ 91ABBFL 1EWK8MR1 -9AKXTGG -C06V26V -Q7SE3JI -O1V4BTI O34BY13 1KTW79F9 4HODOHX 8GI4GOA
KDYW92E -8J865E3 -G9B20KV MFR9PRY RQVV1D4 P57225Q SOWBUG2 GAPVADW -1R33Z093 7P8P9U3 9MN0MZ5 LWZO1TW
P35ZU2E -49YRO4 -19MZGIS2 -AG8WXNC -R30U65P -E5SR5ED TD26SCE -8QPL2JC T4NPUOY -G4RGOQY -M780Z2K
-J286T2A -Y2RVET -24EURV3 BJTTIHI 3RIT1CO -1BQVE57Z -UHKUCON -UHPKM0U IP47QDM 1CXV7TRQ 2UZ47FV
PEUGTSH 9LO218S -KYH7MA8 177RF56E -MM1YNBK H8WQHAP -DANHHJ0 -1NUZ1YY6 -1KRLZLLS -3IKK9ZC9 -13B6CNX2
2UF1WHB3 -1JDJE8FH -1ALQZCZ -2E0V7Z9F -24GBECCP 2SH8MAJ6 313YF9OB 2BVZXOVM 2HNBLZP OYJTWO6 -JR3AHPV
-AETDVLI 413BLGA3 -FR95AWU O6LVG8L -7CUSB42 -P19A1Y4 -GPG424P -TXWR0U9 -Q48QC0O -VRDT6LM -3FWQWY1
R62T4HJ -BBT6YGN -137BGHPE -DZ43JUT -O79KGQU -15K0B9NA -12X3WI3T 1B9UZPDT 1KDHA9XN 1FPBIHC NJ3AF3G
ZKDA6GO 2AXODKZ EHGQDM2 -DEU1367 KZAQSLI S2HF3IW ZZY6GB3 2CTB1QA CDWVWJS -14WV1Q1T -O1YUIFG -VFRGSJS
-KIRT4G3 -1BN5510P -1SL5CX8Q 1AEWRHM1 2MY2APZJ -UJGCKLM 12SE5C0E -T6GEYYS R367FQG -VBCHQNS -OXKXWK6
EHIAJ3T 1Q3N9BSD W9XSFUN -M5B6MS9 -6E3ZTR -1LLUD78 GTXU0TZ -3ESJDJS -DOOVJL6 ZAMERP0 -BOQW24J
26JILOF0 53UZUGW HUTUBS1 1DF8Y61Z 7BGQSRO WDELQ8 DGJ5P07 KLA8NZ4 1M871M3E 1LLOZDBM -M3JANGH
-1RPSORS4 NJF9LBO -KZC1BY4 U7ESQR8 ICAL57J -PU3CP2M -219ZKD1Y -X1KO3TU QFSKG72 -EVUCX1Y -3ZEBFO0
L1056VH -1Z0N1KVK -5VU9Z40 -1BVRMAO6 1YQ7OI3S -DLHAKK9 3XKOO1G ESKV4G9 -E3XP7R 9TMC1G1 9EMAO3M
-JRRQV6E -130QQK7C 3GPVDA5 -UYY89BR -7LOYXUV -8S6K6OW O48KZUZ -2NQSQBD 97IT6RS 4YDHCKG -3JYY1AE
Q0FEIQ C4D0OWU 5E5WDAQ 7VO60KO -P4A96H0 ANW7O2C GUSZ0BN
"""),
    (0, 26, """
12IVCW0H -G7DV5A3 1LLK34T3 -O6J18DX -12ZZREJV 2ZE9RON0 ERSSVKP -CTOIPHG -IP44TVD UMDSQFL -BI1IIW4
-1J7DB0WD 3BMLMX0G 9VLJKLV 78NXAWDP WGVTK4X -K7M7QS4 -9JL1LD6 H6T0S97 YTQOYA2 18KOZCFF 16JO5JN5
-83C3CI -1EENPTZ2 ECTBXQ7 -1WQ9RLJA VUZN4AU 1XG8A203 FS7QIBO 80SEZ49 187U745D -TB9S66A COYUSNG
-3LB5UOE DD55G7N 5D1WVRSL -A39YCGN 29HOXWW3 -2GQ81213 -7OUHZLM -2EUUH9U8 -8ORA5RN BYMV22F -1BL6PBU1
4AMKTSSQ ABQ171B -93DH30D 46SI81C 1YSDMMW -BWYUX90 -3G5SLAG 4CVI1R8 -1HVJPMF0 KHGDLUB 5R7FWNC1
10V3NQ41 -BD16R0I -FCLCOB7 U7HUDVR BYI1W4H SAALN2B 142E07AN 2KTMFPLU -1AI9G3AM -2TUX7ETG 42P767Y8
Z8SKRMC -1ZNU9CLK S3T0A46 -GH1KSWJ D2FPMF9 1BUP0OW4 Y2ZMCUJ -GUMOW8W -21F55I1R -AY62JUM -U19EJ90
6DZEJODR GQH1R44 -E0IPFL5 -4DQDRMP 73JDQRY 5Y7WOU 7ESGPDD COX2CW4 Y5P8Y1Z -WI0D0E2 -11WSUWE3
1G01LNLF 65O09TT T3Z3VUK -1P4AW0R -1KW5I7DP MURBH6V JQYV9GI RLD7ESA AVFT8X4 -9PLBFC9 -23QMYI7M
-1WGJ3PHJ -8E0D9N4 -IWR5BPR 2DXGW7BD -1E6BH0Q 30XDX4LT 1DI6QF03 -PKILVKC 18QX04NV -1ZR7OP8 2QDIUC5S
1XXQ7T7Y 18K76RFV 402Y38IJ -1DDDDDF8 -1LSMLB5T 2RJJ5YGQ 276ERN0Z JX0Z1CS -QWHW03B 750GEOUD 11A8KXYJ
-100HAT3J -N7EMJQU VBIUW5 27NEN70 19IUG6GG UVKHL9W 49Y2RF4 -N4Y71SN -2NPJ5CVD 17LJIIFN 40ERM6FX
UO9CY6E 154DFF1N 24VZZCPU 4TUWNOKF -2P8T0R1V 11DHL60N 67HNU2U -1CTEOQQ2 -62XYVI8C -3KF22AAY
-1GZ9I1JH -16VPZBF6 13DEKTR -18TY98XW -2RMJTV42 -GXQXYXT -Z171RDO 1QTJ6T88 -5YDJX5DW -1WGYLFXP
H3QIU6AK -16E7DXWG 1ATJAR94 -442AAI9 -1K6R9MV4 -22AVK2JA -2B321AM8 -1S4K89S9 2O00VY5K LIMOPZH
-240PTJAJ 3KOHJH9 -1VH2OLGC VI7B7HT -1TAH8SSM -2DVSNN89 DOD98G3 4LWZ2OM7 9F06XFR3 -JG8RD6R -ITJ5RS0
-14M6THPD XWKEJ7M IKCVLEY -11BDLNI -WEBSA3Y -6AX2O3ZP Z6LVAT3 1SX37REF -2WK85334 39S1AAZ -O4M3CYW
29SQZYLY -5JE0LGMP -AVJIRQM 3JJI6HA -1YEYD1F3 8F0TCWPU 8JEQD5A WC02R1K -HO0SGZL 5EMUXHH GVSRBCQ
I9OQL7P HNUOVCW 6O4HOAR 1KNCNET3 16S42W5R -3A61DXR -1J7TUBUC -IGN3V1O -1DOBK2RA 143PSISY -1HOF92M8
-31LAHVX5 -1WYVGJ4F -GRNTGTG 21KJRKF1 -JREAWZ9 -1IHZPLGK 145ALH1H QGKBZ7H PNPDHKL -ANQU6KG -D53UOTN
-2NTNM1NN -2NAD6MAG -AT0R0TM -CZESG2Y QA8MX29 48484DX 2OJUNU0X -2SSMYAWG -TQ1IA1F 3BQ087R0 -2JUOGPXO
3MO2T09G -1DHCYQXF 5UVFB85N 1JF8YLC2 8B0PQCA -2IJOCBXZ U44LSQU -3IR0R4VQ 13RRYT51 2PCLYH9W -141AW67O
1KRQF152 2KFAJABM E6GG7P SIK4WSR -CV01XG5 -4TUJAC4 H3X2GF9 -1GIJWLP -193R7CRX -3ZAN5WCB 3V4PG2O
19SLRI1Y -NFHTV48 5HRAKXK2 -1C3PCWUH 16I54ZOJ -JPN8SJI -Q6LLX7V -MSD7P4P -178F3DAZ -1SV9ZFL2
-1IFRPLJ8 2BU1SU03 -CMNT17G -27QRB528 -TLSK71Y -SB3990B -4XV5NDB -2JM0B73A BWMY42U 379V0EXG 3NNGEJ7F
1OLXCKVX -MSI10WX -1QZNNKR7 -1V2CL4ZV 4IS0KCCU -ICHKTIO -AFN1WRT 1NE08XOT -EDNO8GL 1J9DQJJK -H7BJS3Y
-TSY563R 1TJBOGYN -1LDCDH6S -1AQHJB84 U4TB5T0 -G3MCPFW E7Z3JII -77SAF2W TIBRY43 -FHWFQYR RF3D08D
1E4OEYND -1QCCL166 -HPD7S5W L2C9HBC -2923QZXC -HPRF68A 1L2YXUXM -E05A2IH 2M1NO8EM -3ADHAVY5 -WRZI9AG
-5K1MPKFI -19REV1SM GDNEDI3 -207UJNA 42RJJFW2 -6Y4O4U3 -15AHRGPY -1TAAFAGQ -AFUKJ1R -1Q94SN3X
-2LY4IL5W -GT405PS 42BMJC01 4S5Z87CT -9J70I5T GNRFG7X -3DFWARUH 15ZO7U9N 36D4N3DH -1D1XT8Q0 8FEVJNG6
-1VBM72J7 1E4P8Y38 -107BUJ4P -2FLFXNS -HTZU6VM -1DEXAYKZ -1VN2CT5Y -4O40RF89 2S7RVZ53 22XZ8XU
-32SOW7ON -2EE9081A -13W64TI1 9C2POS9 -5VG16V0U -1JLT819K 3R68U00E 15WV59SQ 63CVE2IL -495HSV4
22RHSMLY -1O31SAE0 3LFPT0KB -SMMUGRW 1ZPR043T 7MYYM18P 6P9VPTM FB7RERB C6TT74Y -7AQJDDU AHGAR7N
-2PJLQGG 524720Q 1RRG0S6J 8KA69B1 TQ4S9G1 ITC0NHH -18VTWO6R 1UT3HOT -1MW1E98O 13UIH06O -Y1UFINS
-1LC2Z46P FFXHEDN -20NE91IA RJPYQN3 -1FATX980 72217CS -LUWPJB8 DT5W6GI -F9IZV3W -1A7UYGU1 1DJM8DWJ
-1ITEUN -VGT933E 19OO89I NRTORIP AE1YLQX 92W25TO -25ETNCN -2D4YLUYD -JO9S7I3 113HASFQ -WH1BBD7
ZRY4XNX -EG8OWHN 1T4IFWZE -17EVLBZO 5EKZY2H T1KLJHR -2C92PYDR 2H2VKPPU -HSZT3QX 1W7SOLF9 W42XUHA
-CL8SJ8 -PVIJTI2 -1K320UDK YKPDBPY -U45FY6X 1QHYU766 HG2Y59V -DISMGRT 97KYOYX 1OPTC14 -58D2CL8
B6EXYO B6NQ51B 12FLI5LL -LDPFIMZ 13ZK6SV6 GO3WVAL SDHQ38 AQMVYXN -O6H9CA0 FOKQM92 41ADC4U -X9HOIPC
E8P27N6 -14WG0FL1 -A9P9S46 -LCEA3V5 L8YNFDU -MX9OX74 3CLAR0M -19E3TW71 -1HRCALNX 1104IRYQ -1KASGGA
1NSTZBIZ -G80MEJ8 5VTPGRI EXAXDL6 5QR8XP4 203CETXF 8P5E3XF -S4U7MGT -1RQ5BUWX X4WND7D 18G5JLS2
-1HUVQ4YN -JXUEQF7 -V19GC9X 5UBT3W3 -FWZVKYV -XKIFZ4W -1T6DHJTG -1W0P8P85 231WXZIZ 1007V4EW 44X1RR8
-9B9218L SMI7PPC -G53QXG6 -WYG2WW6 1WX9VY0V -41YT12F NKD1MRA -J8VGV3Y 1U9EZSW1 -JVGN0LT PR6CW80
18JMS5EB -KY3Y16D FOKOOTF -VVQT1A1 -FJS6YQS 2KZ589K3 -KNL74R4 IVN1UJX H7IH2D9 -2OKEZMOJ 2GYFEQN
-1OF7TLZ1 F6ABWAP -37YV0UTM JHIIQVE 18764DTZ -2JNGY5PB 13E2H1HJ -49F24X4 -14TAO8A3 -1CRRP64T
1HYVMN9R GSXUYH1 -ZW05VSU 1742NFT7 -1K61150M -4MK9DYZ -AIRALRV 40W0I8I5 4EQ461M AQVLORW -WJUI5QE
5AYVXWL -19GI1S0Y -3FFWD47 BZPFFBG -CQ4AXVO LXPB72F -59N2TU2 5XCY2GY -B7F2KJV 3OWQ2IG -3DV1MJC
-P4JFKNV 6PWSSIA N8KJVPK GJYQX9M CJ0Z2JK -3Z9DTFW -62CTZAK M74LPUQ AQOMZ5G -F8AL20N 14JMPAM6 E4QB1MN
-5TXWG5M P6QFQ2 -U79ZAG -BAL6E9H -DXE2VMU BU2OBDY
"""),
    (0, 27, """
267LMLWT -P5FYWA2 3CJPFG0P -WQO9VEH -1MXLXDO5 2XWSQYVX 104WYBKS -30IPUMRE EPVJONM 42G2I5Y3 -1J9N0BCA
-3MUD4313 42AIRUDZ 2DJ5DNCK 8M9OJD08 15BKOOAL -2F0WCGCE -3U0UY6M 2WUCM94F LSSSP4N 34QYYC9Y HG4MRF3
G4X9CC1 -1665OFI8 OWAYWW6 -1Z9V4CM5 FT9IQ1A 2LM7YVHF OK2RYNG T72EVN2 -FL3OSZC -AJLLES0 -1NIJ21JH
-2V3NLMZ G62UQ4E 5I54FZE0 -1IFTYBYS 2KR24JKW -2RD46YSP -JIQQ3L2 -3LLJF7B7 -DK2H4LN 2MIZSI9R -K2ZDM22
7CE2DXJU 5GF2BX1 MNMO7VD PKR7VK9 -2473I3O1 -6LSAAFT -1H0MX6YO -472JUB1 -121AXDQV -1HJ2H8E6 3CQATE99
1VQ95FM3 -3K8ZZPS -2F9LQQ48 1OVYC9QZ -2LJAT10V 1MG8E1RL 8E9WDD0 2X038HKJ 6HO0G8B -2US09F9W 5MBXHO6D
2DVRVSQI -1JSX0ZQH BZ7EO1K VB52OI9 -Q58NJNP 1900EDY8 1S0MPJAE 14B2AMUK -2FF0X5NM 2HN5H8K3 -MNGUZRT
7G7EL4FL PQGPC32 -J1TZLBP -2E6L00U C3WCMFL -APM3EF5 1090QJDX -1BV3Q359 2HA6J9TC -1YUSZASG -19HLCHXM
2PJ6EPCG -NLRESP3 2YQ6H8B9 16EPWSRU -21BZEW14 1GDHNKV2 24D1NVVV 2EVRX2P8 6N6LHL 17MXL4A8 -1DCZ3T45
-2HS1YJ5I 11611Q3H -19MXJI3E 432M1M7E -28ZEF8AB 7PH34LXB 21VMVGY -CVBBAHB -TT3DS 17VHPL0X 8PC7J1V
14BE9GWY TFBUG2C 3C434NO9 YPYELNY -1HJAX6KR 1GPE3D0M MJFTFBI 16MWKVS6 -1G1VM7N3 3SYB1WAH 29P1CZ95
-1IM8I2DG Q86H0X5 10SZ8JY7 ODZDAW8 UBX8JXE OKEC9ZD 2NY8IO4T -3ISCH4NM 1O6DP75B NAOGSMK 58NNK4I0
S0ZX7ZS 2GT982B5 1RU792AJ 5W2K6GJV -37CZ5N27 30K0ZZ7A BA2PJBB -3GIADO7Z -1VDAPE87 -2PXC50ZP -CT8HRZQ
-17N1TX8 3B1IDIN0 AKCENYA -2K1FTS2G -2U54VC91 -YGXVG5B -1VJO0CA0 -RO5CDW4 -49GOYWZU 8YXDVYT5
-2WOI678R 1ZEYUG2U -5BYGHN8 -2QSPKAN1 W7W00AE -1TSJ4TX3 -1YPB9MJP -SPTMY2L 24NNA690 -HBXVRPS
-TGW6O0N -5SMB6HNM PCGUCW6 -5O25FBEN -QM30YCE -4B6QRCAT 3FXJBI1W 7XS19ADB -35GAFXQ ADP8JOG R68VX7N
-2TCCUTL9 YQNXMZF -1UX4OF8B -1XY3A8LH -4JG1HDGD -2ST9LW9H 416YONX9 -3QQ5CH1X 128C2U01 -1OFAV7CD
13WMXQUU -4P8E6FJQ -L4WJXSV 2VJVQ08 1LR285PC 90AW69AS -3VBAAEP UPBARTX -GI7S0M0 -DNS2D50 -F7TDPUB
-NWJ4FEE -2YPVJZI -3792QJV NQI985D -FVK2X9H CK91JHY -1RJH891L -3056BNW -VGOVP0A -1DQE0X3 -S1IG9VD
-HJ0ES6K X7VNKAT -DK9W0BZ 12PCVIBR E5EGD9G -1L2IC59W 1L753LME EM6HZPK 1O7EMSMA FW92ZPB -UAXSOIB
-35OISE8A -2Q9WP4GC 1D1LFC9M -25W5CMPC WIZNHLU -T4FFBH0 2D3GL9CH -2QWOTGI1 -A0RFWDE -ULLQ0L9
-19560OZY 3OIHVOFR -D9M7PME 3UHA8C86 1VYFYP7I 1CX9AE25 -26ADMR6M -4QY6XFJ -4BC1C0Y9 12QHO8S 6ST7UPS
J6JNOCB BAHRWQA -ULP9PLY 2ORO3C9S -FIBLT5G OA4DCJK -62IHXJV -E5UWJXY -7D51QGE -100MD7OR -29NX45MU
-Z2GQR6O 10U311FR -5W3ZXRS 4YG39HUO -1LLARPEO 122P0J8L -3QIW63N -1GS25UPY 16H9OFYJ -1JL5FYI3
-XJRES23 -10O240HR 1DNFG138 Q59PL94 -1CZTCY6E -1RZJEGE7 -US19TR4 -1EJXG7ZD -B7Q12WH -1AJ4Q5VQ
20Y6EZ7C 3273D6OL 1RU5D2DI 2DMLPU5 -16YB98PI -1H4AI060 3E6KMG27 -VL9E6OU -MIN68R8 UTKS34N I6YFHKO
187VUT4R FUTWKY1 FDO2I6U 10BDQ5Q LZJTPMB -AZXIMG6 -WHFG6HF 3ABT06X -9PM3JZZ 5GM7H1S IZ24GWL -EKNBYZC
165K6V68 ECH62CJ -WZUH61U -J9X3GLG 187L6TQ -1SALDHD6 -3FDBBZD 146FV1OR -VYBGL9I 3N4XYP7Z -2I31DWW4
-2IRZ439A -3DKRSCVR -27APBG75 FWHADH3 6YWL7XD 47WKKMG9 -9RFNLZG J5DGANU -3NPAVU80 -OZXPXVS -3VAXG9G4
B79FIEP -2D1L4PAI 1I9FXQRQ 3HBSQU22 -HINIT5L 1WWFCJYK -2MJW367I 1VM17QID 2164WJYE -14CL6AQB 63JAU99H
-1YJNFZS7 WVH1MCM NU9FO6D -2XYB0CMW RBXKDJB -1ZIQ0GG4 -1YXMGL3C -550BXGFU 1RMKJ25 2N891NZW -475K266H
-1FX90UJF -22XFJ78B -2U2KMVY -4KOI9JRX -3SPOI3BF 4FW5QBJC 3HHGJGXH 7HXF8JND -Q17NL1V 2X915W6I
-1M50UFNQ 2YPWZ811 1S3TIEP VYR3F9 9CHG3B3F 8J24IY5 -DN7TQG0 2IHE9ZM 1D6DG5MQ -Z4B124J 18SBXKJ6
-EN7T0FN TAHHF57 -3IYKDCC -2QT7OKAW 25KODLOR -2SRUD4EI 1R8U53YR -158T5UJT GFE1ZQE -1V10ZFIW DEY0A8I
-C08D5SN -3JFEV11F RVOK28Z IV8NOAL 2EMLFQE5 -2JHUOWQK 292TLO2 -B7B9ACM -2IZMECNJ 57DCRQGL -56XQ5JW
-E1FC8UR 681ERBW 1L7LN75 10KLV53B -93SYYU4 IJV8MP -1U8H440Q 23X8I3 12OINSVG -1DQ21700 X59FVQ5
-1D47MG1Y 1J7FVO0Y -123X9C5M 33E28SB -3I9V8DF -EHB8UKP 27D3L6UL -EZ8GCVY QMCUN0J -RRMPS4K 16ADJ4CC
-1WLOHB3 -E9LGQWR 28ETWZE6 -1YJMCJ77 1DDBMVNC FAVL5MH 8ZWZ8MO -U44WHSX -COQRYOG -16KP9D3V E9LA67N
-13ZB01AY -A80H9UA -I3VW0EE -QWGLPEC 1JIDHXLF -1LOTHIUG 1CNU9P35 -1Z4IHTR9 -TQWFRRX -1BR0I2OT
-EYHDG1E 1GMQFSLA TTNWXUQ DTMKOK7 DA7UV86 1BRMC55L -CM6BE4C -N2OGEXN LD7911I Q0GM9B6 1BTVLW5D
-KIN5HXP 1TE6SKK8 AC03L7M 1KS7GVC1 -15Z4YHYC -1O1AYXX7 -2J444ZCU -1844K2YF 1O88RXDP -11UWUQ82
1RAP8ITH 2A14NIHY -1MD5ZZN0 24791303 -238PJBF2 Y2A7ENZ -16M0UKX0 KTP4442 KYNHMV5 -QWCK3XC 2A6NQJWR
-4BIHO2B 5UULC5E 1LZYLHF I47WPIA -95VJIHC 1A8GYDYC 1MXJOU6V -2HUEWQH8 ZE6AER2 -US7DVO8 38GY774G
-1WEQAZJ2 NJ1QJK5 119UO3K0 -51YUEIM 1NPGPNDR -IYFQM3Y DJF736 36GY6KHH 1CYA6SWV -22CIJ3PE IVJ915C
-3CAXLV30 1E9H9AEG -3506VUHO 2Y2VYBCS -VPTOPQT 1FRM92HF 3C963O34 -4QAOABNO Y1DK0FM -2IES3OD4
-1UUNFQFF -2TKRGVU 17GCVAK8 1IEB6SR8 -3SC6DUBV 205NSP2B -21E0YI6X -D8G0I35 -20THO229 6KXL1W18
1YN543W -AYRRM6V -65GVQMA D65WNP7 214PDQM EF7VPYG -Q1LF9XN -11RE6QSE -80AKU05 -N1TLESA GYUPF5Q
-15V6Y1FK AEQHUY7 -9RA2WP6 -SUU6VMT -18PCPRRG -8BSBEH DWGDR8Q KNAKPPY 52YN06N PA7XVIZ SCJPLR5
-1H3Q2DO -9Y38069 -2S7EQCZ 10KKBCFD YEV6JNO 1NO8PA7 UFAC6XS -PB8IXT4 -RK0I6QE QWHHYBP
"""),
    (0, 30, """
N856KG5 -9JMOMVJ 1KO1YTDQ -AU9N7NX -15EE2PJW 1QHULSSD -T4NQAF -9OK38BT 2CYLMLP T8DBRN0 1JN9SNAC
BXB9CQO E9QKEWJ 759VAM6 O1N3YQV -1483OC3S -FLQMQSF 1IGTELEH -8CP2BL3 14SPSMDX -CAAJYYC -N9TX02K
5B9UTOG 2J9CFJAR -4ESM8NP 1M507NOM -1JBIEP6L 1OZIF1S 11OIBVMP 11F6D0KP 2G89G1NR 173VTHCI -6EIJV9T
-BZ04UDI -1I3A031M 1IWU2R5Q 287HH7KQ -9H64E5P 8NIHWYSA -3C2W1NT X25VAC8 -W8Z7M1W FJSR1DJ -N1F0D44
2C2RZKA -6P02R49 F68XBW8 XV6KKN7 -1BUQXCP2 1GYEJIV1 14GF3FNY -19O31ZZT -45Y4FCN -1016IPRQ -IYUP0KP
-DMNV65Z 13EVOYDT -ICSSRLD -UE4XL6X 3TZJS7U2 -1TN8BQ4B 5G96G6G3 14HS4XPF -19CYUL85 4IE8BFLA CUTL7ND
-1340KMDB 188ZVWP3 Z71FBLY -1PXLDGRN CBUUINF -CTWZKRX -DZSDBY2 -TNABCM -8TEFCH1 4VOJCYR0 14RAHPSI
-ZCP94SB -BV9CGOY 8WOMBVE -6HD1QHV -PJ7MH8D -FD5CRBK 149EDKFA 1HM07UO 2D5EFSYB 1FKF9E9E 3DU57DFQ
-WWSQZAH GPB1RZ9 -J70Q8QR -GAVB53N O3WBYSH -G1NO9U8 4QOZEU5 -24LSZBXP 1Q2XLIR 7FK35RC -3139UV63
-19MLROMP 491IJ4OC -TK7FFVY -SPN18AV 1C2RU8JJ B26QHTB -13MEOTQ5 -FEKYCU8 -11WF1R4K -26KO04N2
-9YEEA9N -WX7JI1J IV0JOJQ -KAN4XXQ 16HLALIR 25CIBN8J -4KJ76Q6 -1D6HTU8H 1CK7NSJ2 308IPKQ 17Z6Q3MF
6HG1FMK -J05XZTA -27SDXHJQ -294U9DEE -1F4O5CZV -11ZJ7YL0 4GBNPFJ -WGRHGKH -2AR149S -185I6BZS
-HZJ1MHK O7HAQCV 10BJAZHN 3NZ9TUL4 CIJWZEX TZWIEG1 -114PON4Z 5LXX39V -P6DJ9JG -2GFY5VQ C56O2KZ
G76047D 11OOEOJF 7MWR9OI SMHKMY7 -O6W3QW5 EG3DO3Q -7O07KHC 8N2THI1 363J5CR -ZS62KKO -193STYQH
-1BQUBKK6 2193K669 3FKYBZVT -O0MYFWR 5ZA8O5U -8B7HBEL -6GSPJUP N2GDK7 -11X9H8F -AE8OBV1 -QYEM3V5
-MGJYQ40 -1PSHBS1M 6NHI0K6 -P4PIIA -10OSPO8Q E8N8JY 1NGMGHJJ PCPGH9S Y8UZ6UT -H8WQDTH 155CS8VM
-FQLP76D -691YMQ5 IRY8BTN 5O9TTT2 -8BE74WH GY2FU1 -40G8IRQ -LDUWEZZ -5GPP080 -MYUHLAR 7334H49
-LNF6543 BHLJRHY T7MBIWD 70HZWHA -HBZKY7G -1A00ET4 HTB11HA -6XC2YAX 11F1SE7A -YGB8GH3 6TS9LRT
AZMBG1I HWQICV3 1JQSHAY8 -1HSELB6P QSPF1T2 -Q9RIOQK 7S2N7E6 -F1AB1J7 I7R8U2R -FRRAONV -1H1CBDPV
RKUNKDW -18H2OO4 -5AAOTAD 1IQL63VB HODHZQB -5RQSC9T -HORXTVF -I3L6VN7 MMHA4JD -QXV0JSX -Q9P9PR4
19IEA8RW -3SE8VXE 16YGPT4G -26DJSVLJ SUZR6NV LFLSDWV -MZW51TD 18B50E4C -5OB6FEJ LYF77KW -HLBQDSS
-XIMSSOX 23IFBO51 -EI3I0W8 LWVPF5T 482HX3Q -2RYDUXZ 3TVU0DS -17DOAB -8OA1IO3 NN8BRAV E1PHLJG
-LPUW16J CDYGMHK -1H0FDN8Q DEDOND6 -1K89ONQZ -2JX729K -WTOM1TZ -6CDAHSY 7658GUV -AKTUTN3 D0REXFV
-6UF1B6L 1WVCL6E -5WXPG1G 6HM2E35 7UGYVWM -E1P82WY QUSKQQR 588KM5B 7I84CRK -GPSLASJ -6GR42QW
-KJU26CY -718E7TS MOELTG8 7W39VYS FWM7Z8T 10AUPXGO -39NG6EE S9TYB6G L3I4LS QDMHYIU -HTZBN13 4MS8A7U
BI99C2O -H0LNAA5 -CH4GW2I -GDOJ48B -PU9PFMD M6EYMIR -4YFAG7Q -3KPQ7RM 574QJNJ 6T1TLEZ -DM8BFV6
Q7F06SV NU1QXGX -5QLO0I9 26GM0VH -1C3DOI8J QJWTTEM ZZBE1PG 99D1I9H -IZOQZMU RHUS2RF E9ZOW53
-1VTHQHNW 4SXJ1FP -3MN5X7Y1 -HLUTIK -3DEK3H92 5DU5YDH 16P5A8GB E2S6YYN -70OAY1X -GQ39VMM 10ZKURQL
8O9LA85 -1KL7JP63 1AAOIBE7 -H6K54QZ 4E04K9FW 1RYQD22 -6DIF0HO 2BE29Y4 13TAC7C -61PJ9Q6 -JIYWXI0
-F3E7IBW -OYKJZMC -76P7UR UYRD7Y -BL25KEM 3OT82WN A1XKMY3 33NBNLH OTR4RCP -1TKHHYE ERFPQ14 -4TI6YXC
-3ZXDL25 DGV5GNP -2Q87CNM -58CI1P7 -AATE4NJ 999X245
"""),
    (0, 36, """
43YR0JF VKZMY4 SD6378U -5RD5HJ9 4KBD464 15MXNPQ A4K1L2X -2XCL764 -37ESVR1 -16S1PYX W7NJRA 2YM4M81
-5MOLJR2 1CZ13SH 4GYR5UN 4Y6YU6E -ACMAGQT EC81HAS 57UMI9U 2Q5I3U1 1C6W7P3L 4C8JNI7 6MXT2LX -3EIN8WZ
1A3M77G -OQKT9X5 -6GXF5TC -I2BE6YV 20J325TY 129C7RTK -Q1F5ZGM 10PIDSB7 -18OVPB2 8K3N3O4 -1DDO3BQH
IDC5BP 6NO1CGR -AEKJAPC PEVHLNQ -5XCRVI IWEY7YG -4X96YCA -8Q2LH3M 12690VJ DBW0HOO 2LDZVAVM -HLI5P49
-AW4GP30 -HS3Z6ET NRUAXY -IPJ9Z49 -LNXGKI2 -10GIDX13 2JVMJL59 -77ZA9FN -1DH47HV -ZCDJCQ5 -AIO92IT
-AG56PUB -JHGLFS -13WAND7D FMOW34X E0AVEAS 6SU484N -2I3YU5K -14RTNCJ7 -20GW6TD -1LCC6KYJ CNHMT61
-S2175YQ 11TTEQ0K 21Z1236C LO9UYUP P1LII 54SS168 4I58EBK -FB7AUR0 16IUKB0 -34TGEN1 -9XD9JN9 -1V0YLA4
-14B5EX2 -N8M629G 7I19R4K -3ZVVSQW MESO7HF -82E729M 15D0FPOD QDBCD2D 31H5GWB 4BSPTWR -9O5ELX6
48XJ18U 3WVTSBV -14H9PIU -D61U1K9 -3ASU2LZ 8NS2CXN -DGDX91T -AERJ86Z 7CU5MUS 3JTVCU2 5WHFSI0 E12U96Q
-5KP483R -2SZLUIP 6I8J5TW -6Y7824P -2PR2VMZ -GVRR5CS -DA2U2QU 3CAJO52 5HQHEQY FE2JFB8 HOGUJ2Y
-NQAPM5 BT1Q4ZB -3NKYQGA -61YMCVL RK3YFTJ TRV6QB -1D90KX7 -9P17MEJ -2OXMTKP -8O778HA -2WO3QU0
10GHKHA 1AP2VLMX UU6PV9M AETYR45 4MDZU1J -RLDZ4US 35D8870 -BEOPH6P FJEBX6Q 9R98CIR -4R53IZB IH7CCO2
-FPD4GVL -HBN3AB3 -1959ZC4T -B937BCW -HMLBK62 1BY97AKI -26XEIXI -7HBML8Z I3EQIW6 2LQVP0O 1E7RVQC
-H1PYINV -7O6SVPJ 7CDGQ24 -N54SVTW DI0BF3Z 19IFEWR -3TGIMK6 2GL7P9E KJWN3D -2L7AZVC -46NCSLQ
-HNI5MID -OAXMLN 8SPYZ66 6JPM3CI 6Y6UKWR -4DIHP80 -52P3K31 6NFPL6V
"""),
    (0, 37, """
O97KBH5 -UXL4G7P 1X5FVRJK -SGDSIF -Y6C9I8D 32ADCO9Y 13CFRECG -20ZIB8XK -FTJMR2J 3Q2RB1N8 -80MP2HQ
-CM178SI 13W98CZ8 2J2LZOH TFMRN28 IQKMXEY -P5JUPS4 BYESJUS JDR81EC -5GTWF7N W7AE0MF -1OMUFUU A1IR0AG
S58582N -17OVQ5H7 EID6EZ -3VQO7PH 389YMX4M OTXHI2P -FCSJLFA -29DPVFOK 2AITIHXC -142KNSBP 37BKA62
1B2NR0M7 7N81QVA0 6EJZAZO 1ZF66XY -1QR40Y9S 18YNEQNK -KH4SDNQ -29XGPKC 16AWCCVP 5147KZN5 3S3U7YDH
DLHKCZ6 -NO639IK QXNUASS 12UFSYQ2 2CAZGNU MP1K6QG -V6BUFCA 1430EV5X 75MMHU2 2IQLM36Y L1KHX2F
-15UZYEJV -ANHSN3 1GMCCB14 -2ZO3TNJ 8VJMGSK -BU56VQ0 15TJGWNQ EOZIC3D BATEISB 11F87MRP NGEXI9J
-1MHVPFLN 2OTXK7JX P17YRHB 12V3BG3N 8S28CAD 1XNCQJMR -1U94X90V -1BWDZ9E7 -FOPRN76 CNA9UYK 57JTEZUV
RIB51CL -PSIIFE9 -830347A BF2APLG -IGHJS3O LEFHSYO E8UPUMS 4C3VULB -9D95YVX -EYE5S21 LD49MWY T3OEA2G
1L69FVP3 113B1HO6 -2CM8RWG7 2CC5ORD2 2PL4HSXX 107YSFND 26Y8US1 1EQBE3C9 8XP2P88 -8EIEFQA FQD3610
13TKAQ76 58OF3J6R EHUBSOM 73H4YF3N -HDGKGTE 1O2BDADW -28IGFK41 45TZ31A -SLEH2DP 7NYHB7Q -XXLC44H
3PBJIRLV 2XKEZDZ7 28SP41TD -10NHEPBB -4ABHKFWK -1P9GEV4N -3LS6GRQ5 80A2BXJU -IU5SSAB 1WCQJV3M
-ALYIC94 -1ILGH43W -FU4I5NM -HFGDU3C 2PF2EQHF 2MV8PD5B 2374P1I5 -1A4SCF8 -1BB86GVQ -EHHMQI5
-134JBBB3 -3A4L1XC 2GV73HQD 9LQLSPCX -1Y91B933 2QCUJ4PA -EYIRJMJ -346ILLOK ECMJSRW -1UVCOFGQ
-15BTA90C -3JMY4CJT -1VT9LBKA -1C7O6YRO -1OQCXTOY -24VLA37U -234VETRH -2ZQP1MDV N8B5EPL -19PB9ZR
76LLZCJV -B51O8DX 197STDJK -2Y77G76K -1AI5V0R1 -18CLO43B -25JTK4P -L9QVQFM 10K2XZQQ 12PGNVPX
-1OC7PFTB -3YCZBXO -3NURTE6B U2XD1E9 -501A1YRC 175I94JT -1C31PLV1 ZXSAN40 5G9BNDWD -ISRS0VU 2T0M3UI
1A97UFWI -1W576LLB USLWK56 -5M51KRO -ZDE66VQ -5VDT8VH4 -3QTRAZ53 -1ZM2J1WP -G70IOR2 12X5NB9V J1Q2RIB
-13X2AIY8 -4HTAX5BD -2TWW6F95 2EQXTYRZ YGIWXCZ 61OW1BLS CSD3AB -3KU4HMW TUWFH2P -POJJBUK 3YEEH5M
A51GO2I -18TM42IJ -318MTSPA -2FR33O2A DB71PRB -57ZOCIG 8EYQUJE DJ1O2XO -IWSG8KY -12JXQ86L -2Y4NYN9P
13XS5BYP -3L4DHWB 218YJMK6 2715SK3A -LUMQX6Q 50CQDPJ 1LCS1F4Z -GIYLYBE U9DTY89 -157ISKV2 -25SOFT00
-5HW8S4KS -49OTKO4G -W409P3B -5T6M7ZM 1820LBLE -VWKYJ8W 1PD652VP -4GQBVNJ3 -90DD2KC 478ZFENT
-2GQ27KX0 43OVAEBM 1Q0112GQ 9KHE8E6J 4QYPWV4 -7LTJRJ4 18ZF6HW -BC1AGU4 5TKVFL7 5WNPFG5 -M9OCTSL
-26NRALP7 -1FGU072O -MII3KKI -1F7USBH NRI8X9O RWX8JCW -B7MJFQD -1FNGYMBS -318ZUQP1 AIOKYT8 SZIVPZV
24I49DQF 1CNRFOLR 5OHF65K 1RGSVIYI -YCZ2NY8 11K7FRTN 8H0F36O -1H1C7MRK 7V7NZ4N -YS447FB 14E2VW6M
HC7158P N5S2PX7 -VFQCRK2 -FWNVN1R -OAX8RXZ -13QUKOTY -PNV0MRE -5BOC8XQ 2GCND1WR 2807G4G6 78JZFGW
-SAFTYY -12GRXDX7 12337W0N -195BVZ7R 2LSAHY6O -1FNT0I4 YCLUDTB -1INDTQ8G 483OKA0 -MY9SAMS BR03V5O
Q7V6ZZ0 3AAI28KT 2OP3Q0KO UYCNKLV -NUJ1XRK -1TCD3J7R -KX22DKS -1JBART99 4MPT36OS 3B0JYW34 -11ZRNFHB
Q4UPDFQ -3BK49HFJ -1MHC3RRU -40YJJM9K -178HCSN5 -7PO7K8 3MIRFYLW -UVPK4AS 29E2FIP4 -2JGVG35Y
-26IUGJNX -10JURS47 -1CPQI3M -NW1TSMX VVS6KV6 170TCSXC -E0KH79C -15M6KB34 -4K966FZ8 -FNQR22E
-61A8WAX4 4A5K1UIB SSQS60A 25O2AM5V 4F6H8809 -6PP4AZI -4W0W3M5 -31D8AUTQ 33EUNL9 I43JH9M 2F0FLLDO
5MUVCSSI -VIYTOLN 1M7NMRRP -148BKN4O -S48SQOS -5H41L9C -MF1BOC3 -3UIZ4C2 134B76NX 1AEOHDRI -1PW3QRD
-ZPQZFIY -299GV1UQ -1LCG7YUE -1ZNFZFUL 35JAK8VU 3JXKI4TI 25B97MBM IYRGHL2 -1AFFOI04 -1ASM75C7
3EPNGSO -1FRJHMT4 1K82TXGP 20YIJ2RY 24D1TPFF 2XHXQ669 PDUAYQ2 -6C3YYCK -1JUEY12N OT3K8JY -ZSUJXJV
DRVMG08 -18V40E2K -UUVWY81 -X3ERWXK -SF9P2GJ DGSBQ9J -ES38TGD 1ENIRJVD -FD5W7AS -1223YS83 -1W1VH19S
-IAK6NR2 1L70FD6H VSIZ58H 102IW7JZ 11JNV4MJ 13XU16NM -1N78ZRIZ -QEITI11 82VQFM7 -10KJL2FK 38IJJ67A
-96PD5UN -OBETEZM 1TMLFCOT -9XQ89VH YO6ZKNR -PU3CJGL -6L325JD -2RO8VVRI -26V31037 -OU97YXJ F4DH32H
238XIZL1 -2LKZ2CP 22VRQWZI -438MTW9U -21XUFX8M 1JFR1UPB -1L2BEES0 2MOULZ01 11GM9RPH 3Y5CBMR7 O4773EP
ODF6JMU -36KDO6YM -2P8TXZSK -1E3OQBJ0 -CRTLKPZ 3AHDMR7U CRWLI91 3P6ESX2 -184NNXPN -4B4ZF9M -MKEIX3T
EKWISUG -LIOSTJX -LHYKV5V -DYM6WA9 -PNMAW1U 192XOSV -NEQ6EEK 14BRV74D -1FPL7L23 -8U8M71U -1PLC46XJ
-GZE8MOL 22YQOYXU 11905O1X PA95JKK -W98PXVD 17X7C3XQ -19S0Q07L -2VVXJE2 1AB6K5K7 -RZNEOZM 1VBL4ACC
-P4YJRB8 1P2AURSL 7G3M9OC -1XEK8Z1V 3DEZ4XRR FUXY47Y 19J5K2W7 3DN5LO2 -5BILTVN -2U6C76N5 -2LBBV7E9
J0U0A9U ZS9WIBJ 33PQ0H1I 6VQ7QH5 3AMMUVEA -4MNKON1K -38S9SEED -9BA9N82 -2XN905VO 2D7NPV31 1KUQT4S6
3HPFL1DM KGQBDZV 526NQH9 -3OZ7UPIZ -40J2URC2 -2I3NO5FT -W9CJAXW 3N1HAMWQ -15S7NQ8J 5LWFCQHG -DA599MV
Y7THWU6 -10D49Z8E -FEDAPQM -8U2O9LG DZ481RC EDDTO48 368XIN4G 2NX5QE8W 1OQAFUPF -PPK4T87 -2IA553X3
-Y03E2SH -2S2LW019 5QY1AU9C 114AAON2 -I02RMRJ 17NK78DD -36W7XRZ0 -WGIGO9L -5TUWHUBE -LU3RGTX
-5HXZE42 3LXOTU5F 3GE3U3SC 1KHF1FLK -1WJPK295 -320WCVU0 -5M9ZQIT -2Z8US580 5NL1ONX1 5ZHU507 -A9FLMIW
-FRUSS39 C494TPT -544XBHQ 28CQ7RU -MAXVQSR -MM8ECHG -FXGXF87 -M9GWQA5 AZPJ0ZI -3YGGUJI H26G9PR
-7SL722L -11LNUY0P -1HUVRGN9 IINTAD V0UM7PT 1014S09U DXOJ89P NPRNRKF L7CHJML -E50RL6Q -SGQ9GIA
-P45A90 -JT0V61O 11BG9GZ3 CEYOMF0 O7BMJGJ 7FE2OW7 -10JEXVYQ KO1JH3X
"""),
    (0, 38, """
HFCNLRI 5T4V4OO 741BWBI -1BP5QVM JCFJNHB 7ZS4I1W 1R5JNIAS -C5AC14K -68DD3JT 3JG8BX2 -3BLBQK1
1979DRT0 8GCJC1E -75MK9DZ BNYLP0X 2RAOLUV BFTSWF3 1BLMDSYK FOIM9KJ 62DKLER 9VUZFI5 U9RZGMY X1HXHG9
FYFYJOH 2GF559IC 85OCUFD FQQDG38 -22BJY0F P0I52ZJ -W115F78 -1N4IOSBG -SC3JZ9R 3SZYTM1G -5AONF63
-VBY6AH5 -SQBM82J 19XR4MJN -QBG9TPR -LIKFCVY 2LC18DNU -5ZXCA2T F16CFZB -KSZNGHQ GHSJ61G 556OGYS
DX446OH -LLNJO0N 73TJAJN 4OJIINF FXY7UZC 175UG8C7 HTNWRHV HC6OV33 -40GOAQA TJI8SLG -I6LUA46 -7A0DV3B
TWC5D6I 46A3C9V 33KLB92 65ZRU9P YXKC9UA -15Y595I 7Z79ADJ 1X9N8TB6 -I6XJPZS 3CPMGYA 8MQUZPA -177O5CHW
NCNUC0M FPQCBA8 KW5JRH0 -7SNDN34 -12TFHGRV C1C1S0I 6AQ2PYAO -18XSDNLH -GD4ECIN -1MDF6BL1 OLXFL7M
-J8CZJG5 -1C85J50U -RZ7FPZ3 -ZYY2QCJ -1DGHGYV8 -IL98C56 3C2GW1ML -13M1HHTY -DQRJ6CF -ME8ERYU
-2GT3BXP6 -JVQ1YFO -YHWM25A -2VVOAWDY 9QO3SCZ WKW409C -EJNMP7E AGGED53 -2R4L50YB -PB7W4IB -1N1CPWN2
-1DZ6RXB4 -1MT11FP 38EC4W3P 59ZZZZ5C 34SDFD8I -2M90XP3 -7CUP5AV -90N78J4 -HU52UKO A0NBD66 -QGMNOV3
-12LTAA8O 2696M1C -3YJA5C9 -1MLUJJNU GLLS01A Z4DF2PB 1DIAYQ38 -FP1K5QL -8T7XZ8P -FSCXKAL -R4MU80J
-9S7PG1F -A492Z3J -X3SPP0G -W2SI4KR -7QQCV9E -YYWJYHK 2OYT2A0 -16MSHLS5 -CF6VDY9 -E54XK6O -RV6SFPH
-1P22LFS6 1EF10WB7 204KELD9 1VUJX3MT 1EFBQDYK 1Y1Y9GHX 1VXRMDI -3M7SVIQ -17EVZJS -AQVE35D -5M1DH2X
DVW55YK 3ZBRXTT -10SAQXSQ -LFBK7LH -TVB1J1K -6UAL2G 448MKV5 9XRF2LD 30O9ZEJ -8185P2U -KE240SV
2B669OK 57LXT6F YXY7D54 LUYR8PC JBYGL8D K10S6F6 -RMF0UZ -32G8U8V 2NF1WFQ 5WNNCNC -3HXWY1Y F666CNR
5ATG0I8 -XKDCQVV -S5PQIC -MI2YO4R 2IBQWDX CEFH5WM 5Y46JFN I2ZTPNL -C271V3U -H4M2JKC 34UKWXC -JY9RICX
D4RS6PM 6ZBOQKQ -5IU7XRW CONV8MS 18RAFGYO VNI68B 1L7CX0T 7C4O4ON 87QEZEK P4CBFTI 2YJ73U2 CGDQOZS
ORGG4FA 3SJIPYU NGFQIPA -DAHTSF1 FGG8FX0 -9DDX627 -LZ2RCTC W9M9O4V 18SR9746 -ADT5D1A -JQBBZ80
-VMJ73E1 -V3SQD0A -U1H6XEJ -MOC1QB0 -WHAALWM 1FUY4HCT 1QR5EAB4 LH3RRO5 6RK4MLM -X2JZCO6 -7SZ5W4K
-NOAJ1NI NCFLCCV 79WUSGC -9DVINAX -89JZPUE -CM5VLHA -3OW9A95 -SFAN6SQ 7YQXYHU -9SSMO9R -A82Q6NR
19UJ799 -86CK6IW -ITNPHVO HZ02B59 YAY2L91 15AXHMKM -5YJ7ADI 6WM887X -J483KW -547OBN9 1VZH83A HHSHFJY
9924P76 54ZGKRK 4Y7E77B 10HK5WM3 -8DXU3PX -CFRQ3EL TV4Z1VJ JVISUOJ GQ6ZMC1 KGL06DL -4HGVFRS 1386MM6O
48JCNEG 12W4Z9FZ -D2BKHYJ -IY5GA63 -VBXEQ7N -1P91GLDQ -18B4RKJ9 -GTWGBAI -R94Z30U -3B0ZFVR 110UB607
-Q5CBZ81 -GCAZCHF -16EQYYL0 -KX192WQ 1DPQM24G -BQV3V7J 26OOT3R7 -O3UL0OM -6T2QUGW -71QX18U -EZR5G4D
-DXTF9HD 5M2AKS1 -SNTST8A -S49KRZP 8SL2IDV -BI881QG -1MGSZEMZ RO0URDX 16L9XNI0 12I6RBNW 15F8JY8Q
J15AUFM 8LDUBKO -R2YDBOL 10T7TSW -HV1JXI2 10EQKSX7
"""),
    (0, 45, """
9C02ATM -1SMVAG7 1HGYQODZ -1CQDVWGM 5F93CAX -361FEX9 7SVPSQ4 -1O6JNLE -XAYY80B X5FXO1T 2580JHR
VDEFHPK A6KP250 -KN3LAM9 J1BE4ZI 4W1HIZI 76ZS7M0 NJ5BV02 -6ENBE9O -9ZKL45D DXVS7KI -1PMVK7X 8RX631L
HVQ2KA YS6XQ98 ARCLRDG ZV78FI4 -1E2T7OFS F77UI19 -O9CLP06 -9DDLYCV -BIUOJIC 25X3X275 -MMXW54A
-AMD20TG 1SVI6E9 XS559I6 -II996N9 626J64I HQIGSXT 1HPLDCG OYJMJXL -4RVIGEL M52OXU2 -6GMJZC9 E0RO32Q
-26XSGX8 OJ14YEH -JMIY3R3 UK6ZNRD 1T643EWS 8ELUOO3 -1WNDQPBR 1J8WVQWL G15RWBV 197OTQOJ SXRTV43
S3H4G0L -KTV8DV8 -101V0Y5N -D07ZJYQ -L0BOZ69 2HSTUOIU E0EFA0B 3IDNTZWH -ZBRNY0F 8LFYQIV D1ER9J
GUBSKR5 I1GBVQ3 84JHGGX WAZND64 167RN5MZ FHI62UK 18M36PXZ 3PJ6KRRR -10TCXMX8 1LQ7I31 -H4QP9EE
4JQBYKM -1AV0NVTQ WOABL4B -QAWGWFN -2IVJH5TS -94R9ST0 -ZWIN60G 4Y30R0V5 -8I835R8 1DL9VPO5 -17B9F9Q6
-DFST4NS -13JATZOF -N8A7XBH -ZZF3XRG 9NJ7WIL OO0W067 -1H30RP1 D5PLAZJ -26LQXOHI -D8IR290 -2WAPO8IR
LP3RDBJ -21NB0OOG GM3OTTB 2VCK80RP 1TRJ22F -4E0ZSNV 576ATDT -DXKTSWD -9V0ES2S -28P61K9 -9C4IX2N
-VQQPQ4A -G3EZLLO -VA9YBWS -1HVKKUZC 8ZCUQTM XT63EYT 10LKQB8N -1T3L5YZ -11V569J7 19CAPL52 -4XHH7X0
RL4V1OW DE697PA -ONPJ8U -19ZJ3TGN -WXSTB5W -8GVMUOS -BUK37LF CNOMN9N -B05W9TG 136O1WVU -1RB8PUHI
-F9RGH4S -3X1VQOG -O7WP2FK 1ENWZY1O ETI9082 1P2U5WYB 2L79QVJ -A03XPC3 5VBZ1Y4 -4Y61ACQ 3BV26O1
WEBMA9 -LGU4QBN -PAP8476 -NSVEYYM -IBXZAF9 4XU1T1W 3DPCMN9 CALUCV4 -89AXNX0 -RS0REZP -1ONZSIIE
-7GL6RMY IVO7TLH 16E3OKGJ MPQOBFH 1JPF6ZI 1OO0TNTZ -BA2OGSY -G5ZF9AU K9TZDT3 -77AS1VJ BBOKE95
-4BV2TOX 7LH5SJN -WQYX4VS -A9MH90G 1E8JUQ6 -JXNHPK1 14NZ5M3 -R9V6CKY 5UJFCKI -U7KASNN -K3UUG1R
18HKHU6R 29V4GY9 S6T4NDI 9612WD2 9M5YIQ9 ABTQPVI SYQBWV9 1NXYHIX Y9GYM0Q -ZC6Q5U3 65XFCWH -JVBGL8I
-9XZEPDY 4CB6Y4S 1A8JW301 WQ7MGUJ FVYREPH C99DMPP -HSWZ0TB 2T78Y20 -PCSRIIE 1LS8MWKL 158YWCG2
-5U5DYQJ 9OP7FX2 -1JUNWQC2 -J45CVN3 -UNFQ2JD -ZSLFZSG -KAH5C0F 15P4GKOM -11LZEN2P 3Z5XCWH -1LJQDEE
K1ZP5WX -7XNQE79 3NGR8H AFL2Z7V 8C0F9BY -3XX6EF4 -ERBFUEY LETFMT 24SA9UV -8WTOGXW -8M9BJIE 3PAV7BP
-HAQXA8O -L53KJ8A 5SGOLPA -TMG0PUF -1G5VXAN9 -EEHX3NI YLL42ND RPNG5LW 8Y4QZQZ RQ1NATZ 2VP6BVH
-IA5KQ2U U4I6WKO -8R6YQQL -1UALA2YD 25WCK2H6 -8V8M4WP 159SL8PV Q79D2PA 11IT97LJ -267FMB3W -12027E54
-F8U79TQ -15SG2SIV 170XO2BQ -Q2X7E8W 23RLBN2T -2XJ9NIDZ 48P6FPA PQCVAMM -1PNQHB1O 20FYFMYD A0GG1N8
1QYM105S -AW7Y2E6 XE740IW -16PK2JW5 -1D31CLT9 -E5BCDDT -7VUXUTX 17LC9LIA 4VQPFO 3NE20MXQ -2OJBRMZG
DA3KWM -1RHX0SQ -32I739K -6SE1ESM PVFTYV -FRNE478 -9FT9RI3 4Y01SLN -C9Z31U1 -1BJAZG2Y -6HCU60
OTZ2FZZ FVREDER 3H1JDMD OGL9KJD 37WR0C5 -ELEEPX2 J9TB29W -72VOCVC IX6IZFH
"""),
    (0, 49, """
A8L3CJB -5FF6SPG DXOZ9R0 17L5TUE -CYWRKEM 16L7R4WB 7GJ9YDH -2ZB46ZS -B07PXJO QA49984 -7B770IF
DEMCUJD -5UZ97HL 49751TX -1XSDMX0 5P0M96Y 14HSGUI 5R3D81G 9821MIX 4YKRB2Z -8MIA5MY 76H9PPA -FYUGVE9
6H52Y08 YKS4M0Z QWFS1T5 1M8DGXS -G2OBNPL -922PNP -PUIMCQQ GFSNZ49 XKSDH4G 483GL5HX -PBJJFBI 5AVRIPX
JJVDD82 18R96V7O 2H8XGTO -5PXWQEO M7ZHVEG BUEO5EQ -4CGBTI0 C7OMELC 40XW54C BQVWBYK D1SD1AP 1BE4GW62
UNIQNRV IP8J43T -ORO808F 12GA0TUS -46ITTAP 31M5008 5X75MRQ G71UNNE IGD0LFU -ZE44BPD Q0G9N9P GU7LG2E
2PRAPKZN -BUJE0WB SOZO842 V4KFJ9N T09J5GT 272J52S7 -DDPFBHM 4H0S2AL -1G23I0V IXUIVD2 -3HAI4RZ
FMEWX6M EPV53SI WYJLMKF U21627X 4HY7YQ2 1KTPIKOK -PQPNU7P AURPLHM -CYVW3PN -EQDCFSO -HQLUKZ8
-KW9IDKK -2B9KNKBQ -1D0DGX7H -ZXGP5IX -YA85U5T 2JOFVCNA -852FBWA DSWVGMU -1EYYKIXD -1B9ETM4 -74B49DL
-BZRZTSZ -5RCC1XC 23GVQGX IBCTLOQ -UJMM2VP -QN3HJYX -1D63EQ7B 3EB3PGV -2DR31WPV C61WMH2 -1093NX7D
W4MM45C 2AIWNYS0 -NJT14TY -EYVMP5D S7FOU2Q -JZRP54N 14YSU2CI -EJYSTXI -1N8PS90K -344ATN5S -1HGZO5ST
-6HWNKCT -X3B1IVV -5OI7OEB -4FV8OQV -WDRJNSN -2PUHYFJV -QD424ST 1K8AOYHR 8IQM08N 4CPLJ53U -29SUV8Z
3MIJLUL 5M8JYUA 7IXCKAZ -2PMF2CA -3HUFRGC -8DGC43 -Z9YFSXZ -DYR72LH -5BU87OG -9Z1WMSE 23K3SFA
-81DOXSC 8PVGA4F -76N08B6 -E7QROQ6 DL4Q71Q -E3420PP -1D0995 QTGOUHI -7YQ59H0 23TUNIKT USC7WT6
-A00LJAE 4HHHV0N -8TYPAH9 -48EQEMP -9C1F6AP -CDXGM5Z -10I7NXY4 -MHS7BPH -GCX9749 -OJ32AAN 101MZTMR
L6GSCP2 T075FQ4 7JOMRZZ HRMDU92 -JPLAD5X HYTLLRR -XMJQ57 -6PVOHFP 4B7BO8S -2HS9HZC 1ZNORQ -1G05ZJVF
EC4QAMN -P4Q9BGW -CDW9RED -18ILDENM -U2RCX9L -UZDK433 -SPOHVXR 9BACZM6 148LO3K0 -229YYNL EXXIBO6
CW24WQ7 STU9V8 BVDQXNT 1RIJ37X2 4SU1PBZ AD87W93 -SZQ8J6S -B51WUSF -F4K4E5P 4RD0RMH EZWXW8R 27JP0I4Y
12KL94XB -C9MJ2J AQJPWUA -M22PGYM ERP39X3 -17LZ1FHA 14KXVT3X DQACNWF -FVEDMFH 10TBO7VD -1IMMACPM
-TT7GI7L -1P0TRDY5 -90S3LAL -F0EOOR5 1WLOZB3O 4A2PKFX 9RESWUM 1ETUBSA3 M85BSI4 -8TFYVAF XJQ8HPY
4OF7TKQ -4OHFE2S 1BYMUBG -DLAKF8A 1WCNRS3 -9UM1GN7 -BVPTD40 -VXW8JNV -NAYL0H5 -9JBF9FM -1210QWAB
Q8OSJJM T10PJR2 NJJM9DI BZ59T4N IMMLINV -2A8GR2Z -AP9FP4O UYCX5IC 32KC007 -I61BQTA NWYFAU3 67EPUDX
ESS49C4 2129T6V -6BPBUOC -NQFQHYA -J9PVESV GRMP5H8 5GMFLA9 VWE300P -3GMXDDD 1B4NDPUL -FIGQC6C
79KEPQY -74VWGF4 -U5J5SUB WO0LHHE -1BV3PMW EJURO6E -54P4AN1 -7LJ46IV -TPW69Q8 -1IT49I0K -1NKZY90
-7P0SGBZ Y8R868N -EU07G2Z M0J8O6A -4A44HFW -1MO522M0 107EW51B -RZPY2XC -75GMCSU 3OCGDKR -8CBL6YS
-22PTIDQ -7JYYTJ7 -CQ1SOKV -S6YYU6E -GGRS6AG -FK3PYHD -MILT38P MGZZKNW LCBQSEH RZXPQ2C 5UM01C2
E5Q9F8F 69E187M -85YEGVT HZPJF3T -5NM8V2S DXHOTIG
"""),
    (0, 50, """
KNUSB0Y -L4QG2TT 129PO1G1 -2A9H5Q7 96J2D1C EX4GA2U GDHOM9A -KF9SJGA -EEN9N1P 1LMN9G7M 6DFFHBU
-85BYLK3 -3BOTTDT 35TVBTV EZ7U2BE WSLB2W1 -16BW88PH 17OPBYM X75QTY4 8IW7757 1YHGWOBQ 14HWGRL6
-14XEBZ32 687JENI 6KQW6EU RDBVN3U 1Q65Z2FT 3G3HV16R OEGK8TD -HNM7VP9 2RJZRZ9 -KEJXD84 XRI0MGP
JNNEQ0D 2T4BO82T 3M16392E QDPI28A -39PI0F6 -PUNGRDK -14SUTV3X -GR1E2Z5 150IBB68 T0GYKZE -JH2BJCM
-L0I5AD0 -ND9XB82 -ZE7VRDB -1781UH7A 2QG04X56 WVKI5XP 9F6A2ML CZPW1GA OA492C2 -L3157YP MDG8U4T
-HFXTRBH 4MG2P7I 1AGNIWQU 26B4Y4GF 1FK29N35 DPG597X 2B5G4902 1BN6ZGBX 1FQKQV2X 9VINUA3 HHU14T1
-48L3Y8H 1NKDPRHN -3F4GT72 3BE9QKA -3TNG7A0 -FIOHKHO S6KNQGL -PGY3SXG 3X0XDJKZ 2CZ0PA65 N4SHG8E
-X74HJ6M -MA2YV60 IAIIFIM 14OFFRBU LZKO3IP 27YEDORN 2G5J4FE2 -24IPDY2B 2HBEJNQ -6MH7VJI 3TL4CZYV
-17G57PV7 HTRHK16 -I7YBUQV -12TNMVYG -7P8DCNJ -23BEPZQE -2C3BBP4O -Y8K2LCZ -V7KGOXN -1YIXXA70
-1XD7S5J3 -BKVPLF4 4OHON0DO -14RKCBM3 XDM4Z5U -B6MF2BF -18Z3I743 -O8KUWNJ -2C891HRZ -2MG37KMT
-1LBGCWV6 J9RO2JP AL2N9JE -OMBWPCC -1OOABVG4 -1SOCAQPL -19LX541H -2CS4NU9B -18IM6IA4 3PGV5XMP
47AS0W28 -UG3ZSXT VWLADTA 5DT8ZEE -O1FTEGJ -BL0W4NK -101TYA3H -26PY3D2T -1SWZIPNX T2Q2OLJ -13BTXDGP
-12RZ0DVS -1C9Q24AD 15AQGE0B 18CVO9N5 2QJDSB0K 8IEFBMJ -PA7HUPC -B39NBKO J1X82DZ -7BA8RQU M72C45F
-4J3INNB -OE0D2IT -EPX0MZV -QXSIWGU 3T7D77G -2RYTK6D 7JYEKZ2 -BE2U5RD -3TNQVAI -8R8KFP6 ALBX4CQ
5J0GS8Q -B40KNYG XH470IT -BQXAGLR -5WRL5KB -EIW1YJP -499V8BH -7NEVK1X -BQ28AFD -19JFQGUR -Z9CBH04
-12AP6R03 -YF0JSD4 -150JLN70 -IZMX0J9 1R0NNVTO 1916G69A 11HRKI4I OZICK58 1OFQMWYN -71VCPVP 4EKLI3B
-1C5FE22 -1T4JN4H -640F6QW -8L77LKW -O80W61M -S7THKNI 8BSZ31I ABFZ0YO -7GWQS7O -CVIBM3D -E0YI3RR
-AIV251J -KKV83BH -C7SHPLJ DUH0QT0 L7A96SP LOQSDCQ 35YR4DP 7NCIVKE A8S6RZW -E4YNTD 6FV447E -HPZR9P
D365KPK -BGSHH92 -2VZAQI0 -NJK21G1 -VAKAN6L OX498SE -AT2RDE8 R5LKROR -QT0LL56 -C85DERN 95VW4XL
1MD1JHY 531TCUU -771DO7I 6Z3Z3NU LI3RU8C U2S3DJ -4BKFZN5 8OB8QUC -Q08YH6V BAFMEGL N9I3CH 13XE4TH1
1BR9X57V -52VX4X2 -9AMSVUY -OWTWQJ4 UP4S7A1 1P4O103 -VYGKHCN 1AA3AF6K PIAT484 8XJHNTZ -7F1HYKT
-J8BDJ31 -C1T0JD6 -BSOB43D -9WN6XMI -LVNLWQU ZOLOEDC 3QK72ERX I28TN0O PUV3D4V -8BGFQB3 -YH6N0A4
P0VJAQ6 87LNMD -W4VCDIX -HKM4QJ4 -19IYQWIO -2BT1NLFI -1R2W1XX7 AQE6K2K -15VUBOH3 -1H4MXOR5 -1MM9G4U7
2E9EY8PN 27KTSILP 24L2BLZT 4T56O9C 1IARADAF HMHIYV3 -2CTCRON -9KUMZRB 2EYFMZZS O37X23Z -BITLP1
-BDJ6BNQ -D8C4GA7 109C60H5 C58NTNM 7FDJCAB -1MYV2WX -JKPUXXW -VLU9LLV -PGR024J 1IHNNBUI -K47PVYN
1G09SN8Z -NAR4K9U -WVTP4WU -J50TPHN 113GLAZZ -WFG8JOB -PS6FJRJ 52XSOFY CZFB032 -GSY5TG5 3CHHHEK
1WLUX4KN 8Y6G5A6 -9NMNYR0 -7N6UGFJ WFUOFBU JNXRRAR DLIPHT7 -MLRIY8E -1JQ0S08 -1C0OE0RF -1QCMUAQ7
251SAKSN -3LFL7XG 1NWIOG9C -2G14PFIV -1L6C2BSA -LWHMFOF 125109UQ -BA7YH5X -FOJGJ17 76VBUPO U0DBE5H
-Z4AJE1U C1IN54D 1PK2Y21O 2VHMWO0N ZMUWJSJ -5NE13W3 -13VLJM6 -8PS57SJ 400KQ9I -BI0G863 -9X9DCWR
-WSWRY9S -WUGPYA0 -6BZKTD4 -LOURP8B -4RF9Z7S -MHP87RD V300JRE 10KR7MUZ 8U3EXIA HQZHACE NL4TEPJ
76MC64O 9FZWV1V -FCM4JDF LVOSB33 -DARM5UZ 13JCKY6 J8EJ2XD
"""),
    (0, 51, """
H5X3XYJ -JKY0S8N 1QKQ7VDP -1QAJP84 -MD4A6IK 16ZK4B9Q QYQ0X7D -1RDPAM27 CJNQ68L 27N2FQRZ 6KUZXU3
-1HQ7PZY7 13FR2ZQV 1CGE4YSC 1UTYL9YU GCEQURF -1CK63MAI DZP82I9 1G2DFGLO 10M4FP5L 15V0UI0Z HNTEPYC
-VFCIRME 1CZUO4EL Y1SY4CF 14TON2QS OK8YNG5 46Z9DSY0 MAJW2MF -FE5TYP9 LTFALFY 11KCVB7F 8AOROWL
PMN7H6Q 2TVUD996 58B8FJ0P -R22DY38 1B1U2LWZ -843YV1K -18FM1XM6 -P50L596 -10XTA9YP -P17YHTC -NWJ4619
1RO8587M -DILOHUQ ETE1TEU CYOI00R -NLB4DVB 2P6TTJR -IH5DCM5 RHHWB5E -RV15EBW PNT5A9P 1AYPBE8X
GIN5AQ8 5FYWY3T -13BOO224 GAS509F -VMB2LQN -1DMAA9D -1EOAI2GQ MODZZ9G -GA2RBWY -YH9JG4T 2MS708B9
LNKQ9Y5 -1N13AHBK 1FFLUAKF 1AWHQM0K 1FL65LZN 1D0486JE 36RJ9E2E 1R4EZ83J -1MQ53VU9 79FREIN -1FVKNQTC
3W7BLLLM EBEXQPN -ILTNQ2F PN74FG H9LNS8E 4N3LQEY GDXXFHO 3KZWWCX Q2C4B38 -Z8GXQEB -NK5DVP3 JXCKSKC
NJ58FAE OZZWNI0 CTXQKZM -9UIR9B8 -BXU3509 OZONA16 -8YT75EI 8YKYZ3R -CFQKSC8 19I4Z94 -DJAKKV8
-6X6QLJF 1GEXXWVH -58G8GTN 6PXHG5U 1MPL6ATZ ET7HVKL -MB7AS2H 7XOGZ51 18JR4U9W DSBSL3E WRD5CK4
21V7GBKC 33HSXY1A -574Q78E -H775GC0 -EODA6KS 1D1VKFRJ 259GL75 -DIUNTYY 3BU9VOKS HI4PAJD C9NWLCP
-3WL58GX -57AV7G4 -FX0EH56 -5P8793K 24KM21IF 3B3OBCGI -L7CBZCF -FMSY2N2 8PX6JMB UW414IA MI7JH21
-XR9XIJ8 1PU9SRNH 456B90DE -SCPA7YP 1OJX3IK4 -16F9GQ9V -2221CT8I -1WJU7RQW -11OWV8Q9 -2EGZ7LC0
-OYCV6BI 10KOIA4S -9B83LJL MS8I6K6 -1VXQ95GC -3ERD4VE -C29QVF2 -TYMHBDO -1KEWO4Q -ZS36RHG 2BEY82V0
-1IWDZC5G -2K552EDH -200Z1QFU -1WLHTA9Z -3OYQ51W1 -2O1VE92B 1UUJVGWQ 1NMX1OV OF12X5I -3YKFFKXM
-OAY00SY -OIRS6T7 -24IOXZXU -H6VMENB AAPL1R3 -KGIOTPF -YDJ8PQV -7IFZ77K -J9ZS32P -1FC2DWAH C6Z57HO
13U0SSD9 -TBOTH7P -PI0UUS7 -L07H7BE -8TX7IPV -2917ICAM 1MPBASG 4ARUWIU -GLTEK11 -5LROE17 -F4C2RLC
-7W3UL4Y -1TP0KLMV -2D5OZUC -5LB9FVC EXQ0OJN -221U7AH OPY0PYO -1N86CWZU 8713LUL -QLOV20C 6ZMK7VH
TAL55RD FMCWK4O -S5S7FRK -NIQU1TN -T7F4YI1 477HNYX E72D2YD -9CMNR36 -JWSCWOS 3NWSWYN 5TIHU5S
-GYNFD4X -FHUTZ14 -9MIT2CI -YLNWYH3 -4UEZSRQ 5BPO25S 96QNUSN -25L1GKG -189QYCB6 -D5H615J -A76JVRD
10C599GA W3PQPN2 133MK0ZB A13RRAW QCWX3R9 -1M0JXUMI -BBZPZBP 93YCKQT -3NYQOND 1M5VKFJ A143M39
8GZVADP 114MFIFJ AP34E4F -95IOD00 RH1138 1OXI53C3 -KWYWYC2 -15VH5YW6 -1OMJ7HF5 -1ZVHNF5D 1JUKQL3G
-B5G0TZ7 -U1U9FIY -HW674JF -15MOB8DR -9RCLNUR -G3YZA0C -21LKI3BN 1HLL0OLD -1ER9E5E8 -10I13UET
E70N2BC -BOLOQKX -3OXVG5C -UWYCTB0 1FBBEB5R X6MSR48 -E21RNYJ 3NYJEMS 5GAK8OL O535H0Q -LTT87I8
5EY478G -EI6I1ID -FFLBIF5 BQNSB99 -6LU3BL0 -40F8DGN ATRB836 -7PO5PLR TCAJFFY X72M53
"""),
    (0, 54, """
VNK000F -92ADSEA UEX82CV -2FYWAN6 -42HWB5H 2FT03O7M PDIUUNT -SIA34YJ -HK276HR 235X93WP -3I206P3
-73LAJZT J5HM1V1 6EAIUG0 1FTMFBGA AK1KX2H -VF0DCVW OUV9MTU LPUJMW6 -RE7T32A 23O9BOXD OBWXV6N
-BPB063T -3NMYSJX QCTFNHJ 9FCB95T B2914CB 2FBH5P32 V6HFVQ8 19YLA5HQ -1UI7A559 -8N47R67 -1JMG9F01
-W61247A KB1HGLS 6625VOC7 -12GF5R06 EUYOJHD -1AVC19G8 -3UHCWVE -OEC8GPP -4ENQ2SX -GTIXGEE RK4KMP1
350EITVD Q2CX7K1 P2RPE8E -Y9D1ISX IREPIHQ -10CHF9AU -8VCYJ75 ZTV6K76 4OEQI9CX WQNBWXC 4Q28QA1C
FXVKVR2 BQLKGK3 -JIPJDNB RJTZ0GF -P04A5Q6 -1MKAGSI -2P6KRHN 1DJZ7LUV 84V3PQ6 W5F61WZ 1J7UE2JA
15JRGC1Q -W5IPWUK 292KCTA6 NA7PD17 JN7W1WH 1RK15P84 39M6XRUZ -TSUSM18 -2I0DM9PC EWJ3GYZ -UNBOFZT
8AP3A337 17I9CBEK -B38GAM1 Y8R7ZP8 WESTM0 -15FOL78O 1LR82OZL HGH4VLG 10M2AKUX -23X1BMB2 F8H45ST
KPLJ8L1 2UC715VZ 3SI1OEA5 TIZZ4YH VGM8T0R Y9ZFLY6 SP32UAP 310VDG7 -F5LB2OA 1ZMTMY00 21Y2YYNZ
-DE6SOJH 2BDUZF13 1PB2LAVE 2NK2WGNL PQVTQWJ 66QF0UVP 7YN4415 7TJMPA9 -B0PVO4C -AF9S838 -PQKVDL0
C9YY0QJ -RM3UVQ7 26PQ6ICP MGQE3HZ 20UF79Y2 2LHF4UH -1SHT005N AIWLTIF -EWJYQ53 30JS64L1 TS46I0J
YZ677QA 1UEMTPS3 -QPH3OA1 1L98ZU7N -19QFYNIE 1VKOXZSN 1DJ429M7 -1KPGACGL 1E48DJ7X 1HOTRSK 1VEOTRZX
-1HIB8CQ 5I58Z6QB 1PVCAS0V CBVXISAA -21N1FP96 AV19AR3 -UMLP2NE -1SEUPYCX 5Y3B75D -VD4EEQI -1JYCZKXE
-24S44N6C 2GKSZMLX -27QP9J96 -1GFBGPR9 -3NB1PBGQ -32N817N9 -3P98Q5W7 -INJXROZ -35CQHHW1 5WLTXIDU
-1EBX9EPR LK3D5W5 -2O185RWB -2JB3L7KP -13KZC92W -15HVUCRE -2IEDBR7J 9IUBQGU 1VFFN1WZ -243R2GB2
-RZYKSCN -6HIE1L6X -1I5R36AF -5L7JTGA4 X6Z9WRG -3UPZTR7D 5T46VCMN AQ03FJI6 -IST4ZZL -J8I56XF
11OWH2IC -MKC1B0E 17C6YH86 2MGROD -YSNMVBS -3D791BMJ -132OTPL4 -3BD132YI -1A58SUWX C1NP0JQ -C45NW5G
-2CDGLONU -17I81NKT -Z9AGEKN 1FAO6OW9 10693FXC 37ME5SLC -FIEJJEN -6DAIA9Z 99BFOZP 9G8P7VV CW70ZV9
-7H48HZY -SVTCX21 -1ITCU7A6 3K10STP -YY674X8 -3M5YWFJ -WRPLHRO -TITH29R -W7KW2KM -R89TBD9 -1Z2RJC83
ZSPK3T2 34IN7X9 OPF8RLG 13FXFHGY -U8PFS88 -E902GX5 OQPUGPW ATRC4Z9 1EMU6HGF -Y8PBG72 -1O8SFS2K
-3VVXCF1R -N0WYPCH -32FYRESR -KC2RYRY -1JI0GVER -1RN0I07C -287PCSL0 -2982N8JC -3O28YM27 24AM51YF
G0H5575 2IUKCTSE 2BS9XMEF 5M6939W0 3HOFY09 -BSTS3EY 2UJK58E 7U1B38S SSR5M7Z -CVDGDCQ -FZWMED0
-165J0X13 -TDQ86PF -17RSQU1A -CFM0BF8 -FGGCU6J -BYYG1NL -ZT0ROJI -9ZS4HJY 14NTLLS 1H4YXQ6 AEU2RW2
1A0H4RDE C3M7QUZ 1AX3UQWC WX2COQN -MBJT0HA 135YMG9 W1PR6LP -DHZQUSX -EO2MQOM R5MUJPR -POICUM0
-1N24YW8L IFIQ6M3 -1HNWH3YX 8ABC8L9 -3OXE6AH 8VUWLHM 1V9QEV1 -RAZPSYD -16L2XO93 WA3NCOK 5H6FOR4
O246IPT GE8SLM5 RN0HBMT -A8A27CV 1PBUXWVY -23LDE6A -8HT0QO6 -17E0DPRF -CG8NMM9 -DE4UUN7 1GA2D1Y
-22OTEAP LJEX2B2 EIZHEP7 3SXT9WP -LMRFN09 -WGIH342 -549C1J6 -27C8172U KI176IF -1O8058P9 19FTS7XN
2UCO5ZM4 SM8NGN -9SN10AF -K1C3LQM 2E269HO -OFIDBDL 1GHC7BEE -1RBJ7PQ7 UPPBW2P -1SLPTKVA -1GPTE0PZ
-MYCS8YZ -16DA3BN4 -265TWQTE 6RMBEU4 30U961NZ -TUPTSS7 -8OF641T -4T272NH7 -2L8TAC1C -312N1AEO
-CU7JO3 -4A43CPAC 4SPMD0SJ 5SW7PX71 JQHTD1C QS64ZUM 1EICIP0V -6GGSAW4 TF8QOBW 14KELO8W 5PCMCQKX
-CI8SGC2 HQYZ8Y3 -7BYN93 -1323P3XI -1AZNWGUD L9481G7 -13J7D34U 1AKWLLMC 101NEI4C QZGCSBA 91YZYF4
-1VT0AWZ2 MWIGGZS -IXL7JNO 1V69B5HQ 5YUXMBZ S35NSZC 29M2KGH6 -VC8EO4R -H3OHIW9 -1PM7U6ZM -Q3M0D5N
KRESAZL DMNC001 16AWGJAK 2C2RN19A FN06G6O -MSNKIWO -IBH9KTH 1C82U8R 5CBLWBA Y9BCW -KW1MWFC -10Q98FK1
-1EQD3NL0 -1JE8GEO3 -BUA4F93 -1GZ2NZ4J KBUWHWX -2DR1C153 9IIFGM9 -OYPIQ48 DUNUROH 2SW76EYM VDPSPH8
7ZPGR48 XFVUO9S WXUUCLN -LCCKXS0 116216XB -EA6GERV T7KK7G 2XL5EOYZ -62RYPOF -21TXJ9H 149L67L9
150AQAE3 15OP3JTB -923HFHC VBLB6FY -1LMXZXA1 2PY9GY9 -BMGHI9M BJM1N34 27L96ZEV -122653JX 2NA3SFSY
-1XOYYL5B T185Y8C -106AZLMG -4OQCB8PQ DI3I9MD PLJHI9T 1NBWKW8T 295NMJQ NLI4GL7 -1SNM04M6 -11WPDOSZ
-1VRU49IQ -23CE0FAZ 3QT3YHF8 511VD4O -10HRHPXR -1BD8HQLX KGY7THA FLM1HYO 2BWTJMX -2BGHVVP -1GAK1MJV
-IGQ2RCV -1P8VFI1Q -SXTEDL6 -N13TI82 -DI811ZH -3CIUOCYB -QDCW1C7 -38KGDDTP 196RGY76 2NRYFMN0
1FEAJP9K F03EFQ5 1HT2ZG21 10NU2640 -Q0ACSS9 1IHQ6GIC POJUF0E -11S4Z0H8 24B80V6R -16BP9HAJ 37XGJFN9
7HA6Q02 2Z29M4O 1SCOCVUL XSTP5A9 99BGZUM PE2LJMU 1AKX3MDW -A1U7KNT -139NBRE 15XJAX6A NDGCFS1
3CMSQH5H F2S7LEH 3XPB89YX -RO5U7SV 28GFH557 -2CTBH63E -5WCNOXTC -YFS5L4A 13WMC2O -FW6FC96 -S1X0HWG
SSHQVYO -218X0U7C -2D07MVIA -OSFA0E4 -2KRQDDZ6 35IH0YSP -2L4PHZ5E 45CBFO1N -APZTUSI 8P1S1PE
-1NXN6Y7I -KLND77X -2OWMZJ0 -15P8HR4U -JAIUK8I 14ZH8M85 IO02E2F DHBVWS6 -JJJVK3X -1XU9SW03 -10N3T6J9
-2G1PP3F9 31UCIRC -2NHPTZ61 1W2YSNKD 3ELS20CZ 3091HZT 8MCFIWE R5DD0DI 9CBRIQJ -11B0OZM2 1GP9B63X
288DZ7ID -4YQVTVG VTRII70 -1GGJQ9TR 1O513DM7 -2F4KA8WA 2IPD0OQX -E0CJ4FD -5U0GML2 -C4N05UV -B33SI2E
-JSXT1FD DU8G628 -13IE1ZEC -P3O5BSN ETLEVFL -10IFL3AP -1WZVEHB -1IK85SHV 3F5GPGJ -1Y2KGBQ7 -PL4ZG
-2PWT7HZD 1DFLMUWB 2BXOY4AL KY6P38E GBCRQA0 UYO56IP 3JFXAWW M9KYD9G JFZQUCT 1ICZSMZU N3R867Y Q4SN0EJ
-YMOUT14 T1OFEU6 -189K7H4L KDN0DHK 117CJMTF
"""),
    (0, 60, """
6LZ0EMQ -4CI66UC ST71GHM -422CZL2 -E98DOD8 OWZNA6P 52588MJ -7VXOX4Q -17BOEJF KB0DOER -DZHC5KT
LS2M02T A9FMQG 1SFOXDZ 1D8IK4H -3CPFSDE 1RV6CC2 -6QPPKUI 6G1S36W ZNPS12 63CTWG7 -6AQZ41L -HMGO6W
-1O1Q9CA 8T924HZ B872V3X CA4LR3H -H735MQJ 7TCJNRE -BOT3S92 -4HR7EVU 89WBSVE 1O6KMQWR QYTM5CP -RP28ZI
1M2481V C96Y5AC 4YUNQJV -7GDPTXS 5VL3D6H 1PVET1I -5W4OC9J DISEEU PDKHVED OEBFB6A 3KL73Z4 2S6BCY1
1GWP9FL -T0LFKB -ULJEKEK UNPTF2U -CP5KQHH K4YAG40 -R6XUNR -2MWH0DI -11GFXI26 -ZBMNMUN 4YOEQU9
-C9R2MGV 27GEMQS8 -98VZ02L 3ET7ZGM EPWGHBK -HL8Z11V QQALV25 1EEEISGG A6W40KZ 1ZJZ6XG -26CINAC
7L8AJ6E -2Q1121R 9OJNVZ3 M7S7DD6 6JGAECE -WC0TCX 1LVSD6TL -97URR2A -7V2SAQZ -2210HK2 -BABLEPQ
-34MZFTX O8Q819 -R7FEWSJ -740U7M5 HHXSLPO -15699MF8 2SN6BLA STUEJVA -X2LZHX2 -IO7UYQF -POEFJJX
-3CDO6SQ B44DX02 TBKGPQP K6B8EUW -34RR1HU 4FPOR58 -1018DV1E 9Q3B0PL IBE3J2D -8VQK3ZL -EIC3KCC
FEPCDHO -BW85NIO FZYBKSO 30TDL21 -FBOP45Z -1F09W46W -IR7XTYJ -K7FTFSE 3JTPULF 4IZP5RW 35KZ2P2
-4UFPN9U -ZOMYFQ 91QFQUE -11XMNFN 2VHMU8L -V5LB0V -29AOEFP 10HOV7S -1775EPL MGRQX8 -13X9D9I -177LLBX
OOHKKO -APN8SNR -1VAIPWN UGWVBT -53TFC77 -3109YSH -1WSQFGC 23X5AJ7 3G22F55 -8VNCH6I -3HURJP3 MG59ROB
-BSFDIOH K24IQ5A 1DPQ69X -58OEF0K J4GT67 -ALG2PJW -5P2UTLM -9E01QR7 10SG0QI
"""),
    (0, 102, """
419OVS7 -PGOV70 5KFB570 -JWX19B 30BKBOJ -4AOJ8HT APWG87G -2UWW219 3XI8A3U 2O7MAHG 22HEN7L O394QA
-J21Z4H 22XJ5NA 43V72CE 5XHTZJ5 47STIWV -1BVOWSL -11PP514 NGIFYJ I2LAVSP -6GH3FTY -MS0JXW 4UK3GFE
-5DH7N7J 9FG8SJ0 6H8MOW8 4BXYL9Y 59UWL1X 12PTEOS 6F8474M 5TXYTZY 6EOKKTS LCPHQ7V -6UX3TN3 ZBLPRZ
-5E11SVR -3V1SZAU -9XJI9HW -AK9BLPV BU26R2V -8BZTH8G 212PUMN -9UAM -9N76VIC -741FI63 -836417F
-1JDCIOR -5M8JMAR -6450KB4 -C99JJXT -CSHUIMC -KKBE83G F8ESC3G OVAYSOA NBMIZPU -30XMXE3 -9QVUQS
-1891CRO Z0RDG3 -2H9OWND -1TYAQ8Y -56QQUTW -3QACGJ2 -3GRYD0C -5928DAS 5ABKRFD 6SI2WRU 2O034GY
N7CH4AE 7FVWHSQ 2DVIJ2P -1EWD3GE -1BZ53Z2 2PUJER6 -I0EFT9 -15ACD3G -2RME3B1 136L33E -1ZHPH7T 1D9OT8Q
21PPQDW FXRK6E 13D7753 RS69EU 5IUSLUK 29LTG1H -221FUKM SAUSAV 2WXL5HN 1JLDZKC 18BY1J2 -59QOCA
1J2P1Q5 12968TN 3XC0GZ0 3LK45WI 4P1AGVZ -41LSB0B -6LC8CJL -5GXKQD6 -1QCK1JA 1N47GTO 2TH1QVH -5TTAUWW
-33OD91V -2GJUYAB 23QXXPH -1Z8B1ST D6P5AE 2DFD09J -57XJ2LV 6LR51T -4SXHELQ -3TJPN5F -76IBWAF
-C41RPR8 9GHIJ9M EBHKFL2 4E07Y2W NHLDEK -3KE3WSR 8OSAJBK
"""),
    (1, 0, """
CMY46WD -925F4NO JZW4WDV ZHDZEX 1GJ3ZUT 58AGA2P -6AP0CKJ 5OV8VPK -16YH34W 9SSCL7T -RC6GX9 -6DCD52
49IF32M -6WG3W22 75WY47I -1994HSQ 6NKHHP7 NBZOTWD -800QYI3 3E2K2GN -DINLG5 3DAHMBA 3UQONQ0 74WDF3G
-RTUPQW6 7S692TI -4FDS1PU ATEZ9KC MRAQDLT L6OLA07 2FNY0TZX FV00VB8 -OJ37V9M TQ7PV9 -793QJCZ -9SWBZZD
-6YD5E8W -QTL6KIC 1FNYKX0B -HJEL7I WNWH61 -7MN197U -253LZJF 1MCTX35 2BKF7CX -5ED327C -1W5ITA0
-81ZEEZM -53LY5RF QSDI292 AKHM3S3 -CJBITM4 LBG6Q -6YY8PUO -2QMT99T -BHYFRX6 -9YAI6LW -6L8ZCXW
-DCC0D37 DUKKLKQ -45D4PPS SPTEAIK -1057CXO 2VZB5U6 JGWC9GO C2C67WO -92UF0HM 1CIDR5M -8X9PW9B
-IATXTJY -948NUQ1 -11IW7CMA E23SCNY 7FJ1FRQ 95H2YCS TLHKKOZ EQJT8PN -EFX09R3 M3TY26 -9VOBSQJ
-CQDPYVM -97KF8KZ -TXS6U88 JHD87NW 1KZQXGT EWY3GNP IJSXHWU L2T03II -13WAVCL -1Q37WBE SZ3XKJ 1BYOF1U
-43IEX4K -3GSYITR -1J9KQON 1SCWWAX 2A3OQIA 43AU8SB 39X4NOV 2DR18M3 4JMXH1I 2H1HTJI -7HWH1OS 4XW5O25
-34CDN5B 1JXE5Q0 -2PAJUOU 5RR4QU6 73TG1B9 4QCVEA6 LN1CQ1Y -BDNKFSD 3P9II9B -25R3M6F -1JEUG9O RRNPFU
-B7J9425 -94PIP19 -2KYTLY0 G84AXDO -64D7TLH 4YGD6F7 -16JG41E 3WGWP95 -W9FYFB 3TGB189 3U6SQBD 48A8IU3
CSO96WR -7UNIRUW 1G0M0YS -5KHLAHX 7ACMHJ -5TUV86G -6SXQ9RZ -83XMR4G 3IC1SKL 4E1KFOG 2MJ0KF8 -66HQ5SL
-1H4DN1R -1A6GCNV 1GM5X12 -8HPGS4Y -6961ZZI CYEV1G 2HITIMI CDDZMI -3LIBVWW 8VA699E -9DVSDS 4VQYZXS
3XY54W7 6LTVIJT 3CQB0YT -4JF6ARI -21T1B9O G77NQQB 29OWXGI -54QAKTY -1FE81W6 -14BQIJF -10Z3TOZ
-1DR7F0K 1H4ZD23 2HPTAG 3NNEY8K 62ALA28 IJMZES 70JNUCI -6JYCB9W 3YOSRUP -34A8WF8 2C25CO2 1H9QPMV
-EH39EO 3JRA0WV 8Z36G8O -1QK9S0Z 281N807 1VB99Z8 12O0I9Q 76WZNI -745FCN2 5DD7439 2JA6P1Q BVA3723
-45FBDUY -BV6KCKB 2HYZJNX 1BDS52A -44AJ8JB -3CB7QJH -ZEPO1G 1IJZYN2 -41BXKKR Q896T0 99MNJHN -JT1KER
MP43DLS -99G6XVZ 7AP3YP0 24M0Y88 307EZWV -2LC673D 6CGH1VQ TE1DMU 58IVMBB GTE99T6 -JG92NL1 NK9DZV
-6R2GP9K 4QP63VL -7N5TC7T -6J58AEQ -9PZC9BS -38MBMTB 7E3Q7J4 3SJXBO2 -3MFGW42 -518KNOJ -3JRACBU
JJ4MYXK -8ZA7I3E -56K2IT -4IV0O8Q 3XVTUXS V3KCMH -DX8GTE -A5Q0477 7BOU5HT M22IPB8 -5HQXD75 5LS7FCL
-3QZ36IJ 1X6L966 -4H5V6LI -2NX51MU -4YTB3S9 30UTTX2 2IU5IPW 4GTJL3M 8IVL4WT HFR8L5 -5R2HUW 2MV03WL
WG4Q7D5 7NUHO82 -29NRAT 9HEVAQ3 4X4WQ6X -D6I02M -656XEC1 1F9NPFL -G9IXT4P -7H3LTVA -7CC4H5K -25PV94D
-4LEHAPE LTZYLK -B221Z7P -6WSMRNS 5UALEN8 -9IKUERE 44RRBA5 -1RZEFFC 2VAHZP3 -1MQL17O 2TOYN46 4G3WK5T
-1WP2LCJ -2BW12D6 -HMJWWEF 83GBJXU 5YX325V -5U5AYG2 -9WKFHG7 -34QB1K0 6ATGK3C 1OZG2FT -2KQO7Q1
-83DZNUC -1CLAUSR -6B9BPN2 3BV60ZW -CPSIB7Q -1XHFLVN -83QF0G4 84OIOZZ SD80Q12 5TZ2IOK -3ID6HQB
EHQ5HE -4TL6EDP 15QQ6FF -1JH3TJ4 -2SKNM7M -4FY3776 -EAPVW0V 5W2CBMB 1E9QGG9 VXE0G7 -RUPQ9C 6CXFKCB
7QYV3V5 7D0SQBO -2TYYQX3 -46U1CRX -QA1YNZ YB6E3 -4U1ESZD -5PWSU65 -4IIKIF6 4AZJQBP 9X6CRFC 1RPIDH0
-1VMTCYH 3M8F085 -5JAIWH0 -5O6J441 1NYB2UZ -VJB743 -10ICCT1 1A0B7B -22E2HMC -3I96I2V 63E5IPS 6WGG6SY
92KF0GK -5ZRJC2V 2FQUWMG -41SZJIU 3TQMXGB -YA1KNM -52BBQVB -18TOVWG -4IVZNKF AK5ZYQJ -A15ZB1U
1HWXN2W -497B0HI 1YKCZF V2BKWD8 AS0R805 -4ETH3HP 47UOM8P -6SP4CC1 LN0UOE -4C9OX0M -97DP62Z -82J54KL
-VHWK77J BT1A4HY JWBC5O 7B9JJY3 1X1JAPW 63PFCIS FIBCAQE CTV320I -8604F98 -5W1JSZG -20TN1N8 -ERI53T
-4MQTFF2 -4RI89LW -AHK5L0B 8L0XIS4 6D4YJ4J 3T1AUQB F1TTQD2 2RSS2N0 -2X428CW 7RZE3Z -J5ZH5X -829F3G
-3MKLSA2 -5P68I6I -13IW7D7 -7XDFY68 84DMO5I -1VSQ1VL 1B05O9H 5J02JQV -2EL6WEL 86VMYRT 4SZRSVQ
1J246C8 -2L0L7KG -1BZIH86 2LVC4NZ -12EMKII 4QQ3DSM -722EVZ0 5OGD6AX -21FEX1R -6DI2M72 WUN00E
-AD4VD21 1XM7I1Z E1C1BM2 7XC0Y87 1ADVYVE 48JSZIP HEY7Q0 2R9QPN7 10HSZS6 14C55IC -6XHL97G -RRJE2A1
DUB44IU -55LQMO9 -4TZS5FX -BNEEJS -2VPXIH7 2XBGLFK 420SI6O -RCDCGP -CDPCMBO -38EIWEC -8H943FD
-4A2ZYT4 -2PF16MW -8C1JHTJ -C8I35I4 B863IRG AQJZQLX 2DETVER -B9VQIL 8OKQVYJ 13MOTOQ TBV9XI5 48DJYIZ
-41OY3X2 -30F9FC7 -TPG8YP 174I3YS -41JUZDX 1IOSS8T -3P0W3ZA -8PCWR1U 71BARGU 3FUZGRB 6SZGCLM -ZTMJJH
6TG5ZA6 6UED6ZB 4L780OY 4CHIBAU -1PUFBCF -20WBDY5 1RRD7ZV 1DF1PGJ 1MR35D5 -7SWLI4H -78CYK7A -5FPTUQL
VP4WTH 20YU5EC -6WSB9CE 256OH2G LLYD29 -CD9E60 B7YHBHO 1MZXP1T -4V4Q79V -4CLE73C 2RTR7KS -38ALJ3C
1FQMEGS 60OVGJI -FTU1N1 -49ZXLZ -C3MAYA 5MEU7ZF 4XLVFGR 2U5REQ3 1D2O4Q9 7GHBWES 1ZX7Q0U 4767HZC
-7TNXG8F -9HFMOI4 -6OXTJO3 B70219 -9LCM0PC -2ASNPFM -8L89BZG 26AZ2Z9 22MKO32 7UXSTC 2V9AUO1 -2S2EA0T
-P5ZJXG -7VW4SZ5 48JQG55 -2OHUUDP 1KCGJDT R0TOPJ L31IW -P3T7FT -X894PJ 16NJK1O -16U1FIU -8QRZCV
5FDYN3T 151PKPK 2WN0DQD -3KNJMNL -1YX6Y5X NIZ35L -53U933Q -26S2450 3GOXG75 -1RUWPBE 3ZHLXGN 4U7XPXI
-1SPDV80 -2CW1MHM -15E9Z2Z -TQVHFW -4CYRWPJ -2HW1MP8 38WM83K 3RR16XU 1BETPHL 3RRS32Q -RWZO39 2H6LGGX
6JVBV01 1TVLD2J 7Y0EB8 -7141U8E -497ZN9T 8JQ2466 AESJN2D -23I9KN0 2G2GOH -2653IG0 -2N9P0CF -8GC49O3
-69CNL7C -8ZTYLRZ -1JMQJEK M6EKBW2 -2GYX8U2 -776SSE4 -4R6REF9 5KYAHC2 -5SM7E2M 3SNSXZG -C9DHYY7
-CIRHJ8K 7C0KUBY -BDOONS1 D3NVNE 7AGRI6P -7GVLN 82MOGP 187XDGH -1IUDKZY 3V2J8ZE 3LL0WZD BCHOPKB
14I7ZI8 -333X2G2 B9I71OQ 3CBI7ZN 9L1T8TV 5FHURXS H52XEH -84P7AXL 7WESP8D 2I6F3D1 IOQPL5 -1NSNBG0
EQ6FZR 5FM2R3Y 2H47PVW 3AR32AU -3GSE833 2XM6HI6 JTALNP3 DN49RJ 64YD0YB -3SQIJ9Z JEAKPY -3TDZ4BR
5XLEH0A -A7E30VF -1VUVOU9 -1GID5U0 -2QD4P9W 32AV904 7ZWNN33 11L5ZST 7Y6UTOJ I8GV4X4 -5BC8GH8 -5MZ2TC
-63JHT6 -FKA2KW8 -5LUN2RY 1Y8T2BT -AK064LC -3V7ESCZ -69CEYBY -K90N8S9 -LWLWOL -1KTU3A7 3JNJYXM
AZ9UR4D GEXGPQW 9LQ0FB0 9QFCVOH 3WOWUM3 2GPBVZP -19OEEHP 9QF40XB 1YB5T5U -6UP7OSD 4WGWJBX FQ2BRED
-EIK4JWQ -83SF6TB -8ZUIFG BBBHA3I EKU5DC -19IWY14 -EYBF4GU -Y01FU4 F34W91U 134Y5M92 7WEI9AV 7EBTD8M
3MYGJOS 4ZQMV6Q -9MVGVMQ -CJLX9GS -E7PK7MS -6IBB4FB -BBJTIPU 49AI72V -1YPX0TN 3V7ABIU 2MTIGBE
6UC56QV -33I0RUD -DBY8N4X 3GZ5E70 -2KKBMV3 L0VK7B 3DG37J1 2UAKYXB -8LI3C1X 5EX7Z0Z E8KWBE -7UUF8G
2LWDQN7 -1I0OWZB 1YGGG3V -3ZKOZOQ -AJZHRGV -3SKH179 -1H2DTSI -3EURXXW 6RRTR9G 31NLSK9 35EYNHG
70D27EP 3V30HY2 EB84V0M 6LKCRU6 -5A8TZO3 -8XTREWW -5TIE848 -5AZM4LN -AAZZT0G -55FGV08 SKLVKB 1JT4H5H
2C3NEZO -2ZKI417 -1KP6MSL W7HRJ4 -4TTJ66Q 9JFXVRQ 254YOOE -73AL08R 1LVIA05 -6M61NTC -81XYNGK 3EOF5OB
1EBK7AZ -1PV58TW -4NFQMIS 17J1Q74 5WMMCBX -3KE90RB 2Y1708C -5L0ZE6Q 1CK4B10 2MP3TVH 49D1EO 71QZ1JJ
-7L7525 -2Q6TGBG -4FNYSBC 4SO73QS 1A5W2V7 -6V0WR9Z -2R6W3H -9NFZSB0 4PJDE67 VHY8P0X MLAWYZ 58UQSQI
-BUF3DNL I3SLMOP -10397T7 9N833JQ 6AACRK 65ELQ1A 9I04ML5 -F68P5UJ 55Z7FDC -CJXUNEH -A1PEL98 -INVSWYK
7SRB95K 8K0P5NX -8LJFAUD -3DHA2XW -680HABY 6UJ8W42 AHTBTGC -153TICX -6ZB47VO -41UPZDD -7Z8CSQA
-2WZHRX F7UPM8 -57SCS5N 1K5UYJ3 18AMUQH 11H13F4L -3N3SJD9 -RX6EV6 2PIF2U6 5XQ5X81 46ZP17K A46ILV4
HW4KQYW 6JSNJBZ -EB6IWD2 -82LOBYL -MHBLZQN -AYG6WJ9 -76A8V1J -4VHR7D 4JE0RZ7 16XZGHI 5WCWMFQ IV96XA
GROGDI 6ASNS5C 67P0DYH 75UG38H -68D8M17 36MU99Y -8LLSOJ5 -2DVCM7Z 4XEH0F2 -BVOPBTB HSR0OD -8XE6CD3
-SMPEF4 C96KJKW 6X1H92T 1L53MVA1 1AZZAU2 -3SGRIDX -ABQRMX6 83H66OK 2Q5A0Z9 8USPRCC AGREK7P -BDIJD0T
-5A53ORZ -3O3S17L -I9GZRNH ACU7LYN 5S6DEPZ -3B1SMVI JPV8G7E 28G6RER -BH4QUEQ -2A7X66W -3X93VN4
CGS4MGN -7WIPMKK 502V10H -641AQLK 4TWJBU1 -5VFLNPL -K5N5BPR TW8MOCC -CTY4UFE 49U4EOP TRJD3Q BAD05CY
-K89EQS -948MYUB -81CQHAE -28IV8BG 390ZL30 7PA3CJX -I33FMRR -HVKAYHA 2E02BLX 4D4QU13 4S082V8
-1PV3NA1 A7P7Q1W 6JXAACD LN1HV00 3ME95PP -NAXAKR7 -K9OUEI5 -MK1ES0 4GNULTN -HR2IA2P B7U3AHF JHDPUWN
1D9PV9AY -252LX4E -6GAEXT0 -751ZZ4U -6REIEN6 -1HJYHKE C9WN3Z1 AGUZ895 BW77L81 -69JQGNW 76XXKLQ
-44S3M91 -1MZP9F6 5R12T5E -1FWBTVX R79FGO -1TOF6LM 6I42JEL -12VB7VL -443T37I 3AB3XWN -4BHDL71
-40EEXRX 3V68C4W 3JA4MN4 -3AA8ISJ 46LGA8G H95PGGG -KZ90BK6 -BP1KE57 -JR51DQ6 -A73USEZ 3H21R8C
-340JUU1 1BXP5LU B912T4 2PTT4C1 -2H08IUQ 3E98YPJ -1SU95IH -1Y3I4W1 53JLJ2W -8J0JNZ9 1WT7VAB -8WKZHRH
-YAXBZK 298BW7J 2STRCF3 -1AG85MT -6QWR8UU -1EGY79A 4DSBQO6 2ZW1N86 6FIK5TK -7OQ4GOQ -16R3NQD 2ME3FM3
5GKTQF9 1SMCEN0 -DNFMXWH K7XT70 34KKUUS 52EY1IZ 2FO2EF4 -3ZXJOS9 -414YJQM 14K0TGO 4Y6JHRB -20VI326
1LMX925 -30K9IFK -655F3AO 7GQZXPG 45FYUNN 20XUY95 1FI8OKJ 2GWFTNC -55ZKACR 40P96CH -56HC0A 9WR3P2
-CLFF4DM -VXQPVE 2N7SHYX -1VYYKL4 -1WTZLH -8X3CNDG 3RCZX64 2B3WEDN 69A4L3G -2LLNREI JP6RSOB -5B9YEK4
EQP48SJ 56ZZXDE NGVRII 1FKKIQF -12N0EZ5 -6R229QE -5P583DB -M04WH3I 37SVRTH 3Y73B40 -1L5CSW 9Y5ZS8U
603OICM -47X70JO -3MFCPGG -1B6H6YN -3R832EG -3LWCOY6 -B7RBE4 -4CEBJHG 36HL026 2YSSGZA -MBUO0V
80MCZD1 29HSCLS 6WXZZR6 13Z755U 18JZ9CJ -6MM26V0 -Q6SEYA -8VHBOEI 4FZ0YDA -1UPM3QL DI8YY1O 9999MHO
-1CMLUKV RBXYXT -6QVEYOO 39WIE13 -9O0W2F9 -NB7008Z -26R3HX 3HVMOYU 86P6AZ8 AN1PDEV BMBL6MY 3BGUJXV
-4VDD87Q -6LF4D0F -18UIM6R -27YZR70 PO6U63 -3GKWCJM -K7HE729 -KZMFGL 1GM5083 7A9DWMJ 7S3AVEV AKWVLIA
-5EBDRQL 6KVIQLO 8IDVA61 -A3NI21O -2HDB8MZ -5EENX7P -9CS7E7M -H11D0W9 -QE7JQJ5 IUAQC97 9N2M5US
A55OHVL -1KTM63Q 5GU742C UACEUWP 5K4P0JY 5V0TRN7 4EYVNR8 -53U9IYF -A3J3JPN -A3AETLB 1A5J26K -5ID2XLE
-6WMV69Y ATIIDV2 3L4N731 -4N9MVW2 -4QDF5T -21SH3B7 5W0WE28 19KAZA -3HOJK3S -I23SSS3 -5GGC8RW
-9OTJIEY -4AET41C 3O3B6P5 -1TDETD2 8DN6IV8 AW1KL1E 457E4L -23B1POG -S2V72LF DQISRIJ -OYS75AY 3HFVWAO
-3H275EE -3LP05T1 1N1PPW9 -2X3MQIY -83NI3CU -5FMFRG8 DI5JB66 -5VD8WRI 93X4SO0 25PRX2I -3IOAP93
-1I5FMKC -SMD7MG 3YRLPS -2XLPO9E -DVUPOUU -KPSIMU -CY787JC -BTLLIYA -G142TZF -379I4N8 4UDWFX3
C47V3CG 2P94YGO1 3WQG6BQ 6085L0X 6ZBQP4I -1NPO7OL -9ZIUO27 -5F6WKGR -93A161V 7TU6VA1 -AVFPSA
-366ES63 C2ZDAEE -2J04ENE -3CTYOGQ 7FIWI5 -6G4LQ8T -H1ZYJM 5GZ0SLI 1F6OPF6 A2QCFN8 -11Z61WG FJZKMM
-19GE0I8 -6AJCNYH -P8ZBTN 8WI0XVE 5DDKJFP G9MQD56 -3R2EOX9 -N6ZZAG 20O8GHC -FMCGDZF -A9HUF0M 9KO3R5E
23549UI 3T52CPY -XP5U0D 5ENOXX4 AI4LDP9 6BUWARK ISVAM1Z -BBQKJ1Z -1SJZYDL -FDDH7N5 1UWTLKL -CFQW3OA
-70TF7GS -CL01ZK9 -15WDM5G SWOVEV 4XDJCDD -5UX8B0W -4P4UZ9J 51L3GXE 62NYOF4 -2BYVFN7 31HKZYI 2S12IBG
-1MICWGQ WY9SWN -5NCSYUR -5SYBIQF -1D15BPQ -PV9PB0 -EMM0L 6I1QLDW -3SLTMMP VPSWD7 41WY25Q -4J3SFRL
7T84M1A 1WPXSYM 40SC7R7 -1A9IGAU -75ESOBS -2R1KK0M -3YJC3IB -5PTXGCO -5R8K3CG -JQ2OTF 1BYZB1O
-8W0H72D 59H2EWN 23EYTAR D69NQ6B 43F2PKD 7NY615L -3B586PP -4AAI8VU -5I34BMJ -65SA2UY -3FILUZK
-7WIA38R -2W14DKR -3VJAXD8 1274Z2H 8Q9FQHR 90SVKUK -7GTS5D MV8LCGP 6BAEYPU CB7GWQX 3T16FVZ -1DEB4V1
9LIXRL2 -6VKADEH -4LAZF4B -6FCN1W3 77HHEE6 -E5ME84H 213HTZN -92SLMWZ 3FE3XH1 17TXUAZ -TAAKBHJ
8LINT28 BBW6Z9Z UPYENF8 AIW66DW -RDR2IO ZXVHOA -9J5IPUM H58WKXL 1YN84BB 8JZPJ5I 7ZM2MU6 7BL4CVL
FLUG0YD -L5JVIQK -5F3LRNT -FPQLYVI -JQQBEP3 -IAW21FE -5J2Y3OV 273ZDG3 77H42OY -4706IDQ -T9IHAT
1EKF478 6FU66O2 6TKW78P ACAB9G8 37DWHMU -5KCQLON -LEK8DQ -8QY4L2C -3KLQRW3 5CI81CM -C9L1J08 297L5AR
-E1OCNZM 681EBSP 5KNIXK3 IWIPG9S V8RG6Q5 -CRMBNY -5YUVMSW -D8XOPUL 39HS4QR -4V1C3L7 -H4C5ZG7 3S40RWQ
1Y87XL6 AKWW3IE 3GMETME 754VHAX 12LRNGE7 -C7PYF4G -9JU2AIP 414XKEI PE5YGMV J6BGQNK APUZ8U5 54X1Y5H
-9Q0MU0P -7FQY5IR A4BRWI6 -CA6RGL 3E6PNQS -8M0T48O -34AISI4 BZIDB7T 3IACTCJ CN0UV2Z -JA0M5SX
-7DX0VJF 77QF5L6 -8UQ35W6 2BLRLLB -91S7RKW -6BRRV6B -3OGA7GU -5L1MY2F I3FNXZ8 -809OZIY GRN9FUV
574SJKI ANTHQGE -3N6SMRH -5OY2GCC 52K07LU 33I88BE 5XRBYAR -7R6F4LO -3PY3UOG -2OC0I2V 2EKMUTB 3A5YCL5
5GT9YBW 10MLQU 1ZCF628 4256HXH 5KA6Q93 -3WX552G -CN5W0DG -2HUMKBL H44C9QT 5DE8R2O 2UB8CI 64Q556G
-ZXEJVMG -6G78MNK -BS1HQ7U OCMR0XP -5LR5WI1 -2588RV9 -4RUSZ5J -13MHR98 8R217VU 5GPYU0O -1M9LJ0O
-2CQ6F6W -1RHFCUI -45UJ9RK 1IF8I6E 39XNBHR 2XPBBL5 15DCTTI 8SD1AZ -4JXR1H6 1Q7X5CS 35N0TZ9 IB7I31
22WSJ98 -22ZJ9TX -BS7I5P6 -E5QLOZU -36MUWG9 -43TPC4V -2Y9JG9R 9IXBK56 -2GX6QTZ -4F49652 -25GKDH7
18JPA5A -2JNIZPP 723GX 10590TU 67XS44 -16T13QM NIP9 15FOT1J 2HO3CQP 42XV3RX -6ENR2MJ QDSOMM -22B1O4K
CPWLSA -2D03M15 WZRYYE -1CZI5CI -5Q23NE -5V36OD 4OVX1OT 2EK03LP 3E8EYHM -3DSI6FO 3PH0A2U -SRXBGC
-33UO2JF O8WAAO -3CG5NDW -2DNES8A 2U5L0Z8 -18TFB4O -1FVT5SV -3PFHKVL 4MT1JC 41JGP85 QB65E6 O5EOQO
2DARO5J -1PM5QPS 1JFJRR3 3HYL4DH 21KQA1M -O4TSNN DC9YAO -1AI4E15 -QGYTY8 -10JPGSO -2C0XCVL 2DIO6WW
-C4PSU4 -2RYA35L 5G4DKKO -30J0PCP -CV6218 -3Z26SA 9D6W7ND -3D19CYS 1QDFO9A -3NTO911 4W722K6 -V8EXKV
3ZGSB78 -1RKXF79 -6KHOTIG -3A1TWNX -6TF05XO 3XNWXND -31N3WQC 3M9DKYR -2Y5NN6G 45PPTLO 3CIXSOL
4G3SG7S WZ9OM0 -4FGE4UA 6K6YWPZ -42M5B1O 3P12120 -BJWTSRH -7UFDGDU SDIA5WD M4OEIED DBQYSCY -56MNBAQ
2NPL1OK 97NROA7 -J4IXKZ 54VJ0JE -BP20ZLC -ELFHEJD -6KBNF5K -1BNQ2EU 7YISFA2 -IPN8SJT -P02JFQY -YI2A7
-12QCR7E -5JO8T9 -7VIG9X 17V8AEX -1MDF7XM -MM52DZ -3GS8299 331NSID 4PAN7RF -38DRS9R 1X867A8 -SWZB1U
1ODR4M8 -25JP1JV -2LOWNT -3YWREU9 -2VAWTE1 -4FBMCT0 1UEWSW5 PDJKQD -ASRX2N 2W03VU0 75WK15 1XPS4GT
13UV3SJ -120N7OL 4I71QDK -BPW05K -B3L3A5 2MIH5UD 2TUWCFR -KKOSVF 2JR5URB -3ZS3V2P 2LTPK1U -HZBGJC
3GT55B -4RCVMEU 31SP1H5 2E3IA5K 6XWGFZ4 5BY6XRD -CC1XK6 308PGNL -43L1CFD -23F9RYM -B4S6R7W -1Q7ZMMZ
6Z610K -3MHGEKK -2YLT46T 6BFOTO4 3PP92ZT 2CAKY21 48E8WF8 -4BTDV0Q -8JI28PL -6VO71W6 CCNMIC 2ZZMS2H
5DMN222 2K20YE1 1IKFW1K -4EPILLL -2VH42P7 -18SODF 9FEOUEW AHD56S -4F72TUT -1VNEVEO -3K7ALGK 1V343RL
T4WM6Y -5W7G670 -50908OL -6BPTLUZ 5089BXT 2WOVKF1 5W0DOL0 2FU19K -B8KCQO 79Q2E2 4E1LU2T -74G1H3M
-8XZD9KN -9LQ5JLK EMFSMN 2B5LXXN EATHP8P -6EF4UG5 -11ONOXI -3BLWIHD -U7H8NB -33TYEDP A8QK19Y
-3ECFCOW 1K8FGOW -6TV8Y8U 4J0D1GH 9GCCCC -6D67U5A 2PFG12H -2FY9EYS -4Z1URA9 8M0VMK6 5CP0J55 8D5IVO0
-2K2L7HG -332VG1C 1KKW9FF -21HZK7U 64RLEK0 RBJEK7 1WSKMRW -471JJ9K 30145SC -ANOLDPG 7PRG99E -U0GT6D
RRUJ9H -1VZJTFO -1FOSM0B -4TZ6YM3 -275DO2I -2M6ZIZQ 5WJ90NY 1KTRKQ5 83A4DOC BD78CS 1CPYIPQ 1ZC5CDP
5F02EBY -5MLJVW4 -2UXGD1 -QVKPFM ROWAGJ 5VEBUCV 7ORISEI DZ4PP4 -2TCB3VB 4NZ4DHX 2B1SMKN -AGY9YA4
-6T530WB -11LREPMV 7XOCH3 EU5J77J -64WZBYD ROHH8V -FLWXVH FIWUREE 3M99ZSA -2ZMXLNL -1NMAKRX -AM678FT
-6O85O15 -EK5REF5 PVH8XN -6JMA3XT C9PB0K1 3V217QD -2B6L6OF BZR236M 1CAP88V CB3XQBF SYWRUO -D2RVGKG
-1L0N612 -1VDEVW5 -35HGA27 -3ACUK2V -6JP922M 8MG4BC2 4A2TIAH 397QXBP -3FUZYXD ED8BYBY 2OEC6T9
-22S2CS3 -8IFY43C -7WZFW3U BD88UQF -8M5ZCVA -1IGVN49 -3X90UKT -1JW2QNA BX9XGZS 5L1K4H2 3RQXQ0O
-51MR1AY 1MR09SW 2ZIKFQ7 -4XIISNV -5HEK5OZ -2PU8KH4 4MPGDOX YZNUO28 12ZQ2HO -SX8NO0 AUU5H8J 5NZXJC
-9BQW5XA 3S3OQJY 5IL5SI9 -7Y4ZC2K KRQPGE 4WMYMUZ ZHO26W -4ESQPH3 6Q1KN9Q PYAULG 58D5IPV -DOSL0Q
-X502L4 -1HM5JQJ 20BL2EX ZTTFXV -664WX07 -1FFQL4C -V9IN5O 2JO4GXT 7K9TYH -1CI7KM3 -11I3BWB 5I3P47
HKIK64 -S9PJF4 1SVBVAZ -120CF50 2FM9SLH -22S2ZFO -2JXZSSP -1BESUAT 29L3971 319KYNP -IWJ744 R6JL7M
-M76GLT -1A76D44 1M0RMHU -41YRSRT 26D8R88 1EKBJ7Q -18U9Z7K -67HD0YE J0IRYN GN5HD0 -330ZBEX 3QI5PO
4Q8C8EV RPRK3H -FOQGJF 4VEO844 -QP10Z3 278BJVW N0V2A8 -3C2HTUZ 5FHQSKT 175ZI9W -20D1OMW -3H1HQ4
-27J59O4 8RZJUE KCBCSD 2GRJK0N -A6ETZHD -46NQ286 -3TGM0SF 1QZMA9F 1892TCP 150X6QB 15RBRLC 42OSUL7
72SIBSN -7KKEB5 -19FLEFQ -245KY6I L5MSHR Z28GRY -2I8RZWM 122KVYO -397XWJS E3L4XC2 4SC36G8 2QEKJGL
2324SZN -24BGJCW UFRD4J 7YIGH3D -1UZ9Y5P -208QUFK BNJM6PX IO75G3 -50HFJDS 2RA0KA5 -4SZ3KV2 7VO5R2H
1KFDRI6 -75SWG8P -2NSAT3Y -4NNUOWV -1EMQB26 LTET4U 3F7KRR8 -546FHOY -1ARQXTT 1F7U7FZ 4TLDF7K 65GJYY
-8UKJZK -2TLWQP2 -9JDQRK2 3BUK8UH 469JI5I -6CT0KCK -C8YAA9R 2NXT528 45NK5QE -50IB6MO -1G6HOYO BKXMO2
-24IWO68 -2OUZE8C BW8QC6 6WMC88P -29XIISP 58UCF7X 7LU29SY CNOITR8 19XBPA6 -6S429CV -3S94R6A 2QUYC7H
-1KF95KT 5JCTI2U -1X9HX2Z -BZ062GL -1UM52R8 -3BTOFYL 319N0N9 -GMVKGM 1KTAWNP 6PV6O7G 13T3ROI E7UYJZ0
1ZDX6V0 5RWK6WB -1VEIIQA -1T7NNF3 -2I4M67 -YTR45O -3CM8Y1U -81AECZ9 8LPPWGW 4KKBUVU -3DRE4DO 38939OJ
-2KOVM77 61NI8H 1H1KVWI F6OL62K -3JT5JBI -4UE0IJP -2N46RPT 395HQO2 2LUNEPR 3HLZDIA -26DXEOT -BJYWIYE
-15RHIN3 -496SPWS 47NCADU -7MLMSRH 7EW42K2 -2JSOK42 -4REJOUM CN7JEST 6GI1FES 19KPPBF -2SNBVG 51NGUYK
-59NJ3U 2VDB3TB 656AGTP -3CEZQ30 487EAUP 43BDU8G -2CUWJF3 -3SS3ZN2 -4ZF5ESX 6YIC0J -2UMNWYD TO6I7CY
-3TEWYHO AIY0T6G 80OVZQK AQ63DCC -8DDIPPC K2PLTS 4G6G1HV 285TBWF -77ZUI3Y 36HNLNX -2K0MVD1 1F22M4F
CQXS2CT 8MA7UL4 9YQI64X 1JSCP3Y -39SGLYK 60ND5QI 42KICLR -30W2E1V 46RUNVK -PJ4CEM 15ZCWS4 -1AGL8C7
4WTUSRE -1SKNL9 18Q9QRK 6DPLFC -1CQ1UQY 2OETM0D 2HMZ3VH -E83N55 -2XMBWEY -2FSD86I 7A68Y3 -38QI8CS
1CBV21X LBSMJK -OWX2ER -3EU8RUL 7CSSJV 2OCYO4O 818OYCU -SKQFY14 BDL9NKC 80KXSVH -6D6TU8G 8RF6JAL
-1LB0P6Z -1SG643R CPW0LA EWKHIDS 72MXW28 -76PT5T0 -4HFBFGB -3ZYJPWB -1V2VGLN -41IRBWS -66CG3I
-NLFLO5 -2TDLPI 7OM9VM 1BOFM9W 3QU1I8J 2W8HSAM EO8K8S9 -42A0N93 -1JXOGG -27NEOXT -3PFKU5E -UNJK58
-4S8LRNU -32JROY8 2DEBN68 1337S8G TG2RMX 41R85B 1Z5PBBL 39F317R 2HE5T5A -1EXBYAX -1Y3BYGI BKVS2U
-4A8IBUV -2L99S36 -3VAZN18 -XVZGMK 2CQY5AT 409Q1D1 OQFKW1 207F80S 2ONL3O3 2S3B4EJ -4K2Y7HR -PNUUH0
-Y8VYDI B8MAW2 -560DIC8 -124NJ0O -CXLX15 19W9E3Y 2GTS42T -38C479S -CTPH77 -11RKTWC -1TOBG1 HNLTNL
-3ENCOTK -EP6KZA 2ZROAFU 3JGQCMV 3MA0ZKI -VF1R6H W7E6IS -198WNK9 9J6S26 -4IGCVU -72LXU0C 1SLQG30
-BSJOZF 4J5576G -1XOCN34 11E78QD -5WBC2X0 -7AON5J9 8F59G7 -87J7UHI -86KGV4T EDAUF 56VK4GY -46E8VNX
-5ENY4OH 4Y1CF93 J50J9P IPKRFF -4KTRGL -12UBH2Z 58EQRVL AJGNKD 2093C0D 15NY25Q 1JB1MLZ -1DBXD8S
-Q83W3W -7PIJOPL -5MI2CCL 5QRUR0J -5OKJ0PA 1YWSMS1 -5SZPBLL 3UH6YBZ -207O6B5 -2489R4K T1MF4F
-2UKPTO0 -22C1P73 -37OGCBA 1M18U0S -2IXMI3 60TNNUP S5DV40 -3E1VJHE 2FVPUXD -V5A46W 23HD3QM 7FERO0
-1TNN7UO -59X1BYI -2Z6KAFA -424ESNW 30EYYFV -Z9IYBO 1EZEKTF 2C1Q9B6 169H9VL -ENFWXV 3NU8AL4 -15XUA0O
-2HP5VO0 -1MFDI3T -75YFV9 5KX9HIL -4HC9FBC -4WRV83Y -1SHNHUH -29TASH8 2NHF95E 1O2F3BR A41X1ID
3J64FUG 31AYIVW 2U294BN -6FFAR2U -2IVGD4W -2CDOQPE 2AMVCUC 8LMR0VU -2EFG6Y1 -2Q6V1WJ -1J2QBP0
5PS9ME0 -29XI0FT 5VZFM96 -5UQ9EIX 2RSIEI0 -24LY8YK 48XEN0K -8MWDTFX -6DA85HG -4PAC635 C9336FG
-8HNQL5L 2IL5N01 -6634UV9 -2YHVVBW 6T5I5Q2 -UADHQR 4WX91UJ J2C0NF 6QI37O9 B0YT0BD 6FNYGJ 2994I68
-2Y1Y4TZ 202NSCS -89YNCEU -4L9NIRB -63A0WSY -6EC5TK6 -7RT4D2B -1GP6P1U 595KIZP 1VM5TAG -87ALQFA
BJ6UJD -2QEQGG6 -1KN301G -8U20TMQ 6GL6MLG 3UK3GUT -5ZD0CD -5NW414F -1RD7U7K -1AYOMMA 3J98BQ4 3P7QQ9Z
-KFDRH3 349YGGY -2QHD4JZ 1SZJS4H 1XBDYGO -6K9DEOI -CBXD9V -8O7EUNX 5LYXT5I -1PY6DEG -2J60AIE V9SO7K
-2XPLS74 -4QMDVF8 68CS44N 3A8OCHV -9J8624G -DPRG2PM 6E5J7QI 1SUB2EW 61PFAE7 37WCW76 7UNGI0N -1U19PKP
1BH88J2 4E0M8U3 -4WDLEOK 52R9Y5 -5PLNRZ6 F39GQT 1PEMTKK HE8MAS 1AXS6OT 3VMFG4E 1ILMQCO 5B3J0Z9
-111CQQG 4XOUW3B EG0FML6 215QPDQ -6XN94BP -5PKMQC9 -3RNS0TH -17KQT7Y -16FZDIJ -EGJUFU -E2OWFCL
-2RNGCS -EKTD1P -1W04HAB 22ELO8E 3SOYN0P -1WI1VQY -1NZSGEF IIAI4O -CON7AZV -3UD9NJX 13DO13V 3T7HLYW
-GQJPLB 3RJRUJ 2ATSQ4L -68A4NLJ DPL2YEU -GW6AV0 1D7NKRY 4PTCWQL -1CAE91K 2CDJIZZ -4YJUY7F -2M48AMD
-2VHNXQY AF4NF0 19LZ110 -C4II0HI 5CZTF5Q J0VHZRZ 1OTPJ1G -8Y2B1M7 N2NMUG 268NNX6 -46S3SZ0 A9ISULX
XVWCBB -4RQHY0P 23HZXU8 PO69IZ -2D42SWA X2B2E9 -4361D9P -6QYWFQK -13DCXT9 QWNK8L 1AUYNVY 3NCKJZO
UVETAX 2E8A7TV 2Y4FO8L -KX10CQ -5W7OXZ8 AY37Q74 5772QGQ -9G8KBG6 5MOPS4Z -1WDOZ3A 3F19SDG -6QHA307
5HH79MF -QP1AS9 J4WWFO 2BT7I1V -BUC2TMJ 5G1P9L2 5TZGO2T -9J5MFST -8NOPXZT -3ARFW31 2GOBX63 -8GKORJE
54FGLH9 -FKZ7EKX -CO8VOMY -CAGPH1 -5FPL3GF 5OGT1UV 5I36LIW -V5B5XB -21WAF8L -AEODZDN DTKBZ46
-BMKMJFM E0HYMJ2 -45DDJSL ANBMKI3 7H3KKAX -3U93SQ0 4AAS1QV 1YOA6MO -GB9TU9U 94DGCOZ -E00RON3 8N1HEBO
-35LPSGO 7GB82EG -648MJ3D -9DMFXGP -69NBZP1 2Q0MORZ 1GVY7A0 -6VJAJR2 -16SADCC -2HZ0GA2 5BW9KV7
-1B5U9NA 9JCACDP 3H0X2V2 -2WT3ZQ8 3N0C2GX -1S1ASC4 4YKS6SQ CC7854 -2HYB8T3 5FHL1AI 35Z23F8 4TLXELM
-22AVDB2 -K939LK -5BN0IH9 2F4U0KK 1FMLY7N -1QJ581G -1X8CH1B -3L8060H WFY5DN 266VT5U 18DG902 -DEWJOXT
-7Z2TSO7 3SU1Y7E 4HGWFJP -1ANVDWW 6R3UVU9 29WP93E -1GH1NM -9FGCIKI 51MXR90 29MZ8I9 -185SMLM -DB9KXE0
4T86VB2 -3PFN3FJ 44MRXNW -4C778TX -1N79AGF FQNKR5E GINW5DZ 5FMIXTP EOTUFGJ -1L38A0V -OHOQ3T -66PU7Y
2KIRGDQ -1TFTOI2 1ZDQXBU -6UZH3UV -2WO6OQ1 64GDOL -7EGNCXA -6IGM5YU -7UNTB81 -6T2RSFU -6VYG1SB
86S8U6N -2UTGKP2 1X3SZ4G -169SDE 1DQHVOS CVEK7Z 2OI3AQJ 6ETZ9FE -21IZ628 -SYME8M -1CJ3QND -39XBK6F
-3W6I010 28B4OC5 1WCPQG0 -126Q5T9 -NRXSN -1PDH0 1JJN8XY 2TNS8YH -KBYPD5 -20H1IZ7 -513IV6 -2CX58AH
-2CESF5 -2JD0FNM -10OIWO1 -LCBFFW 2CQ9REO 431G4XQ 5E7H29Z -29LKXOO -1EDGAXZ -2GUBC2M -52OEBOU
-3Q2AI6F 1FH9WL8 3YNZJ4H -YG6OYM 1BDVMP -MKBW0T -QVAGY3 -21DSXN0 1QPI0JC 94R1K8 1KTCP3 AZUQL2
-3NW79CX 23ZI0OP
"""),
    (1, 1, """
15VVNDAC -17SOACM9 2KJ488OI -DQYB3KF J0KUPEX TWDXTJG -MZWI9G9 S78D87Z 1Q2OTHZ Q0DSM00 5FTWTOV
2LFHXJ4 CYL9G75 -11D3EKQB 1WV7Z2PT RDKSEGL GHLUB9H 2SELXPFE -CKXR581 -16PEO9E -2Y4QIF9 5VD66PC
-IO3VGQF TKQD2SE -1H35D0TZ R0YGC8A NRU5WWI JITYNBY TTZCR2H NQ95SFF 31PNV7WI 1EDV66OS -2TQCVMQM
-JL2TJO4 -13O6NSRT -1907QX1X -C1N1HCQ -15OE8YP4 4DB5DVXN YBC7NJS -QPUZPYR -15RQ9AED -K46F2CA 1RFDZ4P
-8GEEUME -PIEYVDN -GEOHD1X -1PMMV7PJ 16BRPIT6 2PNOEBJ2 VY1CN3W -1DG5QL7Q -KWM0R1W -H2DUNXG -F2V4HOR
-EX2EHMD -18MOGU5W -9200JNZ -XD0UID4 1IBJ2KUG 12YHLQTH 1COZTEE4 -5F63U6M IZADT3Z YHF6C20 SKD6CCL
-P83SWQ5 -7EPCTUG -AK44755 -GAUEKQQ -R4GMKF4 -13SNMS23 PZWG82F ONF5YNJ PD7581H 1EYRDKHD G8Q6EQK
-1HEIBY1M -EWVJGTK -8TZJTWT -1JJ64I1I FOE5B64 -4CNFCOF 1F9OCLFV 9FISY90 O6CDG1R NPFLG9 1AVO548U
CHXRKUP -VBHGDSA -DLX7HBD 3RS3QIW -8ELZMRJ -C8HZU73 -V08AG8O -GHJXUG -ADREYSV VJFK1AC 4SWUNY9
IS4130X HKVKLHE Q69IOM9 DQGQS4M MZ1VB8Q YXNLXXP -U0U750J 1EZJX247 V1MUXWM K7BJA0Q F3IS43J A4LMEBW
1MZDUWJG -6XV6FF2 XZ5LTRY -1GTJXD4O -1BPGPNOF -13EH3C1R -5C5BQRN -ZK5XANK -FAAV619 -YPR3MJN -K62BL5B
1RJJHFCY -SQ2EFM3 ZXU3580 6WJHL9O GVFZCB7 CCFWF8B EMMBRBZ TWSJEDO CNDR40H T4EGKLJ -12UE1AFL -KWN99AB
-S174FK4 -S48K9HU -TLRMY9H -N3SFG46 -DB7AKXK -BXRG6CO K9ZWZWU S584CQ4 -RMKBT5V LUXW5AO ACVZAXP
GBEWOT5 -31V0A8U BVGR12W 71QYF53 MWCELS7 121LNNRJ -VI0L86U -11H8X2DR -NA4C57W -A3PCLUP -D8QWE73
-WW80YM9 X7CVUN -WR84NX 8L3LBJ0 K9OF8BZ 176V3S9T MZTCND B0AP6RT 92R5SNK -A7THCNJ 208KQFW 6CZ4D
PFC9AEO -5SBSIQ9 -4YG4JSI 5CK8AL4 60C48UN -493RZ6X -3APC3UH -9NINHOS -8AVNKCC -EG7993V -NAPOWVO
6WIHW8M 24F2TZD -UTTQSA X6WRYLG -Q1LGSYG F8MEMDG 4U7WRJM B0AJCQW -6BOMJ7T JN8CLQT -6Q6FHZH MYPKGXP
1252X0ZH -RAEMLH0 -S8WFFGB -AW2PN2H -B8D3JHV -FK1AYV1 -PL87XBD A1LM1LY -81PJ207 3YXG8T2 IKYAXDK
NIJWIK3 -9PQT0A5 1KL9DD9H -KF5M5CY WLC5EJU ZC6L3H E74N9EU 554B237 9UXSL6Q QBFJWW4 7UR53E3 I0NDYJI
-WU0R882 -ET1SC1G -N84DACR -D01VL75 -FPVTWJN -EXRM5TT -JA355IB -3SRQBHV D61590E HN66P0M J20HFCQ
-1WSQ4N9 29FEGQW VKCELI5 -XIVU4X6 NG5RGTZ 6VK2XAS LDV6XDQ E5YJ6M6 A6BWMDL H04YEKV LZ2J1CR 1CYJ5UJK
-SNZZ8H4 -WW0OW69 -QTGIUSJ -XTM55D0 -R6SJCE9 -X0CXVR0 ZT1ROO -MEUWKW LJ6EY3M S6T2ANE RETCSK6
-A1J1ONL NOGF6KZ FM0MSDK 19UOIQQU AN9T99X -CQ28PUK -4KGV748 -FTBTITD -263QZV7 3RCGJI4 -OTW2F6S
4DTD12E -C1NTWQY 2XSO68D LKIBLE9 EB6MQL2 -AFZDOP1 -1P9XCGI 95HIDOP 8J3OMQV -CZ9HRD5 -KP6YP2E
-5OY41FT -BIV0A2C 1BZ8A7Q 86YO4FW -EWCMNTW -8ZOZHV5 1B26JZMJ ZEJYVPU -1AR2FN7M -I42Z57X -KCJWSS6
-5J11225 -HW6D9YN -V0SP35X -6VZJSR6 -18OC4O1S 1IUS07U4 19IMWRKM Y3BEVZF 4OR3ANS P4C67DW LPZ1PXP
JE1H53W 78Q1R9Z -VOR05PP -NT2WYIO -TTL9F9X DCIUQZ0 -10FTPQ9Z -LQR8JLA -RZ91TPT 8N440W8 1VJJ815M
1M2ZOQNV -1C9YGNOQ -OZ06GEE -1B0CLAW0 -AC5DH5D -HFCIWDT -1AMONTFD -H2L4OCF -213SUT4U 17L7P01K
21SUX31H 1AYGD2RV H8TY0M0 15XOBCZY ZD8NABY 4BOTHZ5 -CJ5VVGS -1JD40RP2 -19TA8FZU -1DMI44ZU FMEQCOP
-Z2HV94L -OJWBJTJ -1UUUIZ7E W56MKJC 1NQ4J31U 4W95P1KJ 15WX9BF3 -1P18VWV3 -KT7JDLR -VJXNEQA -GMSMEB3
-HGLMTW8 -1MWFTJK0 -590JTCX -152B8649 1VWISTAV 1B7ET4QQ 16ZF1ATK N26LHHQ 12OYBKDQ LC23EUE ZUQP7X5
F3H045P -1H816YAG -XXGXNFQ -L1DHG3N 6XAG0T -DY6RBX9 -RAQ0S5B -YEDBXK0 O4LV30F XYHAMQ2 1UHMLRMT
1XXJYXZC QE9DQTL -W4K123O -ECROVJV -3K4UFG8 -8NOY7UC -DAQOFIZ -UL1CFEA -78KQTEJ -1303R23L SOSVFPL
Q2GBLCH NGDH5K3 EYWYIQI FFNJ20G R1FBSQB HYSDZOZ LEQV1NX -KFT6RGS -GIWMOP6 -HX7UHJQ -B2AY3UJ -QA5I63A
-CEC8A8C -DFRZDTY 5JYWPEE U6Y5FNO EG9BZGE NTWYUZJ 18G2A4XU XHY1DIG -1FYC1BEJ -EVMQ3HP -E7GBQ8L
-KFVTM8A -K8DX9UE -1QZBG9PM 7ARGEXY -T48GNQ5 130XR25X EXBL7CM TT8F1F0 P6JYE99 W0P1WBN NSR45TX
W97B0P9 NFZQ04N -143K0IKB -MQWG4QA -782SYV7 -DDE6W0A -BIZI4CP -FYZ8EHZ -J3YG4JE F5VLYVA T7JR3YA
WLIJGW1 116Y4ET4 W8TVRGO 1PZO35HV RJTEOEY -LPFJDQE -1WCHPRY -915A69N -681JTH5 -AST59LH -6HU9BBJ
-12I5XYDG -12PY19UH UF457F4 N9BHHVU OHUUGA9 19G1SP9L W7F4YVZ 1492HASG 1OKWDP HCLB2XC 3YQ34ZS
-Z3TASHE -14ANOYI8 -8BT9R8N -TTW68QC -NZLLQKX -135XKDU2 -9OIVL6C GJQ998M VY14UAM QKLVV5E EM9HDBK
-3QCGBQW 2QXJ3LBN TYDA26Q -VAMYHNP -E6Z0ZGZ -JV3FC6V -E8DO7G3 -AYSK4M5 -19VQCFVG -85WI9G -WOODDN9
KFVEQXL NKM2YYS PSVEJBP J4RAQMI Q9BYEI3 LPF6B9K EYGML7R RZSI6Q -UOFPM0L -JDK5HCG -KLKEORG -1VDK01D
-GWEDOA -IH8SEGP -QH6OPT6 KVYB55O O0FUMFP 1S1AOHFE US0A3JG 75KR8R5 XVR61M0 5M8G07D 1DC8EPMT 26GOOL4
-RO4TSF8 -DX6DH9Z -AJ5LQ09 2W6QM9C 9ZD8RYX -L10R8D7 -GNI9YT2 J2GUY2A KNFFSNN SUU8VTS TH915A6 56KO7GO
DQT9CFD BJLTGUD K4RIWXR 10ETL39Q LQ077I5 2V5FORJ E9HWE3D -42DBS3D EODLDEM ERRXJCL -47NOUKP -HX6OMCU
-JS7L13R -XZRME26 -K16XMOW -136IOH8N -8JXVKQO -RLN18T6 3XR9K59 -2ZTA08Y 14EXN8M -AFQGSB2 B9DQ2XR
4HHSZKJ -LPC5UTV -7YDZ27H -7JT7HUS -BKVJI4U -4SA5NVP -G314WUR 4WXVA5Z -D09J0DP KXG8QNH 1139NC3D
I9TZCMJ GRXN1J9 WFM98SU -68RKT18 -LJLTRVK -1O4CR2ZB -EU0YDLB -7S6I2GI 1T3F32D -129N6AYF -HDJWJC6
Q0CLW8P NRHRTVE I16FX5C OR2GO9W -5C95WZH -Q67MJPP -18DKDX1M -WR4B9XH -HRFLQQT -LHXRJ2D -Z02IYI3
-JPE5T2O M23QFS0 B4HKL0E T5T6KRO 35NICA7 -OP574MF -P3SI1HO -HYXKRSA -NV91Y8E -MDQ91MD -12DU6D2M
-9OJXDB4 GT2CUMQ BKWYY23 3X6EMHW -FN8A6OA -CFOFG9H -O4TDVKC -I7IH7WH -LAYFO74 -R4R9AEY -98TO7RO
UFZTCW9 1HJ82YV -PM4LPNX -13DKO0T1 -NZQSDGS -OS5IB97 -IJYNPA0 -17A7NCOB -FLTQHWM -8QY4ZPB -3BEK9YJ
-29PMBGQ -2ONYOXW AY8CDJ0 RN5TA22 -1D92MJ9 C0W7HO1 WB5UIUI 13582OLD SCYICEH NA29FJT RKJ8NV9 YNLKCZ4
K8CNYLN 1AJMV844 RDW9WV3 G4YCMNX JGSQ62V PVVBN0I TMGISBY 1FA2IBQP 12ZJGEC5 17PZY0KE 6ICCSQT 19E93HYA
1W20ZPCZ 11H254Z5 160CPOAZ RHLYOMD 1CG17PED Y2JMB6Y R38MHVR 28S15QJG 1S4G8FH QFXHVMI -NQGVB8S
RSRMB6Y -2CJU40R B48FXS6 ECCIBBZ S8TTL4W OHYN3I2 -XCSY4TV -ED9720W -NDDT9CM -188TQ3FY -8SAVQHM
-I9RDZ8Z 6HJM6W9 NFH82ZZ YIOPPCM 6NPNE9U LFQDUEA TYD7WGU QDZ1D7M -391EL0Y -NORQJOQ -8LBRP5X -KLCHEDB
-MUY37YO -I1DL4PS -1K8MV4KJ -D8CQEA8 276529V0 -10OYGMRU 1AQ610QJ 4HTK55 S11SF0S GMJ6IC5 JS3LIYW
NXXS3EM -1QNISEJP -L73DKYT -JUZHDPX -RHA2MT6 -CA22ZKU -4HOEZ27 8QY4CF0 T9ACSP8 YQHU6NK -6P7MWCZ
1081MUXD IEO0HHY SG6BF1Z -3JILA1I -XEZAUVF -1C5IT8UY -13YK0GRZ -MAAC0L8 -KUD3PH4 -13JUAL30 -ET8TR1H
MWIQNJR 27MFSBYZ -WNRJXC3 1BBKGAKS H6PILYE LWNSFEY 9NJVF8J JCO4TUN 1DGR4N6F -72SGYQD VRM3DPZ
-140YDP4Z -RVB1HH0 -NR0BQ49 -98V4TR9 -Y3D9BML -9C60TPN -PZLYU3M -A00Z6NZ 17YMNYXM K36B0W0 7L216Q9
-2CISDQ9 HM0XH69 F0UCHQI L7G5CSO -6LJUOFA -16MIUNVO -1ZIF0CQX -129P439F -F0OPILB -148ADIZM 7XZCIZ7
-11TFK8H1 -EXSL5XI SI81OQK 7ZSLE6F 630UM6D KF640N2 BAWWMIR IMAIO8Z E4BUILW -HCIBZ4Z -OHQNYEW
-OIP2JTT -ZWPBSDP -12OJWJX1 -Z3CVAWM -V9GY2L -RMGB0GZ -2EI9DKU LP3GQ1R 1WKF9YLG -11SX8DP6 LDXRIJQ
A99X514 Z5Q4JJW MFAQYZ AB0WHP5 ONG0UWC O6EUWJB 1EFMFAAV -OVNTAYG -1NYLSHSL -U4137SH -EL8NH0E
-NMB3LK0 -SH41YOU XSYN6N 5PMMWGE XLHR8S0 W739XF0 S1RX6K7 -FGCPODM WKVMB6G II8OPNI 1F7XOGUQ -UIL23RI
-QPJ6A4Y -27W8P5M0 -1NMWXDRG -AOSWYE7 -EFU7AHJ -1A7H795Z -PF2V4N5 -GYPC4Y5 2A8LQHC 7TCKKPW KHG5ZEL
U3E2S86 Q1A63OK K5333V5 W610Q9Z AXBEXGW -BJLE9C5 -GB7AX9C -IUH2VOL -10Q0D6HG -NHP25N8 -1JZQ08P0
-JA3417Y QHIPA9T 12XMYECZ KXNCOLC 31YX7WX9 V9Y94L1 GW5J87R T3BHT4F -KOYBNO2 XL2M2VN 6G9NJHI COXFUC1
R9HRT0F AP57DPF 8FI6YMO -ZA7JTOK -B3BW84G -KUPVQGC -VSEKQKF -EPI4RZX -E1XNY1R LME3VX5 GV188PT
EOBQNN7 A2SDXH7 5IENV8E CWPVI2S FOHZQ4I -B071R2G -3BEXSL2 -IPCHS04 -R7SE82B -GH5AL0Z -SRL1EWL
-BXNYX6E -KP1GFZE T86EWE5 NVTDAQA 9BT4MDU FLOJS1G 1B6ADX79 -1HH78F8H 1K8IB6A5 MUOHPOJ KOJZGF8
221PQ623 RD1A00Q 1ULS58NC -14XY6KD9 -1B7QDVZM -1GBC15MX -1VUCD29A -R3JKPKV -UPR1KPD 198PKHR7
1CMJLQW1 1ANRIXYN PS1MOKR WOWF9ZT WGVNFK3 1E0E0N53 -NH7YHVZ -14742N3F -28XWA1N8 -1OQ8LLNS -1DYOIGT1
-1HZUH3P1 -1XAY83JU -1CQCO4PT 1I1EKWDP 1EIAP4MO 1305GNTV 1KO7G7SN 19B55JEV 48K8A47T O9K5SSD -F1BXSIJ
-2CYTVVD -A352JU3 -VUPR3EN -FVVYGKO -F8RL6PP -8G8R0QY EN9QB3C FRLTXMG OOMOG1W 7QJ2HEI 6SONSOP
-3WND0KK -NHU7CGC -KRWWTVG -4SAKNVR -DPVOK5R -MES57AR -PQCAI2M -ZIJE CF6B739 VRHL2CR UDGJFV1 HBWB0FJ
JU92QWS 18YP82AI NFXUHUK -Y2XVVSK -13BK9013 -EUT97RW -16MB6J61 -LG9689C -1QGYD93W 2AB6WD19 ZRV8CCL
-12OCBI5F -ABR1T8I -OIHVCSA -1JZH6KEB -9EN2HJ -WXQ4UKC 15861U1Z P5KLEPB QBFMDUN G4UUFR5 NV8FRK9
B1S547R -VM4T0MN -P2U41GJ -IHCMGH7 -6L9PDQX -6RZ2RUR -M5X0CKT -IWST1EF NTVJ6ZL GIQMN85 13YDLCKO
18SFOEY6 G2PK85U 15ZEM0LV BU0JKRD 105XY36J -RJ2BKPT -TWBAU4B -OODXFCQ -11G774G2 -U2Z42MB -1DGNF693
QXHM7EK 24YLTNIV 1CANW9P7 -1A7O48WT -7UCX8GY -VW1IROG -L79K7F2 -F760SMK -1002R0UW -XSQSS99 -1OTURHLA
1BGOCHKT 179HP0OI 1A0OQGBZ 19KN8W5Q 1AO78HF1 1M71U8ZW 6BI5A38 363BBGR -ZE606UW -18JCW8RL -13VC9LVB
AWMR84L -118L9NXL -YUYTLSD -1PYYUG81 UX83UNN 15M7UICL 2KTX4LGB 1ISY6HE0 N38XEUB ZSD7SQO 1MUG49J0
19PB308F 101FHB5Y -SA3WBPC -QJNWLRL -12XV34I5 -15OOB9QM -19OF8S6S -KNHYDRD -16PBK9WC -3HZW8KR
S5ULV08 15A09EG7 121CGK45 1WOQD6VR ZA5VJ42 1RM3PY1H TI1RA53 -1BSG9OXZ -11C5TRNO -YNATAL3 -234W3ZJU
-RFF1ZYB -X7LSKHF -1296U8IY -2PR56HL6 10JX6CMS UWALDHG 3HIC5L0Y 14XQBY5V -1DSJTCZ3 -B2ZRHKB -PGD3QAW
-4FSU7WR -O3AVQSB -14T2UBWO -GPX1M4V -15DU3NME 1FQZPKX5 X6RBK0P YB9RL4Z NTFN4YX Z3LEXE0 ZIMPK0J
J7NRIHK FLRSETK -TPW4DFM -UPASMVI -XNTNLNR -471VINA -NCGULXE -OVC4XC3 -11DPH4DR 85YYX6R 11VPDBF6
1LWSIN1U 17BAFQUO KGOPKAV WFUICAO 15JHZCYP XVJC2GC HB6DDJ1 -QCJWUET -2Y7UZKR -QI9OW0T -VTQ8U56
-R41MG4N -R60CLXP -XBQ3VZM HLLXXB7 YX0WEM7 T6CRAB2 10F3VOFP 1235647B 19R01T9Q 13W5MLAY MWHLYJF
-12H7PQB2 -1AKFBJKB -ZND6GW0 -1CTITGF1 -Q6QNDNH -1C8BHXHL -LUYZ874 -1PVV2IKC ZH1JUO7 107BI4D9
1CF42JG5 1SU1HOUX 1T84F3Y6 1HAJL3AU 1FKE72CF Z78Y2X2 -3X0H3W9 -5BSASXE -E3WSDCF -XRI6UCG -V1DIJDP
-1GF51C8D -9FTT344 ZURAF8K KH65VJB 1850E6W9 -5WG2CR0 475A5FU -5QSHY7H -Z1UOE31 -14HS0J6D -A65LL0Y
-XC65STF -HRID37R -13P0GK51 FNJSOWJ GE1FKU9 1QTRW0U0 10C1J039 R12YT1Q I34YSWI 1XPU6VBL SDWGXG2
-11NZVMNB -1G6LEAT1 -8LXVP2W -1V6VU5RJ -KVPEXCV -36EXFH98 20S6UU6V 1CZQM3XY 1QO75PU5 17XOHP3H
3ZCEOST9 1FHSPNMM -ZBLU9AB 4DV369A -XRPZZLU 26L8VBV -1EVG8WMV -1QO5REZ4 1JWPIAXD 12ZJJDGF UIO8VS7
1OZ40AVY -DAXHMWA 58378GY -7YV5NIX -16DH20J9 -1JZWDWOL AMZNPDN -1PB3PPQX -R0IQ15X -1LSES53C 5KWRIOT
11ENTGZM 2AUDORID 14TZRC3S U2RGY7V G4LIT54 2401WLJ3 KT6RR7V -1LH1CQK7 -215KYELH -JN9FF1N -1XT0YRV8
-10GVUQPP -2C4I717Y 182YPY6X T3SAU7M 2INL210Q 1NO5RPV2 264R4PW4 3RIW0MSA -GH0002A EQ2CSGC -K216QC9
J61GR51 -H6QX9RD JZNXSPH 3U9MWJB -PZ9DWQ8 5ZAAZZB 1VHYBFF -I03RL5X 6U0T3ZY 4LCPYKS -CJ8S9LL 9B3VNL4
LFRVZIV -CQ1OTSL Q12AOIM G2VBR49 DOOKSMQ JLTN0Q -D81Y2DU -ASM4PCM -9YDFOUS -76U9AX0 -BB7PD4 -M1OCVHH
1TDF663 1336C37M 175O9WWT 1GMPBEO OV3ZAOL HPSLDQP 2RFE1OQ -NAGB41C -FQX8SLF -FNPL890 -TRVCAME
-D7LVCF2 -1PXQWPQB 1VCDD6ES -1M4SW7IM 33ZNWJ60 1DMVM8G1 12E9SGGJ 40EU319R -RQ6W11C 12V904Q7
-3BXBU2BY -1HLGK4NZ -2B4U00W6 -5QK3S3J -2BYHR8N8 -1AIRFBYG 2QH7XGNC 1CEWRPA8 93ZAJ7A L5H4ITE
-GMLCNU0 13OPE3VO MX1YCI6 -TRX8H66 -1EFI8M85 -1U9AWQLD -2L13XYHU -KWDG0WF -2KPV12J2 1RSQPSK
-25Y7Q0JB EG5WYHK IDLVXWI 25RICGP9 W5CHZYS YL3GZNH 27RGXNDC -MTIE77O -2YQ4DZOL -1CQLD07N -1JQBQDTV
-LLOQ9CI NB77UVC -19G87ES0 97GETEFU -OJI07YR H4Q9O1D 2OI90KG KFSXC9K AX4G8KZ KIH12A KXP98Y7 EJNEEI3
171BKVM0 -FRFR9L7 -UWNUNG3 -NONQGVY -HK66OSS -E10HBTN -QSAWFBS -60XVBYQ 77V5P92 L45QXFZ HTXZTGA
N65L4XR -79CK5HU -3YU3YB Q0W632K WA85RJC -OBMQ0X7 -LYIOS28 -1J1CS5DR -SUYJF01 -CT9VA5E -D0MPM2C
-IBSEEU0 -T23ZYTA -QL0FTZE E61TOWB E1CL796 R1Q49XI CE7BNDZ BS3HFA0 A6JENZ0 DJ6ZWH4 87K2HO3 -C081RCE
-Q4D5B6F -ODSZJV3 -43E1Q1C -DLYS1T9 -P724UYQ -CLF1KAL PLDYH8D 83W10T5 KYYZU99 11I5V1LJ JCSX49T
HB3M0HW D0N2REO 199HQ0QW -L6DM89M -GJN2A03 -1EC9H1ZQ -RE29JW8 -TPFJ4NA -PPS9HJ0 -S2M1CN4 -10SSY2AA
8WCVT9F MR9GPDG 1M5EULQ9 -Z8CIVBB 1XV3HE7Y 18FDQB8U BMDLK2X H2Q4TJ6 IMD9LG9 226FE1LW -3ZKAHI0
X16GOTC -1ZXAHM5H -1JYY4S7Z -1SX7H3ZT -DP5C5TV -1DP543MF -DG9IAQ5 -19DYK92D -1130CD0F 1RMWSJT3
T5RRBYD GDGWL5K FSAFG48 63UDSCC KJVPU65 IVCI4CL -8DN4KF5 -12NPXOQ6 -1937OE5C -1LFWQ33O -NGWMKYV
-12PU5QZZ -K0WAR0B -UZ54OQG -TZNSGJ7 1IZ6BUNU AYDYHOL -6EU0DYQ 12FDVIR7 -1VA7INM LFFRZPL T1IWBHN
-8HUIC2T -OG11YHZ -E0QS1HK -176F36PT -1C40YIPU -1NZTBRKN -NRQJVMM -SGYATJ4 B00J337 CHTPNSJ YJ3RPVA
UNNDNUP 155UQ46R MDEI79Q KKJV1K5 1CPX1COJ -9ENP8V8 -12E4Y7TK -W9NXYCX -16G4D000 -180CT1LT -UE1H9PT
-836RZQY -38RR2GX -KRES4B3 3V22LQ41 RATL38 3P10M186 86ONKLW LNFBM1I 2123RRFJ -WGWZN95 L9TOLC4
5TQZDVK HRCYPR5 D7H73YP LQ9U1OV 11F6HFEG -NNTR9B9 -LFUXS88 -EGFRZGT -142C1TK4 16E8V86 -2FVO0WN
ABJVDFI KG069DM W911XZO CMNXGA V6F5JPM 88RAG8E SVL7U9K -937MHEP -LAH1XSQ -1C6YMSWU -PGQ9ZKD -RDGNSYV
-OWN4QW4 -P0XHQWO -PK7UB88 LBHBHDZ 1FLM57P5 IFJ4IHY S9ZBAKX YIO3GT8 1YR71VH3 -13JXNBZ5 -KQXMQLV
-1D40SROM -UTPXWMY -1PZUBRWM -1UNT8O48 O9TVA7Y PIA2P0 HPJ0CHC -34MIAOL 246SMDVJ -I0N2KUY 1E1PQDDO
CUUQ7K7 671IVGD 1C4BS9Y2 -3F7L1YV CW8UHSA -19HVOUL7 -D09T8XZ -NQFOM4C -PCDDKMB -11RQ36ST -Q7MTL6C
TBKX088 KOYU8XA FKIWI3S KZ555JN 6OJ93XV HHWBPQ3 C370G4J -9BGYJUP -RKNPIUV -HC341MW -V1KJPSL -U4B1YYM
-UY44M0F -TEK582Q -ALKXJ3X R7BDO35 M8JHIGW H7Y7DLT 4UB00IW IP01G02 1R7916S4 -8O7TCQZ -B2I40VU
-VLR3Z48 -P46HPW7 -MJ8MLIZ -JUZBB7K -3UD97VP 124E4IJZ BMQE4TB PZ997F6 D0G4ZVW 2350R60O DUB5F4F
-Z2JVSM0 -DWETG2D -43H2B20 -23X9DTIY U9465DX -F2AEADU 6RD38G5 PCSLL6 L1A5HDA -7YG6A4K 1ADUN9W9
LXIDIA8 -18941RSU L2RU48 IDQMPXK -J29A9ZV WNOHBO8 -MVQH5EH 9TB2CY2 KTITQXG A9Y1NE2 -98Z4LDT QN7T6LT
CU458KS 19Y6DXZ2 -11AO6QXL XZ8LIDE -CJ434NN X854A5R -12FDIUKE 2GJ4GJ3 -8R8TLGF -91WMMTN BLI8ZDH
16S3J17A -9MD6LGL IHE4IFR -N0S4FN7 -1ES7CIJX AASZS5V -37AUXRYI -OW5LLDE -1D2SX5AR Q3SCMKG -5G0BTZC
3US4X8CT YY3FQ4R -2PS61HC1 -A4INYSW -RF73YAQ -2BP3C8EU 8ZENVA0 A6F5EXL 2FL4Z2L8 7XC5CL5 1AXCBY10
M7XYFNZ 1P6SLD39 XI7MQGZ -1AA66OCU -10ZEJES8 -G88H8LL -NLPYN3O -2AVCJVE -12YG3WH9 -DW76B3F MWEOLBE
YP8GADO ZBLS7TY 1O32FRBM O6PEZTS 1O8SR6OX N6IGU6B XC7KD07 -129766D0 -1BELGIGT -17QMFXWD -LS350DI
-15DJL85F -1P9M8OGZ QOVGCA2 1FMVLKPJ 180AA0GX 1J6SQ8GO 9WFBBYE RF9WPAL -LKT87KB -3JLYHBAW -9PJVUP9
-1WT6SJ61 -CDMSM1T -1NJQYOEI 1AIS7OBN 3T37UQCR JG7PSOC -OVUXHZ2 -LO3Q5F6 -7IOVCOG -M10VXD7 4EBJ40K
-1D5QEA0S BCF1CUS -ZV9WMQ6 FDV1UIK J3RQ1J1 J4NNETC KQ90GBM HK2FS32 6IPEWZP TJWBCHB 7618BDX -V69KFQO
-874DHV9 -9K56ZDY -8OZUDT2 EGC15GR -B99HVIC -BUJ2M7C G0U0BMU E1M48QK RVVXB7F VOMZDZL BFABQZ5 G8PEW52
75BS7FF VGBMQYS PEKH5RN -ZEXUN5O -CT8CBOD -5AUXADR -8R783LN 61Q4U5L -45WKN98 -3PANIXX -1Y52RJQ
M819Z3G 11OX1XHO 137SK2JV 3RPXYAP QFZBZ9B -AK68RIX 8TKYF62 -W4WXHI -U4RICV -HP3R90G -FWT8SQK
-SRABQIW 5PIYI43 -78A3DM1 -12N13LP7 FAE9K28 JZUFBSZ I3JH7ZR HQV0G5I -33ZO5CT 89Y8EB7 HR6ZN90
-D1MF1KZ J2CLN96 -1MVJ181F -K0IFWDA -15AS6TWN -6RP6A50 -SYRILXB -E5VGDFJ -NVAGQFB 186VD13D CUMITZS
2085AW2H VNDO0HY -14R00R6Z -LQWDVZE -U87NQO5 -7BFO8CG -I62FBB1 -149WP55K P0WJOE -SI2Y64J 1GAP8MRH
16GI9L32 Y56HW6O 9TKCNC6 X2IVVV1 6G3DX0P GML9664 46BNZCJ -17KF65VL -MLLOW0K -J7A730U 3POVP4K
-4HOLM30 -DJNQOUA -OTYMV8E F0RPIGA RNW3MP8 23YDXNY3 164MQX9J -2PTPCAK QGHCIZM 17R44JG 15CC3J2I
FFC36FX -OWLC56G 3ZEQW5W -EQ8L3TZ -NKJZPEA -3MUQEOV -DLZU67L -FS9PI11 67FKS39 NHV3IBW CM5MP8J
128RG9DV OW8OFC6 U8KK57U 164AH4L OP518D2 -2T6ZGFY -IXLYZSV -17317XH9 -104B4UW2 -SJRQ4A7 -GZ8TAII
-CWNCJ38 -NY35027 6ITPY0J 178QWASL TUUOJ0Q ZF6CZQQ USMVUYF LKTM51N 9P4ABI0 I3FYJWZ 1IGMF4N -34Y8QDJB
-JW4UI49 -1HH58VII -44RODG6 -19F7WB21 -8D59UY2 3SRXUUU SRT80JG 131DG9XC GO4WZSG 1YG4O6O6 NUTEQRG
1V1NMB9 145TXNXZ Z54K2BP -1BJJ36OU -CMM1H8R -MBQIPQV -1LHECIBU -6CXIBEL -SS62O4Z 17IFMAKY IFJ64QD
WDPF0WL ZWR31C0 VE0Q9C7 OS74EM5 -19Q7QNOF -POI72GB -GBHUFBE -C5NE9WN -CQKGO9A -IBVTCMV -P6058BQ
9J3E869 NUHPTUI 1ARTODMF 1G332HCY W2K9UPE 13BTQVV0 K5NE88C VRFPI7N -OUN4G5B -13U22TAP -152JFHKC
-XGLYUMT -17E35T1J -2PW87XLW 1BLDOOW0 TMPKLCN 1GV0LLM6 150Z1C77 1NX79BQV 1IETEVNF -FMUY4JL -1IZL4RJ3
-V5IUNGJ -RH4BUNF -1Q1I6NN4 -1DOHOY4S NRUE4O1 19X1ACYI 13E6MW0U ELBRGN3 3KWJ7182 10KFLPMO -V5KIP7X
-BAGUUAG -ELUKFWI -YKH3B9U -K2NKP1L -1B4DPKBQ KHTXU8S X624LDJ T6MEXCN 145L7HRE 513PJ3X AM9MQU1
-I6KT0CK -XPRXY98 -XZHMLEH -9DBJ0LV -UE3UT68 -HUPOJAL -136O04WW EXXOJAN RQH1FU5 1TH8ARI7 YCQ3IND
REXJ3IX TE3OBIO 1ET3LGNB R3RHGH9 -T6Z0G4X -11KT5D9K -JR43HTR -19UZS2CT -KOWMKU5 -24PE61LA YK717S3
TKT33PG 1QZHLDIX 14NOFCE9 1UOIUEPC 1R8CZVL6 -9FBC7DS -RZEDI8A -M57SBIX -R4Y96U2 -ZSXWJRE -U1NQU77
-EIPOOP0 Z8U4OPE 9WR444M GWIVKFW QTIV75L 1NTWBG0M -MNU9H9L 13WLRKF0 9AXVE3I I6W5VA4 4PZJNOP EAVFQJQ
ZM3VBPY 3XK0U9O A50OX1J -13WODVUZ -JQWRJTD -U3F4VPS -5WWHEA1 -O6S3XG0 -FEPH99K -KD4Y529 -CNTEP5V
TI7ORC8 KE8UOEA D1RMUC6 3ZJDITI 783O96G ILZRHRE GCAR1XO -F3F6NEU -I0DT7FI -XMBSMS9 -11K8RZSI
-CO3SYFU -OHGVD9O -EVDHDT6 -J46YRRP -GO534GV LKJ52P9 6M8RBFW 7MO7UDD LII1B3G 8SY9BPE FG7S7E9 FXGCGQU
C2350E -GFWC6CJ -9N9SBTF -PIXYL4Z -SSPEZ1L -SHMHHHT -IKT57S5 -KKKSOQM H9305QY NKK26Q7 LPX5FG4
TV1W2XY R79V5RN GHQU6IF KJGO0NS 11WIMKAA -JO7JV2U -PZC64TG -Y800OCX -RVQD32K -T204LRR -VH9E2XC
-HF0TP5P -R7Z3QOW AL1Z94H 1P80RVLG DJ65CNR 12WR8IYG B6RPKQR WH8HQSU DZB90S2 HQJU4SA -I0BGNRT
-1CM4AWUL -98PE71R -QEGY8LL -7NG71K2 -O7CIBFV -Y8BMAI7 -JNP4B6W SPAGR63 -1WRDGIXE 33E1B6T6 JPNSI3C
16II4ECL SONMLG1 16PKUVKG 2SDMJJCK -366294J 1R6NY3PT -39KLX8Q8 -YIA6PUE -1QAX60ZW -1FLY9M6G
-1L5TR8FC -Z2MJ5HM -1TTYMC8G -R8P1SL9 1G79YUCB 1BS3NF6K 19SACUPB 97QLC6R HJKBR8W 1J2J6MP5 ZNW4P5P
-TS8VCWP -23E18OK9 -1ZNPLQYT -202DIWGG -17AM9EUO -21O9ULRF -WQA7N86 -1T0D22DN -14E0DCIX 211AWHBS
EN2C31G 10O1YDH5 1BF1HOIT ZESMIHI 17C1WAHP ZH7T697 -Q7BS5J3 -2363OVLS -1IJ48F1J -2GFYSCIU -21M952O9
-2CBI5RVS -LSIQCF0 -1FZBEJ0D 1E2H5N4I 1RJ8ZXDK 1R07ZGD6 UUM4OZ9 2408327W 19W0Y0MD XH06ZE3 2C9BYSJE
-XEDXLQR -261RRFLY -1R09BM2D -26I4KIVR -1KJ2C0M7 -22D5YIZK -XV5R0UO -1BPVIRX1 PF2JUI2 4S7X7NH8
150JYJNV 26ATXAWP QBZR6HP 23C9UE73 10WFMXLH 1K0SV9HX -20OSPVLT -3A7KNVNU -1IWQ286O -1QTM7JT2
-U12F5DT -1US6KXJT -1IIYERK7 -1CEJLJIT 18NC27UI 5I7M85HS -NJAQQO3 C08Z2U3 BPDQBT9 MM0879Q 1ESODIF
37XP31A PFC6RTB -35EFVR XYU6HFD 4PCKAA -UZWO1VU -DHUCN5W 1IZZS97 -DRVQD5Y -A3UUW0M 15QWTRW EIVT38I
VYYHKM2 EVO16OQ GIP4LS8 -9TWMU96 DX3FF5I 52CIMQT TL2FVGE -Q515A3Z -N2P6UHT -2MHNEOJB -WCA3J3Z
1F9FDVS -E168PKH -1TDHZ1Z -ZVWQKYD -DQTREVW 5TMME3N BDT8EMN NKQU4G8 GNWCXG9 3J5A8E7 -3MBDQ11 A0720RN
1QN7V1 -C1BCIL0 -R6SV5FZ -OTFCT7Q -T7WCGI0 -9264K53 -51OYH9H -6NQFFUY -BH4GIMR GO5KMWP 1454ZMTU
1BDLR2RD HSTCHF8 5ZTAV6G 3SSRLPK 140QUZPI -9TAAIDE -J6DP3DT -1BCE37GC -O6Z54RD -C155VOI -APNA1BS
-11F5XHRO -VL2UOLF D7EZ1Z I5YS1OS JQV3E4R LN5MHIB 23JEG4Y ACWHLQM P58F3FO 7AH9UHH -9F1PV9 -6XDMODD
-QWT77M4 -YQ805GM WWVHVW -36UUPSA -WRDSOKK -TH3259J EN41OLF K5RGGB2 23K1PQHK -1TA0RGXT 2LXB1W8R
13IVC164 1JV773M2 LRP3O8Z JDSOVBR 2788LPNL IT0C9HK 1OB7786L -2ZRCCFQO -2HG0KZEL -21D9ZZ4I -NBTPI3Z
-1O3GGGRP -1I5EYC27 -18ILL8S5 -C2NXWIK 2AGLFBD8 1FTFW0O3 1K3U20LM 2GPDL0M 43QY768 19F282BQ 1S99ZFOS
-17E1Z2AZ -1E75GQOA -3QLE17LI -2Q8L2OLS -NJ4J72W -1DX0542B -15CCCGKJ -20QDAYCU -1LVHWAU4 1CGH1J7O
GM18MA9 1772SXHQ 1DMO0U0N IEG84JB UIKM737 13EO99FQ 9ZE43XY -125AIPE1 -1JKKKCWH -2BMN9Y32 -KOMWZVV
-1RQHYQFV -17EJYBS8 -11C0JDK1 18EHYSRF 1KKWFXI8 1MWGLXYQ 2AFSVDMM 1AM4D8TJ TQ0CFDL 1Q9IA2RV 2O2APC13
-19AC9UHS -1PJ0KT33 -2Q5HXW5Z -23XMRM36 -28XL3N0D -1NK8N68L -13HYC14N -21ED78E9 FBQ1QZ0 3YQGJGQ5
21BHP4JG 26WIQAVO 7K3MY2X 29L92SGG 1FBY0IC5 15V7U1TA -WDTZQ2J -2JD1MMO5 -1FIZCU00 -2G27UI8U -BFGLTHU
-V8UL42W -24650DZ3 -1I9EL3KP 1KHN9A9M 3B685L61 1CD3WX9E 67PYXL93 -C837APE -6G35BO4 1LBSTPX 55ZA320
38V2KWS 2LV8LFU -3FU9OJS 4MU548Z RMZM0O4 3R81Y57 -FZ5QZ0E 1157BF5 -9OYQKOP 88EGQZ8 -4SSE1IF 69QUJ55
7GJ01JH -5NEGOU3 42EZGRO BQMB7B4 -AEGJLXJ B73GZUV 1OH2PX6 EMS1NGO 39CFGWZ -CWO1A3B -EDED0E7 -219Q9YF
-C6NTHNE -61DS1U0 -4RM0CSH -61COC2H 4SMC6F7 -3WLOPX0 -6ECYJ82 BJ7KTCB 141P909 BNAXKFK 4GGH6B4
8G6844S -1HZ67KR -5H1VBOH -57PX5N7 -39GPVAB -82HWBU7 -3RTC3RB -AYM95DT -76AVTM6 B950FUZ 87VA4BF
-2X5X8GF E5YPZRD BW0CK8 71IM7M8 ZNYNDT -OWDISA -ETBNP2R -CBLTJTL -17XZ0YL -7774VLX -78CVMAS -E4A1ND
-C1L9O04 -E6ZPFOL BQJP360 -8X9GLME DAGVXG0 -ANKAINF -SKGZ7B -EK2AC6N DQLR374 -71PH7WJ RB71DW H8GRR92
-7XXG334 -1Y8XXQ8 -8HAQB20 FXER43 5OV6P9G -89NJWIC -80GRWW1 GC3AYPU -2A9LVBS B3CIEAO 149WB8CH
-Z3PVA41 146KYCKS 2RT01E8 ESZK7BS I6WWN6G ITIV2ED 13KSLKMX BO6H8MJ 11TEMBNV -USPGQ9C -BAKVHYR
-WGZEHYN -XH0QSCR -W9I01AU -ZZ5HFN1 -CIFNJ7N -JLFG7HX R8KHM6D R8X83OO DLMRXV7 683C76H NWPU5NW
JW7EJU1 T8HVQ6V -I9KERZY -OKUGM0X -TQXD209 -XR23JTC -Z7XCREM -1ELXC2EQ -ERAP6SG -LTUZX0P -9LD46WF
RT2QH7A 8RFAVLM CNTJ17H NAHP08G ZXD8J47 M2KO5LO UXUS8UZ -D1X91NV -VKYLIX8 -CAPYC2B -S0LK39I
-1V1THIP5 -RVQKVI5 -RCI8JTK -1BHKQEHT YTC7JXI KI1GBLT NEMVA5D SNQPD5W YT1V164 T9TKIPD QG8L2GY
1ETHYSXL -MCTZ842 -YCT4VC7 -1G7XNUYV -TDNQN3L -1DT3EFT1 -1FCLZ1J7 -LZHARSQ -16867X8P G8SUQM6
1KDZ53HH MJM0FQC M6AZPCC TSAWHX1 1AT9U886 KYNRRX9 FE03GCN -U8EVGF4 -18Z6T48K 5J02JG9 -G8Y8B3B
-SEKKHD8 -16AWVVKG -LKDQLGV -10LOSIHE QN8XDKD 1FSEU4XW 36YOW77 161O8J7I 3FN2T6N 254M92VL -8IKQR7G
-J1F6FPL -CE0T99J -6VQYMC OWEOBL 9UDZXLP -NYBA85T TD3OBKF FONUAV0 FFZAESW E6I9VS1 64AT36F -10K60ZBD
-DDU00SZ -TNYP2JK WIHNOM6 -1K3QB1P -R5NAZX2 CY8MUCU L34E0VH 2WECE7Z PBNVBNZ -AEFF2S2 OOQ81SV LNWSMFP
4RP57NG -F0Z5IZT FXN7P5Y 7E0DUIB AXN11LC -1HE9RIFM -50XEJRV FVS57GP -3H28FE1 -GUI58AG UHIVZEC
B79TWDQ UUEWKJY D3X5H4 TBP0O7W -G0W6R03 -KT2PVM7 -73CCRXU 8FQ6F6Z -1302YKBV -5L8JELH -UHSMP8G
-1RFDY2G JWIYVZE QHKNRW5 -9FRD9W6 GG1P2AZ -9ZRH564 1DANYUWS -UC09HU ZVD4GNB -MAJIKB8 45OJQ50
-PPDG71B -PLFRV70 -14B5D4LK -J81EU6E -1J1EMAMX -1HY30URE EUN12AJ -106QF6W7 -2AWYZ30 -OSMFYZ0 GCZ5QHR
-AKRQX8Z SDTXUD9 -3T60K2A 1IROX5QP J8R1IL1 E2822ET 3FGZSW5 NN5MO2H -2B4W51Y -7LIF8EG -U781PH2
-5EX8U2M -B7Q1X87 4QSOO62 -CENS626 -DE9ORR 3MNP4MX 2HB54ENI -VRM68IR ZYT7XUD J7I893N ILOWAVU 7F8UXD
BQ5L3PD M1KWYO2 KAYEHUQ 17GMU7I3 -1891VQNV -1HJRO39Q -Z6XAK2M -84RL4K3 -OMLEAHY -TOIQX8S -AFHJH4Z
-6PV2JUQ R3J0ECF R0884DW 12QLFRR1 -D39DSS RCIS6G9 P6CTEUA TD6DCM2 -IB341M8 -12HSA25A -1T68DKKS
-11JCBD2N -M7CKSNQ -D6E62FY -15K0QJY4 -KMQDCHO -JRRO3ZJ 9U7V8NQ 60YSWKV T8ZCWDL VNOIZS1 JRUD15K
G4I0V66 V604DRD 7I8HOHV -MAHFTSN -NNJ7LP0 -OW2BJ92 -ZS9A2RM -P7K5K8L -1BN6C279 -CYJ8PXS THXCZSK
TSLHM4U KWYOXX7 12IHG6EC GB5OB6U LTASB2A FS1MPFJ 1K94KQY2 -HKURDYP -K2NUBSE -1JGK6VPI -US99F3T
-1DL4MHZW -TCGEBM9 -139C13I6 -1ICFS8LV ADKTSOS WA6K80I OROKZI7 14MIZO5N F06R8DX M34JARX PZNXGY8
N4F76BR 9ATRPJ5 -TKF3AUY -AR3XY1O -QK2AZ34 -3M2VSIB -B6OCNJF -LXK0T9M -12RZVO6X LVHW8IV 1BW7WOCX
S7P7BXF 1UD3ZSRW YHSJVS I58YOZI -73V21Q 1JCH6MYH 10VXX19Q -1G60WK5Z 3DQUT2Z -16TJWD48 -9DUMC8E
-N5G3N14 -130NT15B -1YQB0TW -E74OYNT 1Q1S0UUB 7IMK4V5 RH9SNUR NVCOO49 TIF9XKK 5IZMEKX M14SZMN
-75UUXWF -PY0GIFB -U9V7ET6 -N0O511U FU4M2NU DVEORN -TD92QZK -YZRHP0X DSIDD4X MBQDNS3 27NP170I
1FWRYHMH -AZLU6PF OZ2Q4J0 KFF1TNM 19JXAR4Y MO8PAJ7 -OV4PJIJ 1S3TWA8 -116JIKNV -QFG7R4H -CBOOIUX
-IIOVSUY -8GX9F6H UD4WR5 10DR4FXA RY5ZG6B 1356VJV1 NZ4AW83 15GKA2FV 9DBGR4D AAKKNXD -J0ZBRQL
-1CEZHD9J -11TAMNZE -1BDGG9FW -Z9OIDCY -REWW93M -L8CGWWC -O7LI0SI VBPQ2V4 1GBMX0U9 170BMWMC 1EBC3WQV
FFXGC9I W92AVXZ J9WG1JX 174U5P09 -YX8W85K -2HUGWPE5 -O8UPXAC -YW67YXT 77XYQE4 -1486S167 -KKGKKUK
-31WWLNJ JVUU4CT 1QM0A1IR PZYDKKH 1P6KRF18 -H9UJSUS YHJDUPB UHP1W5M KVIXID7 -W95KDXS -2FR8BFOX
-156ILEDS -2MEX3267 -BSU753M -E4FQ9UR -5W8XIJS -ITCXLZ5 36L0WY8R IGQU2X8 -J4EF23E -BPO040O -GYGCZHH
-861Y101 -8U0JRI8 -FESCEM2 -8HAK64D -OB8HENZ ZX03LBO ZS76CUR NE2H5BD 8IBN72M CG0I0K4 CJCO4RR 7HC99HC
-516OWQX -MDY6KY5 -CFR4SNO -H261MQ0 CMHGF5W -54ORKR3 -EIA5V1Q -G0LS9G8 HRYD0S0 NB0MPG3 Z35IDQ2
QZ12TL5 76UJ5GS 9I4TNH2 3AI47KJ J17RFHN I1S7NNH -CYCYKNN -7K800YS -CAGKZSX -D30H803 -6CPUEZ2 1OZAKSY
-BU5A4FJ -C7II93K 1HOQ5DW 7VEWUWM FP37F1V 8TRO791 GMCOTC4 FHSLMVU BQRV44Y -4KVWI9E -IZPB1FD -GZ9FKHL
-MERNTNC -BCBI8ZP -CTTS5MZ -C97SDYD -SPEOS0J 8TQB5O9 JLGT201 UOD825V E97X10B CY0SQN7 J31N3RM MBQQWM9
KN8ZQL7 23HM87E -1F2RZ4BX -O32BHD7 -IDTAM33 IUGZYB -L598AT2 -K213Q95 -2YU6Q9A 15HXRCD 98DMP9Y
8V1VAWZ PGENOGM 9XJEULA LC1SO63 OZ9U8JQ A51TFO1 -ESADQAJ -VWKH7II -C9HWTXY -1I8ANRSO EF00TX -9IJXZCZ
59ID4AY -N1V18WP F61NOCF 10ZQQTSE 1534B0S9 -1DF6TY7F -I3Z4CPK -ROJWUQZ -3QOLO3M -HCWWUIS -17IYNCRY
-IHROKHO -1463DJCT 1B6XE0ZE 12LX6QXV 12IMSQD3 FJX7DN8 XFK8LT8 1GUQMLM7 EJKSHLQ 7HKTUV3 -UFSYAVY
-U8UKVBR -1JW32U17 -EVHFR6R -9J1QW8Y -SVRXTAF -1279B0OH RR9CWQD YFHANM0 2AWUZKUY Z5NMQVH F83O0QS
WVQVD2U 157I5GQ7 1LLS9V68 S1ZMVYG -QZQH66M -A12598A -196HSRRI -YCN70LN -LCLSHYI -G6CODKO -XHNS339
FA7NBFK 114LASMZ 1B8UDN2Y 1S48T2TQ PPJ9683 YPNHG5C Q8PV6NP NNLA38C -1CE32TD6 -14LQG3S7 -TSJQALE
-U5TJORP -PYQB5R1 -YRXZGY2 -13QTS9MO -2A83CM8R RQSAQK5 165K4JKK 1TDZ0HVM 1O2932YP 1XQOOEKU 13OISVN8
1D9OSE2T 1R3AZT13 -K7BJMYI -1SGBHW0R -12E9JXJG -10XW0EOH -G1Y2E86 -HRYLVTC -1BI9ICWB -Z9915ZN
9APVJON 1ME8JTXR UOST0RZ 1BBKUBBJ -B3HPAJ6 BWCK3YB 17UB9VWL 1DR9ZDJB -RG2GNQ7 -2L79RF8B -11GQ23L4
-35N7S164 -3MM8KQZ -N3ARV3I -UKMEOMX -1AVK7U71 1J3GTE18 N32QHTC 37RM6YEL HW9J61M -Q1HOP18 -92YLBLE
-DM3NDIY -4V1JIOQ -66DZGCX -DG0B71E -AH0NGQJ -J5VC4DD Z0KSP56 NVEZLJ4 K1XYPK8 B02FLIW GEZT9TD
GG2KFF3 ALT2GD7 7FVB10U -I5NJ5H3 -F57ECYW -F5W2ULQ -GTJ6BJ -8E0S0WO -BC0BCZI -IAB5KUG 63RE0C0
BN9CGWE QRET316 R0PNYGI A89YINQ 7U9LQQF LAV3O1R 9LBKZ7H CM57E5G -CBLPIGY 7E0LOJ -C8OV7UX -EKRYV94
-8SWPR62 -BXCLBX3 -EXPH62I -5S7AIFV CWPGHD5 D6JYLMV F19BCB3 CYI42M5 IU4CZGN J4RW1D9 6ZADEYB -F5Q1H59
-IAP71LV -7RI4OTJ -R9MJ7FZ -D71D5LF -8OBPTQ9 -GOPFPII -NVT5TEV BM2QU13 9KSPK5W SA3GZJM JLQ0BFQ
PCD2RUA HWJU2HS 8M0UXYN SKHFHEA -9F1PSMJ -KPT39EZ -GBT56N8 -MYDRLAG -7BTNYLB -J7ADKS8 -DLPGT25
-CJULYAW -QWSH4A LCUKMLP BXPFA63 F0DD4O0 -63W8PJ 65MK75J JY4UBPP F7GL2WR -EYUT2TJ -PES497T -6GBKUK5
-1HDIMNC6 -3XIIV00 -BAQARD4 1SUPB4P -JFDR1BL JN99IK3 9Y5C41O L5JSTQK IU4WEDC DUY887M -E2MV1EV
-45CJU9 -7K736Z1 -4005PNC -7MX1LLM -K78NHZV -1HF5BWU -BGYJQUW 1Y61168 36Q08M4 7F3YF7C EZFXDN5
D5GJPND 63KBD14 6EF3SSX 672W5Y0 -3Z9ZREK -CUEFDE2 -1SBSZQV -2RQUFJY -BO3WTDQ -6ZAOPV3 -CWSZY8I
2CS5DDN 7C9HP44 E6H90GE FWIPHTF 5PR0K7J B9JBHNQ JZG4KNF 9VVGCQB J825VE -BWA90ZV -N2RFUW N4MGY1
-B9OUZ1D -9LOKVDP -FOU9P1R -EGUBW1R 6VCX7ZA B1BOD5G 6AOJAVE E6D0WBK X581411 I3EIWBD AEK7EDH EJAVI16
-7VNXZP8 -B33NAUT -AUIRAGY -VTB7LG0 -I1WH8H8 -H1QE09D -3U15G5Q -HI0BF5S O9GR0QD B9GGH0A MSOVUA8
IMGHCZ8 E99DCKS KC5X4ZN GSWVNI1 H7S1NZD -8C4JKNV -I9ZOWC4 -6W8OD7N -BNZKS8Y -FAGH7Y8 -C25OQ3M
-42EWYG1 -5UFXZNQ DCZPWXY L3CGFJP AQ4AQO2 5KV05W0 -2O8QYT9 DFNYO8L AYS9ODF I07DFU0 -9Q4H3IU -PT2DJPB
-68YK5V7 -G68B4DA -6RNZ05G -DHV47LA -9KSF6H5 -3G74HQL G6SZF1M -54R2EX7 4ULN1T0 8P8UFQT TNI864X
JDW7E7R -F1BNESD -BD13HY9 -6IYO2E8 41L4XUC -BMSI8IZ -2CXAHCR -EBXAGBI -UN4BIDO N8RDMAA MCRX4N0
ENVZKLQ 9U4A5Q8 H87LWHG JF6P56B -3SZZ5MU GQUXPC6 -A8W3W9U -DKCYLNU -LPWCPYP -D17MRL8 -NHD7V8N 3L4RV6
-CXXSWY6 -3SXQ8CC 9P8YYRG Q9FMVO2 ACZ9F0W GVA5UQU 6YNADLD NWFLGF0 2NFU1XC -8UMV7DM -63Q5O1N K8OKCZ0
-HZS4XVP -FBUMVUA -GAUVCV8 -GDU3AJB -QLVUO77 AJBLSND QJ9TJ55 6JB4DCO BBKY1XW 10X4MGBD D0C23GS
EPRALU9 GW0HY8H -KMCRDF7 -B5EQT9Q -2ZUUS3A -C2SHXOJ -BFW5NPX -IEXR90T -8Q3W9MF -HIIYWKG -2DBYCJM
DN62JRT 972X8SS GDZHHPJ 1COTV4SB FHEMU6A 8SZYAU9 Y6U1BSQ -D4UGLIT -7Q461R7 -1YOJ8OJ -JMGGWP2
-IG3NDGV -CM1YNL4 -9B3VO2E -18Q5D96 -5KWME58 7F7OWKX -47JZZLE I2WRAOG 1TIAAA2 9W8Q61X -4JVC81O
KIXGBU5 -7LU8A6A -G49JR9P -1WKITIB -PM8D6WV -6GLE37E -LY4GG2Q -E0VMRDH -LHFRX15 3CYW7TK -4HNLTVR
O084XJY BGJ42JQ 38H8ZKS 17ZRA1EL K5F3PRN -C2D9IDO D27QQ5Q -FR3I4T8 -4KYKMCQ -A39FU8P 5E0D9LO
-PTNGW7G -MW4847W G2VF7XX 9ZWJS3G FAI7PWL KP8S6DV 8N694R5 W1CS9G6 -AZ8OOZZ -AAM6P6N 2C8O1YZ -HZNE2D4
-LNYEK0L G97TK7V -KAJ7EP7 -LBPR3UY -V1QX918 F5J1JYU IO78974 W5KAX6X D0TKA8B BVUVJT2 I3U84WN KBSKP6W
F6YE4UH 9FTP6DK 4ZQIXVO -BSSA0TO -RR511NX -DYA5KWL -VU5GHMX -6VK1BSO -GR1KHFL -1XE94UV 7LL35RH
8AT0R8J 2VNLSSN O9TEFDG 4915PZB 13CSXEAZ DTDLKWB -U5Y8PWS -SMGMC0V -8GA1F3C -T8P0D0Q -4W56ZAK
-OZZI23B -GZPQQRP -WLWPY2Q LAVRUH3 CRCRDIL 1IHM3EOW ODT3FSG SRE2Z56 WFTE9WQ T8GULZT 1JAG5G99
-R4DY9NF 5T0W97U -U5N9K43 DN94S58 -965WE01 -532SW12 -QRM18MY 32O4KCO -ECTSV72 ESSEHE3 -O4KZ2GL
62TFF90 -7BJ4HO7 GI7B8HU 3H0J5X9 RLXB4JJ -C0FUHRJ -MSC0BRO -69100Z4 -UWF1JMG -799H1HK -14X2JPYY
-HTWNK3I -JMSNBHK IYMWX9B HZ2J9V6 PITNZN1 6WE6RQP NFHRP0 -F0W1BH 1POQ473A -BWJTGT CPWOOGT 3GE5W6M
25W8N6M 9DT3OEB KNFKNN WQDIPSU -LH8PTQ5 -CAUD1SF 3QAT4SB D2WTYGF -YWVXN8 HEYPYZ -44Y6C6T AYNMC0L
-I6JBJB8 -1XUWPU0 ECHOLO3 -3O6PPGA -FGQCDH0 89D7D2I -MSIMWS6 1ALHS1O -99OMHM1 -AHR8R38 7TEWZI7
178IOA3 -6JOQZPX 4I755MD -MY5PUKN WFH78JN -K2FKBY8 -4N0DUJF HERLG1P A5L5HM9 -H6J0UPN -4X87HCC
-D6UCLK3 WBO90B -E9690VC -DXMEN05 2K7CXOL -30A22M6 -MPG1IPN 4ZFBGNN -7GGYCCD ZJ70UZ5 -EKP0FC2
-FL609TE -AJR5BEU HQLIMJA -AJEYBRZ GQT7EXV -9XWSOHZ 7HG23OQ -3LLV759 -1K2TESF -I2OOO0T 968BSBC
-2G2Q9R E52M5W5 309BHB5 F5NEKN8 XG827SX -DPB39DK 1KOZ23T4 614IXB C00D5XC -1QH8GDY FXAILNS -5BFP3AZ
-1QQQKHF -19BTQ90F -NUOTYMD -H76DBK9 -FQMW8BR -AXRHZIW -ECDZM4T -765CWM9 8NRSMR7 5U2W8OC OQTWSPU
59C8FF4 EGM5JGM -305YT4O 6B03LB2 -KPDA6JC -GBJ8N62 -IFD9YNB XAQOWV -53EI71C 3Y1BTYJ -4DQO8BO BZ9RW3G
7VNLJSK VR12U4A LRMFE2V 1E72Q0LI 7U1X3VG 1AIVIBMB -4H1GBUI KZCQGT1 8J5EMNQ CW2URSS -XUC304I -93DNU0L
-RN56HL1 -BEEGJQH -CLCVU87 -697XVCR -90PGA63 7ZJMUZM 4I2O8XOF PJ9F2MX 32VVCSCW 864GUQK 22PEXQ6O
-MM6HVE1 1DFCSZGA -1WW4LC2M -PXC9U2T -1VPDPHU8 -O5ZQ65H -J9U0VIV -UHCHL4P -PT4JWRU LLF5LI9 6GCWLNZ
QWQF6Y EI7EJB7 8IAWU0T 41BPBC8 7WN5U4U -4VBR4VA -1FYB885 -6UOLOPH B6YNSP -2R2FZD9 -7VPN769 -2OCQKMI
-3SP7CDD TMJUGUC 2CPXSPCV M0VEL7J H2Z4TLD W0L8RRR -1AC7CRE3 -9AZGWAF -26K5B8SU -HO7M4MN -G3P8CO4
-NB7A7UJ -DQEDC44 9F71T7F DPJ0WFG -B2JRK6X IB8COWM 71M45LW 5097ENA -LCRCEO -TLOTR0 1F0ZX73 -DP7TB6Y
-IOGNJ52 -1PUROWS -CS3V0N 259U03BM HFEC491 SKAEH07 -ZBTK3AF -NNNJXZ7 -13WEYBJC -S2MRTF2 -UDZRKIQ
-KT4IQXN -ZY387LQ DPJKBMN 16E0D7AQ OCULJU1 6RHDWIF -LLGD2FM -N1Z5UXN -425FULU 2AVBEDY -5OXPZ40
-12NJCL8F -SFECSOM QMNJGZS -KWFJLMO -389A2KR -NP9KWWB -DR69XKG -DDP6M69 -KAD0X58 -NI9U2A3 -ABZTTLA
YI1RD8Q IEIYBZY 6LDOHUB AJZY2UW JX1WNRA MQOWCUN BA3EY8N -3RW2LUZ 75EV4TP E4UCMZJ 8XBUBRM 5VJDVCW
CFHARTJ FJXKC0 -3JZLNJE GLEODD6 45CN6H5 57R9774 N7183Z FBS66ME -3EL9Y3I JYH17TX 54YJ6YQ 1COY72E
VTXMWCW 6WKETOT 10TQ4I0U BNU12L7 1C0P9BQH -ZZBELZ AGIKNWY DNPES5Y 3JOFGSZ FXOPK0W ACF0WG4 RO7LMUB
-1H5ST6RG 1KLQJ1N7 KIYOAYH RTDYBHQ 1X22970W H7RYVDB 1FHB7HXI -18GCD6SK -1ALAQWH8 -1BU3DBN8 -1258606P
-O8GNTNO -IHW1Y2U 12M5UXO1 1CTH5F5X Z013ELL A5V0RX8 SS767OH TMLJ0UP 1BLJK27M -G5GKEWO -ZLIGERG
-2IGSX0W5 -1TFDVK89 -UH40LMG -1B9Z48HI -1LA4DYX1 -19THRV3Q P3TN3CA 1NGLYPHA 17V1H176 1UPJTRPM
WHN8PYF 2WT0PC2L -1VXE069R -1J78RZMO -252PEXM7 -1LORL8O4 -2KIIGPJR -1YUOOMB3 6PK7N3C 2S2HWTAP
THW8RYB 1L80X9OI 1EZZQZP5 VWDO75D -582SEAI -1S3B60AF -OQH7V5R -17VCV8FE -1QJ4RUMQ -1W2ORQ3O 13HM7GQH
2A589TOD 13TB186Z 2NPKFQ43 6IGYDHQ 17IAHO6X PF8BN42 1B7UHFEA -1I565EY8 -RCZBF3W -1LNC2FTS -NRQOEZT
-SZM22QI -DVT7ITS -SBGI620 4M9441U 358DDYML -1CB3ANQ9 YTMZRV3 -3ZGJURA 1086AY7D 13KQF5OX KDDB5HB
155V6C9W -R1MFLZM -O83NWEI -SE4E0U2 -VZYJOQ9 -1KLCL0X -294YNV2 K3BYFFF 10KQXZ6C VYE1AMR -34DY1ZD
VQ3A3CA V4Q0SXY 13JH1OR0 -MSZJMBZ -L909I1J -292WCKQ7 -1B84VGMC -GPP7I6H -1219SU8M -X9EX28Y -16QBWWN4
155TSOA1 1BEIRHHB 1097WYM0 1WHQPV71 11CPQAZT 1S9JX9BW -1I6X8YT6 -1ZFG1A7K -1UQFQ048 -1HF4PKG9
-1YC8VYSN -2EZG022D 1F0C3RHC 1MPUMP60 X18DRBL KGJ0LEY 15PBHE8X -3QIKXPA -NDR0W1Z -1FEUB8CL 296ZZTD
-194PFRLY -19ORPUCY -1DS1EJBP ZC7K3FO 1XS3VCPE 135Q30I7 211SP2W0 FU64JW4 1F1KNNH3 JPAX6YD XJRKI1D
-1ZFZC4XI -G3AYDM5 -1ILUJQH3 -GQMLHZ8 -SLRWULO -OEQ6LN6 -13KX11KH 6XFTL6J 26EHZWIL 3GK33WNR -T7LOHN5
NTKBQRY 6FSUAYY 9WPG5RX FS10311 FR6AKM9 TB5PIQH BFR7B80 13KMM7MX -J7LX71M -AI0IZKN -PJTLV3M
-14ELRAIB -LJKPJMO -SBYJI6E -2XN3R8J -93CXTWJ 7402ITN O7UFXHT RVQ9DE1 DWELORT AQ2DF98 AFU3P9T
P86QDTH -9P9XFOM -ARKDSTF -19NVFNUZ -HKTR8PQ -ILGKL6X -M5E3TD6 -VE9BBNX -RF73UU0 -3SP4JQ2 TVBJGS6
-15G96HH XTNTHQO NDB0WOU KLSRCVQ 7WTDS53 SX8BRVS -N1EEQ26 -UMTAUAZ -LU706HQ -TB7PIRU -1PXTVQ5N
-Y8FBBED -HP4TZH2 -OBR36YZ ESXQJEL NMWDVSU 6FPOGWT G9HQJ14 T9S2EH2 19S653CK GVZJRPB 1IRPVM17
-DL6P2Z2 -TFVSRPG -YJLBZYT -UJFE2BQ -1JS1QIFW -P8R676X -1AYZBAIA -14SFJ2SI 1CEBEJY 128JCHVI FGTP6BY
RDB3FST CQT064I NH4AZCO TBKIGSZ F755WOU 6MOWRHM -NS342FV -HPDW7F0 -JG3HOSQ -3UCCA1P -NC0T38U
-HKVXZCG -16EON283 BXQFKCY 1H2XMV0G HGMYB66 147S6FG5 AVV27U8 NFMY4QL U7YQNE7 KNBXX3R -QX1S01X
-5K24GSD -1E4GRUPQ -9OTKTRL -9JL3J9L -M1OUTJQ -DFPDOIM 1FIEKKF HET9EG7 T32H54G 77UGMR ZN2CR08
10LQLDMZ 187G273U 9X1L23E WTHLABE -918KXYI -HNV2OB3 -9FHR3PK -FB3T0YG -U0QG4J0 -8UYXGEP -LSLIQ6R
-2XZQV7W 1AYFK3UY 13MQPVBL 1M6UAFVG -1EZ4T9UG 1H12B0VF -R39UAV 11G2AQP8 8EDUK0U U49PXNO XQ24SVY
RVFP66O 1GNIL21K -1RSNWZWA -V6S38M0 -14VPG70L -11NGWPPY -13U38CVN -14SBNYP9 -BH1R93U -96CBQBB
QBZY9RO 18NGJ3RI 155ZNCPV -73II4O6 1332JL75 YA82ZC0 1DNSGLNO -HL690G3 -17790RAL -2A6E0INF -1I2FRRBU
-OZGIRPW -WDUX5AG -1KYV4NBQ -V59QPZB -JQB0STO QTLBCLU 1E7WFIK 1AG2LKMO 15296ZE1 17O4M1ET U8W50HB
161O0B78 -5MK7JT2 -17W5E140 -SAHZR72 -XC5N67D -21QB5AGF -1BQ7KMHJ -1MAJ8DOJ -TEOU692 1EGFIGSJ
1L24X6V2 WEDJ4D8 1RT2EOPP ZMCN38S 1HCHX8F3 SMTO6L6 22YNTF4Z -11WJ4AOX -1CQEV70R -26ZGQ7C6 -1KNDT96P
-1UONY0L2 -1OFPBTD0 -1OAQVMRD -2LJLKYN1 17PI563X 1GKIC9PE 11I1F28M TLOLZ4V L8TOENS 18SZ962X 15ZSVHOA
N9BS76V 1A1QGXV -1JXFGSDM -5056YP3 -11H2WRXD -1K9PT48 -12851JG3 -1AWWVK8G -1GY37YAL YSGI04K 2AKVSOYM
WIQXY7W 28KHHI95 BBMHO2G 1CBIL9R8 O9Y2J03 1CCZ7RHZ -1Q7QUOTW -LPUFY4R -1JSPTEXT -O49SOX2 -JTEO1OH
-QDH71LY -15SF4IF4 -CGM2T0R XYASUQ5 270A9O8S 6WDHMMC 15KNSITE V2ZYNS1 1UY7XSGH SO385TW 1EZETG57
-1H89CS2B -FVYNQ2J -HR9VVC2 -XQ26ANT -1NH72VWL -L35HY4W -V8M8FGR -DVHHCDR 207C7597 2BQ132H5 10OC644J
2L39971Y KQI7ZPP 10Y5VIZF 2CK390HD -GSWC3MX -9IHNA5R -9JSQ99Q 9YAAWNX -3DRZBAC VX0XZAI GHIDLYH
MECIB37 -IVPFNRG 1ABOKAK -1295KC7A J13ZJCG 72ICQWR -IQAZ7UX HQLG5CY UI987MK 4MXZUPO JE58KL7 FKKBW2V
TR8UUOK -BPM0JR5 42P1ZNL -LG59QLJ -9444XYB -6XXK40W -8UMTVWY -1J086S8W -EK9CEZ4 108B7C97 193K2867
-6QEAFOZ 1HGU5MA7 KIFBC8A 1NTPVUDE -1S3Z1OF5 -NQH51R4 -1AOD406Y -11AH1KQN -2CAZYJL8 -1Y3Y0LNQ
VQ0E7FY -SH3XB9L OCBQ84A -UIAGT4U 158OI2WU 4FDDVSX TH0OBOJ -BJ44FEO JGAZNTI 46OKE6X -HQV3F5G
-19ZNZLXY 8MC4FXW 79S1UN5 4J1JB46 TPAENTX CHOMEGS KPPRPFK 1GNBEODU I0F559S -BCB53XZ -8FIY3UV
-15F36X6G -7SRK1L2 -JVZ9WJ6 EGLKLZ -1CQOZBTI -B9GC9ZA 1MHXQXSW 1KUVOM22 HT9KP1Z 134PQOYC 3ELE6OCS
-1GPNV4HN 12CUFMEU 1P5MEAF XD4Q753 EDL4SQ0 120XG69F 1SH733EQ -1HLOESMB -12RGXHBT -YOMPGHA -190OTXPM
5WL1NMT -4WC12X4 DOUY2L8 16K5HWSE 1E2RF6KX -CW6AXJQ 1MCBBC51 OGT0P16 1GP2FQG5 -3WBGP3O -1BBJB41T
-2HYVV3VW -19AE4QA9 -T53M9A6 -I7J5YY9 -1SLL3GRC -QLE7MQ0 157AFLCU 1XG95405 UFE9BQN 1V10YKCA J01OXCR
24GFJGUM -18X6S8A1 -XCUPV2N -2201PEXQ -1MQUZWC1 -28BXC85T -314XMYT5 1AAFBBX3 FSVNQ5B TVWKU3N KJGCEEF
1KI6Q74P CWO9W8U Y15F280 -QAOWBUE -15GNYQ0 -UP7G4CS -1AKG7CHM -1MOD02MC RNTD5XB 1QZ1C1CA 11LJPEFX
1T755W8D E6CJ99H 12WAF90H 1D1UG512 1CUL91Z1 -1FBAM3CW -NDFH8Q6 -1GSL2CPE -MED9IJK -JLN7SXD -UZ3V7CF
-14NRHNX0 -OIGEDB1 23FN0NDV 285ZYCFW 18STV022 2CV2UTHG 16W8383K 33LUNLH1 1P38DSJD -1MYO25NV -3MECNFL
-1297JUC6 -RW9T1NT -19CQ5132 -1WX12KNR 24EMY0PC 1B1E418D 19MXTJZ1 1QKU3F2I 6DFTRAQ FR1C0YK -NA678ZU
-1GEAX6OJ -1N5UUHTA 3HBXOKJ -1NDCYK3L -11L5QHPX -1O90H9BS AFEV9Y0 1EO3E8PA 2JUXYQAF 1LRVZRFW
11WU0NOX W361GDP 2A2ODOZJ W94JLFJ -1S6TXY5W -26W5Z8H0 -WWL46EW -22BG4QBA -12LLCBSC -2V171WTB
1GF3PNXQ 19BJHQ0A 2P6U9HEF 1ZPSLV8C 2GAFVJT2 3L6IPXRE -1I0S6XJ7 -V0TKE88 -152W513E -TFI5XC5
-1RE6YSSX -YWQ5Y63 -RGFTJH3 1JQG4KS2 -C3VPVL WKLE5OV 1PRC9G67 1ZHT88G3 -11I36ZPU -2CMIV1RK -X279RQR
-2LHQX5WU -B6DCWPX -1FBGQCTS -1A421NW8 -1R14M60J 1J3EI8QP QTZ7QUH 225VKQBA VJVS1ON M4I2Y04 YFIR5WA
1HGHQLPC PDVA5M1 -2IKJC1ZA -2KFYBQN5 -1BPLK5D1 -2UJOQZS7 -1U107665 -35DEW86V 3SVOX8QK QTLJFYW
-SGV1HXI -2ZWEK2W -EEL5AFA -TDJM82E -AWPM72Q -MHL735M FQ44S9Z EUIS7A1 KYQXYZP Q8P7LI8 7H3R8T7
80XPIGE -DBGWIUF -NP2WM9H -M26TQO7 -6ND4X98 -I4ZSOZH -IMRZAH8 -PBBH26T DJ5LONK JAWKCQO 16X12AAF
PVRVTYV GOGZPON REQR7GF UCMWTUR NG3D3GR -U3M30YM -Q7G1JWD -I9MZFHK -WSAZJ4E -KG4RGC4 -1AJB6W3N
TV8MEK8 T5UHUA2 17IPNFAN Y135EQJ 104JBUIT 18K7Q32Z -KEGVBFT -TT43A40 -FYGFEEH -JLPB2UP -N9564PF
-FW4IFTC 7U8IJ6I 15XIA4H4 2ZB6DOD H0Q1SGV JJWIJFO 11VFRULO -JG3CKFG -1AG8P3DN -HT3ROE1 -17CKJ9WE
-722DTU4 -XCMO0DE -ECLNTH0 -O00J9MF T4W6PTS 3178JD1 13EG9CMK AQFM9VP H8AAYDB F3CBJPS MLYFGG4
-16T4GT8 -19WYQH4D -1FKPU0VI -QPXB0G0 -1816HAFL -WV3TNOK -13LWDVFQ 1EOLYUDV Y5X8DR1 15W79GVQ
-15CGMXCA -35QUPCH -QHJVF93 -CJL1D4H -NIPC6B6 -18CN0C1E -ECFZQP4 -17DHC7ZF 13BL1LEA NI8EPR3 WNX5DDK
XMK2T4N VDDXRZ8 S90CVYN EZXEPCW 6IZOGAH -NR2PRE7 -YVJKL9P -S0ML375 2N94T79 -NPCZSPG -QL4L2EF
-113QLP0K G8JCC66 W2VFCTB 1TV3PD44 1A7H793Z LXNEZ3X YKMLKAE ZX4OCF8 Y1BQHOW FSVZ3NO -RIZ5ASN
-82RJJU8 -U19ZEBS -WBAX4VG -V86J8TE -LWI1TNU -T9LR4N5 EDC3DGV SXSXK7S PGT87NS VW34JT4 1NVGKTN7
1AESSHN6 13CVI2EC T5IBS99 -VCVUH27 -191VGNOE -UPJ2BX1 -1DWGTGE7 -TKJU4WA -1DCUWYTO -NAS9MS0
-1UIT4JKJ 13OEVOF4 1FNWXDMS 1JIR7KU6 1BX6G06E 19JON1TJ 1ANFU2YB 1R2MGY67 1NIUIJ3O -P3U9CNT -1RP0CNMG
-RQEEQSU -XB8XZNE -FXXRCT3 -14Y6AA53 -Z9MIZ2E -GAQ4KBG DZOBN2C 1AR38545 GI0PE6J WEC4W6D F0Q6CAP
YI24Y53 13W9RJJ5 194SOR7A -QZ6EO8C -229MZQN9 -UN5V0D2 -1Q4X1ITG -D0GFNFY -11IY6DK3 -GKJP9R1 -US2UAOU
1IDC04OT IM6ERCO 17T86N0G EGU7YVH HIFAKE9 C3L05CE TBKELY2 -2C5KX1Q -TDFYZNG -1V2MJ8ON -5BKSOCY
-104BD3V4 -SXU3IBW -1NNODA8F -H06TALL -10SFTQAA 1647JM1S F3S4T8N IB4PD77 Q31K77G 19PGH2OZ FOX9G6I
FLXF4V3 WZSKXC -1W2UMSFV -1YPY6QWW -11SV5QN6 -1TP17J55 -Y458KB2 -1OHZY5LB -V28572U -1S9WU7UD
2009NJJH 103O7Y8Q 1OZ2YKTA EO2X1CQ -EBU4UY7 -7WL1COA -BD2J3L8 DNLTQH -8ZODX9E -ER01WZO -1AFNK53
-GAA1CON F1ZG3C2 IJ9RP2J BEGVO0E 3PCEQIO 9CX3LKB 42JLG4X 4M70NU8 5CHAISN -DCTX79W -B1WDSCC -9RFZVWZ
-50LQFA2 -A41KBTK -3DRFWSL -8BEJS1H 7005P2G 8Y91XZO TPLIFS7 HLIT1IL 902EBHJ 9DGM6G1 77XCXNX 867WPIC
-1VD1JMW -7K4288Y 815Z5SW -8L0PCQY -AXGV8MN -4XFP8J0 -9WN19CK -CXE7PX6 304QI96 EDVVQQX 2O79VYY
E80DL8Z RX7ONA0 CRUKSOQ 4MEYJHX FY61JNZ -P7CTC0 -CBXRCXA -C62D51V -IXC458O -J6A667K -ALFZ1IG
-4AGS48Q -GVO0H0N 7NKAEJY FEI30EL 9I105YF AKBUVDE OAG6YY3 CJNL9UF E6XWO4T HHI1U10 -3EOA8AK -R5EOB2I
-7K70621 -CC0L32Z -6OF3TV5 -BPH02E4 -9GY34WN -3LARWT0 3OELYCX D0PU0TQ 3K4ME9E J5XHC5Z 4BLBG19
D2ACFFG BUVXLUR DBWRI72 -AJIBHDV -KCOTB5Y -B9YVBQ1 -S7TNJCA -4A5B409 -AWQ5EGL 11I40LL -E7OQIZE
CZ253Y4 5AQFYJI CC4K5RO 84GOMN0 7YSSBXV GNZVMG2 -1P2NBBW -6ZMTL7 -770P0FG -R938EDT -27V829O -9GXAZUE
-I6331PC -C0IAUT5 -353U6Y0 -9FEU3YD MW6L6GZ 81AFYNP 521VI5E -4WDMKR9 AV9LZ6R XORBGK CJALA3T -49HU9NG
-N5Q1G6G -NYM262P -BHY5QV8 -KB2GT71 -B0VD0ZB -K3630DV -4WPQ041 -JX6VJVJ LEWS5ZA A3NDUBK DG83SIX
FUBLKXO 1GZBG3AW K0NAF50 18AE5HB S3WKLCG -1665ZDZH -LHVD2U5 -FY98KVL -1R0C0F5N JAILFNZ -MPUV1XA
O1720P7 JQT8QSI PLJUZ04 7HAC670 QL1NKLI AXM8WAY -167LP7IM -H0312J2 -1I9OA2R -BWOFX94 29FE75A
-4FZCFVN -FNGCWH6 MU5SYVY KB6HLNE 1GJRT4P7 YXDEKV5 ELRPNH8 1DZRKQ9R -HLRR5S6 13G66TJ4 K7NX788
-EV927UN -18MY6SGU -HNXEG3H -G2UZSO1 -12SB02OL 8QA8QUQ WZ2MIBA Q64CL1Z PMY9BZF 8X103X3 -11EEXBD
JQCOUS4 -2P9DSRNA -9F0X22N -15FE15BA -HO6ZCU6 -MIJ764Q YVK9FKI 1CZVW19D QBOGPPQ 124XO1MA XSKDDLC
QG6F7QL -M5P9T5A -1PBYE3Z7 -WPRJ1YA -1LGYHN04 13BY4KU -TAGUP4P 7LZFCKL -7V8KYV0 TQ3Y9RW CR7RTZP
XR5V2XA 6MHH1VF FBGI8W7 LFP8S9 6F5YG -U7IEVIU -1DR7ZJVI -SJLLTBY -Q1P8KK7 -HJVD5VZ -3N166NF -805DX3Q
BTLBBMY KMBQ6X3 P70XCLU ELE6UGX 20TD75VY -HIEWR7G JOZQ1LQ 4J1S1QQ BPEDQL2 E6I9ML2 31U508E JJTK8RT
-MZ4H8ML -D5SN017 -CCJR8O6 -9WMHS5F -5ATRL95 -3HQMAFJ D4TQO9Y BZ3JRA2 A84H4TC -15ISZ5Y B7RA8ZT
6NRNP4C EEHSMIG -6P26DM4 -ECLU5P2 -SPTCDBI -GQ7TC14 -82WWRZP -FFNSGLV -7Q8UZIZ -C93HJGM 52YLJS7
FUPGTIZ FAR6OW0 GJ84EMU 8DS3YDV GJFY17M -398501G -F6N8RZY -KQH4Q4R -H2DYR17 -7IDCUA0 -NCGG4W6
89GX0HZ MUGE79L 7TRI965 DLDKAUA APDJZS0 826XM7F -1PBOC9V -IMM0D8F -2LHY5VI -FTOIXTP -ANUK1NG
-G9YZ0YJ A17CN9G S947OZ0 DDGOSHO QWWNA72 3XL0A2L FFX2KH8 3IV2DVE CRW4EI4 -I92FLZF -5VCA0BG -I0L5602
-75ZW4EZ -6OXORRX -95NQLT0 -944TJML UQ23RE L3CETH0 N2AUJ4Q CUDB4LA N9KXJZM 7QEQBNI KLPCBFQ -PJEAGYP
-CZ1CRBR -GONWMIM -7MWZBFG -HY56KKG AK5T5US
"""),
    (1, 2, """
DOXNIIE -54GC1R2 W6V9XFV -7YMDWPF 4IIXHNR HGYFCFF -5UQY1VJ -18ROQS7 2ASHJPI MJE3YV4 -1H24A4R 313NLUR
-J78EO8 IKXSN1 MM02Y1H -BD7ZOM6 BROKKUK BMFG0OD BPDX9YQ -20NXT9D RBGCMDX -WKICUX 9RYA861 8KHWAER
563FQYP 1TU4XJO B2TJXVP OU6IQRD -3G2U5YE 2LIAQNE 1X1M20Y 48GOHK1 -6ZX6M3Q 35M6G36 -4GGXACS D8QU2BD
-G83DCUS -7WYJT0 7FWPJG9 A6G2076 2LYQR5B DNJQQML -1P4VIRA 6QY863A UDY3UY1 9CL587Q -EPU5O0A -JHHSRE9
15NZBUT 4Q1VPW2 -GLN0VXW -934T2TE -48JRGAM -8GHLPW0 137HVLHL 45K3M38 -8BDT1QW -DY8VHXT -7MXNIRN
5AV0MTM -FYJQPUX -FCKR0HW -5XJ7ZRN -9L08CJP M02N3ER S5U6SRV 6R4FNPS -2K0OAUV -2LFKS0H -PYUUXO
-85V8I1G -A31024W -41V6JGO 1NB4HKU -BJRYUB9 1GS4TJA 4QO873G JS6TEZ2 2GHLAIO -9V9OKB0 -A4Q5C9L
-H67TI7E -PRFHR7K -H4H6643 -JNQ6B0V 4F82WFG -59YYI4O -1KJ28YM CC0BZUZ BWU60MF 20X409CO J2P6O7Q
-GXM6XKH -AN076DQ -GHGTOQ2 -CR2CMGH -LCO3NL7 -HM59VLX 27RWLC1 -INXGFM3 7689LUT 4RIKM17 DE06BPU
OQU7Y4E 1IH6ESW5 5NTTUFR -4ANYT1E -GJWT77T -61WG53B 1ZODCLU -8B07C3I -73CK4YB -9PPGSYL -8O794FH
MC5OTEA MKKM4TD 1C3051R 5XBBPW2 1Z6MI33 104I22JX 2HUUSBX -E10J0UB -383WP4I -DSAT3P -8EX62S -6EVXRS0
9T5B4A -3TTJ6UI -88O4YE AD5D0H0 3NA0730 -2SD9624 24WQSKD 5EES5AG 2IIJPXY CAAAV4E I6ISCV -18F6OBY
-ZXNG61 1R26MX3 2UUY45Q -5YVKKX7 8KOBHR 5CZ1B6B AUYWTTE -2MEV0NJ 6ZNOUNP -BUM1R42 896KFGS -JGQ5Y5
54OL1Y9 -NBKT21D -AB189DF AZ21ZC2 -AAIUKJ7 -5663MST -BIYNM5T -3V7B3DG 6L657Y 6M40LGY 40BUBRQ 358WTXJ
BO4D6XK HUO01H1 D91I9MI AZOQBLZ -GH37W28 2AFNER2G -1WA1TOZ 26U4K3G 3GX2A2U -2J70O4 62JIOF 9DF3LQ
PFDLU7 3Z8AXTE -1D543YL -1PR2IIY PSBEER 3CRJBWT -2SH3ILC -37LHZRC -2QFZTTU -43RGX28 -EGOXJRW 8VHSKVH
8C4GPF4 -N6O8OQG -DIOZEGQ -BFEMADD -48SQQUE -FZ2IU9Q -IISNMAK -9AIJHE -2YH9IKL CV97R4Q AJL6KJ3
-2SB5QPI NZVIAVX X2NAW4E 7EJX50D CMLRYED -3FYX7Z9 T9DWDHC -7ZYLX50 16PD72L3 SCHY7J BC4XV02 5ZG3C5L
G2B8527 -6OOVKWG CITE3V9 FYCVA2G 5MYWK4T 3BHWBQ -2S5BX1U -HD1J3CM 4BQYTNT -JQ436VO -BPSOZYO -8XK2E73
-5H33EW6 -9U5AK80 -KT9WLQ REVV0V -LM9MGHC 10JEN7O5 -D97RSY -7LN30SO 1QD14FU -705BPIO -5ILENWQ
-8BMU027 A25PUG 38C8D32 -1J2AN9E -1K31U0W -13D6HY8 1AWFT5W I7AHJKQ 4KNC3NI -9F8S1S3 4GAPS4Z 23RF2MU
-DW2SRXX 3S7IKC9 2HUXEXP -FCM4P88 162PXDAF -68OQ8H1 -ABMDBRP -443ZLHU 5JSDAB5 HXL0D1 348790W
-DW79EPJ 31N9EX0 EW5JFQK 2HXO8L 2QOXNT3 -7WQDSGH 67182HP 4H6A1WS -5QGZ7Z 62ZQAGN -SVE2U5 X0WDBI2
-9P6QXPC MOGO2QV -9UO7ZNB -9ON3IJ0 10P4GHH8 -3TUJ28M -CS2S4BY -GG24ZQ1 -AJCD9AY -BIPOZAZ -HMLW150
-1776A7OA 56WSY7T C68DRIN 2KC2URX K6NM9FT 663SHY4 1M3M0AXG TGFW83R CP0B7BW -2G6INF1 1NRJ6TC 1FNYN981
-8TXN6PN 13IW57DW -SCGWSS6 -3E7AT97 143WG032 3FZ82T9K 6MOK620 -1F5Q7FH 10ECC16 1Q93KWK GWJX6PQ
-2LFHZDW -DZWEB00 -FYIAADR 18QDRUP -DUEDMHA 1YHAPEQ -HEHK9XU -MDLA5 -9HP4MR5 -AHL5L1N 9N302ZB
8CL22IP -ACI3UWR -TKWUMDC -B4FZ9WF 5ZDT27 BTT5ZRB IL8ZY03 KD2A9PG H3WEQTC AVU9ZXG -O4YQLF JZLQ8YT
-AXBA0YK -C4WB1K7 -9TFAVVU -12GBX949 -VOMG7U2 -9IN9YU0 -3V7WYHP 2SKV2LU -852GWMF 31TSPA8 -K6WO9N6
626QBJJ -2GYQV9Y -Q8LKD8 -T08EMMI 19AZ283 1R3V9ID7 3XNWH6R 4VH1MGH 30Y8RXI -8WY1Y3N -7SQNNUB 3NXM48U
7NV5FTS -6HFZNNX -CRPZSMW -3Y7A7CF -ATG2J 1BCWAFQ 74LXPLS ZCB6DV 8OEQI7D -1XT1DJZ -8LPQ7VX 1QM6DLW
-5FLMTBC 2X1XJES -5120U3C -HZI5I0C -JLOIO0E -DKTTMAW T1N5VXL -2JS67V1 88LMUJB A1PH26J FI2FK0 ALJ4TCA
8VQAY5C 5SBAYO6 4SGW2P3 3DTPA3A -9UO0ZRL -D5UY2OJ -9LQGCQ5 -Q51DTEE -3U3QJO4 -JZ5PJ8Y -5ENFTXL
-5882TA6 -LZDDCQV 3OJIRMJ -5R85PGH 4VWCVXW G6ZSFM -1QBODCW -K16ED2K CE8F7HA 90BEB4G -58E6VMZ WWZBOIQ
F53W50Z -A4VI61O -8ZQKEFB -CA12UZ2 98OA13T -LQ0YNFT -2E7HKU4 -76K3K7Y -EYEF0Z5 DSQGRQL 9DH5PHD
4LYZ1LY -9DRNLS4 OC3JOLV 6V88XIC 8AFQXYP -9NKPOQP 5GZ5JAR -26EL0XJ GD4ZC7P -CAZYDF6 194WI7U -1YCAUEF
-408P2K4 5IUWSHW -FZDQA7I -1RVN2DB 4S6Z07B 18A9A6MC 1ZE6C4Y 10H8IN1 2HEW87I -4OZI3IG -29UOLIV H71WQ4
-REEP3N -3T128PT -B438CKH 2CPNKUU 6EYHSFO 2AXOHNJ 207EW4S IXQ0J1 4DIMZM2 -10Y784W 37NBCQ1 -4VX4H6W
2YTD74V -30XCJEC 1Z4S59G -6NZHW4X -7WTDAXW -7H684JO -3F1IAS -9KR3AHT EDAS323 -1ZV88CH -5TPNP77
H3ZSV7F I44YLK OKCY5Z3 ARKIDYF -FCTY0MK 92F45XR 1S667LZ IYL005V -APYFAB9 -ACKCBI5 -527I4C1 -1MXMKSM
-56EBRPG -9LXBF9L -J6HNSQU -1SDZQA5 -5WL3PTY AS18IFF -1TJIZZW9 6FCKO2R -WSUGT92 4GO1H2C 5G0NUH8
-140SEHSA -1M0733ZB FGL86PD 145J7MV NYY88KD 444SP8X -5R9DL42 FRZB3X6 2J5BG27D -HPXJ8E 636YLMD
62A8F4Z 8SZY6U0 54JIQOY 58EL36Y IYDOT81 -YQ4GB7 -2WQE47I -4CFWSA -5274AL9 3ZPID08 -LM7TM5D -J5YKU6P
-4612GJN -4HC7LO 4BVAYX3 -SQ584GT 72MZJ4E -OHQRCO6 CQ1NKAS 1RK5CRP -K53H2I9 -1JKKWUNJ 9STQ0RH
HD7SL3T 4VC7H74 1AMO523 DUP5D2 -1K1A6O R3K3A4Z YI2PAUX -8A47F71 -35HXSHR -8HOMY81 -A536MKK -23U72QT
2OASPXG TNZ9ZG 61CDY3Y GPUI743 7H1CDX8 -45NNTWL 7A4ZCC9 3YX69R4 4Q0GHV0 -4O57QNF EBEY6RG 3PS1T64
AAQDO0S -CUKGA7A -954F4IT 4CNNC92 -4IHN160 -2HLOOL4 76DJWQ -969FYE6 BFA733L 55HIQM7 -ADNSLGL 3RHNQTY
5R0NM0K 5X29M1 -HLZ19F 47PG0ER -77GJH1Z 2U796MR -2PW59EH 6CXV1G9 -9E4QHRN -2WRRQK0 -5DLLAON G6UHDAV
-YSZLPL3 5LEC3GN -58FPFNK -ABZ41DI 2UEPWFC -9KXZE09 -6C1VVET -4GG457W -5QRY2IJ BUCW7WG 9GOMOKR
-9S855F9 8BFYN9J NPLSASB 2TIW9TO -5SLQCLH 1AYE3XR1 -77Y7CSL -A94WSRE -31VTEDB -FMPN00J 25T9RRX
XPS4XN -2ZRBHSN PH86NPA EU54AEQ 9JOTK7W -11ZQGYH AOXDPGX MZ65BQZ -N8O978Q 78EW7QC 97LAZD6 10BE0JRV
-8AJY6CJ -592L6MU UVMKYY -1LU06LX -M62DYRD -J2MBVDL 61LYNG1 T3UQGQ EUSCWGG -1F6QD8 -9NFDS7N -78JXQAX
29ZL3UF 3HL19UQ -1ENONO0 -3GQE4C7 -9SECEUI -H7P80G 19OL5LS A809KW9 -J0U1TI 8KW2USM -366E8S3 -56M0RIV
BHUWRSA -7335GME -2VK0HOT 3SSIHY2 -75INCLH 5QJIMTO CASD5HF 3R72NJ4 -DN4C9D6 39Y5HYQ -9UP2VMB
-16AMTZ0 -G5SQCA 21KH59C -72P0U27 4LD519W -7IBUUXE -3Y8NON3 11XT3FU3 -DCX2JUR 50YGQ1U 1WQZ823
HSVIW8S -5ROZOSJ ILNYGYC -32GP99R DTSSTQ5 LYHOIMA -B51HS82 -BGWCJCK -5HDNZED 2E7S0MB -H085YW5
-9XZBO38 -7NGH5NM CQGQBUN -A7P1K -39Y4AYV 9QHNQLY -45CARI1 IH2UF4N LSH542A FTDCKP8 -DM8UXQF 4DGI69M
-OLMZ8FF -AOIYT2Q -Y4EYTNI -7I9P1X4 -44BLIX5 -1O73OWB 15V3473Z 1BIN1N1 -HV5K1UY 5ZHL5YC -69K88KS
-J5IQ1XW -2FTL0BQ -4PLGH7R 9IIJR2H 1WSJPKZ -451U288 -4QC929D 3606KID M6N1RNV LES0SAN -ACTCSWJ
8IB4218 WQTXDY SGCK5R 3MHI5DM DXKPA3K -7AP43A0 J6V95AX L2EJ6V 2A29BYX 1CCN1CB -EMYTO0J 2FSL8NC
-RRPD1P 2W58WWP -141IXGJ -A5L4C4N -2KXHMYH FIJUAIM -VQAC5A 8MTMROD -30YI9H7 -2DXALTS 19NUUWE2
-66KI1IL -279CMV9 -1WSD6J7 7TKN4LX -58F3WIJ -1DYBVX -B9XI0QG 8BGPOL6 C59BQDH 4EOGY4B C7NX00 MVEPJL
AS8TMVX -1SVSB7O -1GHF0EB -4954V85 6QUWGRM 3DIIGA 1EEV0W2 OJU0EH 3ZHIMF6 264O30 139KVTM KDQXH4H
-CTYRCPD -10233E4 -30SLYDR -1XHVR0V -EO4D57N -18LZEIO -53S9L6O -7FRSCD9 1QIJF8 8RW5S63 ZLD67J
-DNZ6FPH BOXUTLJ -1B8QV9W WZ244HY -FV9TW84 -1JTCFHR 911EN9O -2LWGG7P 8PXM7ZT 912IDDA -AXBOOX6 NR0OPR
IAMG20R -CQEAV86 10AFRGG -8GC0DYM 3AUZXSY -BGB0SZY -9D7OSYO -68VOZV8 D83CGWW -HMF4O3L 58UKSBU
11L152Q -JIK6003 8KUDF45 BESVJS6 POW33Y0 -89S9DA8 DF5RBBE -86D5FZT FNP91SF -BE2NC5Y -2ANMLVQ
-5I1ZDFP -BEJYN9F -2THE51N HYZ2KIE FXE6F75 -FZZUTM7 GUMA6KK -3FBUWU0 66F497H 1MIOLQ7H CROUP3K
IM6G09N KKGDXEE NPE0SSW -7WB2JA6 -3ER68FB -9NK3HLF -1LS2JUVW -OHKG5PT -4U9ZR6L -3NT89S0 -1CCDV4A
-MEKOSF6 -OVRBSDR -75GIQ2E -1MTG3Y0X SB2M7ZM K9AIHUS 4RDU670 2GS8IKB 8BL8TVX KMDUU49 -B8X7XZ4
-5CVUKM8 -QAJX676 -CSMDFT5 -9TCTOZ3 6N0L5EO 2PAWO4J 41B0G5B 3ZMLO6E A1OKP8I 6YCH5AL 6IYQVJB -2CE20IJ
-65QN9P7 -ARBMJFU -BURJ1ME -3O55FRF -MLH9VAN 3CTMLDZ -7T68GW3 -55KN4L7 -9YLW12G -1UX5BTE -181HDN9
-1V84GSB 7HHLKNB -CRB464Y -3BBIHPL -P1L4KFI 9JJCW5Z K01YTMQ 536P2P2 BS3880W 19HWYA1 2SRL057 5L743RT
65L1N4K -HYZDX8I -55DQBTY -3KBBEZD -7K2LPMC -1EHMRO5 -F97F2OI -44JRM99 -3TI0AKH TJB1JFX 14L86QH3
-9SOI9OK -5WH8EYV -NLATET6 20A35JY -71QDYWV FNVA5H7 7FMO26E G8Z3TJR 5ZD206F 8HP2N4D F09ZZ3 63IBTKJ
6G6X3XN -CDK40ZO -9DNWCBK -3OM5BL0 -BULIA5K FOFJ0N0 -8I93O8 HNMIJOF 6IRSBR1 -F0XABCW -34EYHFM
-3F8HZLO -2WLBXB1 -OH5ZGEX 7H6M42E 5DEV3K9 -8JYLN0Y -601Y83M 3NCQX5F -1Q2PNWB -4DYF3J2 3YBKC7D
26D17J7 2II66XZ C0EQC3E -5GHTGI0 -4QSE04L -53S31CU 8CSV9I8 -2HLBTSK 971RAP6 -6CZGYHW 5A4NDWS
-3SIFUDJ 70994GU 64OAG5 IPBOCW4 -7LAM9O -8HPSHCN 5WWBT84 4JJG868 -CZSRNQ4 6SZ070 93VCP43 -DM183A4
-6QN3H1N 1JSKW5L 85C49IQ -GS00148 -UZNGH3 -3AX6H71 -1USJMAU DNO9WYM -26ZVZEX -E79FXY3 -36TRT6C
-8M7SSRY BBVVDAN YUDXVIJ DSGPBXV -152SPRA -AM9F3WZ -BCHZJUZ 4NCEWQX -GXNEVBK 2UHGCSL -C42HC2Z
-ONA1W06 FMJ5NIX CQ0TFIM 4SVCSWW -WOZLDD E7EU605 D4MRKQJ 6KSWAME BP9V0VH -3DCP94S 8AJEEHY -40R60T6
16OX9BX -3O0XCNX 2BJFMLF -J4VNXWT -LD7PQQ -4JC7UR4 JHXTGXH 5U4R1IL 31YDKI0 -57ZGCNN -A15QW2J C606U1F
-O607LMO -7R7CBTM -J12T8GF -HJE8WJO -5WHPIUN 7QPD7KL 16X3M2S6 850NEQG -81JUWT9 -8MB5C4W -4GYW861
-37TD2BA -FT31EG1 -8ZE3IMP -132ECA4 -7PWXONF DADGIWA AY94M9G AATWZKO AT8NN8S FC4XLEC A5CG04C 24P2JKP
-3MSQMMZ ELUO28N -1LF2AQT 9AYLLDE -HGQY0I -54INCL8 XMR87U JOEF8H0 -60EWZ0I -G13IY4P -175AQV8
-90ZZAZR DYSGERR HMLZJ3 -AAIC3Y8 -6XQV12O 5SNLN0M -783GSQS 9TQ7GR 2XUYA5P -7XXOZNU 2B142WS 3D24I25
-CK3P82V -B4BQDKV -9TJS97M 9UTHMYQ PYVTD7 96DOY7A JL630SP 6WOVW65 N56G6B 3PKD64B -8D7FECT 3JL248F
-BE0FZNC 6286LUM -DSJ7E6K -IZX9GNM JZ4YN1 3UZ4MBB 1RUNFE6 V3EFPR 2Z7GW6P -1700R7V 9R59NAY -75O0NFK
68VQO7N -7ZCMWIT -17JOJMY -5CQ8LKS 7PRAKTJ -3XGTJG0 -GO9N4Z1 HYQ7UEZ -BNKTPEF 8MP1EJ3 -9HRLYKG
BX9VHQY AGJ56IV PAWV3KH 3YO9CCG 9U36R5F -BUSM5RA -GU4CHMX DQDKZPU -TG7Z7GV -A7KBMIG -JPP850E
-EVZ3M3E 5MMUSK7 6B0MFUN K3EKELX -1Z548PE O3H58CN -21XR29I 1XHCARL6 817GWL1 -5GPZE54 -38Q0TAY JJUCCS
-70V8TVU -2QZ4E4K B2X5ZR0 -47Z8SY2 -B35UIQL 6ZJ2OE4 -DSWKI7 57ZYV60 -2SW3YPN 8WJIEW4 7MAFDYZ 7KDY4EX
-2MFQNID 4W0QPO4 -TQ6Z14 2PBKV5N 6WF6MW5 -5V5KJ9H -9JHZ1JP -RSR2KXG 5NY8DLJ -CQIV3J5 CW4WXIZ
-8HBIJZ9 A9P7MIS 3IAZDG4 60A2XTF DPFRL9T 3389AQO 3SZ5VCQ -7YF3S1G -MRLNW0 -GMLZGS5 9SM9CUH -1WW7AET
-TQWF400 718T22W KCDG39 9A06Z21 4X33ZZQ 72U2A36 5I77B89 -TPP5O3 YOZ0YO8 -7RH56ER -B92WNWX -95P5PY6
-CD389TP -4F5Q0T4 82IX6RJ -CI2JEC 3D2C4AZ EIWF00H 23SNAOF 69EC71G CJ6GMO3 -1SOVB4A 4PP48MR U5ABUMP
-GF7DQIA -AORR93B 7E5NO5G -2BRN4QP -D6RH4MC 51Z3WMN 1K8MGHE 1O8W12P 10K2NDE CXPDSY5 -C676AMG
-CIK24A5 7OY0EGB CRJ9EW -6UMWOUI 3PD2J5O -LFWGEFC -4JNLNR3 48K3506 -LMUHT50 -CRZ4KJE -K793DCB
9OSEALN -4UJ0CQN D6557T1 9EDP24C KUSJ1A1 VIF1H7C PLH1H9H 29FUXEP 4E58O61 3VTPI2G DKPJ40G 2BDWX43
BAOJCZC 2ITW82P BE99IEJ 40DDGHY VIKKDB4 -7TUK987 -F0KOA3C -76L8GB1 -EQAGJ2V -9VTPFL3 2GZVR9Z
-P555YNE -8KMGPB2 GNRMB60 -AJOSAL4 -ASWQFK -5O7Q6KY 23TEMAJ OFD7FNO H8HW9WS Z5R9OV -XKY277D -IEPC41M
6E08QS8 5DCCCRL 86IULC AH5GGGS -44J5ZV1 -19KH2GO 35J6JTF 21Z3LKER 7QPSG51 CO7JGVP 8X5ML4B 1CCI5VR
-3J1RSOU -62V494B -G4AWYGO -6B06UF6 -1MUFW4B 9HJVRA1 -7X1K0T7 4DP0U7U BMT7CP6 7QOHMXD GUYMMT3
20OG2R5 -EOAJD4Y -AOGDA8Z -3HRGNCV -88LKGBG 85PQ0V0 -D5KKK3G 5KE8XX5 9QNVMT -23U9M94 DSN2UQV
-4TEW87W -1KDSRIE -BDCX8A7 -38PUH1P -88DXS5B HPJ5TWC JHQGSU CGEGL6Y J4VJQU IGDZXRE -2E6TA93 6QN8BCH
AUVN4MA -7HEB2DU -9FY7857 -9WK2BPR -7YPVAKJ -DA7SDDY -51D5MLF -AAAL93U -2ABI0J4 753Z2NS -1E9Z7P5
-84F929A GG4HWB3 -MGIZ7CO DYEF5LP I11M1MR -4SF68I4 2MYY73Z -4NM7KI9 70LST16 -P0SZD3P 475CY4C
-7OWI23B -CQ6KAMN -CA20R8E -UTYX07 -XHP84O 3HKVCF7 Q6AL6PS -IA6VF70 6R2Z5Z4 6WINVT0 92WJGWU AD5MQP6
-AIW2QHS -CXDNHL9 -7Z9GCAS -845N4KO -9FPWE9C -GPXZCA5 -W8DROT -BT9IFVS BY88Z0M 1KKUZI4L 9SC7AJA
76QIYD0 DLKCO56 7C88QEC -I17ZRL1 -4MZKBLI -2LE9K5X -AHJH91K -6SPJ1EQ 25L89ZZ -4F2TBZT -6ATYQI1
-2LAK8QD ANJ1FRO 5C4WEJR -6ZBO9EC -662T0LR 1TZNN6M 3Z8M08 -QWYMGM -JUX611 5DYD4QN Z27CDP C271M7E
-QQ9K3F -8ORFX53 -BQINPC4 2HSQLXM -HNBWYAN 7H6C0XD -GXZ187M FPGNISX 2OMTPZJ F2L2T3E -4Q75LZS T2QYWNK
-3GPN7RN DFRTUGF QM3J6KD -C1EOW05 -9KX471X -8HSQPBY 22W0FDW -RWUP81A 1GV9WKT -I6XH7UL ELZVD5S
-CNR9LKY 3WKATOI -I3B5SAO BX0XRW9 -9ZPUR5T 5Z2RUFW E0GASIR -LD1AAPV UMFWELD -4NN67VH I8PGM9
-16CX8OLH -6Q1H9IL -6TKOPFI -14O56S5 -G4DYOIQ 5HD0DPW CTU1G8Q S6XO28 171AC5MJ -A6MNWV0 JB9YX5U
NK9VWE0 U75G1D 3KV2RWD -TLVCDEW -6TVD3JA -ZJS69TH -DZ98XO1 -15SPCREK -LXMQRIN -1I59YBX S0XN81
ILOCIX6 UUQQFJN D3E4AWU 2BI7Q2GD -61VQP0E 5FY6COY -1BK9HVI E00W5K9 -5IO5D1K 9X5Z2B9 -8K97TFT C210G9W
9MAX7F0 -6G6PL46 -63VQP19 WH0OBB 2TAUEM9 -2A3SHOE -BW535B6 -5OH5G5F DANW8MH -1SUHRUL 1MANPT3 6O5NWMH
-222EVFP F7OQ1P9 MV4ZTRH 688HV8E -E48E65K 40R2TTG -GR6OZRT -63C35HV -T3KL4IN -9XD423O -3P7JMRM
-1GDJQ78 R3832ET -2M9E5G5 C81OUEI 6GEUY5O G4DFCE 1SMFLLZ -BCF50AD -5WBHSCC -EF202FV -BNZPSTL E5UYT22
HLEAP3S M2I96CM XGEPT2J 5MJ3I11 EIXTHKG 35CT6ES -2VOMCCK 4WSV8K0 1VE1GAW -I9821SH E20K2SD -5C29NWT
-COQWFD7 -6SUZIQA 7H5OULQ -8ANQ3VQ 8GJL6KP -7T3UORC -S0PHAXV -HS8W532 7ZFXYD8 7D78HYR -A9ESCH6
FCG9P3E -4X475NM -4014NVF 15O1XS3B -3OFU766 MM1IHI5 -A8OAJAI K6GHB6A -DXKTFK0 3W4GZ7S -ODCIIBV
-UA867DS -OY3TABN -O48MWZB F3PPT1U 9VJWLMS RY5AU9B -KIUPZTL OP4A7X JY97WE7 4MPGSQK ORQEAT1 -6O8MLUL
-CYWVSOH -1X8A9AS 4GK408H -D6AMNBL -1KYPKF2L 3G94DX0 8QEJCG8 9NZOMSU 13S79WKU -5NQ84PQ 17Y2BUI7
MA8YE2M 5JERVY1Y 535L8VI -6PS3GRK 30V38X4 -3IXAZR0 -D4DRN3S -4SD1LIU 9692SXP -B1W8BZD ICAQRF 3D132OD
-PMEAJU T413W1 -EHAA7KM -CBS37X9 BQDO7JH 2TMIQQB 9CK1R38 -40UKI4H -26BYD1R 86PTI8C 5Z56PRQ -CIYPGAC
8Y91GUB 3SWSNG8 -1H0A1RC BFIU04T 8QQZWOP -FWABBMZ 6JBZRG1 -IV04PQP 29VA2B4 51MNZ54 ANK81DM -V7ZBHK
-61PSIW0 6BRMSJP -99N0YNJ -2A27HBF ACAPLHX OET7ZY -5ZMW5OJ -7Z6G23K -1J1DJWV -1H0LLUN 8XTE754
-JG9YVX5 -3MTR26M -6S0GXSY -LECC4O7 2UVFMNN 1AWIJ3H -50106OG G94Q6OC -8VQBNXN -6OJWIYO 8GQL66E
9P9WGM7 -CLDLI7E 6TQNOIY 7N8T6KX -99TDG1Q H6CJG1G 42EHJ02 C6V9F7 -420SVD1 3A6DAHZ -1JVMOV0 -4FT3SNQ
-G7APC1 2L38K4G -CFZDA5V -6NRYWFX BPBYSPZ FK14M5R GQO4510 -2QIT3AT -475UGJJ 6N805FW -7YVJDNJ
-DWM0DGQ -ECI12MD 3CZSF52 -66HAE5C J3X5BYS -3Q4OOMS AL8ANSI KMQLBVO -3UVQTYR 1YOZTU4U -MX5QKO3
-FXJNVCV -ACF6R6A -CVL1IOC 159513S 6LZS18B AF24Y7H ASS6C6Z -1DNQDI1 965VNZ3 2H6JIW7 -BL6RQAI
-CJD6L1C -8UGWVPQ GVFA0MB E7KKAC5 6FEKW1D H9ECKDL -981FSPF MP61H3G 6RBLLRK -AF1OSKX -EXVHGC0 7N515R7
EYCJX8O LZ9VN9N 8GDXF3P -19D2YHZ5 -114I5JND -1IWKARHQ -N6SDGXR 6KHU1YS 9GH9HBR -8KBK419 -79U5XH2
4AA1VNV -DIJ4MSO 26PQHO0 -3LUTZLA -90VP75I 7S9F2AO 9UFPXBU 8X6JSTC 7TZSXIT -25GH50Y 6GCD38E -3LHLC3V
35Z8QE9 -Q5GOZGF 188SUOX -AQYY10C -1D20VOR 64UFJZZ -C7NRMNI -89KSJW9 1OTZ84A -A2EZN04 -29F8DK4
-5CJRLT3 DFNWGT5 -4OD4WR1 QNN6TV9 DTBDN3Y 6XAO8WF -4SIBXRW -7U5TQ1Q 58WG8VX -9XTVIDJ -B83XMAE
-6GAI4AS -1D9V4Q -3E6OFYK -64O9N6F GPK02U5 -7Y47JW 6TSW619 74RZLHB 6Z7U15C -45A549T 3WCP662 -5YURL82
29O1T8I -A1SHO6B -9M4ZD5U -4KW5QZM -C4E4BAY -64SO6JQ -80GD1AD 7BUTS51 -C2D5VGA 1AKKF2CB -ZLDM4D
-G5RLWGV -HVQ348Z -GDNZ68M A0GCL32 5PXCZO6 750CRXP A2EJHUH -2IDBNOY B0MJ4O7 23BXOLI -5PNR14W
-IHP2C5X -4QLEAJN 7RA6C0T OOOM6G KU3CIIH 5XZG474 -A0RHLQY -5GMRSZK -7WZQ3VI -8CLYZ0G 7YKOAPI U4DXWDH
CY10FPL -4VNPLNS -NTX2J70 -19G0DYRR -1A38NEON -CLL617M BTL755I -HF2004 -7N77X4Q -2VWNM2P 1BQ1WJA
9MSP7FE -4CUYZDZ -EZMH5X -8UDFI8S QU6M2V 8XHVJAK 8XBCSRX -5LAYDWA -9Q06C1A -6Y6OUY4 B8QT8TY 4H3IHTD
1Y9RMYK 7I6M3UR -6M8BNU 1AU7ADF -8LADJ0J -1COTPDU 1PZH5SR 113H8J6 -3LPDP4A 2MHFG02 D29F2F -1PR3J9G
C9E0Z71 -1DKHRBH -29OYXS5 ABSYQO -SGNT0A -8D1EQ8X RH1IJ3 -5TXD6TS -61E8P6D -89GBRFK -3GQ63SR 9D5EKCB
80DJR84 EQV0HQ 2ZP2ME0 -1CLBZAK 4Q01M7M -HKGFE7 73CSVTC -2J5UIFA 8TV5KGV -6OFJ6X5 -4HLBY1U -4QCILNW
-2D2GQPM -AP73RX8 -9M8AWA8 -8QQ2QZN -36MSJSH -CX1Z4GK COQ2AY8 3X9QWB2 -BJ5CKP O364X1I JLT89D8
-BTHHB4A -DB9ETR -PTWNGCI 5IQ6LGO -OJ0H3L3 AUNOJC2 -H9YGBWY -RG0J3NJ DOO6EPX BO8W8D2 6HEKJVN
-25DKHCB JZFG7B6 GZY4BSR 93BWZ4V -U7R3P8N 6OX86ZX -ROAVWT -9KRILXN 5B6QPII -123S6RRT -1B29QJ8Q
-GNF3I6N TQLEIPY -5BM47JB 11JZEVXF CVXPM00 1IBTGQ8P L8IQPBA 3L4F17D -4XLVNT8 -1JFEV8Q2 E5FPI86
-I74NX1A -LTUJAFX 62EG1F0 -AC1K5P J3TAI93 BYW4LAG MA1RSL0 QOB55HU -9Q43WZV -13HXWABG -1DR7UYQ3
-1GTZ6CB1 -XO2WMC6 -30B9HIP LMDS5UJ FLQ1EZW 2ZKIIF5A 3G9213F 2C5OC50 1EFIVHB -60IV9RQ 96ZQWDN
-3PX9NE6 FMZLPA7 -EDEOKHV -84AA6B7 3TH3GL0 277RDAA -4WEPN9U -CX0BO2S -6U3L1FH 4IA4J74 94VXW9T OWIKVQ
-A3YBF1I -3XD801C -3PBNY9C -39GQSK2 -338KGD0 -AQVJ620 -YXUYMAL AZPK3B6 -2U5VF3A BEQREDB -2IO1JV1
DZ28L7O 4GUMW0Q V4CCGPM FCXSGF7 1L5JZR7 AV00BBY -DKZ0Z3I 1UBID1K -R4SL4VV -54I240V -AUOF0P6 -HGC3KMB
EI2XF8W RNJUMU BWM4O9B 2IVRYHC DWC57FR -OYUO0I KVQ7MQJ N23VOU4 -3Q2XXXH -NRQRF5V -5NMZG02 -IT0B48L
-1SMW6UX -VOTLKKV -K2805X7 -1Q20BV98 9CPPYA1 FHGWGY PIDQ18K 4CULQVG UJ3UK55 4JSFW2T XGRB4YD 120JWK2U
-EO4EQ94 4R2Y4CD 6XYVAU CNSIK8 3EEWMXV KMTL5N 21I05ZJ 58JXFAL O9REAU1 BC37XSD 2OON3GP I7YRMTI
-56JWZ92 -8S1K493 7GY5OLW -A172MRV 25KG720 -AG2B574 8YBZZ14 72TZ0K7 -8ELEGD8 -54I1UI7 KUJJ0B 4C6PWN0
IU0DT0H -26BX24I -25X2OI8 -CVDAC4I -K5SJ6HR -NJMFSNQ 4CGGG7W -4KWGW54 -N8UW9LA -6KATI50 MK4EBTO
8XIC8FR 46MGRC3 MJDJU2R 3FIMA9F 3UOTQ9T X4H5N7C -LNNWU00 -74E96GQ -AAR44G4 -28KAD5S -11G1LDTE
-HPLBD57 -9C14RB -XTVKGDM 4AQ6WZP -JIU5RZ7 -7N3OZBP AGCEL08 6XQUY5X -J15BMU3 X4F0IOU -3W042G8
9CGWU6N -N72XGIO -454B6UY E1P9M3J I5NK2UN HU4TCKY -8XHOUVQ IRAXNIO GST1XOZ 1ZCKMIK 151FWT3F -37HNNIU
-E35Q6BP -16W462Y1 -K3SH5MQ -CKUCKRH -HH92R7T 17NHF1B -2WN3GP0 V93LLO4 -1H2Y5ML -K515O2Q -GPMBW41
4WNXDIR 5JJJ8MY -57PSQC0 -69FW570 342NE2N9 -2ZWGGE 3NXPUGJ GTG1H 4DCMC1L -CDG71OH -SNAU5D -4QARSQM
190YLYQ 4O9FAZA -6I1YWFN AEUGUA9 -CMCK6UV 8OJ1C1S -DW427X9 -C6R2TW6 -227YNA6 GX1L9Z7 -QUZ4IP7
-BT3RMQE 6IYSK2I D36FDPW -39PJ3VQ -4X22EAK -N3PRXLK RTRWJMY D0GZRGU 8BT5D2L C6DUJI2 DMCG3D8 -6V5ALY7
7PHKQ7 -1D53G65 -F6RWE1Y ZLQHB0 1KAN3BO KSBF1M7 59TYYGW D24E9YF -CNZ3F1N 5E8AY9I A6EHWSE D829SW
-N30ON2K -UJSWZHT -JYDXNKP BGGSM1E 8P6D5SY 4IR7A3X -3Z12RMW 2807ZKE 404DZQ8 -AYMYSOH 5TE2RS0
-AUJSJ70 -137R99FJ -3JGWVPL 158LC5JD 8ZTA8C0 3WIW4D5 1JKL87D WYYW39 ETNJWGD AGCSY85 -H7SO0WM
-1MJLY3M A648QLM -NOPWYQT -85QDCMY -AKYLNFX -1QXVHUQ 8BT2PGD RK5OPVA L9L2SR4 70GPQHK A90ODYF
-3YDRWGX -E8KE8TN -34ANBCO 3TZHF6M 1YUR12T -VHA1AHE -7SWFX0Y -HNWEHFY 26D19MF 5TCJTOX -HFVA8X4
-9LN0GQ2 -3HQNHE8 6ASLPJO LW5X432 -F7B17V5 -6BBBERE J8ZGME4 Q138R41 GROAS28 A3PXNOT 4HMY01M -EOK45X5
2LWISEAY 4S2WK7A D3QDHFO C9HN4H -9U21SFY -OLMEOR -FGRUOLH -142MUHH -I7EXT77 2D0DDAS -KKNY56T 8FFFWMC
-6F2HBQV CIO69JI 8D0XJZE -2S9KBA9 3HMYOGZ 3RZUNO3 2ALJ5MH -5XCP0I -8POGW94 -9B91LQF -2BZHGWB 3OXDFBF
C89Y9H 3GJIX89 3D8FPU6 -2TCEGZP -C0CXS6G 3NK79OA FGUFZM ALVVMTR -IYL4P6J GRC2OKA F8KJNC0 EU5SI3I
64RRAWK DPTHJX3 HT3XIDX 7RMV8GW IEQ4BUN -I091NPC -FT5GRQB -51ULP83 -DBQMZ2Z -167343AU -HZ5Z7DF
-9YGFQSD 3L0YTHS -L5Z5JW5 9QLX6H0 -SAPDDXY K90817B -6GCZ4M3 -7VHO508 -HRMC7JA 5DUBCW6 P0ARH2I
-3XGBP1D EQFX88Y -MHBIWSY -5DLWNSM 56LHC3R G9N23TK -26VWJ3P DSE8A98 -ES3QNPX -71HCD8Z O3ZCANC
-E9UL34C CYCVYOQ H8KKM8O EB9U34E -3DQLMET -FGRIQBV -E14N81S -I0H067F -AA3TKCE -MZCXC0H -67EFXEE
-4Y2YOYZ -9POWIJL 83E1731 8LEIC2D 2F7H38S PW2NO38 7UD9EJU 8IO9R4 -X666VD -73DUX3N -6ZHZ28L -229TWV9
-EB3YIND OEASUO -LWWZZUC -23QFODX 4FYB1BQ NSKN0DO -1DFIIZJ 8JQCU6C -UUN4FE 270B2SHF 11TDAG5 BRJSNMS
471JV60 -CK0L5YX -78YLUHN -QC28J5 -9E380X5 -9YMGK46 -5GUTI1T -R4PJH4A MT7PAFG R1SQW6C -2QW0EM6
7ALYPF7 -NPY3HK -43TEZ87 -25H0N2Q N71FDCG 5M7CW7O -DTX8MJD -861V7BO -PJEW139 BH37ZJR 5P45FHW WFGG2LK
UPXPQI5 -4900XFN -99Z9RYA 64HSOO -TKSAB7 -AI2YN0A 5IZZMRS DWZPVR8 45U82E5 -8DAIM9E 1IWTLSZ 2I5K6L5
6VM6YNO -4IX19XD -56DUK0S -OD20MVL -FAGTEH0 19FFNKZ 70E5HDO 61RS9O6 -B4D3DR3 -CMTNKWY -GK4CSEJ
2DSR0PF -3R4ZLJ4 -66ACXP1 6VQMO3 5GPSDXQ -4OMX26K EDU19NG G8P2QZZ 4BDNJQ0 -16Q9ZST 6S62GMF A3MKKJ
-6HMNEU9 4TBX2SK -AQ8KQRV -63SLR1I -5JUYK6R 68NODPS CLNAW2C 3TTEKXY -AAZ37SS -APFEJH5 2IJGELQ
-5BKDLE E8HZOYW 3SJ8760 JN1QJ7 6TOS8GG ERVFLF 1GDQRFH -CYP3C8I -4RBMCMW -PWKMSPG E9H409Q AFGPMP4
5851N81 7D9MH1P -1NW0XHA 1CU0B2GY NHG4S6K FEJAFMT -OS6PFE2 8BN2YQZ -A87O1D3 -7R697L7 -40EI0D8
-5SULZAJ -I5DSWCJ -DCKVK99 O081TUS -8LOVXN3 -EP1KG8P -3WN47S4 FGYBPZS 1PH0HLQM -BISU5EO -6A5F2XL
-24XG7BE -G54G1SG 4GHPIPA JO02G4Y -S3YWEF 4LGZ94M 4CFQYMP -17QXKNE -19AZSDL 6QW7DMD -5A9TS1V
-435WWDD CCE9X96 3IJV5SI -9N990SP ATW113V 76YSC9S 20TEV2M PHY8CU -5PKF02D -M08EDJW LONNL54 KQRVJXW
1CG84F7 -6F4M5RU 41OSCB9 -657H9Z7 -9BT07TZ VL9EPNO C3K5CK3 -122S56E -A9MI8HM -5OWLO47 5KDRI20
-HMY00I5 -3BHA37K -5E72TV8 -KTOR1VY CF21B4P AB63RZM 82TPHR9 -10K7H49 H3BEK7A 62LVDYG 3FYY39R CAXLMZO
-3ES9RS5 8YAXJE1 -475C60J 2PN4N03 2BIOVA7 64MPAXM -B5F3IFL -8VR8YZB -26DM6NX H8VVM3B E6WV50 -66ZZHYV
-46NK7UC -CPBPQH8 61U2019 -F5C525J -9LTR2D9 -C3WPM7P -DYMIMJQ -EQEPSJ 7RAJNIJ UPHQ8L7 AG5BMPA
MHM8KFA 1T1VGWE 4Q721QI -69BJYN5 -QJQ9WN2 -3F05BX4 6UUADEI 3VNQGDE 98X9LS1 -1LNGKZP 3FT1CKN 56V05NX
-15FNY7LC -BG3G7RG -GQ4T4MS 7NOUE9S ZW6MHWU -33H0UJD -233ICV3 FGX0BTL 1DGX78C 6ZUXHD0 1GIU4VP
9DGWSQZ 8JY2J8I XXYZK8E -K88TTF3 35GOMDX -7RKMUGU -8T6HKVA -1IZ5FLA QW6X4ZR NLOKLOD -T2G3BI8 QRXCTZ
56781VG -C2JQX0X 2NTONKA CSQHI4D -EE90SC1 -583D2MT 95H3RDG -6MF3VGR -HV7NEGY -13LV9QO7 5XBB2M1
-DUJU1KX 2KVOPM0 2GCEUQE -2N7WUE -SA10UXD -DUV7P8X -7VHH6MS -AAKVQAT -36V7TW2 -9OXMAFE -EELBQ65
8EHIT39 32XGWGQ 16WUO5L5 LOJ2K2K 8VEILRK -1P3Q9CQ 40MY1LV 1GN8B3D BUG0XH HHNC7NA -ML0KLWM 2SPW2IQ
-1SUSUFX XFW9HCA -5FGQNZE -YVQCFJ9 MBVGJD4 -D1ODTU7 2P0DJ0B BTELINC AJ4VAMR -J4DCBYT 430R8FN IQS84LU
NZN24N8 IBHUUQ3 -E4CPK86 G4OISA2 -5JJW246 25JBM2P -Z3PD671 -7XVW6HL -32A8DDF -I6DCBNO 4DZZTPG
4HMX9L7 62XV763 3PEMSF1 N81H2O9 -3BE81MK -OLZZWJ2 -4RE1KMA B3BH07 -D58UOSU -BN76HIB -4EQFI61 90VNOSH
402OHD TC5MATE -3DBT3YE D3UHG8Y -434ZMXS OFZ7RVO 3PLSK2J 69A2AWA -5I205VR -A8LF2ZG -DJMHSVJ 39CK3CJ
-JBAUNX0 -AMMBL24 BNAFTVK B3QARYW -75PBMUG 6ZGK0KS 1PVIP1RF -3W5SZRD -B9ODNZV 5UP9B4W DVD42OH
JFRM7I0 1CDOEG0 9D5NJD8 AWUC9YH HX8MN2S -DKM6R63 -1E8BZSY -4GI0U0F 11ATTJR IG4EF1O -AZWGM5U -HFS6TYP
4IZMRCY FUSF86B 9AREE8S -E2TVI8B -467TDW3 -DKZZC63 -5DLMD99 CNWQW03 -6P6IKT9 -7720HP2 -REFNI5M
-LP5ZFUZ -6MQW5X8 AX49YTM -14C7QFG -4IKCNDA -2VIMORH 4446ECJ 3M64A09 -17P2AA4 2VTB7GJ -43S3ZUM
3Q8BZXY 54321D1 2Q6NEH8 -5EYSX4C -2CQH6OH -8CWTW72 3L25CF7 5GJ4Y7W -1V91FQ7 CYO6K43 -334W5BX 2O39EVZ
WAPKR -3P963Y9 6HYWI7A 4G6SBFP -1J7R359 21UWKK4 -443RR0U -46S57LA 28LFNOE -2HINQE6 -6FFVLU9 -1E1WPSF
1GHKSRE -8XY9WGE -1QW2IYI 1JZZXNC 24RYUXA -3P5O3ZH -30ICW7G -2RJIVHR 461F3TL -3J14WB1 44AR7LX
2YM6PFO 5GZT9LS M4574W 17IJRRL IDST2G 3Z8929C -71573FS 3VWPHHX 2UXSNHU -2WHTN4V -5OMAV0K -12VBEIQ
-AZV0F2O C3DBUZ -4PEUVJE -2TDYTW5 G9KXB4 -16KQDX8 9991485 -14Q8EE3 4K27TQ3 1C2JA8T 1SN8TNQ 38K0D23
85OX7VG -35LIX9G 5305K7E -61LQKF2 -2JZOP91 -1AO0OSH -17UYB6F -3GH5KIN -3JF0CW6 -61KCB2V BDNEUF0
AEW8LNM -FW5A7LZ 3JTCFKT G5VDBAZ K2EKW4P 72KPPFU CLH0UGO -5IMEM6M CU540LF -1WUNWQA -1RPF2Z0 -32V61E
-RBH5GWP 29604M6 25BKCCG 3MYA2VT E6PZJPV 95B7A8L -FCTS7FS -LZZLY5X -HQHG2CX 20W2LAO -1BPO1YN 487EJBY
-2EQXJKL -6KIISMC -2OSU427 -TDAM9XR -JK8QOMO -JED77F 6T1S53C -NSGFPA -2JKZWCY -3C769ZY 7978JVA
-6EXLMVJ -1657IOA -75VCSFE -DN28LL4 CJA61PJ 95GJBCR QEK9BV -B7LDEUD 2FA7KBY AUQ4587 UVU705 8OA7KB
-5AA21PX -TCC7SX -3P9BLTU 19E3LEW -47WM96J -7T2HKR3 -EN882YL 343FRLO -UHKQG0 60EYOVS FDXVRV 5RWUKIC
9GZ3B5X GZJNPA7 3DSGFIZ -3OTQ6TF -3K4ZAZI -AH11M8I 9QHCPB -I0FUKV8 -A6LT1SW -30FOORL -7SWYFO6
95P3XVF 7WX8FKI C583MMF -2N8FFT0 D6RXABN 303WOX5 LA90I5T S39FKH 5G4J29 4R3IEMY -42PJM2S -1TAERF0
-C8AG05Y -AAH52U2 -BG20KBF 9F8QBXG 2BZB15X -6BXU04N 6ASNBKR 3BZRUXB BUOQJ6B 4WJPZKE KJ70APV 6ABNDRI
-10AXEN9 -AMW7QJP -11NKZSG 6GB597G 6EDDM2M -CRX3PNK 1GVE9BB -5UPY6SA -4OOQS29 DF3FOLU -EOF3TRF
-6WHP0QW -2VXPIE4 -3AKSFAW -41USUPK N49Y0AP -4MB8S47 11OD3M2 93MQ4WJ -2KH1C2A 3J7UCDJ -67CH4KC
957XJC0 53MRK34 X4O81KE 4FIR78V -7YSCC6Y -EHRCGOE 4DAX9PX 3A8L15Z HXKHXZJ -3PLA9PU -29VU9AT -FDPQBVJ
7HN65S0 IF98X2D JUYD34E 1DCH6HW -5D7S2UA -GWAHFYE -CBHFQPF 6M4MEMM 9J99JE6 BGNK9TX -1V5L9OV -CT5OAWL
-73673DY 37CODUD CP2ZSNA 7K7N0UJ -31EQWU4 -7XLMFX8 -9JRIUH5 GI5B07I -A9B4A0M 1BQUQ4G 15BGJXY H88PJNE
DR4TR3G -7RMD9NA -AEDD2KY IHZA2MN 9SLWP3G 3OCWD8 -A0PVRPM -Q7J44R9 NNWFT1S -6P43YKI 6LF395Y
-1EDYXENR 7TS6Y6K 8GE3O3Q SM2MBSF -ACEE3L -DQ0B0HG VJNEYQ -3TJ13GW 3N8Z7RF -406GXFB -1ZJMSDX
-FCHH76J -7U8QLDZ -JVSZOVU -WAQMEE -7KV9FWV 8NOR7NM AQL0BXO -I5PDJ79 -QJ5RW5C DYGPI7L 46AKI4V
2SU3XVV 5PXA335 -3B8DJDW GA0R5DL C4XVXY1 -30XG04U 67AEDV0 -6M4DNLE GIAMQX0 -O3UIS7F 28EVOIH 5WILRGI
1766AT6 1MU07X0 -MMZRFR UMLE1C 46KQ2VW -5HLDTGW -229B56S -40KQQUS -986Y0MQ -1TSKWU5 7FQTJQO 3DSKUNX
37XDOH9 -1FLW1PZ -299XKHF -AN4LV 10Q48U9 -1US2W3C -2B8CNC0 -67DYSOC 371GUOW 4CHUE1M 3A7OH77 -1UH1L7X
-6SIMTNI I8OYCM 2JY6I49 8ZM0O4 1KTHVV8 1WZ98BY -59SSJUQ 2TMTEZO -5AU1SS6 -572XEFM -4MC5EIP 1YUW3T1
-1M7ZEU4 -1PYKWY1 BWHCR54 -20IPYI F1BTKQ1 -21MEPYP 6QC3LB8 -624MIOR -B2SRFLA 3KYWXED -CQQA5GS
-2D8UIE0 9N4YF2B 2DKUTL8 -5O5SUMT 515NOT3 GE3S55 -C3X5XI2 1GOGWSJ 1SJZLDL FUMTWQO -5RFRADH 1N56CPK
6GTO78B OMHPGOO 3NST7HP -BEF1MW4 -AG3IAC5 -1QX56F4 8H7FU9V -1KTUKWZ 28IAV9R 2DZKAVK 5A4ZW7B -A3DZD2E
-B3WEMUB -5WEW4IY 5SX3HH9 468GSXQ -384WQ31 362C9CI 8NDK8OP -8GIDWAW -FL3PP8P -G29R9TC 8PKKDKU
7DMBJU2 -7TS5ZO9 -3F9UT2L -75RQ6QZ 5TNWMYK 7UN2JKP -78VPLYR 4FELZEL 7AYUM9T -68BN5NY 2BHVCGM 2I4N13U
4PSKME4 5EWBOFM 8RTKT0Y -AJQJY62 -52J8LUX -5OTQCBL 1W29FO9 -6RLH590 -A8X49RC 1EIDZAQ 8KHPUJ7
-RB5PO1S 554EESH -KNRGQS -717C01H 57W02P6 -3CM5KJT -I8E4P7O 1IX069A 67H8OU1 1WK2BSR 5HWSKQ4 -2OTNXBD
-1N8RYCD I14WNL1 BUPODU1 4HDYWDP I0XMY7A FCMAHT -36NDSPM -1TELLUL 90LV01K 4LJW0B 6LOXXA3 -7KFRALP
CM5L4K -259601U -3PE3VHG -CTHLVPM -9FJC6HW -4Y6WQRB 4FYSOY3 -1MX1YJT -A7OKZJP -8RVXM41 -8U76S77
7X8KF9R 2CBAI4O -4J7L7GD -VBC7PMH -3NHDM7E FGPQP74 AVKFNIC 1XVBOYC 4UZCZR2 -6RQPTAP 8A9CYPM 9MF23I0
-3K29JHP LXTZXW4 -870AP79 98CRPJP 23XK36U FW8NPM9 4DUWGJC -BJNXFN9 -1TH59V -B0BVLH5 CBIC8IQ 8XP88RG
-5HJADU0 -35X9MV8 -54H81MP -7Q8M178 6H90TYU 5XWG53O -EZA4M9V -2SORNQ5 -DYGVQYD T70E9B7 ATRK0GC
7ZV95ML -48WXN5 -4W8CUYH -1UE8DWQ A4MIVLL MEJBZWF -4HX1CNT -C3LY3XP -B4N2RGM 81F3QJO 4J839PI 7HG6M48
-2RAHD3U C48HLY -3H3CYIR NTYCK4P 5XTTH1E -KMLVN6A -31KKOKS -GPSZ3PX BCYMFPB -2G51EAC -1I504BF
-U6J6EJ -E8OKV0M -4Y0FTM2 -5F1VMXJ -8Z3YQUI -2MB0R24 -GUZQNQW -B5SR1UC -8LR1VYT -VS62QQ5 62C0OCB
A52Q0FR -51P68M2 7ZHPC9M -1OY0CZO 17EW9T6W LDREKQB GEXX4 -30M0E1R 18JWP0U MYYGSXJ -37PLVAD QYLC9V4
-NLZ0AKS FZATFUU MBIP09V 2C8TSG4X -HTFAXHR -MPOEDLX -6WC5JVE -4FRMP6X -89EH0L5 1OMFQY4 -RYO57H9
-1BUQ8FDD 7LYUCO8 -4QZSZC7 VSJ0MSF 6LX4DBG GVKP4Q0 8GBCM9F 9J3U45N 151ML1CW -1A5KA8EU -GAQ5AOC
-ARVMFT1 -84KAJTD -55TXH5V 5FAR06E 1IEGE66 -16XCGYSM TI5LP64 KZSM3V2 1BMMUT4 IXVECC4 -8Q3X3RH
BBZRKIQ BV2QALP 244UM8SM -4YBNLCE -25QZ1T8 -AJW5WTK -3LPSSNS -AHTX4OU 2YTM5A1 -SBZ20OR -13QYE5G0
BG54MU3 2ZOI3VJ -COPF9B -I8TTTXP 60WUFSJ -ML08WYJ -M75EOM5 FJYORN5 3K5FWFX -3TFN37I V28D3EN XCJX1LR
BK1MNAP -1JT8P95 -1JUCL98 -8204GL6 RMZAHXO 8VAKWAM -JTN20NK -9G6CKO8 1V5F4YV -DIIJDVM A09NB8A
31SINCO5 -30POFKP 1S3ITYX -2X865PW 6M73AII -GW48GE 53WJV4B -I6TMCW2 BTK7SS9 40081IX 3Q6X9KH -1BOWAQY
-12JCOFQ 2Q3A5D1 -4HN92OH -1UCCBUP -6FG6FD1 CWZHNQV 1S07CXV -1LCF3NT -3M91MZ -8R38I01 -CT4WNV
-55L8SHT -3TD4KU6 78K22Q3 3E4E4EQ -5CXP1YW CGY6SO1 -ATXXIAS -M47SAX0 1ZGEWYO -9AYJ06N -1O2CEDA9
3SWVCYC C85RXWM LS5AMW6 -EFXCUVN -INTHSGC -2FPK8F -7KVQX4X JGDV7TP -7Q5JN4A -M1QF4M0 -6BOY5JU
AKBE1O9 LL1I8UO 96KB1MT -HBVC4CS -KAYK3IP 2BX68I1 GU9L2JS -8G6G6YX -15Q1SX98 -4UMJPCP 3T7R5MI RJJXRO
1368BUI 5PZPMJJ IULSSGA -OSK0URT -CS1FFQ 2XM6TA7 8QQ2THU -42PZMGD 12HCEPG 4S2SJNA 2X5JEP CI2OM8J
-3UM8FME 2ROSK1O -1QXQWNS -AGBE5TY -8IJ6PX5 -BXZ2K0A -4NIMWA -2R4DNKK -1MUR6Z4 5ZG0FUP -1J4LMNG
-1C8XQ0O -4LZCMX -16NC53C 1U74Q0H 3PORJ6 11FHFTC -142YA56 5JRZU61 2FD8T1L -1KCJSZO -3HYZBAK -300PWHS
-13DXCTK 1YIHKN6 2HC2CH5 2L8J0J2 -1MKKV32 2L68TAA -CL1CZE -16GPXN4 2F9BVC9 21QDRSZ 1WBYTAO -1JIHN4I
-1475AGB 1EMPMK2 -22URG1W -AH0F8R -28S315E L78XOK 1BJWU0Y -FKD08G -ZXQLAP -9S4HZS -9O1RF -2IPECU6
37XZ4F1 KJWX5 133N2ML -E6LIK7 -8C4QBF -5MTBSPC 12E12BE 7AN90D -44S97KF -20XM95J -116MSP -2DSIAWE
NBYZQH 17VJ7E7 27C0DUW -1ZLPHF5 5L3XDD9 -Y3D8L3 43J7FK -16OJ7FK -CUXTIV 1AGD2O9 -10IJX6P -6UHA27V
12D84YY 3S6LIGZ 4P7UYFB -AK1O12X -Q0G504 G2JHBC9 8JZWZS -KCN6QW9 TT36LUM -3CTJ8YM -DARUDJQ -7BQ9Q0L
-4F1GHQ -2Q4GDSX BJ3LMNH -65Y2MGZ -486AYFT OGOTUFN -CEBI1C 1N3MPLY -5Z8DVHQ -5YOXYXP 40QBHY7 3BMAFS2
185GD4P -62YN8SS ACOT50S 3R0RJ4Y DUZON6P -BN3BUK4 -40V1KTZ -27IM69I 8CZ8G4 -99C68LM 4HTK6YJ -34HHMFF
YL8TM 7GKTR1P 5E7LQOV B9EDKR3 70L0NQ8 CQOMR9Z -AC55UOH 5MMB2LY -74MSOGQ -EL3AKY -2HEFAOB -7FOA08E
1B71WHG -HS0KMW E65PJEK -AB3YEXW -DNOHKL -3Q3VGL4 -A4LRSGC -277NGPL -71Q7IUF 1LB60R0 -MC6GFB
-53YU0E4 -1IEFC5R DK0QI7E CQD0J5U 5ONHCO0 -56LC052 -T3UKMY -6TB07FQ -AA7GG39 F7MVNB -24UYPFC 4NW66GW
-2NT4T0S 1BYMNIJ -9ROLAUG -47J9G9J -38JTPXJ -1WC7P0H 776H0U6 48AC73C ATZY1AP PN0EAW4 7U4J896 G7VQHK2
-CUJK3UH H9GTWQH -O96IDX0 F1M67IS -75L5XGD -99AF2QB -B7623LI -9VQ6S9X -DLLIB18 -AFBRFD4 IRZIC8T
-FQ8HEZP -918I1TX -LEX3HWM K1PQHM7 E4HOWH0 -FA4U0P 5VI1MBM YKJXEC 5RYCKCT CQ5AL2L -86INBS5 -ERACV3T
-HUCPQS AJV9GLD -30EW3ZG 7O2S7XD 2LHX4VL -ER18VIQ -1YV5MG5 72HN8V6 366OQ5 2CQWUR0 -HOIMT73 EBU3TWH
-2F48CES Q1TQ3W 16OJLVKV -C060D34 -5UP7WGL 5XONM0A A8FANHI 5AAT79G -DHWR72N R1IU5M 76X0CID 6TWSW7N
-1VUUZHS 4CS7STH 7OG2345 -RV32XCL -EOO6BX3 -2K1RJV5 8CHUM7H 9FC6QBI 40Q5SV9 1W6OUXN 67YEOLX 2G868Z4
2TNLCJ4 -FRN7BWN -LA5TIYJ -31S4YVQ DHUCH6U 6OO6HSO CZIJKM0 -C05YI7 GVBUM2R J19SI8Q 16J6653 HLOJEQ
-3G62J54 -C6P79SQ -2XNYCON -QJHLTDC -IR14J78 -4AAQPVV -2Q6UT6T BN9RX2 -DR7KYOB 2MXQMS5 -LV1BVZB
MQ8D2XG -BPE7Z4M -D5TLCOP -1989PORS 7QN6K8U 8KHCW38 9RADSF9 7FR1TFO -8M5GFIQ 3CLW605 FTOQ32X KOWE6DO
-8TT3V7Q 7O301HG -HEFS4JE -1V4D848 1GAFLEC -49R5UOF ZXMPT4 -G71HWZ1 UH3R5EB 6CO5YGN -7KW69SC -3IZOW3
-63TBZXE -8V6OKI5 -6E2EYGM HUBQIVH -G6R5BL0 -AGMTOM6 1H0EPJV 5OP3RJX 8PFWABT 5DBQVL0 28FOCBE
-Q9BGFM0 5DAKRRP -5HM16ZA -2P0AKYK -72VIKKL -3E392EF -3PUNQ71 N76VSH DG7PA4G -2LJ2MX2 1WC0OYO
4O6BVVN 4BZMLFK 7VTTJLF IOWHK11 BJ6VCEZ -C3N5ZFH -7IEJKL4 -9T1LNBY -DLYK5LJ -FMVHG8P -6N57SX4
-I835N1 -UWCXC8 LIJFMR -CT9FH9Z -11R9WRH B0B64M6 -3D7IEBW 1XUKS1T 4J7W4YZ 1GGO379 -18HVP37U EHQ4V5
WRCXRX8 -7HG0IHA -1LB1BUU -BIZO0O0 -531OL65 -84LHVSJ W385TJB BAFI4E2 5FD10IC -8VHAOCI -4XN164B
-13TZ0IF RHH8WTW 35NZ2LO -CFQ95TG 6MIAZ7K GYEQX5U -2WNMI75 -969UANX UVK3H65 9WH9ZKW -4XRH2YJ
-EZTJKGR 8NJVEH7 -3EZBBON -1YO1RW3 -7H8YD92 D99MHF NQ6G9K6 2U1PMHB -3HL5FRX 6AS6J4H -PH5S4W3
-2Y7J86Y 7HADF58 M2UFLUP -3O4AG8D -OR6KR8 4WP867Y TGJPZ6Z -8K7U5KB -GJHYKRX MY9TN38 -AZW9O7U CCI26NP
-BQXWSGL PG92PI8 -8USW0NV 8UVFGTT -KG9SC7N ADXNFG9 P8ZYDJZ 22BQF7F -6W2KI4V -1B3MSQX -7TA13HG
-282DHD4 -PRMHD0D -BIS05MC 7FR28CM AMQ2KM9 -G1ZNT4O CYQHP4 3SSGVDH -H70R1G -8B7ZOAD 6OE05IG 4DIDQ9U
3BW1CVA -E1A7OLG 1ZZ0NSV 7AHYDGN 23MBZVD -GG8H5OP -6SMG8BM 5XZB35J -2EU5CQF -DHRKF8Z -1AOM3FN
-3RS6VMQ 2J6Y8LF 720YM0I -2L32T99 EUR9J8Z QUWGMK -8IS2N0L 1AVH1ZH 3XEZ5CD 9Y9PCA4 -TGI58X -7MQ4E6U
-2NWUC4 1WPEQDD -21QH0BP 78VXEDZ -AM55P5Q -CMSIFT -3LV0PRW -BJ014H0 -9AN50BU -LFFRM5U 2BSLXU2
C5FSTA5 -HVQEQ79 6N0J1H7 -5IFZTL3 -93MMFR8 LGY17X2 YDD7BZ5 583LKXG -328CNA5 OM7WEL -36NIR9K BH0WI3P
-EIBYD6P 8FIF2UP 8ZBXA2W 6IYPPU 3OONCZ8 1M9OPH5 -34IGVLN 4B8ESVU -9JEONPS -180MYZ -V3G5Q9 -6VU9RZG
-W5VUSJ 3ZCNII7 6NYQQ5R -1LNJZ2V -7IVMQ9 -3HOQ0HS -SFDBED -A8B4KNY 4XGTBPT -40UATYB -5CGNRH2 6JJBPVQ
-AT0YAD6 -B4C1QP4 -74EL7U2 5IMW398 -1S39TDY 8EEEPVO 5CFI658 EYDUPA7 855IMGV C0N384D -96QP4D7
-D8W6BYR -9PK3MHO 797D8XM -1HE89K3 4QPI6VB -ALQRG0I -Y9JOPC 15Y0VD7 HH5R087 5N6EXB1 -8T0YL9X
-8PXE1MA -KPYO8OY -5JYUERD -H7JTRR0 EY22JVX 764XXCT 1O9MKQX BTH9DHS AX06BJP -99KKPNU 2M4O0Z7 1YCWXZX
-6SG9PQD 4K4IY7K 51JOTSQ -4KTSBFO 3MK9Y3G 1OJG7H7 9DREKSX -52RBIRK -QUTTEV -48J6IH5 K7KG70 YVWMKGE
GUJJD6V -A00IQF2 -87KXN78 FKH4IG7 -4QXJDDJ -8VC6BNP N1WIC1M -7YP4EBA -6J8PG4U 1CG96RL6 EORBIPG
-CVXEC6V -RB58JCK 3NMQP2E -41D318G -MEHBRNK BQUNV6A -2V23PEK 85AD050 -DG7QQVJ C850POE 626F8XR
-7G3YLV9 SYD53S 79PEYPP -K2I79MY 9KDIVKT EOOL68V -EI34DWK 7GM7KBT -5MJBQJI D59Y3PX -BJQGV4V -SBG7QU
-G40D6P8 96R48L8 -3RUB2T1 3ZI1VUV -3J11KU4 -9XSW1SQ -3UTL354 C0Q0PB8 1C9IWYFT -I7P65T0 -LIQKXW
-4830P2Z A487V2W -EGB7I1H 23M0W2Q -AH7R4C7 -OJOKJ0H -7H08WRA 6PBBZJ2 HA3C2D0 C9C32TB NE5DV9K
-2ZSEEJC AF107O9 ZMLIZCQ -D0YTK8L -AG15HZS -V45R0M6 -KPM7NBR -HIGXKB0 1ZU916 -JV16UJO -104O263Q
J8SNI19 JA4UCW 1PAG93L I8QHYA7 3UP8OTY YBIBH2R EM4K4ON 1XTBBIGV -CP29CVS -3C4OBAA -7M7L6YJ 1ARCKK
-HWQPMIB 243GJJM -TY9W2JT -UWING8Q UN8FM3 QXEE8C9 -50O0HN0 -FG6I46K 6PK517F DZJ2OUK 6IMN2WN 8U870SS
-9M15930 -FKE3QI2 NU2PGR6 ID719N6 1E23N9Q -1M67Q8K -EH4DUGL -6O3JB98 QNT59L7 6CU23G2 -HLM5DGN
-593ONS -D9YIMMG -39RTP87 AP0GW8J 1LQZNUS5 -4TTP69Y -PGGLDGJ H7QFX8 -2F5FMLM 7MB9JL1 7T20ZOK
-INX2IAB -HO7RI1J QGR5T2E SVDJY42 406QQVV 87J3PFU 81S8JP5 -99AJE8D NC5C7FF 225PC01D -31TQ8NB E536KUI
-J6Z1T9 -TA8LXHH 2RRN74 ACPH6LA -10CB183W 85AAO1A CANNDCW K84M2P5 -4KSH4E3 777JHAG 3SJFJGY -4DETPQK
IBZZF0I -WXN4Y9B F97PC4Z AV6407L -QPMX4SY -2XRGCTR 21L79L5 8H7R59X -6JPGHQ4 -33834KU 3378IR2 -HDU4N
-27Q4YHS -875KX95 5XE0KNM 307FGG4 6G36BH9 7EY0T60 -69HN39T 3LOVQCA -4F98GXN -2XQII45 1QEEKPP
-3PWTFJ3 -2Y3QDP2 -HX3T3UF 6ZVBH9P 6PVWGA2 -2EQV55H -40JLVN2 7IUEK5A -87YSZ6I -3N0VAAG 8K36547
2WU435X 2T3NGS9 -8KWR1ZV 3FHRV62 6PDC117 -4MUBKMW 5E9P5K4 U2DIIN AVJY6C -7Z62SJC -MCG3AP 3K2SDYM
40F5OCR GWI4OKF -4SM5OOI -B27M9IZ -2KV8K7Z 6HIUF7M -203GKIE -H0KJPT5 3IJFCV0 -63GHMX0 -36DWV9C
28FNQAH -ISGANQD 4T54VBG -8A1JRD5 -4LZ1SNU 4HA5D8D -T86QFI 24J1SE2 6QMQU27 A7YUIVI 48209IG -CDNZDHK
QKVWD2 -K65VDFP 3KHYATK -23KKCLH -MW0TRU -80IXLKY 2D3WPAA -34HLN1N 16UTXO9 -9AEMO83 -5MXB2FM 4F4HRZO
4187E5S -2A4ORQJ -MJE3UL 5D66U7P 6V3IH6T 5YLPDPY 3UWT5A3 -6V3QJTE 569VEAM -539BB35 -14ELU2L 1UDYACS
-2GN8D56 -6D89QKZ 4EA9774 -3MX2V9E 5V3VISI 4DJEQAB AMG2HNU -3LWAOOS 1YN1DNA 9IE0B2U -FY0JMHT
-197D3RB -8L5F03P -6G6BK4L -1QXZQE6 2D0HXPX D4MU5PS 1ZKZLBU JTRTN9R 4IRP3W1 -2188RZW -6JJ4CZ0
-FF5VM58 -ADB1I3Z -E3ZPBNX -6T24XAQ -1E3ETQ2 5RUN6Y CL6F0H2 DDMR4GQ -5T6R2NE F6QBGQ -HZDUS5O O843XH
8Z9B5LC 5WKLQBP -BVN3IC 9Z101BU 2UF1N8N -37E9MRG -116COKH 2UNMHJU -1YK7M99 -2DW8B9U -20LHXQA
-9DTKGGH FMMO1L2 -T70BJV 2BOQ47U -5FCWZYZ 50WIL3O -B487FA5 8KNUNU9 -OFR948P -1RR0HWJ BVYLJKB 69U2TWQ
-5KMV3D9 -C30CB1Q 2J8V7PN -6BP9B9C 22RFMWM 5FHGLOW -95U5JQ7 5QFXVJ6 53O95UM -BW1U8U 53TFBTV -1SJB7LW
-17Z6VQP 8RWB8ZT 2XIW5R8 EZZIJB -5YM2OWH -8HMQL14 6GKDSNV 22XSB5K OO3IWG 5KRYV7 -2G2I092 -35QC9P2
3GOOG86 -24V87I6 OXML3Q -8Z5ZX33 -28M5IFQ 8KG2AC1 -5VCE1XF -8DAVOYY -64PYU8 -50B1P7K -FN2VNI 95A93AZ
-34OA3FB -6VQT9XC -S2ZF6T 41IAU0K 3RFE6ZW -DL5W576 -8Q9E7QR -9SRF93X 7YQPYBY 247F4MU 7MOIYEP 6FK5KAS
6OC0KY1 -3HPTIU3 5U8VK58 -DGG8YB -4RNMLFL -6XBKO7S 8W7Y2C3 4ETJKVK -189292H 43H6AWM 50I6X8A -3WGKE3R
-9J6IGXN 9ZHAE5W -LHQR4B5 9L6N1K1 2OC6P39 FS9B8D -8YWSSRA 2YASCTA -8PTVRVW -7W8D70J GGKCLNV 38CRY76
-5ZBKB4J -1WXL5D6 81IQVED -2051RZV -AFD84P 5Z6JZPA -AAE2HMM -BHJVMPP -5Z98OOL 4DYPX93 -20CFNVL
-XXPW0Q -2YH69UP -95BGX7D DJBS732 -1YM4AD -RMFMD5 -GOQF49 -OLA17K -CSAZ8XM 20T4SK4 2Q8GUU0 68HAUEH
XATMCY 16CUFYU APBCR5N -55OI659 3MON1VT -7PFG8EW 1V4JEBE 463KIBB -51PB085 6JIOMV0 -1FLOHCP -FFNQR1D
-E2S3KEI B5JHT65 2XHZTOE -14ZH9UC -FXPQ4QL 6J77Y67 -GR7S6W -12BX9EI L6F0ESH 5KG73Y0 -5IU2A6A 4ALTSIL
DATMME 9LMKO42 -7914QNA LPW8PND -D46DV5C GUZOT -4O2W7NN 3JY2LSG 1D48I8I 6QIFI8B 24DQ2RJ AKKQMCQ
-D9JO7W 17A1A1O -DJK1GU2 GYL0IK9 -WZQAACH -PEGIUO -X9XQR22 7GX3HQJ -FWQAPPI 3XJMHLV -EKPL969 3TKNLUJ
1GE87HK -1GUAMZIV IU80K2D -RPG9P6D CD2VEMQ -LJ4E614 B3YQRPT -2FC1H8C -1PZPVWOC 12VS65J2 -10S0H8IO
KNUY5VN 4066T3Q W3W1OOA -VN88E83 OF68H8M -12BFEA4E HCCVVF7 -5KEU3S2 -226PIREC 15MFRXC3 -1723ABMD
PJLRHMB -RV6NBH NX33GWB -855NJ72 2QKLBE0 -N5H9VKX 2385673 -8AE90LA HKPRB2Y -1D8UVM0 5ZUX2C7 200SXUY
NATCWA0 F8IT9WW -1B8S2ZY6 2504URO -CGIK4ZX ST69OG9 -SZYRBN5 8LN2OHM 8OSF1Q2 G6FH3PL VZC2Q8W
-178XYI3Z -GGN42JV -ILV6WMS M440DZW JDH3OK9 21V9VUK -4WLG7LC -1XXDDQ 1L3TT2Z 389P2XJ -7994XH2
-3XSNYWB -NTH5MB 459GPQV -CXW4CS -GI3GUI GZU9C1 13ZW3KC 677R0KV -6HQP2RP 2KPIXEE -3MT87OM -1ZCKCEB
3314SFA -4FNHML9 -TPT9CH -MI65AP 1CO69P9 3KN14DD -4AUYYGF -PCZE7F 9QGDIDA -6JLK6OJ 7TFH3L0 3VFJU4Y
-4U6TYP5 -8ZSOWNG -7MPF5UT 2LCN2JG A37F7Z2 -2ANFRX4 3MIYO86 5JD2SLK -7L0EV87 2BGJ23K -3O7RIX 55AY9FP
2EEJKCD -DDWRDZA -7SBRJRT SFJ0UN -QY2ASE0 HEOUHFU 79WJR6W 3QQ4SYF A3JGGR9 8TZV669 52T3IYN 3RB6HKC
-A4SE89 -40KZZJX -3YRHBR8 -4BKYIRZ 1ZNHZSV -28HFRXF 6ZBKOEX 6UI1SLV -D9KG6BW -20MQNVF GVT34M -FYIM0I
6G9POHQ -7662VGQ -28131Q3 -35JJYLA RPO70CN -3DCWNC -ZI7JDW -5MCJJ03 5X9CSI7 2DMHF0W -4FSA0BY 49XDEYK
-B5XRVJ BHEQHXO AV67IN1 40AY6B7 -3VQR9ZB -4Y1T9P0 -7SK7456 -CH0DLKH -7FUTOYI -K8MP76Q -EIV5PW6
-BPZM127 -D1O8VHL -GJASABC -BEB7505 -8FJ3AOS -13I927 -8030I86 -7XH4WTD -5KYHFLY G7CYKY0 -3PA9187
SQJ9X6 FBOHOQ 4UTCM9Y -ZHBYSZ 64X1FE1 -2ESOU63 4AW433Z 69M7KL0 -2D0IJHH -2M30RUC -1G9F7P4 -1HE2SQN
-33RDFWU -1IV6ZEE -2QPMGKV 4KHPOMJ -AUDGEC -G7HY69 21ZCNKC -HNWFS6 7QQK4DY 7OZW8JJ 5IXNWY0 -6OBMOO4
2FMZZ9N -7PMTX0A -35QA3C7 -CD3158C -3PHLT8X -1871UF5 12P7CE8 C7CGR35 -EEKYPZ 2B1ZDI1 5GTQH3O -PPQ1O
IKURB9 -596XXS5 -1U7EQJI -8RSD5FY -60DDIVU 286WZ0M 9GZC0B0 EJFX3Z4 76Y1PMK DEEYPEH -40SK92D -44F65TJ
-3EZPT06 -IHZ8QI9 -A7U6DD6 5FFA9BU -54K7HAD 1P34467 34GSFL5 -W4M63B -68MQKRK -1CAR37Z -2D0ETGQ
-1258JXU -2R55KIX 6CJU4ZY I09PYE 4R60V0R -1C78B0D -5QEHC61 7548FYK -2DVO8A3 4JGJHP -62KE46V 65ZQ728
"""),
    (1, 3, """
LQOO9MX -13KX3RRS 3M5NDYSF -3PDPQVX 804ZC6O L8M9RTO -CLQB258 GVPA2YO 2V9RV8W S7RGVFU -55Z9KKP
XRV02JG 8RNCCIS -8MG798M U99PWY5 -M5VJFUJ 11HZZO0O 4B7F6GD IXLYAO3 -6X81TS2 16IXWTYS -V4J43UB
29A8RNT2 -43XJBM4 DN8AXZK F9HOXQZ WFJM7QO 23LM3YZH -8JA5HT4 -4FMTTP1 -FESD7A CYGONV0 -ESP1HCO
HRU7NJF -16748KB W6OR4WC -46IMRS8 -S496BBY -1MOKNM3 7CDN12F -F8GIR48 -2P3Q2ES -62KPLNW BOUXXUI
1OXSDG0T Y8DJVW7 -2TR3PG66 -9E97EHK -ZAXE1H6 -DT4U1M5 -14O46W0C -1WKEW2YN -JIU75CK -2IXTC1P 41WC8XMA
OBUVVX5 -1D891O2F -TXMZZ5G -TNXZKRQ -27CO1T1 -ZM5UM56 -W4II52R -HQK5UBF -RHG2N8K 2CQBFWZ0 31MAJKPI
GNJCBLX -1CBDF3C4 -159WWIM -E25WQKS -7F912YP -O1W083O -12R79XHR -42OLFTO -4I25OP1 1H4X77XV 17OLWHTX
1DQOD94Z O7FHJTN -1AZF4QKT -6NMAD6A -EFY75AI -C4SS1Q9 -SFLC657 -1436M0NG -IMLUELQ -C0CNI21 1O75LUGT
1C6KNJBN YAR2UAZ 1Q4EKI39 RG4JQEH -1ZO9GK0A -GPLWOEZ -55Q0ZB1 -PG2CGQ3 -TCYTQZ1 -1AB5C7F4 352XQ9A
I36R8J6 ZQKNGIY VTRTFIZ MDUW5AZ TLT0CHE 1VKY454A IGRC4YO -SBHX3B7 -2ZGADHD -RI8E0Q1 CVWUCS4 -X5ER20R
-PT0CXZ8 -14GLMOG0 -D0WPB71 1ZSBLGBF 1JC9H8I0 XKAS5GP ZRDGKI2 6DLAVEL 2J257K6V CLJVOHC -1EI4UNTS
-2AA4HAB 2SFHT47 -NR1SIUN -4HJ18WL -W4TKYOZ C6K92NU K7KAL2N RJKEFYS -XFKIGU 7C9MFG0 BLJVTOX VWP2WQC
-AAKTFTU -I03T9I -2DJG336 3RR7689 -512F24T -2GR6Y5M 3ZBTK68 -9W3HXGW -69TAF1Z -DKO8H7O RFA9KIN
FITV3U4 GWJP716 GE85JGN -9B2Z3EI QG27D2J -KSEKQ7 SOMFZSK -SWS7RZN 1M6OW249 5JGG31E 12UC9DOC 4DB8U2E
XWF0BDX 1BVFP8E1 E9SUUDJ B9YC5QX -2BSCU0N3 -1HVR4MKS -10DZGNX2 -YSQF2P9 -VHH56R1 -18U6LCWR -EC6DBEB
-F2NQ1AM 2G2CYO10 -7T7GMYI MJX818B EM0ZZ9 55CSE2F 150DQC3 DRRGQFB ER367JM 4WAE9NF -4IUJPQ5 -GST3GQ9
-F7QUZGU -HBIB2XX -D548XGG -BQJ3A1U -DX0STJG -50ALKV0 -43C9CG6 8IDQGHG DO3EUIP -HQA29GL 1F2Q2UE6
-2B734V1 6VZDOCI 680KND3 O8LLZY5 1BEBGP4Q ED51G81 4JTH8OC -1MUZ68P8 -19WPNWWW -1HV8UNRN -19OQ87BW
-I8JD2P2 -1IDY5JR7 -75HUQOR -RT8INDA PLXI7AH NUWQ3TP 2HX1477C -1I9RIWJ -KITTWB -45X76CC JJVBKP
-D3DVB2 KMZIY4 BRJGITH 4QGJDHZ 8VKEBDL -47V73F6 -6NYI0ME -9STF6OT -HFST5WR -7MH3Z5 -EYM9PR6 1SPF5NE
-GAQBUA6 -2GDIBJW 269X2G4 MX8MAO5 RU8EQIU -KVFZIMW P4ECTOO 2AI2M9T L8X5N62 -A1KZ8GF MTOSEYQ KLIW6ZS
RRZA5SQ EJYADP3 -11KTCOY0 -TKZ9CU5 -A3N14NL -IOA8FV4 -H6KM5C2 -11Y6ZH63 -5DR7S6H -8HM2RNB 10RURWZR
AYR8QTX H91E2O2 -RO9RY9 1QK09SHY -L06VD42 10ZUJ1XJ -20G203B 7ZV7FCT -2YYWJAE XAVN7P8 R0LFXYE J1YGUC9
-3F5GYYW -PU5ONPP -I39WHYL -OIH9QZL -P4O1YYK -OQI566J -SSEDTJB -5SEEJ2I 53NSE2U GIH0LKH ITCQ48O
ZRPPJSB -66UM82B PSX666M 1FFYLCRE -JIWYWSR 17YI9DQQ E9PGO5O O0B7YE4 59ZWM7U UJVR0NA VI14U9N 6I8O1OS
-1IFO56E4 -1PAOH3ZU -1152AQ2G -10N0CKAF -SBGTOLF -W1CXU1A -6XZ25E5 17O2O15P E1UXX1K Y3XPQ82 5NMJY0T
92QJXCB HSAR5BZ R8O9GSB -1RFZMIA9 3LYNZRO -FZ49GZE -36ECDK5 -ZZTBQ9K -1DWEMM7C -6FXLKIQ 8DH1ZZK
1F99ZYSE LQ82ZPO R4EA5R8 MQW7U3K 123294YN OMQLAJH IMN739U -79KOK5P -15UF2G7Q -88NC9NC -T6EN820
-3USIXTG -EKWTE0L -S0HG9PB -PMC5GBL 1TFO6E8V FBFJV9Z -1D95M7QP -3CGVCLF -72S7B19 -5DDBKB1 -M16L9SF
-X465L6G -2CHTST3 6REHSL4 15EG7Q5M T4C74PX XDAR8F0 FSXKZG2 POVZAV5 RDVL56G C6TLWR5 6UVIFXE -W4JA1X6
-I0AEU9E -1CRZNT50 27C42GP -H2MJ48O -QKH5BO3 -OF1B1XE SFIBGUP 1KEQ8RKB 14G6A4KT -1XCR27Y5 -5S54GFA
-199RDIAP 929SSIC -1IEQPXA8 -18PLM6OH -VU5WPX6 -8M6X1C6 1KK8F1J7 1STNMQ2F 1BCJ2KLD 1EAKHQB8 165MX65O
1F5RBJM6 6SIDUPG 14IF8O6 -1MBS0FXD -139DCQP4 -1FZSZZ2O 295VK53 -1TSHZCF4 -1VW7QQXW -1LI4SLTF W9E5WAV
18CDVDPV 55A7WGMD RMBTVY0 -1SHQKM72 -LC215O8 -12TGJ7ZY -87PG6UJ -Y5KRLI3 -140YM0EC JRQUF4 225L3SCX
209E628W WWA1YMW 15SZ1HB6 VN5JONG -7DC0SM -1V8UKMA8 -AIRJKOF -KQBEWXK 40I0RDJ -SD1J47K -G1GI6V6
139TCHME LS8H40V 1Y0M9Y5Z L8BALK6 -R4FMREZ -3LSO4GU -DERVSBC 9OQXPB -R12W8CS -UZPMSPV -JMGONRN
-589ET00 PI4KUC4 M8IHI4Z 932ZW5S NAZP5D0 XI91BXW RM8AMCS CRQT0W0 5TPKJ7M -UTEUT5U -8UQUH5L -DZX4X7J
-96YQTBS -171Q72LV -MXY1R58 -C6031SR LWM8CMN 897S9TH 18KZ44H4 OL29XTJ 1HBDLIWM P9X86K6 -1Q5YQGYJ
-2MBIJKU -IVQY4OV -AV274FR -MCQ44J0 -15NS82P9 -4NI9685 4FJV6CR 1HC2TFXL X1YZRVJ Q95UDVP U5RDKCQ
TJ32RVJ GMX0DAS KSALPS8 8ZI8Y1 -YI6149G -DZSU8CI -N8B7IKB 4NY7DGO -SDIASXG -RKL2HV4 -PRLY5WM QJADD7S
CT47GND 1VUPTS1E 17WXHYR4 HRZ21RD 1J1VGW35 QG7BE4X -CJZLZ55 -AQL5NN3 -V02WEV9 LRSFZ32 -1JZ9X5OI
-P6BMF5A -1GC1SK68 -WT4996Z 1E87M78N 1YSGR07S SRXKXBJ 1GGTYINR R508IJX 24KM1N5V -GY77D8M BROMMX2
-1KQZ9WBY -GY0QICL -15JUW8WR -C22TU09 -1E6TLARI -13TANPRU -1C7D71WH RLAQ01A TS0FJ8D 28Z9PE6K
17EUKVVW 1H064NRQ 6Z33SY4 47ZGIEJD 9YVHASA -13ZQKVK0 2BYZLAC 2UGNZ31 -8ZE02S6 -EGC224C -TO6IC6J
EYKWP6G OXII6NP 92E2T5F FLZ7YPZ IV08BHH CFYGI0A 1ZIGBA5 -758AXCP -CRNQK37 -3C2SMAY 2HYILGM -LR7MHE9
NNICWC0 UKW6J5U K154ZNK DCPMOG D3GM8SB 4REOZ09 3S8BXDI -V1IR2QY -41OL9JG -1USP4TD -5R4N2JE -9FQIXVL
-BSEEVAP 7ZQSJGP BK9369U OVITLEA FGZX4AP CMLNJ4U 1V8UCA FVJWV80 -3GARLQU 7FLP0CM -A9KMOMX -DVWY3BP
-2AHCK7L -377X41V BJC22WT 8XGS87K -5QW94WM -DW7UHQQ L3SIP26 F9GMNVE 1TWE128 KAWWNMW -8DXVRXP 8ESHS1W
-2D2A3V0 B5Z9FST RQBRED0 -QUUOH9E 1P7PPCWX -1YHOQFA 7V2YH6B D72PY44 P9J56RU 1BY153NP -3OV7SU0 WMB5JU
-ZZK9Q0R -GG5H33D -GZV1OLH -KULKJ99 -187W1T28 2AJ374J -S6B7HD6 6S45QXK 12RD2903 8OBIKX6 BYRIRX8
1JRUH80 I84S5H9 GTAR2OG JCOF2MG -1BS7MOBD -P25ZOK9 -11DCRLLB -PTKFEPK -RIJSHCK -RN36P5I -KVLEP6K
-FD4PW4H -GIHFZE8 1ZMQWQB9 -6YBIEWK QY36U8O A9RNXNX OAG98R 3XEIXAS KR35ZY9 CG0W36R -2ZAZ4GW -CIBF035
-DE62Y0P -LHNM9QK -CWWLOX6 2ZMDICZ -U8PXUFF 4Z1A2QE -7FPKGL0 JEI3RLL FXTYXIB 4FAA1BV M9DRGZ -IZ80JEO
KYUA3I IJ1VII2 HC9KDMK -Q9A6UV6 -GDU1GJJ -8KPPKRZ -VE8SXYI -9E3H3GI -6CQPRZY -Q70KHPM -A03UI2S
-TNBNI7S HLRSP6E 1PKMEUQF -JICAC5Y 12LMWP1V 1PWI76J 126BMJN QQE9R7A TP1BSC5 -39BE5CK -ZCFN0MQ
-SF6N06R -17GKDW3G -N0A0FUJ -ZRFH82X -6QQ9KBF HHI5YEW GTAIFNG DIWJ8OC N7PF6O9 XJU89YE -ILQXDHH
-JRR47VL -1X34JOR6 -JZMW8I3 -SRI9MJ6 -14SULOGV 38GD47E 7POS0NM -8MS76L0 -Q5W4B6O 1NQGQIH4 -2FU2BAI
G1KF6TE 9CDLUIF SJZARKH 1IAVT95U FTO49SX -5W3FXL8 -1POAKT5Q -TOXG9ZK -WQRA3GV -16LFF87I -VXV5O61
-18FRRQAE -KI3UYG1 -HRG10QF 13L6AUK3 FI8RE0J 1C6AKSRM G3316FY SSND8GB RJ7DK6K PAXBWA6 -WP957TX
-PL80QTX -1E5F0C1U -SLXJFOB -VX98MPQ -XTQB3P2 -10ZZ1Q96 -LMF42UZ 28K7ST8 QT6DVUR -4WG3M0U ZYUWGMY
1JXU43FI -EB16IZQ DQBU8PR 27V3PKK 8QSZ24V -4UJ0COP TC1W8GY MWU2ABR MSEEU43 6ONKM6D -P7EDDEO -NKPMPNR
-EKI7J4Y -T730VL3 -M88Q5WX -13J8G3QL 118I8FZ -7W3PQZN L2ZCWK9 6F3K5D4 JG3FKPF BKZ0702 KM2IWI8
KCHL87F GJYMDQ6 -G6GWWOB -78OQTCU -LLSTIJ5 -BAEW1CB -WEHAHO7 -401W89U -1S7W18QP -4JYLSLG 4W2EA91
7Z0EI1Q 7YSH2ZC LW5ZYSS S5CK0Y7 189WZXYD -J9CFU1T WKXE55I -7E3BZ2G G1971GR -1K1WY3 QBS66MA YNE5TJF
F8S3TFU -1BMVOSF -YDADE13 -9AVQ001 -P9Z826Q -R0UXWCJ -HNGNBAZ -XHH5RG3 -AFA8STF -AU2EC9O VIYUBBJ
BVQMTOV 11RGH4OW AUUC5ZG OP2Y15D TQYVF4W G3OAD0G -YLTUAZX -JE3E9D8 -147TNQBX -O3FAXXU -RSQUVI3
-K0PMSH6 -XF0LDM6 -GFKPS40 5T0UME7 DOWZOXD 39D45BC P7YHYUP Z6G48X7 LMEHEBW 1EMAEWET -L8R8Y6Q LER7QVQ
-1M7SCKE -986I9EJ SJA52DB UCPC8SS QZLFS74 -1L78HZVY -19F8MMOC -15WD8RU5 -7GXOUBI -1LZXGBDE -N6KPDAZ
ZVFFQIL AFW78PV FPIGEIX 11KO0XEM SOGVV5D -K02OZB9 -AMHB7YI -1A23UW98 -Y0Y6AGV -1L7G8RAQ 8OS0IDT
DZ07ADX -9XKLBDJ 15NB0FGP WHL4S2P R2BFZU9 QR8R6QT -12MKO3A8 4VSYAWC -2P5N1CS -5FG8M5M -V6VHQBS
-16CP34GB -D3Q4MTK 5N2UZTP 1ZTOOGG -2TK0T5Z B7LK5HU JSVQG5O 17C1GXLL H27ERWV L7B4UZJ -41Y07M5
-INSBUV0 -GR7RLYS -V5I02JT -ABBHHE9 -V5ETA4E -12LPFIQD -8N4WO80 155YEWS6 SVLAQQH 1GE6OHU5 8WS2NB7
19VBNP64 GEK5WEN 1DN1OKMY LMAKNQO -9GFVQMC -1A00HBS6 -CY9KBMC -MO4ODQ6 -11MPDVPC -RUDPI5Z -17S38W66
-HVX8WZI 2MP4OVP7 SJJ9Y0V -1JF3SK66 4H968W4 -A83DE5R -H881ITB -NY3IIO0 -1OKG3S35 -2I3CTP7 2PSMJ62
YT4YDFC 8SMOII8 N6MFC38 145UGMRC 19H2FAES IIMHLY0 SFI2AWL CPE9PXA -ZPOXCUD -9UVZ40T -P8SJEUG
-JLEFQCO -OWFVBXQ -HNSPLKE -HG1XVHC R563ID7 D7T0U5N 15M3FYDS HHU857I 15VRXG78 VWI9WZW Q2EBYP4
DVFZS2E -9RBW31O -15QD6X4M E39AC4X -U8TZ5V2 -1H1V2FPH -XRINDFY -TFFNETT -VKKMM2P 19OVI55P 2H1E7AH0
K9SJRKK -1489XRWG -6YJ3YG2 -9125EYU -5RWF9BC -ZPTJYC3 -ZBUXRDV -D04INA8 CO5IBEW U0G3D4X MR2BHFJ
PIYSMJ9 WLBEOVN 13O69F3K N9UT7KM EGGWKVL -2DSY0D2 -MWUSTPO -EKWNREH -YDBPP9A -620A562 -FIS4M05
-ZPS5KUS -RZJ6QMB XXFFSI7 OJ0YFFB 1AH1R7HG VJLTAU0 UUBFKN1 DH01OKU 1FU48M1P KP1VRNC 5T8AENY -I8BL0KX
-SW5URNM -UDWDO19 -V62L5UM -TJ23GHH -ZBKLBVD -KCRPP6U 17A1IUN1 QAEKUN6 1U5FCGG0 JGLVTH4 -1NQBG2CZ
-9DVSRO2 -MLECKA2 -FA8I27G -101LMCJ8 KM3XFSD 1D0K7SQS J41OMFJ TPWYMZ7 KUXFHSK 18P5AY0 -G8BEBFU
-5IQ61CS -42ZBJ1Q -C28X4Y3 -J17VOS6 UHO8ACJ J0Z3QLT 86UJM19 I7WZ3GO 4DK7HPJ 72PPT8U -NJ4N5SB
-140XBHU -WUTARNY -BJ0LJCZ -HEEOM2D QG6EAOL PVRY7J8 ITVC3A8 V9LXBG1 -15J9AIXV -4EK1O70 -D2IMOOG
-AEIYOUQ -Z27BE9C -16K5STGG -U43QHMZ -7X16X6L 1BZVVLMB SS3KOS3 NMRJBAZ 1GCP9YFZ 11YKMFIC 1BI8TOZV
HNUBML8 ER3RBRA -YY36HBA -AHLA899 -1008G2TI -GXL56OB -15Q03F3M -YV5CJLV -KXJQHFB TLD6ZKO 7RET9A9
18Z1K62L QGW64N7 1GZDG7J4 RYDH2DK 1R7XOMR7 8V6UTZ5 -HI5N7VV -LY7PWYX 171X3QN -13H15HMB -1G0ZAYGK
-19UOKGGX -1BXW3UQ7 -1HB6VNI4 1HMIFR5W 1IFBCPAU 1DCMW186 10JZ1EQD 2SP57R34 I5G29S1 -18BN7EHL
-1GZ6Q2C -ENFLXCF -K4BRGNT -169YTUD3 180JD4X 15VFPBUS JMJ1AMB MNTGU2V EUHS32V 6FIFYIE -SBI6P8U
-4T28B5S -2DQ2UGK -CS7LZCW NQ2V4DL 6KTD95J 7WL2ATM QSXOFIA IT1DG4X 4SS28F6 -SRO18PV -CX65IG2
-U5AMGA2 -P5Y4AYI -HC7KOVM P7YNB48 16GQC51C JULK079 11DK7OYG QXJD3U7 -1QM6EP16 9P1UXXV -GBN6O1M
9Q3XK9 -13N3YR0V -1P6R3612 -P11KJ3U 76L6GYQ 1R2PT10J 104CV5ZT 1D06AV8V 1JPHN1VR XKUOJ4M 16KQO25W
DX36WLQ E18S192 -15TBI4UU -NG7DWDX -225PY496 -GXZJIUZ -122I8YLM -1ERDXXMG -VVN7Y7L 19NAZYUB ZNY8Z1J
26KRK5VR ZM2H11D 12M60IRS 175NAWC6 1KF948P9 WM8HMRA AWDEFQ2 -VE8ICPY -I0UR471 -1JN0P4JE -1M7P1CE0
-S5O9U8M -188TIL4O -1H1RQ3ZV 14BPXFNE 18XF7H39 1AG8NVZH WJO1T5Z 17CN244T GWJV5L8 3KCV1LRF NHHE8V5
-1GU3DOYD 2SFPA3D -9BPCRLX -Q1GQ9V8 -1A0V8BH9 8BC14N 1CVCYK87 N463U4K UXOZJ4R UNXU473 BIUFEK5
-107U1EEC -BYZ7HZN -B1FFF3C -LKNEZUV YUGTILW NQL9T1X 12F8H9VS KYQDQ87 KMNPY7H 1YY1RLS -VEG3OBH
4CY7USH -14IAGO0F -UNNYPPP V99NIV2 19N4VI8Q LY8V3U3 12XO7185 TVDRFFQ -CUCG1X6 GZWRDXY -IZYT9E
9LZOL0R -7Q4BCDU SYM7JEA PLZK79S FH9HGLM -27HIX6H -Q50V36R -MFDNUW8 -JCV6SVL -I7H7UGU -BTDABPW
-XIJY6FU -63CBF6 -4FO8BP9 EUV9QVN BMFA5MQ TU16EGF 6Q4M1K6 CON5XQR QZXGPEO IIT3DU3 -MRZB99G -D2E9ABS
-S6P0QHK -F5U9LUW -LUAHMY4 -BCHYAID -15N4T0ZC -E93WHRS 4Y68DR 6YSN8ZZ DZ14KAS FWP19E8 Q0VFN94
PMFA4IF QFJWDY6 TE0G3VS -U5W7XTD -GXCNDHK -VBWGD0X -8MF1VZ9 -V6ERO70 -J8S2ZTA -Z1B80B0 -J3UW5RT
112GW0UW -P27SRTV NTJ1AW4 -BNLJHUS M7DBX9V -IT2R8J8 YBWI5H6 QQQI5BK SXJY81F 4UDBL5X -JT5C52V -I4IRVM
-7NMSRHX -MLF151C -E10SXBC -W4FE44C 1T2X6EH 9VIGAN3 TLYIJ7X 8LMG8T9 FUOOWEL 5TQNQ3 ZJPPZV4 10S5R8JR
AHXFXVL -1092UMUP -HJLV3WX -1T7ZU6X7 -IOVY8AC -PXCEZOD -M84CTOR -1HP6R6X3 -A2ZJSMH 31YPQW9 N44AUUK
547H1N XFSJKAM UHI7HA0 O7SNLDC YRSB89R O1MKX3Z -16586BSM -VQK157S -OG65FY3 -9EQ6G7O -YC6W3AA
-2YJQ1QT -17X6HL8Z -NCREZ8I HX7QM78 290ED2QI -HNAO9ZO 13X3RTE7 4ZTJYTE EWJC4KA 6E5TWRF I436I0W
QWBKL8J 3SX9SX2 -53AIG4B -VKFEU9E -K4HYYUA -CE5ODE4 -FL9Q1DE -R2NM2KO -ERI543V -EAGSZY4 29YVZ6L
SC9MWSB 66FKER1 7CGN7ZQ -26GIEGG LF7PCMC CXCSHWX G7NRT9O -M4C4UX1 -D9D7ASN -124H6UCW -UUONTXK
-I1QR793 -PGO3JQ6 -GCIVI2H -5Q3EK12 -5HXYNNS N7LH6WL 6PMMUD0 DML4UWU MAFZSG6 AY0ZRZJ DBQIH2R B8APZ1D
-I4796WM -RIC5LH9 -FG3IYQC -DEWUUTS -LC9WSEL -HVEWMGI -FM85UPD -KX3H7GL 6M0AYJU JFNQEOO NSL5D23
-G1P21UO 11DXLL64 82JNHTD -34B4N9Q M8LMNKC 46H6Z7N -1WDEGO0A -1BQ15BZ3 -K9VW0RQ -15BZV10E -AI6GAN0
1L5N5W7D 64NK0FC -31Z1VSU AAAY8CJ -TI1TZVX -PGMSWHQ -10JDPQQ5 -86AQWCJ -V7G0DP1 -E1KTPA1 E4TO5VB
5OYKV6X M4AC6AD IZW7S18 39DO1YM -45D52DW -7IQDUDW -7X9E8VG -OC3B8IE AUSWCK9 HOWU084 EC94C6J -J0AWRUU
ZYXK8QI -8M7JT2Y 7O57K2Z 440S8XZ H5AIQDJ R955O3Q E4QE7S3 DHC5Y0D -15BZWCGK -8UW4Z3L -FJSEAR3
-O2Q3C24 -FPB9HBN -JVOOPH3 -DGR8LG8 -5XHWW1T W7R65J3 6J1OF79 HQ2XV65 -6ECFC0L TSHG0PS TLT2E1E
6D2ZTNL -NTCEXQS -EEB1AX5 -10DPIEZO -BEKXT77 -O32ELRH -O9RCP62 -OWWF7TJ -7IT766C -3TNB189 QVQSBK7
5ZE9KNR HU6EIYC MRX8WYI DODEZF0 NI4L3AP UPD0BTV -KOBQ0T4 -MIOZCWA -FA5LFE8 -KK72DHI -121G6CDM
-KIXDJOO -XD9LHOE -L8K38LM 6HQ37JA PGGRANL C4S7OB3 E7OFQ2L 1D1ZKNRY -R45VL99 YE8A0IG -1UN39ZE
-8NY6WRS 11NBP5D8 6NAAEZW -133G8D6S -T58OGXB -YMMMKWU -12P017EP 9BMGQ64 TWERZKP 94FU4HA -35HSGR4
1B2DAAN0 -14GR3UWK -1E3IDAU8 -108RKU8T -1U5O0JTN -8HVHLN9 Q7PFR0J R2NGMTK WQ45TWH PRM85X9 -11YMUEFV
-TR4ASTL -12KJKDWN -1FT2OZS6 -1GEI24FN 11N87D86 130D4HOY H4XSVCT Y7X19RG -OR65W56 1U8F9J2W 6J5NNYY
NG5LS6U 20CXD0X 12VKQHCK 16A6DGLQ E70SBQJ -KUG7AAP -1OQ4YLV7 -101V7YDX -NV1ZL75 -RLSNYU3 -16MX4AE9
-135FKW3H -GG2I85B 2SRU91W 1869YFKJ BKY5I8J O7XUHWK AASNZLX KPW3SCU FY4R7NB X8W3Q8G -1G5B93AY
-VKCO0OO -175H1XV9 -1ALH3BXW -P6P3AWM -KTFLRMW -1AON1P7I -IU3V6RF -IZTIOAT 14JM33E6 GPN96EM QXWKSR9
12HF14WI PNUJX1F MDT4UKH H09JFW7 -USKI0SK -WL1PY5F -W3S5NUS -TE3C37H -RPE31IH -INFBBX1 -10K3FY2S
-XFRCH4H IJGCC74 11H2IGJV SI6AFU1 YG3QS6M 5WH1I0E Q6VJOXS 27F1QEHK -V4KNXVE 2HU5TSZU AUBRBML A2UYZVT
1KZX4UZY -9GRA47Q -2IB4WZ7V -1YBYH61Y -1HXPOSE0 -205BQ49A -HPJ34BN 1TDUH9C4 VETKBOP 7YFDY5I 19KM6LPL
-18FJLQWA -2R46NUXM -15ESF82A -2O65GBMD -J13XZ9A 137PA2BY SV1M1HI 1LH8APET 12DUR290 -1DQIMIBZ
-1ESFUPM8 -1C34WF75 -22LTV0IL PNF6RAO 13DF7SOV WAAX23L VVETRY2 1YVHQPOU S01BOAF -13ON9JWJ -8RVVDZ
-GH3SYFU 11E4XOF -1238AEJ5 -14VBACLQ -FQXDGFS 37J5CB WNSO8II KM7KT7N C38CQQC W2N4HKL V6RWQS6 NGKB1F2
B37GM3P -A37EAEK -RV1TH0Z -AEF2AOY -9G5QGAL 672KS3W -KJ5RBUA -10XK7MM6 -MRNBFV4 Q58A126 7HU7SG0
1LO3B3CX PT24SLG TGC7W4B X60AE1R 1DINBQLN AV5G6B0 1O7DMCO -R10G84V -D1IPBEU -NG2P1EA -109RJGZ8
-X5F5SR7 -MJF6S0G -S2TRK60 ZT6NAPY 1E5FLHLU TD8JQ0M CX8ES60 14CF46NX Y45IPVP XG7IEUL UEZDX2I
-TFVP482 -1IG4SZRI -NZRSI3I -A7LM7A6 -MCQWMUG -1HYQQ3MF -QISIFTI -V7NIVVQ 2D3SX39L N4S19HP -1L2KD7WO
FLI308N -7JIP3J9 -1HVFDJD0 I4FZA6A -A8KV4KC MVZF3WQ 1HTBR85 -4KULYZ2 -V5CW58B -7YR8RPQ -JA08F7
-O5YJ9MY 18O8WL58 WW1OT4U FCZHD0F -4O5VLX5 62MDX5Y -18Q06AHP 3WK536N -122U08X3 -TJKFOI6 14Y76ZT9
JUX7TBY OQD6XON 16ZJAXYB -DAZSYHP -126HPNAT -IOXJNHD -RGSDVTM -TRLHATT ZKKA5IT UDKZNDQ -1QNPOKXR
-5RQNAWR -13267SNH AGTN5NZ -1EJ1G5HR -11NO8VFI -S5UG3SU H3B69GE 1SFUWHLH 1B3SFVY0 RK2R8HH P7R9X2A
128V8UL2 1FJ20ZJ0 7IYER4N -8Z5QWMK -1KRARMJN -E6RA6K6 -J6OXB6W 16QP22R -1CS4BKHV -WAQGI0W -YHY7AJC
1M3WS59Z NWJVNEG 24M479WM 1V8L835L 12N2O07X 17TACUXJ 1M9OX5YQ A8Y3U9E J6AZK8W -11IK1NQI -S1FXOVD
-TUHD6RV -12KUVSS7 -S0PB4NE -YNXPZ6M -UWSKBA3 WB8D71S R2IYD3X PWWJEQF KCLQ1M4 103VLOGL IT4TDJH
1JQGLSWM W90XG0R -RPM74Z5 -1IOV8B5G -12FFT699 -16QAYKE2 -G8B8VEZ -1ABAXZEH -25AMCOAW -1ZGVU3Z1
12HY3NCB PMH1EJ3 3HT89ZWJ ONM1TVT -1PZRQR39 -19Z028Q -8885LUW -1G9MKUKN ELS1A7 14F08505 15MIDJ5L
1ALOCNIL C5JL7J0 -18ZMAEHU -IWFJ2KB -5GUB41U -13BI2M9A 1860TZ90 16SIZSFG IS1N60X 1QRN9VZG H5XPLP2
-XGDK06Q -MVXPQF5 -1726MVFU -X7Y8JAW 160B6NEW 15ETPES7 YGAGAOG 1RYDO1UP -SBJE5FZ -B94IPQU -SYZ3XJ2
-12MIDYK4 SMZHRBL NIL8M68 YA2WTUT -1FVL7D37 47KC4C2 -QWK99TJ 64ECIR1 -1FR2YPCU -1LZJEN7K -XIB11NU
-7BLN6EQ 1PQGCVC2 1452N0BD 11EGGPIW 1CSWTWJH 1151UDK8 1VSD93JI 9UCV86Z FAISZP3 -1EYWZMRO -KU8MF7V
-1DJ9HZKF -FUFMGBL -1CIX7EKQ -1DWTKZUM -XM4DN37 18R1XE6Q ONANPET 28ZOFL3O 110LXM9Z 1JDEHH53 126IWGVO
28SYX5AS IH7YFV2 -6UILWLS -SVUYBLE -4ZQCMJO -1C7MK76D -1O0DTBD8 -1HRI7BL6 -1HHN9IJ7 -1PTXA20H
1OZWVWTV 1OBGPGQY 1E49VJOP RSLOJGB 24B1NRGS 16DV8ZPT 1VKASFWV 1C7D95BH -1C758OK2 -19HSHPHH -SOGEYQA
-OVOS4WK -ZYST6BL -22DLTD23 -17GNRLJ9 -1YRNITX3 1E5AOPGR 10KF7SB5 1S15W5D1 1C2Y1UFV 31MPPJCR KPOQEXP
-NMQAK5K 92BPZXM DJ0BS96 -Q7SH6DY -GA6C18M JCTHWS9 VY7EJOX 1467B3GB 55D0CGX -3NB2QHT -FHAV3V8
-MLROFCU 15UV486M T8SBIDE OWYPNL3 1JKK5QJL 43GS9SG -VB9PYG4 EHV8RS -TSEZ7O1 -NRK2DHD MVIBAGI LJU60EK
13PTDII2 1CAIOMIX -FUQV7WW -91KOW7P -T9K8F1H -14Y2QPMX KNVB2IO 15BWHA4I 15Y1PT32 W732U0B -J5O0UI9
GH4WM7 -17W60I4J TVKVYGY -1NQSZJGZ -RALA0P9 -1FS7Q241 -NDC9U4H 1A7UL6M0 176NBPO5 NAY6JW3 P3ULURN
OU6UPO9 2CYZQ9Z3 -DWFYIGP 1JK9D2K -1X3DMRFH -EB9EPLK -MU5L9HM 5ZPLBID -1PO8CYTA -1J5WKLLB -Y9YT0TC
194R8OE9 OZ5A4D4 2LIGKM3F 1GN5YMW9 1KO2QNXV JA2H2V4 3EWN6SVX 8F21EL -5M5IC10 -D5EXRAK -SOECG4Q
-SXQ29EU -12TC7CBT -1NDBQ3YE -1LL4PLL9 -1H7L9PG1 1Q3DVPFB N6ZTHRD 1GG871JR -OMYYRE 1XU7C4EZ Q9UP86I
Y6CKNFD XOE2YQR -19ICV1J6 -24SO63MQ -RSS1XIX -16IN0JRP -13TB60BA -263SW3JP -172VG6F6 -27QO4EZE
1R27GUKV GVISJWA 23T4GWK3 18KI8F7J 2PBQL782 1DD6XR8A 58CZUSZK VD38BQD -1FHDNEG7 -1LQ262L HBNWJZB
-169AICN7 -F27KLYX 205AICTF 1PH6BTGC 2H0WO4NF MII4VJ1 -PFP2UKE -HHLJ08C -1AD9SR5S 11MVWBNO 31EVPTUD
17VWK97I 2X860A0F 13FY44G 200KW91 -1MUW73RE -14ECWMQZ VFKG5T3 12P7BEQC 1LK1EJKM 2DNA0IPI -10BRPDTN
-PR4L6FD -XOKRG0S -1O2YCLRZ 13G8MZ3C 28R1AGL9 2EICKK22 2I0TNPO1 -ECRY2GE EUGQRI2 -GVF0XYJ DL26MG4
-I67K7OE K50CBGB GYKFBDA N0CO8PU 6B15NFY -S7ESR13 4XS8D07 -9128WA1 -9SH49JZ 5QTC1EN -XYGCJY9 540GXR0
-5ADQBP J3X7API 31KP4G2 FQNVKH9 1Q0CBO5 IMTXJOM PPINRTA -93G5N3 -WLE6CNO -99XLWOT -MP2N7TS -MIJHIV
-91Y2DUQ -BO88TZP -KHKLGQ5 -8KSGFC6 -1VZV9DT ASJPZDF -546VVVR G2JKCXO MG2CDI3 DA7NZB4 ONJIDRR
VJZ5XZ1 -GV93OQA -A8U75FM -8N58YGE -ADCC8AQ -JVCNOSY -3IGQT56 -WTLI5MI -J80VCCH I9DPX0I 18TM32Q5
6VFDGO5 KMBJWNY NCDDBKO ZXYOE1D NLJ09YR 9IR2QWX -M1QLE3N -SUZNBJ4 -10E7C6SR -LF32JM8 -1186935R
-178O9TJX -1B3CTKYV -14Y7HOAO 1IDCK0XR -TC00IWG 1E801B5 Z3SD6EJ 2EWDW1WM -ZUHP5ZV -EGQ1LLL -1BACBVH8
-HF4GSC6 -E3PVVG7 B92D3CN B3FDTNU KX5OMJR -1GBIZK19 740S6D6 -PLT2CB9 -3765R6M -98WJS9R 4DLPAAI
1T2F6A6O 199QWYVF -1E1JG4GQ -1BTTYUGY -1HWWTFYL -1GXLCVO4 YYI2TFZ PPA9282 K4HUD3H 19H08373 -1FEU1QOS
-K9196KK -1HAV12HR 3RG3E8E 9KMV1X4 -LUMZBNJ 1J2ASCQG -7JFM7Q5 R7SIUVC -4G7X3QH ST6FQC1 1COL90LZ
A04ET57 QSXV7QU -1YMJML1M -1LEEB1HB -1CO4MROX -1B6SNWOB -GG5RD7K -10CIMI18 -3HTHEUC -JJ0HWLB
1EDH15HO IF8WDFQ 1DH7GWW8 FPEVNSB NLCYQIH K3O0SK4 1A3XPEFY -TD6C3LR -S7X0CP6 -270Q0ZSA -18BZNSN5
-CQN46XF -13XKD7X2 -1BU2QDDY -GIKO6D0 -DG4E2LV XFR2L4S STDP1 12YDQ2O2 10CZU8Y9 FQEEFLB HZF01DI
10S1UVBH -3ELRYJ7 -VNMB379 -CHUHFS8 -2WE3MT1 -HDZDELB -FHDEQ1N -1LKSYUSP -WU5GO2K 9HWHSZE OWSBHXT
J82EVNF V1YPPQ0 R2B9BYJ PRDNTIK XN4ONW6 1VFNWFNQ -L58UV1U -OQG5E5Z -11TYTAUO -14CXEX53 -179F44JJ
-10F800PM -RNFSOB1 -20BI67J7 E871E9K A52T6SJ 2O29PDTF -UC78GL8 -1MMXJB6 165NZ2SX 2CKIOS7Y -DSCNOKE
-T1FP88K -16C7Y4ZS -H8ROVAK -KWB0T2R 7F08VCB 7ZYQGWY CFHR9OU -1JK2OVGI 61081B7 -OQLNM3Y 6NA1N35
-MDIW291 KQP5FQA 1L9CAB6K ZJUX7NJ -S7JLWH7 -SA7SJ8Z -1EQRBF9K -1B1TL2IN GS8T5CJ PCF56MT 12EK0IWH
12PHVFNI -QY2AMY8 -NLC45A0 -18RXUSPA 9HAIYDF 113VOQVA -GCES2L3 VKHXWQJ CIW7UUC 2Y7J6H8 A26XO3N
K3BJORD T524GKX -5AHFS8R 72BS60T -RJ0IY9S -SDVNWMC -BMDCISP -LU2DQAT -ZN1X0FJ 6J4E1OW -J6BVPGX
QVUHVS NMKI4G8 3SMLE8N 2JDSWAN -1ZA611W KUW57B0 9P45LBF EP5TW2V -CYQ0TNY -92NXMTZ -FOTQOUN -P9LC4VD
-S97CDLJ -HV36R9M -HD64CX6 -2GXXOXV -3AGYWDY O5CA777 EV0D0WN 8KVS2F6 DH3FMNT GJB5GGA BM6FPC7 BWM7LML
-E8OD8L0 -UTWWMTT -LV9S2PT -GSK6DFP -WCG6J42 -R0XJG0A -DNLTP1T -FWDAGYM 5EX6BNI 2FAEMXT DC1GN0M
6CGNDC0 IDMROZU GKP34MT 9900HL8 KLC5EED -IBFJL9E -BUD8UCO -9P5F9OW -FEF3BGO -M5NS1YE -5M4YSPJ
-AZC9VFD -70PRIGM -CNV614F 18GNRDSR EBUXU05 14JY9WXE 1KLPVO0V -16JT0Z2T AO28WXH H3CUH2B 1RWM48Q1
ASRNHQC -1M6MOMJB -1E2DJU7Q -12JQ3GKV -1RGW48B BZL76DI 84Z2DNV RPF2CRB -1DURQEMQ -2FWI077Z -WL6BEUC
-A38O36X 9H1UKO4 1HBIJTFI QSIYOJL -14BMU8ID -YWJUE3T -1BQ8CRW9 -1FNYYSWI FLS3ASE 11H21CE1 QRCR4RW
1G5YGU0L -1DD5I6A9 -1HDRC1ZC -1KNNUDJY LF8NUPM 1J4TZRP3 9DI6FUK -CHAWLH0 14WDXX2B -7K9IKTV 3G4S14C
7Y1JMXF FKH2MA2 GDNZYD4 R84DVQM -BL3GMK7 -1DIZ4YQG -4Q507PN -GBANMT1 -SR2E866 -EGN4ZZE -1LCI7ZW7
-7NLRV5S -I2NSQHZ K38NAV5 AB564WU UMXZYTU CIC2LTK EC13RNZ I3MO4AT 62O3AU0 -KLF7598 -NGAGL1Q -JIR3BYQ
EJY6VB7 -AZOAITJ -5BPRQFL -YUL5V6W -FQZO2OW -2HQH41B MCRDW8U -LR7J4K9 PXA2OWR 12JN78UW SLNEFM3
A42MH8E ZN18LPE -HJTPI7V -XAPC6PN -1OX5MGO -XPTZX8R -S1FLIUU -EF5N52E -OGP8JCQ -VPH3QOF 6NR7JFG
P1MBP5K BSGU6UH KLR16MS NXBW83R LEQ9OUI 19MMA1W4 1Q8T33ZZ -HAQZJUT -E8RITAM -VC6CRV7 -14SVRDQX
-11IT5LFU -1BFETM60 -S59TK4I -1OHLZIK3 YIFXTGP QW0OARJ KIA8ZGE V2D7K5Q -LEL3XY3 KCD57KQ 3BTWT8YC
-NG9LBD5 DJIVDEP P6VWK55 1N9GHRB1 -U2XJNUJ -14CPL3AH -OMAWBXA -G7IRRHQ -2FGJ3IP GUFL4WJ -4TZPPBV
L81K05H -14K5W80W -14JFOIVU -T28HZQZ -O85WME9 YLJO4IY 11O5HITW P72IPIT -V664IQX -15MMH2N0 -Q8LQR0M
JBLTLBW UNNBZMI HAWRDHG 1AVAU2ER -O2FUOUB -18K31H92 -14CJ585N -8JB092A R2SB0GA 12F8GNDE 5Y7FJVF
J6P2QXK -1A784X41 FX0CZGU 8VNLJ1Y -H5Q9JMQ -3GG7FV0 -19ILZAWB VQEH6V1 -260UGI 3IGCG3Y -13GOF5S8
-4F4L1RN 27LPPQM VRAQDZF -1BZKYRB4 WNPWHUG -M5XUDTO -AIR3JEM BTHPEE0 NT8DS87 63QPRLC L2RU1TI
-1F96901 CBJ1VKX 18A98K7Q KCTGDW -VYXWM6Q -4S23OK3 -3KPSDMM D0743VX -1EFRM0PK C4YXOM3 GRHE62C
-1E4WHM8L -4W3UBKS CJ49FXE -8AO4JXE 54WTL8S -9UE08CZ HHABBD2 LKDRJEY 1AG7ZHY7 4KT3VMZ IZ37DK2
-11TA1G1 VWVPVU2 -57FWO2R SY4YFQG 9OXG63V -PUF5IF9 -GUFG98Z 4XP085S -LOJ0HE7 -H4IQRND -EZW642X
XJX9148 XEHCI44 1PYDG9EF -3WHUXCT 78Z2Z76 265TFVS EASARSZ -KTF2VLG -19RNIIRM -OO9YQL3 -23E8WI6W
-2V9E3YC -1ZEB0V07 -RSI9Z3X -TI3S2X1 82YPOPH -N3TFG37 4CHDABHD MCAAUMB C41JHTB 5HR87YN -1BEZTGXQ
-31ACWB2 VXRC2K9 QRDTUGR E097TR9 -IVSODEG -9Y7DC12 -VZCAOQL 1AXS73FE 1HTYOHQE QM1EGV8 CO7V2QQ
-83ZCPEC -164GYDZB -WOQN74C Y1PPRWL N9OB1K4 SF1HORW -T1MPMW3 -J54GY0C -WOG3PVJ -19FJ5OWG RFOXNU0
1GEHU8SI 1HXUPFNZ -10DINHYI -1DUF77GA -2JF5IAS -19T7ENUS 9EH5OVM 9L97Y0U -22P1H9F9 BV7SVBA 61AMFXN
-10SQTV84 5HU60OL -1JC56BR0 M8PVA23 QSHNJD7 1Q8L7HS6 -F0B4BEP H0KVZ4J E6PV8JO UQ7AW93 -PI2T0Y
194BCUDU GQSC6JI -1453XI0C 2PDHBMJ -KGYMD7W -43PNL92 8P2KO66 D2WTZOA -YM7IXT Y7R5LI6 QBMEMWU
-16J8CO0O B3ETZFP 2PWVNDW CVB9Z00 -QNAABJF NUA587O JAV1KE9 -11Z9SMWA -5LC83PU 4Y6BX4X -VU2X326
-186VF3I -HXENCS1 BWZ8YBN D35UK0M 15KWBD1J QRL0YC 16VET14I B4VNSDT 101WLKB7 HWA75KO TUO3GGD AJQCST7
493DYCL -CTT1FWT -HIAOZDM -P1FHX5S BSR5CS8 -TW4FLY9 -15E9JYYS AN9YCC 1A5E6XCO 16BCEQJ 17671AKO
2VSU9WS 68FFNGN -OVGINCE -BOGD3FD 6JLX62 -2M4FNYG2 -J8HOMLF -3333U75V -ET4LMO2 -PUYHJK5 -11EKWDTE
-1LHBP71K 1QUSQP18 QVYHPP4 3Q1X2EZD NGSVBGD -6AB2LT6 -BF3EOHV -11LG2A9W 91BSTHS NPRC1TS X1WKKQ8
72V74XP -7VFZSJ8 -7M6F8FB -CC457IY M6Y8O5A 1ADENGSS KDDQR2D -4JEBD7U FEVOCJ3 -13CT9EET -MEOSAIZ
JEEVL0O ITXDADO 10GK8KSA -B1XZQR8 -NIA31HS -AAHCY1I V5B126T WL27Q2O 12RX2Z6X -CBD557A -LX5E0C9
-HOSL2ZD -JN20B0I KBEBITN GA4G8XE KP9OH9U -1MLTRXRP SP6UUG 3GF05H4 -R3513ED -2XOFKFS -1CZ37W3W
I517NJU -22VM6R2 WFVFY06 8COTXLV POSKC77 H2VE4QY 10JFX7OD -28BFU5D USP5GME 9J1PHIU -RO74BZQ -7AUVVYM
-OBCU3K2 -10FR8BK -79CGZIB -C42RDZ2 -B4H8DXR J08EJWA ONI7UVF J6MEMFB AGSBY6S BXVWJYN URQSANA
-LP7W1XI JM0YUES 4VYSWTR -11A70CRU 4UMDVIQ -A5YJFGM -U8KPVE5 -OB5AEU -9P7J9A8 -BOPM616 LJ4MPUH
1GR3TLG2 45OYGLL QNG1JFC K72HOAO V05JEQX ID68IZ3 XJEP8B8 16ZMWWL R3JZ8L -FH2A33D -69BL22U -OBCYA60
-7K97HRH -45H8CF2 -K2QIXAN H92C8KX U74NF21 -9YLA7SC VKAW5OM LI2XXCE 2PWKICD -DBPBZ3B -4RCYVSX
-2P4ZMM -1NPFJ1PO -MVSZQS1 -239HIGNO -RO0S098 -1511BDT2 -EMKZRKC -ZQSWPT0 1GJ90JNL CF46KKV 1F9L27G5
SEG8TGC 2405KIZ5 MSEUC5T -6G9XOSC -548JUIR -11LZHY4Y C074FK0 OZXQC7T O7KJ55T -2ODFG11 -90QQFZF
-SEYEQM YLSHIT6 10EQ2JTQ NAEXQFC Z6WBJX -DCA37IA -WL606JF -V5KSIP6 142QXHXU YMQELBP 17H1DS8X
-REZM7P1 -IZI6Z9W -ADNZOID 10BNDBE3 13KPROJA 15OMWR7V -BM20I5V -97LRGWW -EA8O88Y 6WHAK 4OWMXCX
CNYDWQV 9IO58GZ IZEXBJP -3ZIVQH3 -2M9D1SI -S45ONKB FVONR15 KWW51OW CHPTK0G -9HWZK9X -BH7QALK JORHX5B
SF5WONW 1CC7II46 RZF98WG P28ZQ3V -T2BD8G0 -HWGAGMN B0ZDXCE RC6713A CJ99B0Y -82KNQJ1 -QBFD0NM
-VM3ZUFT RCQ4D7Z 1AGQ4SCJ V0Q8W1Q -DO0VUZD -Q9YDRH5 -U69ENYX -X4HBFX3 MV60IXS MMGZ4TN AHZH7I1
TCPR71Z -F3NAWM AHE49OZ -18CNJHXD -CGNF2PF 1CUK99HI 18RXSCFP 5DR9D1H -CV4TKD9 -AVU81YB 18EFRQL6
1XQ3DD4N 12QKMSBG 5VG275D -FTPNEW7 -17PJYQHC 11TW5B1L 10QFUAGG 1DCNF2WC -WWTICX6 -NEFZ8HF -QIJHMGO
1CTZCEAL 1UO5CD1C 20R0TQZL -WGJ8USC -1D3JVDNW -BOGG8FS -N1517O 2RAAUKX 3CCYNCD -TL0U0P6 1WZ91CXS
-2CF3E9Y MVDHC2G 3TD3ZKO 143PKNVC 1H4U336O M5Y7ZJK -4EU4CNH -23HTG8Q4 -14MXFBR3 -15BX4FBJ -197SYUC0
-ZF0BOPN -1E4P84D0 -FFT7J3H -9CXTBY1 1HPL74OJ GGZNROS 1DR63ELE 830CUAI W6JFPKX 10ZDH6X7 ZS1FAZ0
-1ETNVAEB -X0XCFOI -1QN3N535 -18ZLU0OV -U2KV05I -131EFOD0 -1GYC9L6V -OHIN69J -EKTSJJK 10XORD36
FU6N0L5 146T0WRW 1DAHYHV7 RV18UT3 123NB9JZ 15HFGO56 -VV6LOGD -1209HO8A -102P94MC -WI854ZI -1BNYJKWJ
-OFJ3KPS -1Z0KKBU4 -12988AK5 PPQISEZ 15JKP07L NVWKRHH YYMQWBP XR7MECG 19FHVNCE 1F7T4Q7M 21TF3YGT
-XNBOUW3 -1151RN4X -1REZYXWQ -1J5ZH2OZ -1OZLVFYS -1ACOOC7L -1HV9NVF3 -21OA8RF6 VP9YIGH 1D1ORA6L
1EYS5CXC 1JPWQAZI EQ6TTYU 1KNSJ721 14NSJXC3 151PGURS -6LHN6V0 -1EMJLRA4 -VKPQLZ9 -VCGPAMO -LDV7UNW
-XUX6YTA -VXTD0YU -1LW5IKAO 1UKE3EQ2 -RP795B1 -8YO6M4T 69ERM0A -8482OVJ -TQS3JWU -12PXI6LR -HJGOSP6
NVS5NX4 QIINHB8 -1EL3QSO2 -1JXQ9N5C -R2M64OF -2DC1I2W -CQB3RUZ 1LCVJZI4 -1GGUH8D0 -109GFTXO
-17320BFL W7TJZ8M JDKUBUW ONZLTF0 -NPWGUJ4 -UVGBHTS -1R6ZMJ7D UJMX6U1 1DYI4KJP 8WEY1G5 -LYSCH26
-140XWST6 -W74JMQL 1DTKMJX4 -VVA5EAO 17BE2X78 A4VSXKR 12Y5NVBA -6M3A5S7 10B4SRKN TKX1HGR MW78T0Y
8PHI02J -14WXI8WY -12G03WOC -2F3VVGA -KD8HT5K -1556FE4C -NMA1D47 -B13ILST ES9T7JN 1QK9BMG2 56KUHE2
-EQSGF1J -BHY72RJ 1J7UHM2S MUR8KI8 T62N60K -10FV8TDW -73WE8K7 -2ESHV3R4 -1W04R5W4 -1CBWOIRE
-13IZ046W -1T5XYE0Y AS49XIA -6X5SWZX 16NX2Z6U NJ7QGZ1 LHWJ2N5 NN602L2 LRFIKI9 K129LFI KMGZJK2
-Z94UGTS -WM64JTL -PNBS17R -A5551VR -ZGFFJ1D -ISNUT85 -SKYIUC2 -GWO4ZJH 8CWKQIJ 1HI80X56 10TP9CB6
VX5AWBQ SLHLXMI 193HE7DP 19K16FII 1F29J4VR -1BRG7EYU -PUAHF87 -23UAOCBF -9I3SWBW -1C1OE5ZD -SUG5MCS
-2F2617PN -1KYFX79J FJFGUSF -7FTH7ZL WIPH9MC 7B9VSB4 O1IAA0V 24NZZ0JB ENJU7A XRDYMRD -A89D4GH
-O9YTGCH 4HULF7Q -WBFE94E -2UL665M -WJM4P54 -1JVXDRJU -1KDQLPTA 13AMWREX 7CE34Q1 31WDKK1L -10XDRT4O
4TMGJSK PLSNU0E -WDL20JY -1AGF0D9T -1V28EVRB -7A56ZR6 N3ECCJK 94XVZCF -1HPTHGMA -242S2ZJZ -33SQTE8
-K4CU3C6 -79UWGWZ 1V4KHJC0 -ALZ8UU0 -ZTKPTNC -197J3E3W NBI6YJQ S0FC92B PHGID1D -11RFEUIH -1ISUPJRI
11SPFJ65 1IW8G2O9 D8V7UTT -XZAUYAL -Z7RD177 -1F1AYMB7 22I75Z3U 7943QLH -8QTZ389 BN9K4VA -5FKGJJ5
-T1R7EC 8D2JTYY 4E2AVGK S20SG8V -7M84H2B 247F4VX -474I3PQ -21IU1 -FMBLIXN -KKZWVUU -5ZC6MUA 1HBDX5P
-843U1RW -AO683T0 569OKLY 3ZK7W6Z MJC71S7 E34X0DJ -6MO8DWQ 3MZGZNI 8HHY9OO -3KYIYVT -3F008AZ
-6206I3Z 3MPDA5B -1NNUGCY -DNW5TLB 6PFC37F -BP3SY7Q BSOK96Y 7GFVSXT -K9R4ZSF EZ7YJFC NDI3Y7G 61009P0
CBCK0XK E2J5WZ5 -F5SLXZ0 -1119ILXJ -420T5QX -96HTL2S -KM3K0VZ -DTYGOJ8 -K3PNBLR -KYXDOSR ALDZF0S
2C61LEC 2R6U4NO -303B9GM -JW2SB6 7BKVUEO -4AQAVCM -8EF2F20 -F0URLPW -NBIWTCV BK9800N -DLN6RTG
-KEA1QPZ -45QSGXE HYR21O8 -1DHQILL 2DEHNWG 1B13XG7Q ELDCYPN TLZPGUD 8BZJPQ8 FAKDM5Q -3CMGNK1 39X1189
-M9P2VP3 -57OA7C -BK3OG7D -OM8Q4Q1 -TLY1MJI -ERALKFC MAUGAIQ -6C3VCX2 7LEJW1D NJBZF0F -GA8GDBR
14NDIGFZ 18W4RECQ -LPJKV2I 1I933H9 ANPKVIY 1R0LGQ -SV0PPCJ -W210G68 -G17F1YA 8NV7ITX AFKQFQU
-SQHCZIX -PGB1NE0 46464CV -GGL2JR 16LFUYT3 -SP7T7CK -O3RB996 -1BF6MVVE QSAL4XH J6UYDD2 GAHCUDC
-10G0PNN6 -1BEE5EGL GAIFVLD H8VJZ7Q 2VT7ZD4 34S60UC -FW3RK42 -JX1LGNA 12JWHN26 O9K0G6V FEK7HNV
-8CK8CVU -49HT22Z -XDCU4KX TL8STNG -Y1FUXEC -FDHLIJE -6R2SOW4 3MDEK3O -4ZMI4WW -D0IM7PP -Q42YYUF
-36S01H3 L0BC9ZK 9SY4OZY -G1G64DO -KBKX090 KQUNH0K 43X4A15 NAK0YVC -O9M4051 -14G2TJ0A PQOT41T
WLMYM0F -2HIE7R8 19VB1IXF 64YJ70I 10MFQH6U WEZU5RW 1HE7BGP8 -RID8W8Z -JE73OUV DW4QA1Y L0Q6N1H
428QVBQ -1Y9A8JLW -18IVK3YG -PJWQ87E KY1GXXC GO896L6 -S7OWYRV -JZ3UTXN -GWE73A5 IAK2EEX 14LRZ2J3
-C28VCPJ -V3ZP6XS DC19BO1 H1XEQIO HRFXMCJ 3I19ZJ8 -12WV68X4 -7BEX6SG 1K355SR4 UM4Y14P BL8MOLI
-1370LCVY 1A63SFR1 -J4J72E B4SN8TE S926A28 -1P9KYZ9N 6W4MPN8 -ICWYYZR -2WELFOH -Y1PVCIU -1AF9QH7Q
-FEVM1MV GNJJ2CX 1D0OI9LI CUA2WAL KAG6ZB9 WF67WZS UL0QUVP LVEYSPF I7E0DJL -8BW07TO -11A4HSIK
-BKQXQPC -L64PNUB 13DRO20 -LXSWAUP -WK1IUBG -NS345C3 17YQU5W0 GACDDRF 1O1SPV9Y XW9NW8T LENQN35
16OFQQF0 TK9LHIK J5O35EY BO3LFVO -12OQY0CC -9QVHMK2 -129YK6G6 -13ICLS7Y -FGFPWAC -OC5P46U -N1GXYIY
UNZT7MQ 11EN2S98 PBSCMGW V97IAHV 12Z87V5K HUAT2N2 1J51JVK1 SQTBT9T -HRCPPJ3 -1CKSK2E9 -M0K7OVO
-JVD7V3M -S8BGU3R -1BP0REA6 -18C4RL05 -158E764M 1795ZS5M 1F7RTADR 1JKVQXUQ ZP1US2M 19HB4CXV 13IBH0H2
W3CN09J 1F8E12VC -WXKHYHR -11RKANVU -11QI4HPX -121I55ON -7S2HF93 -1ONDWU8O -R8WBIKB -QQWOG05 O154WFJ
Y45DN90 NW4LESX YHPVSSP KKDFDPR 10Z17IDJ Y4I13TL 19GYYVC9 -1HC8HC8H -16CDLMD4 -19FI0QY2 -24P2VCVS
-FZYYFFC -O11HHJN -LRVRAAA -6JVHFMK 20LINWCL BCJIYFX 2YKZD71 3FRPNKH 3BKTB18 MFS1EBM 6LFAXAL
-AA3AR51 -8GGO7Z9 K6LMQ8H F4BKYYV 1GEUQHX 17CFU1Q -PDNEENN H05FK7I MJM5OCJ -JG84LDC -5SB1K37
-EIZZYGG HU455E0 ZSJ7WCO -IWUVDRA -J6ODBCJ -5ANETKF -3LGKVF8 61JTK0T -RZLWHFS -5B9FFMK -57XPI96
JJP5KEE JC20OF1 GKAJ3BL -CFZJ8CK AI4BWKF 15FFSRVV HW59BIF -C3LA3N0 -LVDB780 13D50QRK EVERJ6X 1DC6RE8
EA04SGL -1H857DPW 12CRZQIM 15HQ8N01 -MGHK29E -UPOQXIQ HHK05ZN 1A903QWI -10H8ZJQ3 -Q20HTN3 -4CMOSBI
WMNF1EM 141N6MLP -1DCETQ6D NMENP96 -VEN7FCP 1456EX8G 9RKV6Y9 -59KQ4DV -46D6ZQY 53M25Z8 GDHWWIQ
2POTDOX -4R6NYPM -P9CMA8 BZLB5GE 2UU5XW2 53YV4K9 -31T9JG -F5X3NM4 -2VASDBU DX7Y8IO -6A71N28 -4NBDUT1
AUIKAEZ FU62FKI -8SQPJUB -EWUXCNW -2Z78OQ8 SABO29 52F3366 -I8Y7ZL3 -4M4QDZ9 H9L6U7T GTJDIC9 -OGNL5XE
-B7BCL6P -JUJVQ4C -4GK8T8S -IWR6TRI -M1H86G1 -5GNB5GA 4LR0FK T0JRRYC SLZEO5S CRQOJVF HTGRTSK LF3FSQI
F8KVX75 B2EPJ0J 2PWOQR3 -UZ1CEJP -3UJALK9 -9203OZ9 -23SCWA6 -OTDL6Q4 -8G5OD3W -JL46YZJ J1QQFF9
4NOSZG7 TQOCMWC 15THTIR5 MY2CYW9 NFL63E6 KJH14XA -E6S4TQ -56HUVTK -9626FUR -7A6COSC -8SCIRPA
-LDKVKKT -BHHXLN7 -RAJ6BCM -G1VA10S M7KZM8M KTDOJGC NH29RBY 9OTAGD3 10EGTRO2 GNY0C6X ETUQRIE I10IT8Y
-FOSDZHG -C1OYI6B -JSO6RXB -IQD66F4 -48QIZCD -CO1LPJI -HSUY2IV -GE6ZRTP GZBTBFM AJCACDM 10H8BS0Q
4GKLV4W V78UO7Y 2YUX61Q Z8XLIWU KLY2IRI -19UX2JB -V4CONJD -62SN6UR -NNZBCLD -L82U53B -U0QZIH8
IGLWBVR -SWSWJW1 PJMXYP 8YJMQJB -1DXSWVN RHETW62 3OIGMUE UP63R4A 796Z5CA LH9Y4R5 -HYYVBA8 -BM8ATRO
-XQ8NQNN -LFN5QIT -BBK1OHK -TH5X43D VPTJ5Z -GTSD7I4 BS4CKU7 25MBU9D -5I4CQEK BJ6C7XQ 18AHMXU8
2KJ0ZG6 3WJUY93 -2IT0DU3 -M4YP9AA NELKY15 Z5V45AH -U1NTGDJ -1RNJBID 742JBT5 -GNU49R0 XCKVF29
-PUMCL45 1GRE57J K5RQ6V0 -6JA9VYD 1SHPR2K -52SY14J I7NJ4WE -4MC7Q7F -LRBR3KC 7NXZFVX -BJIGXIF
C9ADNBG -ACDXIYQ -KL4GA6H -8VI9MUN 51V6PSV MYEPBD9 -3QS97OY -8IPG5T8 92ZSN9 19OXLP8B LNYS9M -7E4EW7D
15W97R0G 2HKAH92 USX8U6M -V5H7FDE IDRM0V B00YV1X -8D5KW6V -G0DJATK R69INC9 ST3EOWN -9HMQ9S5
-2309WPBS -EV01Y7O FUBEW36 O71SMPM -1JTTMM2X -8XRHR2D 1DWZNOQM -11891YK -10YGUAZ -23H9E32 -31J33ZI
-8628JRA 5I06HKR F6H4LOK -4DA7QQP -6RKS6EU 4KBCO8G -4LHIW7Z -6GQLJM8 -2PZ1ABO 9KF7CJQ -3AI5T4N
-73EDDCN -E75TSOY 7M5TGR9 2J5R7B2 -59Y3UML -KMVTPI3 8UE43RC -244CYHG -1UHWLJV -FB12O7C 3AVY76N
-TRUS882 1UB6SYW6 -2H3D04A EA2WZ8Y 8IM827O 10LD5MKH 1KHSB6SX 4SI98VJ -M0LLIZU -18C2PC13 -7VXAL2X
-HKDYY4A -OLUB2RN -18YK7J80 -IF2HGZU -SBUTWL9 8T8II6C 12NITVDX B6LMPDF MD0BVUY 2MPNZR HZ282ZV
VNZCAQ3 K0KPO3A -1HAN890U -SN84J97 -16HRDSF6 -VWMCCZZ -SLORNK6 -U8Q42IN -PQ2IPXA -P0UZ0VV -AWDINN8
19PO9VR0 G91KLE6 N3VCQVK 1788YYX1 KUUGKW5 Z03JPBV GIQL7M7 -1ID8NBJK -1C1HJRZR -155114P0 -YVIHNIQ
-117XRPKF -VAKZRUP -1779CEP5 -12DLHQDU QBYCJX5 18OONTWN RHIC0H3 LCTGPYR K1L6Q8Y 1520KONO 1E1SAB6B
17FVZ93T -1CGBX6HF -1MW3OAUQ -1BX7I8QI -16WMZ7EV -1FX40NH0 -QZW94KY -197730B2 -Y2KVC7G S0Y3NDP
292JW742 FNAUDNK 1IU0SQTN HV2R8XV 1IINIC4V LI9CHJ0 1DVSKRTJ -1HI6KRR6 -12LKG3FC -10GSZW24 -12B09HO1
-SHZ0XTL -17BX3UHU -10XWOI6A -14PXFDI4 18BESWGW 1GT7MK02 14FKM6FZ 1NLIHBHU FJU6NK2 WIHM2DR 76J3DHH
CDTIW1M -1CRYJ6DF -K0EPJTU -16J9ICFN -C6FLR9X -MVE1ZFZ 143N372 -QA888IA C1K88OG 1X7PP4QC -1273LBNE
ID76ZZ5 -M0L1V8B -1AMXTL5T -Z93LVN 68IP1ZQ -1GI7UW7Z -19858972 -7TITB76 1P2QJ4LG -1GBFIUMJ -1VZ0YIZ6
13QRFSJ7 QEUDEC5 -1VN4F6DW -27ATU227 JCCGDWF YGQP3HW -XHTMW06 -15A38V2G 1MCLAOOX TEEMSVD -1LL9Y3NL
-11YQF6LC 1VBP75BA -BU9HS90 4T5DLS3 -4OERSVS -K3DV5QX -6YGS5BE AA0PU6M -K375N9C -J4ZDEB9 5OAM1KZ
NKGM32S -Z6F34CN -127HZ2MB Q48VLU8 AMMCKSX -B4LRVFN 85YAQYF 7ADWDLL EQP2ETC -8ZF9D12 MQMG9JI 9PKLYG8
-AAXFW07 -BPDEO01 HZHD9S5 -MCOSG8S D7DPV01 -3CLIVS5 -TBHNV4U -4375RZI 9EDCZNE -WLJU0LL -TLFA2Q4
-9ZBCER 11BKY5VT -10G9TJXC -1HY0FI54 MLUM3R3 KKM7CPR -R85TM41 JT2NFCS GZXXPZF -N0E2X25 -NLG7ECX
WZ1Y6NP FA0LYEI -SMYQE1M 10IUTQSQ -UJ8G9LD 1HIA9966 16OYFGS LELLDDV 3QT6FZF 144UDQCQ 191MSYE0
GNOATW0 2TYLUMX -1EZKV03M -XALRT3J -WJIIPDM -XQ7TLK1 -Z6WDZ6Y -10T4NEKQ -F6VB4GU -1ZB9RMH 18VX2GWQ
E9B4IVZ XXL9R4Y 4MWJ8Q6 SHIL99I 10SUO8DQ WM2JYZF -1D87UKEF -OFOI4QY -1N5PD782 -16NPJXYB -Z4PHP5G
-VLSSONA -1DLVJALG -HJ34P3L -5II2PE7 12AC0IQZ JHUSI9N PYMT77V 12OE9X7E QDVECFZ 16AHBF27 ZXCUXBV
-1BR1SK0N -YLKSPCV -18U69RU3 -KLFJ3H2 -1NC5VR3Y -U1VCODP -13R1RLHR -136SNUFC VYJE1TU XZQDM32 OMD2H6W
N3Q9RND V4DVG0J 19OZAV4Z 13IJUAKS 1D34Y5C5 -10GADWD4 -VMREN8H -1HU24KRA -12EYYN5D -1RUFJV3B -YG5ETHR
-1UYF1R1V -1EQ36JND P52VH9R 19A8O6RY U1WAJK2 1BLL4J4W J1USFBI 1GLIAMIP G7ZI5H3 113GC7PT -ECJV1OD
-19AZJI67 -92U6YCM -RTE8QVN -HW1ZOMO -17OK4PHL -RRWBZGZ -1BDCC8WL 1DDSIZOV 1BV19G4I 15V29308
19OGLK2S 9OKVUCN 16FNZHDU J2ZMOQQ TN5WB6P -15A0L338 -IQTZZ6E -ORD55IG -F522NOY -URT6RT2 -654MBQ8
-RVUTSG5 -1JPOOSI 18RFA5V3 1MY6PL0X UPH6RLR X1212GX 1SJK04D8 -W5I65EP IRAMIMN -77YAYI4 -19RZMV6H
-2ZVRQEG 6OY8KTY -10ZCZP9K 4JO6ZT9 1ADXGJUJ -1R4PXFFB -2B693QD7 XLPYFHD WDCEZC4 -1AM3COJU 5TU155E
17HMX0TG -7D49PF5 -Q3X0W4E 1AEOO2KA FTYDW61 -14LK1VG5 1APY5412 1JUQOKMM -DLF2QYP -H7I34CL GZXW207
-SY61BN0 2N8L8RT -3MIL6UY -A7O0MSM -1XXFUAC BFFMPLG -7LLW0F8 HHQSLNT HRJ0JEB -PVTLTFU H4CKFFJ
DA5LNUA PO24H9N CF517SP RE3NG5E 1SIQIDE -NWS85I8 8GEZDU3 G9FTPMU -RCFIE82 BUUFVUX 4BV5D14 -14X4CLZN
-43PB50M 3IW8ZS -TZYDXDZ -9ZYP02F 11KIJ2V7 -S1QYYML GMF0YYU U6YL68H -ZYH20HT 6D2Z3PI RQV0BFK
-2P5L69O 1AJE0MIB 79LM6RI -12CIJU1N S0YR7RE 159H3FJM MN70B1N -18AAPG4E 4IUE93L -IOOBXC9 3WPA8FM
-W3YP3JS -1C6MVDYZ -D641MNA A9B0L8L 1KZ4K0KJ OIZHK1W R8GTDEF IYB4QLP BXJWSWO 1BPSELKO DI6PVV9
AY7V8A1 -VVMIFD7 -DBDYH48 -17QKFYWN -5PP6441 -O838G8Y -VDZ1IRS -IXYH4SY 12VRZ0LG OWJ2J0X 10BFP6WM
QD8XKOR P8R283R T5F557Q JY1O1AA MSX23V4 -2G3YP02 -GYQ7GJD -ZOO2L4 -HJP1AQV -1AYDDK5S -IEGQQXP
-14NOUA4F -1790HT0A YXZLGDP W5V8XVW W79O97Z N42FPPX 190G0QAY TVQ97T9 140QD5EG 145MJEZX -17GR3DL6
-RGICPSD -JP1ATIV -QIWKR88 -GQK9B7L -XN73GYX -TMMNZQY -QBR5NSO 13ETQ868 14CJWS5Y 17KJXKWQ WSBW2C1
1O3SZ50G J62J9OG 1DPDKRZ9 18QBNTZI -XTNT3KZ -23TPW181 -C2U2R1D -1AQQIZSN -5GH0OCB -Z0KY9UH -E9SJQ3Y
-109XP12H 5N6AOT1 1GEA3Z9N 8YDJW77 WJB3HQ6 HN8C1PQ 1BSWT5I0 COROCJ5 YX7M8VH -13C09BVG -1R82OPWB
-CTLKILA -1KX05ZWN -LPMQ6VW -1F1OOYGP -5142RC1 -IZO2E4I VXN8QYC PVDTQNI 17WJ99F5 EX0VCPI V371XOU
I6CK0ZM 4JI2M3R 7GVNYTI -1BCNL1HI -1Q2XS7Z5 -ZZGIGLS -ZZ36LCV -1ELYQ7B3 -144EKS20 QWFLPW -K8OS1DR
2GELSNKO IOXGZ22 -87IHFDL 5XVZKM6 99TMBZ -4E68X6E JR7TZF5 1UI0HO -RSPLVKW R9YWAEN -4L8W7X3 -BUUPTWY
NMVVJ3X -637AGQB -K5UAXSA 7325R09 -UHYY1B4 -APPWLOW XPRC7DF -UA6KPVR -FUHFSYV 3FE43IM BYEIH2J
88EUSGR -9BCIMNN -DPXSME9 7SIZ2C9 DL1EMRQ 2P3ID8A DC0Z2 HQ1G5RS -EENQ3FL Q3CG0RW -9KX0R9F -BCYXYKB
8BFVK57 -C4WNM7P -2V2JSBN IZSLGET -AEIXDZX -M2HHEXH 1VYDCNU 7AL4CV8 -15623PH 9OEGVF -CGMF15I 66X2VYN
HR0MG3D DK5HH1U UXJFDN 6DFGW71 -8CNW42W C5M1ASX 1GA2K0N -7XZZMSL 6DSD2TK -9LJAC4Y BXI5TQC -7HFISJ5
-I40ZB0E 7Y3SD26 QF7QB65 -68NBGWI 8ZXAV55 93A5IKP 19DEW6C7 -3BG98F -1AAQMULW 1D74M7HH -WX1YY7Y
WJSWMXM -JGWOCNG -JDBSNXH 5QAUMUF -1DJNXWNC 136QQTHN -1ABEDOJ8 -1EMHDSV6 19TNN2RB T1455KP -3K9GJSI
4WBOCOF -2CPMV1S 14HQ0ZK3 BEF4LXL -131ZK5VE 12PFXO9U -SVWG1WT 1A17N5G0 -L7PWDH0 -KHWZZKW 99R71TS
-1DDO5VEH 16W6997V -19729ZQB YLQUZ20 D6Y615S -1SBYMS8 -MWDEVBE BQU68U7 87XNEK2 -9RE7N0K J5PH5JX
-AMH9SBS GCFVODJ -8U7HBJW -BHZYLFV -C5JYLTW -JUNG1NK 5YJA2RD -2H38AGI BIOH898 1E8E6C9 E42YGSZ
-HORXTJL 8E7C9XI -9CYXYMP -7U68999 -2PAPZZJ -AMZ8OLB 2DLZM47 -6Z5GON2 -17NR7K13 -8E02V4F -38262G
CSDSUQP 11YM83P -18TNE17P 2PTB0U3Y 4S53C2C NUN4JPM KA4VRCX 1F1F53UP 26958JH8 EVK4807 -JIZAHMK
-26S6101E -14TOO8IT -151PE5YY -1J4KUUV9 -1RMGLMLC -18P7J3HY -127M47W3 -4J518QJ 1LL84X8D N697G3O
1E9VURVV 5ZP2O0R 115IV6FD 1ERVSS9G 14GTYJ9P -1LQGWL75 -10SI60VS -2BQK7B19 -1HVOSZL4 -1CRZYT17
-1KKBZS68 -1BDI3B4E -W98FL2I -4WKOTLQ 1G30WKTT D1YRK2R 18LNOFAZ 20AXNZZS 10MIQMXE 1G861ZJ6 19MSL29G
-1VRV5JJK -23CC0VMY -1HT90PBP -1ECTV0BJ -24B4PF7H -1EXHA2Z8 -1WRZL35R -1OUC4Y3R 14F0JCZT 1E6MWLJJ
13T3HV6Y V7MBFQZ ZRBU2PN 1KU5G8PM 1M6A65YI 233MDVTK -212MHM5Z -1RHR85H2 -1VJ1W4HD -1LG5EV82
-2BVHOWOW -WO8LX9N -1UKM104J -1URRJH11 RTCRGDN 2VKIUVYO ZPHKKIZ 2CWPDEEI U1F1FQD 2AL0WJAT 13A5RJ07
1UXBIT8L -YLNZXJK -1L1DF0IT -11JT4MEP -1NWT5EOX -19NXXXSS -1OXJC065 -12PQC04K -1P708J4O 1VCDWW43
22YZKV0E 1GBTPNB4 2OZGDS5E T649AFX 1RRVEQSA -D8VJI8 1AXEFOLO -1RXM0M3X -VAZHUW6 -1KQL78XE -O3W3UIZ
-14768ADL -B534SQS -164GQO9Q -LJH2ZY 25BSNDCD 2VTPCAP6 11W7EG5Q 1IY8FIVD 1XP4F0SF 2ADL2PCS FHIBTXR
1O1YBJF1 -20KXQH1Q -11YBW4TO -HF7XUYT -C3S5EL2 -1XYJIUR6 -1V71H041 -PKLMS2N 4IYWUNU 3EAS5GV3
-KU1NVHL -8TDYWWO -79QB9CK -UTI1HBZ 47F03AM -13DYR9EP OOW0F1K -13YR9R9N TKGXMEM -1ABDS1QG 12DHCR1M
-ZXTEHHO 1D33ZYDK -WWHOE8S 1QRWVI49 -R18JVAB 24Q96DY -6J1F7XE -10N102V7 1JKFAJD -1ANHLW51 H3VP16D
X86POAG -NUP3520 1DSASHO4 -1K0ICAGN 176O9N4E -OTR8BHC 1MLG9U1Q -OQIYK6B 8X9Y413 -9MTOT8F -193ZMFKR
EWOTP3 -18AC6P1A PM2F691 SIDTFGV -8JSZS9S 1A92TPR8 15ZLGW6H -19BWXMSV 1IS3QCSW -N44H7QB -O5AE1UV
5L7QMDF -24JVJAO -1MZV6RLK WOKX1LQ HDTNCTG -A8GRZA0 10ZDY28M 1IC53LQN -14ZBBPO8 1TL12G6A -QBM31BA
-2ZV7OF1 -1FVY0VC 4B3MLYR -RUVIIW3 TDNAVR0 16761I20 -WFZ4XSY 15RDCUR0 1AEKQ250 1SJG0V43 -595K9P4
LPEKRJI 8G0JZ5O GLKRXU5 JPIL7U6 YOTPDGL 9I354A0 BKM5ZWR EIQ8S8Z 98QT785 -RM3126 DH9YC1Q -9HTMQDD
FHMJ0AJ BAZCMTX NPMUTRU -143CRJA -VE3PCC 1CSNBDD 153YJKAC 8OGWSYC -1PJMTG9 -1E2QJ0M5 -1A2XKELL
-1ZHHO7QP -1UAL8MJO -2TKGEEH3 GGB14ZC 4L0RFLV -ANK8O0 -IS5GQGJ -6G8B1HH -MQI4CB1 -X6Q3LPH WDMS3BV
9AMD899 A1QZ0NP -ITZUXR5 -1LMWV2Z8 -1CJHIH6F -55V4DF8 ADSD8O0 -HSP04BO -BY934TF 64J13OV PU6EETQ
-3USP1YT -19J5JRO5 -1DSKIEL2 -WIWKGO 2XR1AK3 614OAOP GD7UG1X -637V0J5 -H2VQZDL
"""),
    (1, 6, """
5MLP26R -8J7VQCF 19TTG1GG -380QHZS 9TARQVK 5EHBRBU -5E5YOX4 D9JLW8U 3ASXUCF HS3MFVG 30OVCOG 3V4UL9B
GYJ0QDH -4P5FRCU IUAGPGH 4VKEZ5Z ADFQMPW NQAJQQ8 -27TFFYB -78U777I -I7P6JL -DFTF5O -5ATI88A 96BPSZU
6RACZR9 -DLNK956 -3SP7956 -K8ECZ9M -6WVVDJK -4Y4XPMO T73FXX5 AJY6ATB -QNRRN1M -9OV0G0X -HA6LEQV
-E48R8ZJ -14JYTNA LSU1MMZ WWHTMM0 55V3OUL -I95W5DL -6H680EK -BHBCK6L -68HGZ41 -ARCFRT7 -F501ZUF
35RGCXK 9BD687O FQIWLVT J65WD9J 5O90JDV -EUEP1PL -4OEY1FF -67COAXH -33A85CW -6U3HKKA -ACTBZ2I
-MM26AZ 7NH82YW C4R7OFS 6L9J1VL D47PHFD E3ELXZI 812MGIY 5I113Y5 4GYCPZ -2IFZ4M7 -2G8U00I -5TK9ID3
-AHW0BZJ BAQ2UK 6ZRX57Y 64SEEN8 56PXECK 2TDHZVF HMUD1D6 6KFFLJM -CCYW3CC -2MVSHMF -8J43ID7 1KIGY9P
-46HIABF E4TXKIA F6PK37U 1LP9642 5Z8LGX4 -52OH47Z GFG8KJC -LJBREN 15M5PZR 2HGDNAW -991SIV 2P5H2WY
-1SOHRKA 30ARML1 -2UECVIE 3QWN0Z -12CZX34 -14UQE4D -1RANS2X 3DY0D9E -4WTFG7W -6RU5UGN 1G5P7PQ
-R7IZRN 9AD1NOD 63WWKHK 8CHFBC8 58L6HS0 6RNSCW9 -CTOQFU0 -D3OWPK6 -4802M2Q -32MBNY5 -4N78KFA
-9A49LRH -5DLMZVI -7LKX662 1X9ZJO1 TD6R3YN -1QVRQDS 3TMCOZU U2TLYD 4VG2GUN GFASJF 4VJJROQ 32TNG5T
2GPPP5F -7N2HD9W -4RLEMH8 -28OW6M5 -372EVVW -2K9P05N -3803YY4 -2QY47XB -31QI6QV 287MZJS 449FP70
-ZYOLA3 -DE7OM2L -2KZVIW5 -1H3BXKF CACI0G 1FMZHSQ -45IYELR 6YSMXDU -280BNX3 T2OPYQ 2DM4ECO KPMPWO
UQ5AFY 50WX6ST -VDU8DA VJ9TTO -ZOVFRC FB4JJ3A -58G752 UV1TNNZ 1OWPS9 28T3Z8B 6W0W67 4SNX66I -24O2A4Z
7D6U7LJ 2QODZ6V 1TH2UJ3 -9S4UM1F -2Z298LQ MUPE5V -7GLWJXF -2NGAE9B 3YT10NS -4GOR8K4 -2CW6707
-1P8ODS1 40OT674 8D32HQN IUOAHAI -1A4I9K9 -1V2MXAK -YL7RUW 3VXVKO1 H1AI8B 23SCFJA 1VF0SYV 326WQ2
-38MBH25 -2K8KA2E -2KRD9E6 2HJBP96 45ADU4V -28VPH1A -2K4GSJT -1ZL6R0O DKGA7O 3Q59H12 -9P9Q5V
-3SFVGNG -3OIQ6BC FQGDU92 -696S7GT VDRS5I 281D6RY BP235CK 43ZCM7D BOSRW0P 1JOFGX1 56YHOPM -GKF1VKJ
-G4ZJJI4 -55THXKD -2AR9JGU -5NQ6QU2 -3GG8BN0 -23M8J4M -9ITB8BE 4S629B6 I93FHO7 1CKPD8P AKXDEUQ
8Z8QEY 2FRA2WY MCKC95H -3S1ZVGC -H1INU33 -6J7N7BL 6BCJQB2 -2DJ2G7O 5R9HBF8 -HU6F8VH CUL6YHJ -G4CLT09
-DUXVRF 8QTZ4DX 52NEL9O CPHUMF2 -10V0E9C 8VYIE68 -FBEZRP3 79RRHP4 IABY1OP 2NVWEY7 ELD3MOQ 1JAD7SG
68UAQKD H7Z1OH5 1F9KUH9F 1NQW7GI -34DI9K2 -3OECJ2U 8B84L3P -96JRZXL 5CUC438 -4UICX2U 3753GGN -5DUBXJ
1XM47GO -4PUFIJU BTS2LAY -B4LJBHW -6QVAZDB 21B4XO4 -95PX4WC -KRPSTNI 4GFOQMJ 3KBW23G 2ESNEBH -CD030V
-1JSLTZ8 -1VHFRLW 53A8WBL -5ZJK9HI 3K8KFCR 207CZ2M -5KCA8MO 3SMFWPR -2Q779AL -13BDAK1 -3EX2JFL
72DBJ55 -2EBTAM9 -CTIYOEZ -HHN54B -JB3GSDO -6M6NZJT -1402OQV -798XQ05 -HWF8S5D C8ZJBID ROJ259U
7GAZ2ZH -CK3XWMV -1341GOG -BFT1YGV -52QMH9H -AQ4SMU0 -A8SSCDY -48HQ4ZY EZPTO8X FZXIG7Z 7LJD1G8
9M66U9F 68M06OY AE757FY 3AUZ6FA ADKC8OK -IRXD2S7 -4C6QALU -6Z3GLT3 -51WXZOU -3GPBQWD -BDT61KJ
-BO6EDCW AW0FCTX KJENBSC 25DOMEL -6ZIOP8W T8P28U -6EQWNYF -2E9WOMC -6IV4NCO -37GDE3B O5LJN6 7G68HTK
5UJ4YOB 678481T -1Z0T8NO 2B823F0 788G9YP -1FLNS7E 4Y3MJCM -K9OM2M -89OHWLI -ZUKGXQ -1SMWYO7 31JA1Z9
-45L6MXI -524SHP1 -B9BJJCR 15330EQ BU6GBU 70QTK4J DD3F2EX 9A3GVNM -HYGS7A0 -43ZLOUD -NZV6LO4
-2WXLB5R -N5TWI46 -CII3Z06 -44IPZ55 WZYPGOY S3D8VIZ BWEY2KF BXCL4NG 5BR6R2X 9WB7W6N 8QBNTPO IPROKJ7
-IGYC8IM -7OQWEOW -49BMG42 -AW8YL7R -8V4YWFY -M1GB4BZ -IQTNGZ0 3RMEP8O LO3VMOQ 9N3CA0K 1LH0JNLQ
2QH79UG -FQHV7M JAY7J0 -5AO2XK5 -298OSZW -3LVKFYM -1NDW8YW -3LQWDRI 6PV44IX 47Q37I7 4LHPYRA X9R86U
2UAZHJ9 3EOAVVG L7UJVC 2L18WF9 -135HQTU -98B301W -18R7WQ8 -29PPEPN -C9O7XY -2F9VC9G -6K6T3FP
-A8IBHVF 516R06E 2UITHSG 8RGDXZH 3HAOPZG 3S12X8H BM94FW9 6OA4YBC 4QNPQQY -1TZ96DB -GQ7YRVI -4PIDX1K
-HJOPNRS -5YHUTA -AA573C9 P79J2B6 I9V8VRN 6WNYJGR H69DUU 7Y9GZIZ 35919XA 5H4BBF9 A1E204Q -5SW8N6A
-O0P0DSI -6A9RENI -KGNAYWX -4UV75E2 -4KFHCH8 -QEXDWAB -OOR9428 CYW8MC4 E4A9MK0 E7LD0NC 6BOBEHO
OLA75OD 88NOWDO 1CO2SOGY 10FWSGL 1MFUI2V 35HAVWI -1K4YF76 OD7WVN 872Q5K 7V7PZLL -4RRN8ZJ 5S20EU0
-YMRF84 -5PJ0ME7 SJGM0C -6DULNF8 NR6F9O -3OXAQCQ 7ST2Z2A -1RWNQUK -4NXML4N -139ZF9P 1NLLOCG -195U04M
-1NMZVQ5 -26GGH51 -HIWO0G8 9ZU6YSP 4SF67BF 4Z3YMO0 22EXW23 7905HKP 3VTOZS2 -M5UVEY DAMXQWT 53Y2928
4DCYAOE 2WTRN4E 4S18I91 B6OFCHU -8BZ3OBW -2N8MBS7 -3B7CH26 -6UC7N5D -3R7UNKQ 4VX52GN 4DDATFK 4CK3HP3
84BTCWT 14S5PHH 7M097KY 4LWI3UU -7GSFW6A -3GPWLNW -6MAENTM 4JEH0HC -JFRZMED -2BHMEDU -B6CNCQF B8TO0D
-6OM57X1 -4V4EUT8 3YR2XWA 4HO0MZV 7QV0CGC 8R6FNAB -77OJOZ4 -D2TNXCV -4CXHZUR -7VZPQBM -3IY7SUY
4ELEHC FP30LK 3HH7RPY 4GBGWZQ -2MFWI8R -3N9ZURO -3GF5P9P P8DKZK 41AIUE9 -46THZZ6 48NPHWO -6N4F1HJ
1MP38U5 373GXXF Q17OEY 3ESTCTE 3Z6D5SD -1H5VKQS -6BHDPKZ -1LD8URV -3JY8CNK -736ASVC -1HESHPP -D4CV5L
6JMK02N 6BS5FBY -30T7PMG 52SSVJH 1SI0KRU 4TEX21L -3B37LQS -69U4OWB -8NB9QBQ -2EE7T3 D9CMS28 E7HS5J5
-76KWOJI -62BNI5W -6S5AK9O -2CD3NNI -KCRU1O0 -43V88G5 -JBW5AEN -1KFE83W 10VC4W89 -MCFE4RN -ARQVUZS
-2H7R3HW 302HEJ2 -HHML55W -3N456WE -IJWZCGM -ET0ANWZ 6T6MAL8 3LPYYRV 4IPK19C AOGWWYW 9IZU68I 1UOLH05
HHODXA -1YE2W4J 9L63SNQ QGIOJ 7BIWW8R 2G64EDE 8LI53LT 1425C8CQ 7WGH9DD ODF80BD 6FNHP5C YGWXWH O6HFCT
-18K6RYW 9NM4UOS -1DZTXLD AHW0BH8 1D27MSM 9IOTAGJ D5KKOK -4ECK159 -196LH89 2NH349B 11YEND43 7OSV8B
7NW6QB3 -3N5HHMK 2KRW60 -8NWVY6K A7872OH -3KA6WNT -3ED30FV 717D4SC -D5U9PHO AZKWSTQ 7GEQTRO -BQQTNA
6UJ200E NAC0ZNO -D455XZ6 -NC1UUC -3IIHDP9 -9ATZTH2 -A25NJIH -4A6NHPA -8SBIDI3 EYL96X BSQDPUV
-5ROY0QO AZ5EEBO -JNV53Q9 -8UU1KM7 -586NDMW -JCLYRK 4BIIQ5S -940FM73 8H0EVR6 45U7ZEU 5779CIK 5ROBY1X
43BVFUT -2P4AFFI GAPWQ0X SRHI3N2 -DPF9MBD -12Q4Z3M -59X2YCT -7KOX5T6 -CEY17RQ -93G7ILE -N54EI2H
-8LZN7IF 4C2DLZ8 1MXE61XC K0J9QK9 D4L9LCK D2X9VVI -15PKR9H -I522YCB -7Y134U0 -6PWNYC4 -26R9YUC
-CDKBL62 5AGM2TC -5833XNW 5TH7LEU 8X83582 65IT7LE -439LFZ0 -6GZDBM7 -54UDTJ5 -5DCQ2NP -53HNXXV
5W9JE4H 1URGQRB -5HASMMQ 8RUHBAH 2WW1E9K -D29TFC 2X7A651 -697GQUJ -8OR8CUM -3QB9WS1 601Z125 -44VNDEQ
BGE060M -9ZKCRB ANAD2VM 36F3PBR ANPMWJ2 4S38SKS 33DRHIP -GXSO0AP -AC5D8XA -87RGRQR -AU1YLMG -23AFAB8
-60EUCGL -SRBA2U -A4T8J1D -1ONUB7K AUU7KZN 3YYMDSM 6RK6INA C0UXHOW B89J0B 79QTJQS JVAL052 -789C58H
-5O59O5R -HFV4S7X -AZF2K7G -NRJNZP8 -8GXAA37 -52BRAD5 -CMA3M98 6DSFKIB 6UNQ53 1SHZUG9 -70SRO91
6BSL3A9 -FIMTMUW 3EYAZZ0 77V8SN7 -9OXJABE DG5M1TE -CGZGDTU -3A4Y2AL -3N4QTND -4GVL4LK JARJHL
-7UHUX1I 69LWEBW JHR015X EE8PSBH 171WSMIB 76WDQ6Z 9J7JA86 -1GTSE1N 39ZUS7N 12ZKPQ1 6G4YPQO EFPMWR
L0ATF0 -9CKIEM2 -6WN2GP7 -20E18Y1 -LJRQ4N -2949588 -4HSIJVU 2LFQXCF 1G3QKX8 5AJSKC 2MU19KA 29YWY3T
6CZVBTE 5RBU8L2 -T9BEOR -2KCYKDN -2BTK4W3 -BAZ21B5 -Z2WDB9 -85OACZR -1V5SHHD 6PPA4CL 3PEBHDP 4EXSVY7
4BFLQKX 7JGW4FY -3J5VI43 13YSHM -L2SBU95 9UVHPLU -INCQX4Z 2LWEPW8 FVZTMCX -UT4Z1Q F0MHSA -HC1NAD8
-2XDQHN -B1SIFN7 6T9BDQZ -L1T97F0 BVBHHDM FZ7GPB -8FB6LTE PVYBSHX -I6EWEG7 8VDG50G 1AVP3WY -577922K
-B296UYR 1V4542L C6D25GY -TSX3NNS C08ASQN OUUEITM EWLKZ8L YVMELTP 7D7AUVX 40NXV6PR -P15YJB -2TOYTDC
-2EA5CJA -NMMJH7 -FL8WQN -AUKU471 8UWBQ4Y 22HIS2D SQJNFR 125MW4N -FMPIN0U 3ICFJNP 3LWA0OY 1D1J32H
4IR2967 6ITSMVV -B5Y0E5I -6VQG0MX -GH6681Q 57ZK7NO 1SM795Z -20UQ4ZZ -5LGNW09 -7JB7O7Q -8VODT65
7SVOSLS 4K4BBXL 8X9D4TV 5RNHUIJ 662AFKS -R1XLVY -3B8MNVB -EGMBJCF -4J885CQ -CEKP67B -30LU429 4O3HRGF
-6D5ZSC2 -5KD5MQ2 8MDJUVX 43AIYK6 AGVO92P 1QXCBM0 43TP0PG A8KEHGP DXY3EVP -99UGM1 -5GQH6WF -CM0U6WX
24I18HW -8170TFJ 24EIYKB F8GXU5P -6BKCRLQ WL7S9Y5 -SUGVIZA -IS7XFV5 -H8H2IF1 2NVWHK MVQLV3W CFSBDRZ
AKVNAPV FU1Z56M -1KE8619 E2PRSXH -2QCPPAA -7I3L5UN -13C6TV4 8E63WN9 6VIQT43 3DUH5V0 B8IRPVW -2XKYAQN
3FKO7LX AUKDAUB -4TE2GZ3 -4I5FSNV -1H6GLSC AG3MFUZ 9NNOZWJ 5V0RRAP -KD31W9M -S9Q6E87 -KT52WN4
-19HDPWOY 3KJAVU 5JU3FI 1YC97IU IGVDTS -2U2EDXO -2PIM5QO -328X2XQ -4E9VCWA 194HK1K 2AKB6CA 48BP3RX
3912RJ0 1QS7CTR 2JVRO3P -1RFYW9Z 5995MLA -1SG3NLI 34BD784 -9XZZQ5G 29E9YZ9 -8RI4T4U -2LHB9TU
-3O0IFW3 -9CB5VAG -14SCL7 -1P6N4KX 1UWPYJJ 56WL0N2 1ELB71U 8V4TLCG 15XIEGE 7V53PE9 -O3A4TL -J4YPCI
3THMQY8 1HMUSZV -57X3RPO -DEO4C0 7CCHUFF QXOO9G 5VXXQ2C -3TUUAWL -ABE1HYO 2MU6IRQ -1IXHC08 -4R8DKA1
-OQK6ZC -1L70Y5T -3IJJC19 4V5JU6R -MM7AVI -2JPGB2A -9GDDJIH -LK90XI 9DIRYSF -1WXUY7Y 4X9UV6O
-4H1HYG0 -1V44Z8P -2BN2GP9 I4HA8TM -1USWVQK -12VOMWZ 8ET24N5 -KK5AYI0 -5OIMJUK -127N04F8 -47JAUJW
-5I5YAIT 1KF79PTC 10WVPUM1 E0UC5W5 5VPNCUT DYWYGLJ O6LSY1Z -HEIN0Y2 -B44BEBV -2E3TA1F -IOEVYSV
-98O96YU -XTUGSVM -Y3B7BVD 2CQMIMT HXJKV4F EI4IQHH 1R7PNVI6 AETSORW 1BJV8V8O CDWQP47 -140BZ4MZ
-T5NGJX7 -N01AN5O -1BURZLPV WX2XSG 8U5CCAA 3NM8PSCM 26SGB6I EGL0GP4 3QXYD0H -43SU8KE D26V5X3
-EEWWZPT FM82APE -FBCMQ1 -8RYZ572 -218I9K -2H6H12L B29AYFN -686RKAU -8WUH68G -5LQY8H0 -79Z5GTR
-73KPUHQ -4P46SN -9Y0FJTD -YLTSEY1 IFCV3SO 7YPPT5G 73NJPKS 2UNL0IZ E7XD2K8 6ZOO6I0 H1601UX F56M238
-IZD7EUW -TD2MZ7Q -26ZB1UY -GTW0E2J -48OIL13 -14YLKLUG BPSA92N A4QLW4X AVGTS5K -2ZUDGW0 T15KET5
ZACEAWK -HWX8X5U 74IZNRX EXYMN4T -6XU4RLB -31GFJQN -8URM1TL L04YX4C GYKOA5Z 5VPW74P W8GZDRR -FXEOW54
-16MYXTS -A04TP21 -6RW2MTS P1ZW3FC 676FIDB -BL57D4N -JY09ZF8 -3AU32FE -PTYR67G -3XT7WGN 53DAXDT
3L35569 FEYSJYB 2RQ6FW5 1O1RA9F -J67WDJ4 -J7R43E4 -5YW41ZV -2XUMCEQ -2JR0TDM -C4VAMIU 7WO424U
29XVOQZ 1Z3BC8R 1UJ5LSO 3H46I7A EVHZFBU ADWCPX0 -430QFOE -88SJY96 -5H214F0 -LY5AMN5 E0Z2V9 -KCPM6JD
-24PZL1W IJND7VI 5XT4XVO 7JHPKUS 59FX49L 20NBPAN -2YKF7XU -YNPU3ET -6S7ALX5 1289C1TU BGDIHUF AJC4SHJ
-NT9HC5 -FXXLKI1 -BZS9IIC -7UBZPQ8 -BISM13P 9290S03 1MD17FS 48YUGVT 6PIU7KN -9BEXZ5O -7UZ5P0W
-8VLBBED -6K5SPFP 3V6K9K9 -3NHOUHF -9GTYBNY -2CKF5I9 7J43NGJ 2D9XD60 -6H1X4VV 49NJDT 4JP2ZB2 OZZ0G99
1WQIOA9 4U9VIPD -4FZ7PHQ -4FHK47K 58YHIFV -1CW1FYW -A45F3FD MURC3E0 5BVCDZC AFI82BI 9UE9RR1 A05H5SX
G8TC4SY 57QF41U -GAZ64BX -OJ3FWLW -F13XZ4K -BHC0IPU -D1FNU2V -IZ19KKN -405XBBA -AEXIAZ3 QLX0L5
HW0PBGF 5UVO55P 1YHB1FI PBER8G -7FB9R6 C2C0DST 7UWZ2JA -4EBWJ1A -MWYWF0 -KW7RPUI -CHH1KT3 -KOOHLY5
-AESWUGV -AMJ5AJR -2YF62KB 3LS44ZG 2RADQ6I 8V3FGQZ -72RCWYZ 72RGM2D -4WP2VMW 893YQGZ -5S7DO5M
-472SUC0 5QJ3KOC -N667V4U -3ULOTA1 -CGPBQCS 1XZCJEK -3EIWCVO -R8G7I2 5PVJWZA HHNQPC7 BKWV3TM OBHBBN7
9LGF8IW GO23HOW 38RZJNT 8Z20QI3 -2D52HQJ -B80FN0L -M0EN7BP -4PZZ9CK -L5FSWEB -7S1Y8X -LPGGYGY
-7QJML03 B1A6AT2 17NVJBJ JDXMPKF 1EHIKX1P DOIYXTL 1076YKZ5 GN97RNT -1R0BZRB -KV9TJRC -4XWD9Q0
-8TKT8NA -4X0EO48 323WP0F -68RIUL3 -28FSXWU -24QW1KZ -CMMX8L 1RVHIKE -1D7XRCJ -MYX8KN DVNW56Z
-1BXMQR8 436WP0 5BKT5PE -4E7N2AJ -33WM5XS 7BFTHUE 13OQTCS 24VT7G4 -39T2G9P 1N3H5K4 -5NVL8W1 -7KPW7BQ
3WIF7MX -5H90O4C 2NRMIHC -BWY8QZA 1XKHHKB 3G4BLDL 1RCH1UV -7I2A02U 12XEQNO 1KAPQBZ HTAW6B AW8OJR9
-9YJLBWX -MSBGKW -67SYOV5 -2C6F4U7 -79UJX6Q -FNABMH 3C043F7 -9JHGQX0 BGBTDUD 2ZME5X 6V0Q5TH D5CXBVE
GY6EVV VWC1OBF -46AX5S3 3I64N0S -CZ9U981 VWWU3Y -57C9FIU -A96D1PZ 2DV3AAS 4JGE00V 76ARBVF 500TJQE
3WXAW5V OB4QILS -FO619Q1 -7V49PIK HYIASSZ 8H3Y8UE GTXNWJG -54IUMJW -5VP6C4Q -NWK3A36 EM8EJJY 6HBCDXU
5UJARP7 7W016Y5 -BHMUO31 -399BAPP 9I3QDRM -9CLZZM HA5BDRI -DBCCUQK -55AFB23 24YKJTY -5AEADS1 -6LNTMW
-8YZOHOJ -57E3V41 -2YN3JFN BIBU5RI 6D281I6 5EWL8QH 473Y0AX 39CX33X 51IL7SG -86LAY8A -426IKNA
-3UMRB17 -6XOBY8U 1T1BRGY -4AYOX8L -5R5LP39 -U70KXM 92U9OF1 4PAQINZ ECDQZUT 4LKV4SV 7OAI68V 3D2YB3Z
-78LIZVE -ATCLRRQ -1NFPR6C -6Q3R9O9 BB8VLFK 1JZJGSY FWJXVBN 7K1D22Q -6PFGUV8 -6DTZEQP -3AQFLR9
FPJVNXZ -6SBAGM4 -3853Y9J 3HB8IAG 494973W BGYONPW 2T6XH5W 89V26DH -7I6UTOH 3YSDTEM -58JHF8P 7Y6D0W6
4ZMS25W XX0N2H 56P2PY1 5HO5JMI HVPTTVM -57BYQNY -59PH3KZ -3K61LPY -8C0IC5P -AX3K45Z A89FG 42KCGE7
-1UTK1WE 6WO9JUY 15KO5SW -7YOOCNL -NNZUK9O -ASQ9WDA -49W25M7 1JQEC10 -FC0KO4Q -2T0JOY1 -6JG3G4P
-32QNJ9V -8JKUVCG -2O070RV 2GLRQEB AP8N9U1 B59XJA6 4VSJYQL 1LHMIXO 74CTRX1 3E3VWF6 -FQG8AM 6H5H4FT
1AOYVWL -PD12XH -TY2NIX -UPXI6C -6DXM373 2NFP63K -43H88TK -2370EZ7 18P73CD 1EX89EM 4NB3D7T 6RWRHDG
6NTCDY2 3K2KTG3 3U714WZ -E350DX IWHEI6 -1UYKHR -BGPR84 28CZEQN -23AQQ3D 5R4GFWN -551KYNG 234GDPV
-1VKAY3K -7RZD6CB IYJD2BF -1DP7WZX 1XNL7WP 23GJVBO 2WQLCBA 2Z82H95 12CWLJW -26S1YLY -COY555A
-7JOAJ74 -60DKXW1 -7N8ZH5U -4J2GDM3 -9V9DP8A 4JQR36Q -3FP8YB7 ECXWJAK -158II7N D36OI1C 12MAIMQ
PYUL0G1 -VCJTDG 7O46T3L -6DO6NLU -AFJVJ69 -BH60EK5 -57MBN1P -5U9YWGQ -91WNHX4 -Q9V8NX 2VMX01A
3EY985L -DADZ0U KHRG7P8 63LGR7L 3VK2CUT -69M3AMV -1GVPPG1 A0Z770W A1LJEPU 5QT19HN 3L1OHW1 -WHZYV8
559ZAA7 52HYMND 4MEC3BZ -F8M0V8Q -G2ZX2EA B0XSEKI -3N79DFE 3L9ZIMI -CNO5SA7 -E2TIYL4 4L7C620 80HMPYK
2HIY6JX -3CD61BD -EA5RWX0 -7N2EFN5 -9KF936T K9A01KQ GM793VO 6P0BX4X 6SBIFJI B42YT5E 7JAK5OV -64HKF29
-GWH0ZRY -6FGI1GB -8N7TC6S -4Y3T6F2 -6BVO6HU -HFRVIBT -FTZ5U4A A4ZTOKL 9C8BU4L DZSYQ47 2500GJX
MZZBBSR 6XTRJ34 SKB3N30 1PWRFD9 -7KEIDQQ -M8BOFX8 -7W28NKN -73WFPEN -5R93XZA 3YTVKD6 -235A90V
FH7S850 B3MOX8U 40Q1Y5T WE79ZI5 GA9RVXG -T3SF8RQ -GBVM2PC -4ALF7CK -E4ZVWTU -AATFGMD -168XVYZ
NU0V25C 6HFVL6J 415LRFM -2QS5XHO -2KPJ8TV VO7311B BEBNCNH C1O0NF4 75UIPAY -589G20T -4SUWQCW -CW3G2X5
6GV4FUH 123GNFJ H2FZXTH -5EF73PU -49QVGM7 -6Y7UCTE 20WXTRR 1V7ES4G G269OUE -592MBEW -47OFCCN
-7TB9SQS DR3X09C BLAZUXF KNVLEO4 -1W6XJBZ -LPNHAT -G46DLUS CY1HR5D BXZCGH6 6IPY60G -82UDNUD -62EOO7W
-EU2V7KE 6BG5KPI -BPX4L0X -5U32TW3 -DPW3X55 91MQ1IU 8JGUC7W GIZYLBN -JAJEZM -9ALH64D -6U05BTG
7P6U315 -8WBWFY DWC4IKX -41G4YZX -4LK22MW -FFWHC6 A2VRD56 -61PPUGA -8NZKJTL -17V05CZ 9UUE6JU
-9MTHKD4 5RLT15F 55L9YTD 6DG8MCD 1TE9VR3 -H5MZ3K -J6864TK -65O2PNZ -29Z3R52 -8O2CR17 -46JMJSH
-IZACPUT 7F5ZAL8 -369I9M0 -6WSAWN3 -5LBO7IW -87033ER -5GVSWGF -5UJO9RB -CKTH3VU 9JBD443 -1YQXQKZ
391A1PZ B5ZZ99U 86CP8GX I99NXQG -GLJPZG -1DJARJ3 5R4S317 9YWJ7WT -2AES1L9 -6ICU91F 6VJGFQL -6H7QI83
9AVHYST 4HFTJU4 7PC7NF6 3P22589 84KCOV0 51PNVBE 267T5SV -A9C06ZE -EZF9ERV -5CL70WL -6GFEXJK -4S94U52
-5VAMNDB -YVZPDV -923A0YP 83F7O0M Q8YLHN -K63PY3 -DVWERK 2RK96YE CKGW1NC 5LMG29H -5GBFM2J -9S6VCXL
-1U9VRLK -DT6TGFY -41WKIG1 -BD20RA7 -96KGC2 67WBKYJ 3LTMPW6 3IGLRI7 10PEWEM 6FWSRIE 5IGMAY6 -7I0QKEQ
178BB3K -7BO40Z0 -2P6MM92 -AQS7P4R -1D39Y3U 7BY0D74 47BOJTA 2EKDK8F 3H1N91Q -3PUFDZF -Z8OH1T
-32RZXM2 29MNPK7 -FOI30A9 -2U896FN CD2SV09 AJ3IVW2 ADYVS30 3SCGDSI 8JP3LV -49STMS3 -GV4Q6H -CCYMAT0
G1EMJES -VAXN86 L5UPPD -37JNRJE -3B7DYVS -TMX5DS 2RAHJW9 -2GCLLG3 -ESZFXG -2XACAU -8X7TRFS 2BMX0TT
110S86N 7E3MJK -1GCDEGL R8LAN6 5GHQJQO -13E0K6J 6504GBM -2KUA876 -6JIYXS -188MXSF -5JB6662 -715GV9S
W3NA2T -3IP5NUD 5AI0N0C 1N7FT6X 6CRC7KZ 29KS78D 18QRWU9 415NWBI 2K0FZB2 -43YOIDG -5M6VHX5 -4VK7C3U
-7TREF7Q -57XE66N -1QVLQ0H BYFJY3 -3KYBN8Q 38STXK3 1ZE7WDP -9QJP5L4 -1QMXBUP -176PK8H 1NFEX21
-3MTMEF7 3OY4XLK -6EHI5V2 7FIM2QP -5C6BTA7 -7FQ4FQ7 1ZZ8018 -70R643L 876T1KY 2TL466A -2K6K6KC
DUI3BSB 2T6KZW2 6ZMI6LV -7HZ6YLL -T0FEEL WOY0ZN -BGM0HPE -AGG9ZIX 5C0XWTM 4U969MT 2OFQONV 7TC2DHS
-13WC1PE -3AQALSS -AM69G1I 1R43SH8 BL9M18 1BIYO53 -2J3O7ZS 3L72306 -4A54LN BHC031K 3J74MC1 -6G3LRLG
95JSMMK -87FTOEW -51HW811 2G07G4R WTE1KQV 486KSJF D4C0WE -6UF8H2T -4OCC0E5 BPE91EG -7CSEF29 -EKK9E7R
-29YLNMI -1LDZ8LW MMJ65G 2E18YQG 6BV46T2 3MXVI8F -19G2UHA -DT251WK -5088QP0 2KTTOL9 -3UEFY96
-3TP9YHL -83M6G4O -1JJULA8 -D12ZF9Z -5QF91H7 -2W0F5AU -14NJ9W6 4E51K5N -FBZ7JE 27L450C -AQUG5GO
BCDNT7V -BDBCQL9 -66HPR4Q 4WPB4N6 -1LADFVM ALGL3PN -377WNW0 3X6DZ3P -FN1HQ9E 6O73V5C D2F10LL 36GKSRG
4I24B1U -2TLBOM2 69OI4AI AO59KQS RSIUUWG -FPCWCZG -CAFAA4E -99OZ4H0 -2W3WLJA -NNKXHGN -TDVFEU
-DKQM0CA -E6XSGMZ 7FPTOHV A7AFA1D 6URYPF5 -1SLL9U 2AIHWRD 8W9DDWC 9JTLE6W PB7HPJG -LJRTBYR -KJL1GZO
-982EWGM -3FZ9G7L -9695MSQ -4NR3GZ -CT48BR2 -AQHITF2 LHGTNDF A66ZR21 5MXG3CH 7POQD8J AM0RP2E 27OSVGO
3TFE8RT M4L0RNZ -7BTZBS2 -3X70WO9 -7UEOSJ1 2R5J8GA -83RMQEK 5P91L5H -ICKLP4O -LNIUP8B KYDVNIW
BN1BO2Z 3M2I9AU 1P058IM 5DMAFN7 1IXAPIS 5IWFWOI 9C6EFF5 -MANP19P -4DULYXT RZ4ITD 7TDPPO1 CUOJ6OQ
-6TCKT8E -1OVSCGG -DDNGG1O DM2GPGD KA2451O -E5AMQZ 6D96HI2 4BJNK6U 7Y95THM 2I25FVX 11VHDQTI -5EFNH28
1KEPB8K 8XVIM1P 6YMXH2R -B0GJ2EL 5GI8HGZ 5FB0IWA WEG7RB -6OFE63N 3MO75AT -2IJUJG2 23HZ7K9 8OYIW53
-3TWYC2H RHFKN7 722U7RJ -30PIXN3 23VK3I -1T0VF5T B8G64I8 -9G8XXL3 -3TS767K 35DICYC -DB5AOGR MK2ER6
46HBUC5 660HQAL -DVS0OSH 2SKHUF9 3NWWF7Q 1PU8L6H -6GQSJNK 98WTB18 -6GILSF B91G7UD -19BB9RP -6L9BWSF
6KWWUKU C31EIDB -D92ZH8T -2SWL7G7 3F3W5V3 -3ELNQQQ -4729KKZ 4IQTZT7 4QQFKGV -6BYAQ3S 1H8ZUB 66GBJGV
-21MQUE7 -AG6ULY 6E4TQ5X -1EWACTP 3ZB6L5M -142ARXY 6NJVFCV -4J8NZ0X 3LEGWFQ -5B58WM0 -33G4AZD
-488791L -1EJ0IYO -4LB3I3J -382J3CA -26KZH8V 6BAIBTJ 86MZXKW 2MH8WJN 48KJYBS 30R8UZO 3TBGJ5Z 1F4TKJF
4THBG9L -172C7QL -2NCLGAK 2E4GXEJ -SRQ5QN -KIE4AX -42C076X -11G8KHK 1LR8D2X 3O48JS3 -JGYY34 6ZXW0A3
43SRQN 6LF3UYE -TKZT4E -5FGESBQ -2C8QHJA -2HRWBJF -1AJUVMI -4HXV5LI -4J17D8K 60JKCWX 1YHMP64 6YXQW4K
1SWLHZH 891UYHP 16CB6NV -5KVPVQR J8NBOW -4CAJMA6 -1RBH1GN -URO90H 15IP7RX -2DCF191 9RMRR1 848LWP8
35C7HGV -5YUG0QK -5XO3ERO -94CRU23 -1YG0LL7 -8Q8CNP EYUS2L MO9ENB 8LXWC98 -6W1NLAY -1F3YG1C -4E41AY7
5LA6VQ5 -VG306B 43373VP 2HFP6J9 1RCJTDK 200VO49 -3RCTH3W 3A40YS3 2E3LP76 -9BWBF33 -7ZWK8A7 6Q986YJ
2802EVL -3TOMRUL 22HEF44 -1PZ8M24 1NZIW9 15QIUAY -ZCV9D1 1X53WYB VHN812 1NZN9H5 -EOVAA0 912HK6
-2QFMLWB N5KXDD -2DH1SRL 4RYZVAC -1QM2TKM -4HKQB7H 3GW5BS PWXKB 6V4AXZR 53H9UX -1H4A2C -5Z0L5XV
-2D3BYO 36I06FC 5IN6274 5OWHMJJ -D86ITK -7L2Q31V -UEUH7Z -2TL03QF -4CL6RSN -XL9H59 -31MJD7Q 93MT3N8
-2GEODD8 30BMIYG -1DVZK2T -O59UZ9 -14NLBF7 -1WVTT5N -32W7XRE 3PJ3Y7T 2JQWK4J -2NA7YDB 11IL828
1GJVY73 8PUYPAB AOE2L8 3PT4V0C -5QAG6C5 -60SW94 -1H2OXG6 -7JHSLQW -294QZH1 -3TS5T7K 4UI6QGZ -3OM9KWB
LRF7H2 -429MT29 -2PSDWDS -2LO0F7G 1ZFMOSH -2X699LB -3M0HMEI -55Q9CU 2Q72QNA C6ICLXN UGW5UY 4XJRX13
-CN7NOIR 6M2U7SG -1M1VLCW 1MS4AEQ -4JD68KZ -25W8OFJ -4DAK3OR 2474CM6 -CI19YJ -45YC9Q3 -4K3HG32
1SHHELT 6Y29P3V 1IFBX4E 6S051A -34FS76 UAMBIJ 4KO2GZ5 -4Y1IS4R 19UKGVZ -1ALW14 -1SEAXC7 -25JSJIZ
-4HHN63E 18S3VXO -1OCU3DV 32YD04S -2BLNC4U -APTVQBY -5FCN10 -7IRPSX7 4GV2XYL -2VTVRIE -6QO3B0J
-C63APJQ 5Q89UTX 52JEFRR 3PNT4LK 2D7DM7D 5WXCODD 1ANZESH AMK0H2K 2RSOG1Q -2QN0PMZ -2MTGHZA -3TOXBEI
-5OG4PI -9ZKX2P -5DV6UIC -27TWXAM -7B3FMTD 7XNQ2NC 7TJCBRB -1B9FTYV 2XO65G5 1P4XB9Q -45B0PDO 4U1ZD5K
2266QHK -8DNBGL0 -XPA3SA 3ABH0KA -KTU0ZS -KFAHVA 3IAD7ZJ 8HGGR8 4H0RZGJ KYN3SL 5I8OU3Q -7N1IN4Z
2HAPQ98 -3USVXB1 -2TY1AVU -D8XT7W 6R2ATIT -C4P1HQI -YW1PXI 2G1PLZ2 2EJ9UE -I1KBRF 4J6N7VQ X1Y8N2
-289YP9C 5TTO6SQ 1MQZX5X -5618BK -63WRXOY -85DDFQH 4LZUPN 14A7HA0 58SYWV7 -30SHF1O -7LNETZR 3JFGF7X
-132W8FE 1F4RSO1 -PNLMGI -5PQ5YU8 -CSKATR2 5Y3WYHB 6VC2PIO T7ZUOH -2AORSA -1XFWJ4S -403EANZ -NU88LL
9A8X2UZ FB664QS -38XY6F9 IRT4LVY -88D7SBS -G9OW6J 21CXHSY -JND0W4O -2960MSQ 6UTBWRZ -3AHJRDA
-7W4N9VI 5SQC5F9 5H9YPBT A9Q86K1 -5JSE7MY -1RIIXBA 6HRIYF8 -3W5KJ2B L3N363U -8GX9C48 -11M09Y1
-5F49710 -59QJIEW -1V1FEYI -38VPHGW -9LXYXNI -44DPN4Q 31M374J A8OAR8 21Z0W7K -1OD79BG 2LYNZOS
4IZR55Q 41JEH7C UN78DF 1CD0ETI 1O8APEH -4PMZT19 -1FX9H9D -8LH6P1Q 3B47LAC -43TTHK4 72FV5IP 1E0JV3D
-IC5QFU -667YXBR 3O5XZU4 3WQX2CL -5BWAQ2N 7NI1RCO -10HQZ2EU 5G0MUP3 -HF6001L -9NDBXGF -3M2TA0F
-HZSVJW -IACEW1 -N3BQBFT 5VNAF0V -QGWHBBS CKLPWZV -5OGUFNE II6L5Z1 -4UU661G -F17YK21 8PXC6DP
-EFLUTJV 821WJ3I -2JF8KQY 9ZE0HH2 8DLOC04 -N9W4KBR DBLYUBN -9GK79C8 -HWL76JW 98JQDGL -488IDX7
1J0GHYZ GBMZFQN LB3OKED -1U2EXLNP 8EFX7AZ -I08ML17 284PIN4 4P9QM0J -7YYIQ2K -2FU6MPP -7QFSPWN
-5BR4342 -3ZUU50B AN3OU28 B1VBZOL 5HLOD4C 5VRT3JT 2FY9NA8 70HL77V -6OSLIYJ -4JX7I3W -WOFUDA -3QH7AES
-I34R2J -5ND9BC2 -4KZOHP2 3EDYBF9 92S3EPK 2EXZ1UA C5H8WHR 332HOD4 AEL18WY 1G59KJC -9AF77AE -5T5MXUQ
-2AZRE0E -4B06PPC 6YB4R6I -QM23BV DOA1S6B 6FSEBUL -780KF6C -B9IW8JF -2JY7UJQ 5YWV77R 1S6UOWC B697KBP
-5TO0S44 -42P2S5R -7I0K5ZB 4XDTX69 18T9DJF 16SCOYL 8ZALC07 40L5MZ6 -2ZN29UN 1V2GM2 HK8SPUV P6HO1D
3WQ8PDJ 48T5N44 872WL16 -2CMJ1M4 -7IQH2B6 -74JWH88 -8WSXWT1 -Y5APIP -2M2GXD7 -6JRYKRR -6PNFD1Q
-6NXEE7 -DGFRJ7G -6IRNYVC BGTZT64 3FZGOAD CAG6D0B 6XJJNO9 436MT29 -GXILZRL -FSBMO36 -7T3UTXS
-7L14TME -357BF76 -A81VEZK AT2YMNM 4XXQ7EW 27RYLI8 4YFI1GG 1DNNTIW ADYGCZG 8ZO828C -3YYA31S -CDRA5D3
-4UW3R9D -K8ACAFJ -59DFSQT -ESD4OIF -39S9986 ARSS0E2 B1T2TOM 49FGR1S 54STYCA -9F53YHD -REJFWS
-R8UPPAR -8PO9ABQ AB0U8GK E5TCK5X 4U1I0MX -8MTD969 -5ANF4EG -DOLB7NR 7PBBID0 5C26VZS 8NFSHBW
-4NTQ2X4 1QBF36B -22JSJVM -8GWH9AA C5H3I9R
"""),
]


# Lower witness. The domain lists also specify the elimination orders.
LOWER = '0.2177'


LOW_RATIO = '1048576/678433'


ODD = [(4736, 147712, -37726476484405), (13952, 1060352, 19272000602899), (5632, 26624, 114401778754162),
 (6656, 14336, 172423323396234), (26240, 28160, -1569504470581), (30848, 1056256, -2027716276061),
 (7808, 1052288, -2372393620532), (32384, 1076864, -12934148578), (6272, 151552, 77990934806335),
 (9344, 11264, -257683256912486), (62, 3968, -32643047838305), (15872, 31232, 11243416974812),
 (15488, 1059968, 12588655722027), (4864, 9472, -339150686127844), (4225, 155648, -258106326010438),
 (14976, 152320, 10516530775805), (30337, 1076992, 1239291097160), (14, 8960, -49874241072806),
 (30592, 1076737, -1761926331475), (5761, 1052416, -8137667475226), (16777216, 1, 1736414065627755),
 (4480, 147457, 1550967640127), (184321, 192512, -3442051403708), (1080961, 1081216, -397214323970),
 (13696, 1059841, -892192772124), (26113, 26368, 1856942993107), (7936, 30721, 20126408909665),
 (12929, 156416, 1028667029536), (7681, 30976, 1386078418891), (14, 896, 501208397659868),
 (22, 1792, -500718240172330), (13184, 148225, -7864781405009), (14465, 160256, 10792938168183),
 (1064065, 1064320, 2277282899362), (14080, 27137, 12699145051589), (6016, 1052161, -2764922707394),
 (16001, 1060736, -7688055543878), (9857, 12032, -17594808681243), (13441, 1060096, 15381505034566),
 (31361, 1064704, 4872162317175), (31616, 1064449, 323901831286), (6785, 160000, -72151944827964),
 (7040, 151809, 17702286503045), (4609, 9728, -362820460869232), (14720, 152065, -12469028897446),
 (26753, 27008, -1978515627233), (28289, 28544, -4639814942296), (32257, 32512, 1223102508589),
 (16256, 1060481, -4661454648377), (22, 1664, 100090341656583), (13825, 27392, 23186429691462),
 (185089, 193280, 5254622567877), (6145, 6400, -71921879327281), (1056385, 1056640, -500003082737),
 (14849, 15104, -223578114732), (9601, 10112, -48348192088736), (15361, 15616, 14496465298181),
 (11393, 11648, -61057024376562), (4864, 9217, 370598859413499), (26497, 28417, -308207839928),
 (31105, 1056513, -466979884148), (32641, 1077121, 2604408278680), (1574, 1700, 16431556210199),
 (6529, 159745, 7062712581569), (236, 3842, 47288195435372), (5889, 26881, -64517878248020),
 (262, 388, 801343489945591), (8065, 1052545, 4706067584675), (174, 1922, -109674073175908),
 (1646, 4004, -26485739138353), (16129, 31489, -3500932412815), (1610, 1736, -39689334877957),
 (14209, 1060609, 704669348960), (164, 1538, 586438064991688), (15745, 1060225, 5392103317470),
 (4993, 155905, 78742381410561), (15233, 160513, 11991224901493), (9601, 11521, -28502423948539),
 (140, 770, -119658234960346), (9089, 9985, -37907017261725), (782, 908, -266259381626080),
 (134, 386, 104799631843220), (8388608, 1, 6624464393659897), (328, 1540, 3128462825957634),
 (458, 1670, 25406577896806), (1580, 1828, -21405194433865), (1772, 3878, 54313980211923),
 (334, 1924, -50253085121572), (494, 3974, 40846398929939), (488, 1826, -326214334321341),
 (1612, 1864, 125549607516185), (460, 1798, -206763766890601), (422, 1674, -104734277598403),
 (3950, 4076, -8842439587392), (866, 992, -273817233056682), (1870, 1996, 30092327336102),
 (398, 902, 244118198884816), (1710, 1958, 1570991788961), (806, 1676, 206086433901439),
 (426, 930, -100714380893301), (266, 772, 4929138988160763), (878, 3980, 64663057571211),
 (810, 936, -445525009255454), (932, 1550, -483864704479757), (1900, 3884, -3469054100224),
 (1004, 3854, -175430589878174), (1742, 1994, -75873750169508), (812, 1804, -21206027384963),
 (1898, 2024, 59515474598076), (428, 1802, 569387553042304), (942, 1934, -76171750702914),
 (998, 1962, 144567134458014), (1838, 1964, -146791215839335), (2030, 4014, -31257328869477)]


DOMAINS = [[(-3, 3, 0), (6, 0, 0), (0, 0, -6), (3, -3, 0), (0, 0, 6), (0, 6, 0), (-2, 4, 0), (5, -1, 0),
  (3, 3, 0), (0, 2, -4), (0, 4, -2), (1, -1, -4), (3, 0, -3), (4, 2, 0), (0, 3, 3), (1, 0, 5),
  (0, 4, 2), (5, 0, 1), (2, -2, 2), (-1, 1, 4), (5, 0, -1), (2, 0, 4), (2, 0, -4), (4, -2, 0),
  (0, 5, -1), (4, 0, 2), (-1, 5, 0), (2, 4, 0), (5, 1, 0), (1, -1, 4), (-2, 2, -2), (1, 5, 0),
  (0, 5, 1), (1, 0, -5), (0, 1, 5), (2, -2, -2), (0, 1, -5), (-2, 2, 2), (-1, 1, -4), (0, 0, 5),
  (0, 2, 4), (0, 3, -3), (0, 0, -5), (3, 0, 3), (4, 0, -2), (1, 1, -4), (1, 1, 4), (0, 0, 4),
  (0, 0, -4), (4, -1, -1), (-1, 4, 1), (2, -1, -3), (1, 4, 1), (4, -1, 1), (2, 2, 2), (-1, 2, 3),
  (1, 2, 3), (1, 2, -3), (2, 1, -3), (2, -1, 3), (1, 4, -1), (2, 1, 3), (3, -2, 1), (4, 1, -1),
  (-1, 3, -2), (2, 2, -2), (3, -1, -2), (-2, 3, 1), (0, 0, 2), (-1, 3, 2), (-1, 4, -1), (0, 5, 0),
  (3, 1, 2), (2, 3, 1), (3, -1, 2), (-2, 3, -1), (1, 3, 2), (2, 3, -1), (3, -2, -1), (1, -1, 0),
  (4, 1, 1), (5, 0, 0), (3, 2, 1), (3, 2, -1), (3, 1, -2), (-1, 1, 0), (0, 0, -2), (-1, 2, -3),
  (1, 3, -2), (4, 0, 0), (-2, 2, 0), (2, -2, 0), (0, 4, 0), (1, -1, -2), (-1, 1, 3), (1, -1, 2),
  (-1, 1, -2), (1, 0, -1), (1, 0, 1), (0, 1, -1), (0, 1, 1), (1, 1, 0), (0, 1, -4), (0, 1, -3),
  (1, 0, -3), (2, -2, 1), (3, -1, 0), (1, 0, 3), (1, 0, 4), (-1, 1, 2), (0, 0, 3), (0, 2, 2),
  (1, 1, 2), (2, 0, 2), (1, 1, -2), (0, 2, -2), (2, 0, -2), (2, -1, -1), (3, 0, -1), (2, 0, 0),
  (2, 1, -1), (3, 0, 1), (3, 1, 0), (2, 1, 1), (2, -1, 1), (2, 2, 0), (1, 2, 1), (1, 2, -1),
  (1, 3, 0), (0, 3, -1), (0, 3, 1), (0, 2, 0), (-1, 2, -1), (-1, 3, 0), (-1, 2, 1), (-2, 3, 0),
  (1, -1, -3), (-1, 1, -3), (1, -1, 3), (4, 1, 0), (0, 4, -1), (3, -2, 0), (2, 0, -3), (0, 2, -3),
  (-2, 2, -1), (4, 0, 1), (2, 0, 3), (1, 0, 2), (1, 1, 3), (1, 0, -2), (0, 1, 3), (0, 1, 4),
  (0, 2, 3), (0, 1, 2), (1, 4, 0), (2, -2, -1), (2, -1, 0), (4, 0, -1), (-2, 2, 1), (-1, 2, 0),
  (0, 4, 1), (3, 0, 0), (3, -1, -1), (3, -1, 1), (4, -1, 0), (-1, 3, 1), (-1, 3, -1), (-1, 4, 0),
  (0, 3, 0), (1, 2, 2), (2, 1, 2), (1, 1, 1), (3, 1, -1), (2, 2, 1), (1, 3, -1), (0, 0, -3),
  (1, 0, -4), (1, 1, -3), (0, 1, -2), (1, -1, -1), (3, 0, -2), (1, 3, 1), (2, -1, -2), (2, 1, -2),
  (0, 2, 1), (2, 0, -1), (-1, 2, 2), (2, 0, 1), (2, 3, 0), (1, 2, 0), (2, -1, 2), (-1, 2, -2),
  (1, -1, 1), (1, 2, -2), (1, 1, -1), (2, 2, -1), (3, 0, 2), (0, 3, 2), (0, 3, -2), (-1, 1, 1),
  (3, 1, 1), (0, 2, -1), (-1, 1, -1), (2, 1, 0), (3, 2, 0)],
 [(-2, 0, 0), (0, -2, 0), (1, 1, 4), (-1, 0, 1), (2, 0, -4), (2, -4, 0), (6, 0, 0), (0, -1, 1),
  (1, 1, -4), (2, 0, 4), (1, 5, 0), (-1, 0, -1), (-3, 1, 0), (0, -1, -1), (5, 0, 1), (5, -1, 0),
  (1, 2, -3), (2, -2, 2), (4, 0, -2), (-1, 3, 0), (5, 1, 0), (1, 3, 2), (0, 4, 0), (2, -3, -1),
  (1, 2, 3), (2, -3, 1), (4, 2, 0), (0, 1, -3), (2, -1, 3), (3, -3, 0), (4, 0, 2), (-1, 1, -2),
  (1, 4, 1), (-1, 1, 2), (0, 0, -2), (3, 3, 0), (1, -3, 0), (2, -1, -3), (0, 1, 3), (-2, 1, 1),
  (0, 0, 2), (2, 4, 0), (2, -2, -2), (1, 3, -2), (-2, 1, -1), (3, 0, 3), (3, 0, -3), (4, -2, 0),
  (1, 4, -1), (5, 0, -1), (-2, 2, 0), (3, -2, -1), (3, -2, 1), (2, 2, 2), (3, 2, 1), (1, -2, 1),
  (2, 1, -3), (1, 0, -3), (1, -1, -2), (3, -1, 2), (1, -2, -1), (2, -3, 0), (0, 3, -1), (2, 3, 1),
  (-2, 1, 0), (-1, 1, 0), (-1, 2, -1), (-1, 2, 1), (4, -1, -1), (4, 1, 1), (3, 1, -2), (2, 3, -1),
  (0, 3, 1), (1, 4, 0), (0, 2, -2), (3, 2, -1), (4, 1, -1), (2, 2, -2), (1, -1, 2), (2, 1, 3),
  (1, 0, 3), (0, 2, 2), (3, 1, 2), (0, 1, 1), (3, -1, -2), (4, -1, 1), (5, 0, 0), (0, 1, -1),
  (2, -2, 0), (1, -1, 0), (1, 3, 0), (4, 0, 0), (1, -2, 0), (0, 2, 0), (1, 0, -1), (-1, 1, 1),
  (1, 0, 1), (1, 1, 3), (1, 1, 2), (1, 1, 0), (1, 2, 1), (2, 0, 2), (1, 1, -2), (1, 1, -3),
  (1, 2, -1), (2, -1, 1), (2, 0, -2), (2, -1, -1), (2, 2, 0), (2, 1, -1), (3, -1, 0), (3, 0, -1),
  (2, 0, 0), (3, 0, 1), (3, 1, 0), (2, 1, 1), (-1, 2, 0), (0, 1, -2), (2, -2, 1), (2, 0, 3),
  (1, 0, 2), (1, 3, 1), (4, 0, -1), (0, 3, 0), (0, 2, 1), (1, 2, -2), (2, 1, 2), (3, -2, 0),
  (2, -2, -1), (2, -1, 0), (4, 1, 0), (3, -1, 1), (2, 3, 0), (2, 0, -3), (1, 0, -2), (2, 1, -2),
  (1, 1, -1), (3, 0, 0), (4, -1, 0), (4, 0, 1), (3, -1, -1), (1, 3, -1), (1, 2, 0), (2, 2, -1),
  (0, 2, -1), (2, 0, 1), (-1, 1, -1), (2, 0, -1), (3, 0, 2), (3, 2, 0), (0, 1, 2), (1, -1, -1),
  (1, -1, 1), (3, 1, -1), (3, 1, 1), (3, 0, -2), (2, -1, -2), (1, 1, 1), (1, 2, 2), (2, 2, 1),
  (2, 1, 0), (2, -1, 2)],
 [(0, 0, 6), (0, 0, -6), (1, 0, -5), (0, -1, -5), (3, 0, -3), (-1, 0, -5), (1, 0, 5), (4, 1, -1),
  (1, 4, 1), (-1, 0, -1), (0, 1, -5), (0, 1, 5), (0, -1, 1), (0, -1, 5), (3, 0, 3), (0, 2, -4),
  (2, 0, 4), (1, 4, -1), (0, 3, -3), (1, -2, 3), (-1, 0, 5), (0, 3, 3), (2, 0, -4), (0, -1, -1),
  (4, 1, 1), (-1, 0, 1), (-2, 1, -3), (0, 2, 4), (1, 4, 0), (-2, 1, 3), (1, -2, -3), (4, 1, 0),
  (-2, 1, -2), (-2, 1, 2), (1, -2, -2), (1, -2, 2), (1, -1, -4), (1, 1, 4), (1, 2, 3), (2, -1, -3),
  (1, 2, -3), (2, -1, 3), (1, 3, -2), (3, 2, -1), (2, 1, -3), (2, 3, 1), (2, 2, -2), (-1, 2, 3),
  (-1, 1, 4), (-1, 1, -4), (1, 3, 2), (1, 1, -4), (1, -1, 4), (1, -2, 0), (-1, 2, -3), (3, 1, -2),
  (3, 1, 2), (-2, 1, 0), (2, 3, -1), (2, 1, 3), (3, 2, 1), (2, 2, 2), (0, 0, -5), (0, 0, 5),
  (0, 0, -4), (0, 0, 4), (-1, 0, -3), (0, -1, -3), (0, -1, 3), (-1, 0, 3), (0, 3, -1), (3, 0, 1),
  (3, 0, -1), (0, 3, 1), (0, -1, -4), (3, 1, 0), (1, 3, 0), (-1, 0, 4), (-1, 2, -1), (0, 1, -1),
  (1, 0, 1), (2, -1, 1), (-1, 2, 1), (0, 2, 0), (-1, 1, 0), (0, 1, 1), (1, 1, 0), (1, 0, -1),
  (2, -1, -1), (2, 0, 0), (1, -1, 0), (3, 0, 2), (2, 1, 1), (1, 2, 1), (2, 2, 0), (0, 3, 2),
  (1, 2, -1), (2, 1, -1), (3, 0, -2), (0, 3, -2), (1, -2, -1), (-2, 1, -1), (0, -1, 4), (0, 0, 2),
  (1, -1, 2), (1, 0, 3), (1, 1, 2), (2, 0, 2), (0, 1, 3), (-1, 1, 2), (0, 2, 2), (-1, 0, -4),
  (0, 0, -2), (1, 1, -2), (1, 0, -3), (0, 1, -3), (0, 2, -2), (2, 0, -2), (1, 0, 4), (0, 0, 3),
  (0, 1, 4), (0, 1, -4), (0, 0, -3), (1, 0, -4), (1, -1, -2), (-1, 1, -2), (3, 2, 0), (1, -1, -1),
  (-1, 1, -1), (1, 1, -3), (2, 3, 0), (-1, 2, -2), (1, 1, 3), (2, -1, -2), (2, -1, 2), (-1, 2, 2),
  (0, 2, -1), (2, 0, -1), (2, 2, 1), (-1, 1, 3), (0, 1, 2), (-1, 0, 2), (0, 2, 3), (1, -1, 3),
  (1, 0, 2), (2, 0, 3), (0, -1, 2), (1, 3, 1), (2, 1, 2), (3, 1, 1), (1, 2, 2), (1, 1, 1),
  (1, 0, -2), (-1, 1, 1), (0, -1, -2), (-1, 2, 0), (2, 1, -2), (1, -1, -3), (2, 0, -3), (1, 2, 0),
  (-1, 1, -3), (1, -1, 1), (0, 2, -3), (2, 1, 0), (0, 2, 1), (1, 1, -1), (1, 3, -1), (2, -1, 0),
  (1, 2, -2), (0, 1, -2), (1, -2, 1), (3, 1, -1), (3, 0, 0), (-2, 1, 1), (-1, 0, -2), (2, 0, 1),
  (2, 2, -1), (0, 3, 0)],
 [(1, 5, 0), (-4, 1, 1), (5, 0, 1), (5, 1, 0), (1, -4, 1), (-1, 0, -1), (1, 1, -4), (1, 0, 5),
  (0, 1, 5), (0, -1, -1), (-1, -1, 0), (0, 5, 1), (0, 1, -3), (2, -3, 1), (-1, 4, 1), (2, 4, 0),
  (-2, 0, 0), (-2, 3, 1), (4, 2, 0), (-1, -2, 1), (3, -2, 1), (1, -2, -1), (1, 4, -1), (0, 3, 3),
  (2, 0, 4), (0, 0, -2), (-2, 1, -1), (3, 0, 3), (3, 3, 0), (1, -2, 3), (-2, -1, 1), (-2, 1, 3),
  (-3, 1, 0), (1, 0, -3), (1, 2, -3), (4, 0, 2), (0, 4, 2), (-3, 2, 1), (4, 1, -1), (4, -1, 1),
  (0, -2, 0), (1, -3, 0), (3, 1, -2), (0, -3, 1), (0, 2, 4), (-3, 0, 1), (2, 1, -3), (1, -1, -2),
  (1, -1, 4), (-1, 1, 4), (-1, 1, -2), (1, 3, -2), (-3, 1, 2), (1, -3, 2), (3, -1, 2), (-1, 2, 3),
  (3, 1, 2), (2, -2, 0), (2, 1, 3), (4, 0, 0), (4, 1, 1), (-2, 0, 2), (-2, 2, 0), (-1, 0, 3),
  (-1, -1, 2), (2, -1, -1), (2, 2, -2), (3, 2, -1), (0, 3, -1), (2, -2, 2), (2, 3, -1), (1, 2, 3),
  (3, 0, -1), (-2, 2, 2), (-3, 1, 1), (0, 4, 0), (1, 4, 1), (2, 2, 2), (-1, 3, 2), (2, 3, 1),
  (0, 2, -2), (3, -1, 0), (1, -1, 0), (1, 1, 4), (0, 0, 4), (0, -1, 3), (2, 0, -2), (1, 1, -3),
  (3, 2, 1), (1, 3, 2), (0, -2, 2), (1, -3, 1), (0, -1, 1), (1, -2, 1), (2, -1, 3), (-1, 2, -1),
  (-1, 3, 0), (-1, 1, 0), (0, 1, -1), (-1, 0, 1), (-2, 1, 1), (1, 0, -1), (1, 1, -2), (1, -2, 0),
  (-2, 0, 1), (0, 1, -2), (1, 0, 1), (0, 4, 1), (0, 3, 1), (0, 1, 1), (1, 1, 0), (0, 2, 0),
  (-1, 2, 1), (0, 1, 4), (0, 1, 3), (-1, 1, 2), (0, 0, 2), (0, 2, 2), (1, 2, -1), (1, 3, 0),
  (1, -1, 2), (1, 0, 3), (1, 2, 1), (1, 1, 2), (2, -1, 1), (2, 0, 2), (2, 0, 0), (2, 1, -1),
  (2, 2, 0), (3, 0, 1), (4, 0, 1), (3, 1, 0), (2, 1, 1), (0, -2, 1), (1, 0, -2), (-2, 1, 0),
  (1, 0, 4), (0, 0, 3), (4, 1, 0), (1, 4, 0), (0, 3, 0), (3, 0, 0), (1, 2, -2), (2, 1, -2),
  (1, 1, -1), (2, -2, 1), (1, -2, 2), (1, -1, 1), (-2, 2, 1), (-2, 1, 2), (-1, 1, 1), (1, 1, 3),
  (3, 1, 1), (2, -1, 2), (1, 3, 1), (2, 2, -1), (-1, 2, 2), (2, 0, -1), (2, 1, 0), (3, 1, -1),
  (3, 2, 0), (-1, 1, 3), (0, 1, 2), (0, 2, 3), (-1, 0, 2), (0, 3, 2), (-1, 2, 0), (3, -1, 1),
  (0, 2, 1), (1, -1, -1), (-1, 3, 1), (1, 2, 2), (2, -1, 0), (0, -1, 2), (2, 1, 2), (1, 1, 1),
  (2, 0, 1), (1, 2, 0), (2, 0, 3), (2, 3, 0), (-1, 1, -1), (1, 3, -1), (2, 2, 1), (3, 0, 2),
  (1, -1, 3), (-1, -1, 1), (1, 0, 2), (0, 2, -1)],
 [(-1, 0, 1), (0, 0, 6), (0, 0, -6), (-1, 0, -1), (2, 3, -1), (1, 2, 3), (0, -1, 1), (2, 0, 4),
  (0, -1, 5), (0, 1, -1), (2, -3, -1), (0, 1, 5), (0, 1, -5), (-1, 0, 2), (-1, 0, -2), (4, 0, 2),
  (0, -1, -5), (1, -2, 3), (0, -1, -1), (1, -2, -3), (4, 0, -2), (2, -3, 1), (3, 0, -3), (-1, 0, 5),
  (2, 3, 1), (1, 0, 5), (1, 2, -3), (-1, 0, -5), (3, 0, 3), (5, 0, 1), (1, 0, -5), (2, 0, -4),
  (5, 0, -1), (0, 1, 1), (2, 3, 0), (2, -3, 0), (5, 0, 0), (-1, 0, 3), (-1, 0, -3), (2, 1, -3),
  (4, -1, -1), (3, 1, 2), (3, 2, 1), (2, 2, -2), (4, 1, 1), (2, -2, 2), (3, -2, 1), (4, -1, 1),
  (1, -1, -4), (2, 2, 2), (2, -1, -3), (3, 1, -2), (2, -1, 3), (3, 2, -1), (3, -1, -2), (3, -2, -1),
  (2, 1, 3), (3, -1, 2), (1, -1, 4), (1, 1, 4), (1, 1, -4), (4, 1, -1), (2, -2, -2), (-1, 0, 4),
  (-1, 0, -4), (0, 1, 3), (0, 1, -2), (0, -1, 2), (0, -1, -2), (1, 2, -1), (1, 1, 0), (1, 2, 1),
  (2, 2, 0), (1, -2, -1), (1, -2, 1), (1, -1, 0), (2, -2, 0), (0, 1, -4), (0, -1, -4), (0, -1, 4),
  (4, 0, 0), (1, 0, 1), (1, 0, -1), (0, 0, -3), (0, 1, 4), (1, 2, -2), (0, 0, -5), (0, 0, -4),
  (1, 0, -4), (1, 0, -3), (0, 1, -3), (1, 2, 2), (2, 1, 1), (1, -2, -2), (2, 1, -1), (2, -1, -1),
  (2, 0, -2), (3, 0, -1), (2, 0, 0), (3, 1, 0), (3, 0, 1), (3, -1, 0), (2, -1, 1), (2, 0, 2),
  (1, -2, 2), (1, 0, 3), (1, 1, 2), (0, 0, 5), (0, 0, 4), (0, 0, 3), (1, 0, 4), (0, -1, 3),
  (0, 0, 2), (0, -1, -3), (0, 0, -2), (3, -2, 0), (4, 0, -1), (3, 2, 0), (1, -1, 3), (1, -1, 2),
  (2, 0, 3), (2, -1, 2), (1, -1, -3), (1, -1, -2), (1, 0, -2), (2, 0, -3), (2, -1, -2), (1, -1, -1),
  (1, 1, -2), (1, 1, -3), (2, 1, -2), (1, 1, -1), (0, 1, 2), (1, 1, 3), (1, 0, 2), (2, 1, 2),
  (3, 0, 2), (2, 0, 1), (4, -1, 0), (2, 2, 1), (3, 1, 1), (2, -1, 0), (2, -2, 1), (4, 1, 0),
  (3, 0, -2), (1, 1, 1), (2, 0, -1), (1, 2, 0), (1, -1, 1), (2, -2, -1), (2, 2, -1), (1, -2, 0),
  (3, -1, 1), (4, 0, 1), (2, 1, 0), (3, 0, 0), (3, 1, -1), (3, -1, -1)],
 [(0, -4, 0), (-2, 4, 0), (0, 2, 4), (0, 6, 0), (2, 0, 4), (-4, 0, 0), (2, 0, -4), (1, 1, -4),
  (6, 0, 0), (4, -2, 0), (0, 0, 4), (1, 1, 4), (0, 0, -4), (0, 2, -4), (-3, 0, -1), (-2, -2, 0),
  (-3, 1, 0), (1, 5, 0), (0, 3, 3), (2, 4, 0), (-2, 0, 2), (5, 1, 0), (5, 0, 1), (0, -3, -1),
  (0, -1, 3), (-2, 0, -2), (0, -3, 1), (3, -1, 2), (5, 0, -1), (4, 0, -2), (-3, -1, 0), (0, -1, -3),
  (4, 2, 0), (0, -2, -2), (-1, 0, -3), (5, -1, 0), (-2, 2, 0), (3, 0, 3), (0, 5, -1), (4, 0, 2),
  (-1, 5, 0), (0, -2, 2), (0, 3, -3), (0, 4, -2), (3, -1, -2), (2, -2, 0), (-1, 0, 3), (3, 3, 0),
  (-1, 3, -2), (3, 0, -3), (-1, -3, 0), (-1, 3, 2), (0, 5, 1), (1, -3, 0), (0, 4, 2), (-3, 0, 1),
  (-1, 4, -1), (1, -2, 1), (3, 2, -1), (-1, -2, -1), (4, -1, -1), (2, 3, 1), (-1, -1, 2),
  (1, -2, -1), (1, 2, 3), (3, 2, 1), (2, 2, -2), (-2, -1, 1), (1, 2, -3), (-2, 1, 1), (-1, 0, 1),
  (-1, 1, 2), (4, -1, 1), (1, 4, 1), (-1, 4, 1), (2, 1, -3), (2, 1, 3), (1, -1, -2), (0, -1, -1),
  (-1, -1, -2), (-1, -1, 0), (-2, -1, -1), (-1, -2, 1), (0, -1, 1), (0, -3, 0), (0, -2, 0),
  (1, -1, 2), (2, 2, 2), (-1, 1, -2), (-1, 0, -1), (-2, 1, -1), (-2, 0, 0), (-3, 0, 0), (1, 4, -1),
  (0, 5, 0), (2, 3, -1), (1, -1, 0), (3, 1, -2), (1, 3, 2), (4, 1, 1), (1, 3, -2), (-1, 1, 0),
  (5, 0, 0), (4, 1, -1), (3, 1, 2), (4, 0, 0), (0, 4, 0), (0, 1, -3), (1, 0, -3), (0, 0, -2),
  (2, -1, -1), (1, 0, -1), (2, -1, 1), (1, 0, 1), (0, 1, 3), (1, 0, 3), (0, 0, 2), (2, 0, -2),
  (0, 1, -1), (-1, 2, -1), (3, -1, 0), (2, 0, -3), (2, 0, 2), (0, 2, -2), (0, 1, 1), (-1, 2, 1),
  (0, 2, 2), (0, 2, -3), (-1, 3, 0), (0, 2, 3), (2, 0, 3), (1, 1, 2), (1, 1, -2), (1, 1, 0),
  (0, 3, -1), (0, 2, 0), (0, 3, 1), (1, 3, 0), (1, 2, -1), (1, 2, 1), (3, 0, 1), (2, 2, 0),
  (2, 1, 1), (2, 0, 0), (3, 1, 0), (3, 0, -1), (2, 1, -1), (1, -2, 0), (-2, 0, 1), (0, -2, -1),
  (-1, 4, 0), (-2, -1, 0), (4, -1, 0), (-2, 1, 0), (-2, 0, -1), (0, -2, 1), (4, 0, 1), (3, -1, 1),
  (0, 4, -1), (-1, 3, -1), (1, 4, 0), (0, 3, 0), (0, 4, 1), (-1, 3, 1), (4, 1, 0), (4, 0, -1),
  (3, 0, 0), (3, -1, -1), (1, 1, -3), (0, 0, -3), (0, 1, -2), (1, 0, -2), (1, 1, 3), (0, 0, 3),
  (1, 0, 2), (0, 1, 2), (-1, -1, -1), (-1, -1, 1), (-1, -2, 0), (2, 1, 2), (1, 2, 2), (1, 1, 1),
  (3, 1, -1), (1, 3, -1), (2, 2, 1), (-1, 0, -2), (0, -1, -2), (2, 3, 0), (0, 3, 2), (1, 2, 0),
  (3, 0, -2), (1, -1, -1), (1, 3, 1), (2, -1, 0), (2, 1, -2), (0, 2, 1), (-1, 1, 1), (2, 0, 1),
  (0, 3, -2), (-1, 1, -1), (1, 2, -2), (1, -1, 1), (3, 1, 1), (2, 2, -1), (3, 2, 0), (2, 0, -1),
  (-1, 2, 0), (3, 0, 2), (0, -1, 2), (1, 1, -1), (2, 1, 0), (0, 2, -1), (-1, 0, 2)]]


TESTS = [(0, (),
  [(12332, [(16, 1), (17, -1)], 459431820625), (18566, [(12, 1), (16, -1)], 4376447735513),
   (68800, [(16, -1), (17, 1)], 5678075148584),
   (217152, [(12, 1), (16, -1), (17, 1)], 3790351086860),
   (86304, [(12, 1), (14, 1), (16, -1)], 1971511986176),
   (92224, [(11, 1), (14, 1), (16, -1)], 26037570130779),
   (84288, [(11, 1), (14, 1), (16, -1)], 43349168716843),
   (197698, [(10, 1), (16, -1), (17, 1)], 361704255076),
   (99488, [(10, 1), (15, 1), (16, -1)], 16993172188326),
   (196720, [(4, 1), (16, -1), (17, 1)], 15210405408700),
   (77890, [(12, 1), (13, 1), (16, -1)], 20918795124962),
   (204848, [(4, 1), (16, -1), (17, 1)], 4570565031133),
   (200737, [(12, 1), (16, -1), (17, 1)], 3306213139610),
   (77824, [(12, 1), (13, 1), (14, 1), (16, -1), (17, 1)], 18072593123496),
   (217344, [(8, -1), (12, -1), (14, -1), (16, 1), (17, -1)], 6236768027321),
   (233728, [(8, -1), (12, -1), (15, -1), (16, 1), (17, -1)], 21856262573617),
   (207104, [(8, -1), (11, -1), (13, -1), (16, 1), (17, -1)], 32056286581640),
   (208928, [(12, -1), (13, -1), (16, 1), (17, -1)], 2614196409893),
   (118816, [(12, -1), (14, -1), (15, -1), (16, 1)], 16779471715726),
   (201472, [(8, -1), (9, -1), (12, -1), (16, 1), (17, -1)], 1520890459149),
   (73744, [(4, 1), (12, 1), (13, 1), (16, -1), (17, 1)], 249349298895750),
   (199712, [(10, -1), (11, -1), (16, 1), (17, -1)], 25816455038571),
   (200962, [(8, -1), (12, -1), (16, 1), (17, -1)], 19735487168006),
   (118786, [(12, -1), (14, -1), (15, -1), (16, 1)], 55722675367614),
   (74032, [(12, -1), (16, 1)], 5579121561869), (86112, [(12, 1), (14, 1), (16, -1)], 364213640384),
   (80896, [(10, 1), (11, 1), (12, 1), (13, 1), (16, -1)], 8658547867399),
   (92416, [(8, 1), (11, 1), (13, 1), (14, 1), (16, -1)], 23355857514004),
   (78592, [(8, 1), (9, 1), (12, 1), (13, 1), (16, -1)], 16408950749874),
   (76064, [(8, 1), (11, 1), (13, 1), (16, -1)], 18886988027729),
   (4300, [(16, 1), (17, -1)], 261859904917),
   (119040, [(8, 1), (12, 1), (14, 1), (15, 1), (16, -1)], 2233528941847),
   (170240, [(8, 1), (11, -1), (12, -1), (15, 1), (17, -1)], 180806044376),
   (94210, [(12, -1), (13, -1), (14, -1), (16, 1)], 14219296149778)]),
 (1, (),
  [(204992, [(13, 1), (16, 1), (17, -1)], 13574978478448),
   (204834, [(13, 1), (16, 1), (17, -1)], 3970428901204),
   (143394, [(12, 1), (13, 1), (17, -1)], 9315068369342),
   (126976, [(12, 1), (13, 1), (14, -1), (15, -1), (16, -1)], 5101658516266),
   (184321, [(0, 1), (12, -1), (14, -1), (15, -1), (17, 1)], 16218963248910),
   (201760, [(5, 1), (10, -1), (12, -1), (16, 1), (17, -1)], 25042501437755),
   (196609, [(0, 1), (10, 1), (11, 1), (16, -1), (17, 1)], 101040514014489),
   (143617, [(0, 1), (8, -1), (12, -1), (13, -1), (17, 1)], 5441635465484)]),
 (2, (),
  [(52480, [(8, 1), (10, -1), (11, -1), (14, -1), (15, 1)], 536632816700),
   (205568, [(8, -1), (9, -1), (13, -1), (16, 1), (17, -1)], 9075960403236),
   (67392, [(6, 1), (8, 1), (9, 1), (10, 1), (16, -1)], 54228633997468),
   (83520, [(6, 1), (9, 1), (10, 1), (14, 1), (16, -1)], 61979857328973),
   (66372, [(2, -1), (6, -1), (8, -1), (9, -1), (16, 1)], 43027008675415),
   (98560, [(8, 1), (12, 1), (13, -1), (15, 1), (16, -1)], 180211762667504)]),
 (3, (),
  [(112640, [(11, -1), (12, 1), (13, 1), (15, -1), (16, -1)], 22614050810119),
   (161792, [(11, -1), (12, 1), (13, 1), (14, -1), (17, -1)], 16385495263645),
   (62464, [(10, -1), (12, 1), (13, 1), (14, -1), (15, -1)], 17274125918128),
   (106880, [(7, -1), (8, 1), (13, -1), (15, 1), (16, -1)], 47534459766629),
   (59648, [(8, 1), (11, -1), (13, -1), (14, -1), (15, 1)], 37604083480861),
   (101504, [(7, 1), (10, 1), (11, -1), (15, -1), (16, -1)], 53597406014308),
   (83458, [(1, 1), (9, -1), (10, -1), (14, -1), (16, 1)], 82273656373449),
   (13058, [(1, -1), (8, 1), (9, 1), (12, -1), (13, -1)], 4966546545674),
   (138368, [(7, 1), (10, 1), (11, -1), (12, -1), (17, -1)], 26249167461304),
   (26128, [(4, 1), (9, -1), (10, -1), (13, 1), (14, -1)], 37804935375784),
   (25360, [(4, 1), (8, -1), (9, -1), (13, 1), (14, -1)], 89743322755752),
   (45824, [(8, 1), (9, 1), (12, 1), (13, 1), (15, -1)], 25474087972723)]),
 (4, (),
  [(180242, [(14, 1), (15, 1), (17, -1)], 2689087835932),
   (131840, [(8, 1), (9, 1), (13, 1), (16, 1), (17, -1)], 74826060405620)]),
 (3, (1, 2, 1, 1),
  [(96256, [(11, 1), (12, -1), (13, 1), (14, -1), (16, -1)], 29417749725370),
   (160256, [(9, 1), (12, 1), (13, -1), (14, -1), (17, -1)], 19295229395990),
   (79360, [(9, 1), (10, -1), (12, 1), (13, -1), (16, -1)], 28540490922560),
   (135968, [(5, -1), (8, -1), (9, 1), (12, 1), (17, -1)], 255234798258),
   (20488, [(0, 1), (3, -1), (4, -1), (12, -1), (14, 1)], 305220554232204),
   (21128, [(3, -1), (7, -1), (9, -1), (12, -1), (14, 1)], 100384018715722),
   (20992, [(9, 1), (12, 1), (14, -1), (16, 1), (17, -1)], 444468979503229)]),
 (5, (0, 1, 1, 0),
  [(200724, [(2, -1), (4, -1), (12, -1), (16, -1), (17, 1)], 15909655414333),
   (149764, [(2, 1), (8, -1), (11, -1), (14, 1), (17, -1)], 42447234384366),
   (197408, [(5, -1), (8, 1), (9, 1), (16, 1), (17, -1)], 4552757648367),
   (198976, [(6, -1), (8, 1), (11, 1), (16, 1), (17, -1)], 2029722670548),
   (198944, [(5, -1), (8, 1), (11, 1), (16, 1), (17, -1)], 22492995940170),
   (84256, [(5, -1), (8, 1), (11, 1), (14, -1), (16, 1)], 37670759478041),
   (78081, [(0, -1), (8, -1), (12, -1), (13, 1), (16, -1)], 26623538417356),
   (68896, [(5, 1), (8, -1), (10, -1), (11, -1), (16, -1)], 45128998595912),
   (78082, [(1, -1), (8, -1), (12, -1), (13, 1), (16, -1)], 9485845800430),
   (196690, [(1, 1), (4, -1), (6, -1), (16, -1), (17, 1)], 12351894861090),
   (72736, [(5, 1), (10, -1), (11, -1), (12, -1), (16, -1)], 38816495511130),
   (200738, [(1, 1), (5, -1), (12, 1), (16, 1), (17, -1)], 2378088589401),
   (77858, [(1, -1), (5, 1), (12, 1), (13, -1), (16, 1)], 5587065535069),
   (73778, [(1, 1), (4, -1), (5, -1), (13, 1), (16, -1)], 17541567448544),
   (77857, [(0, -1), (5, 1), (12, 1), (13, -1), (16, 1)], 1042391866005),
   (70432, [(5, 1), (8, -1), (9, -1), (12, -1), (16, -1)], 4892483636171),
   (68626, [(1, 1), (4, -1), (10, -1), (11, -1), (16, -1)], 27595831245434),
   (68866, [(1, 1), (8, -1), (10, -1), (11, -1), (16, -1)], 108338890772309),
   (197378, [(1, -1), (8, 1), (9, 1), (16, 1), (17, -1)], 19939183706020),
   (74498, [(1, -1), (8, 1), (9, 1), (13, -1), (16, 1)], 17644403319447),
   (83974, [(1, 1), (2, -1), (11, -1), (14, 1), (16, -1)], 80319155400522),
   (84226, [(1, 1), (8, -1), (11, -1), (14, 1), (16, -1)], 100702972047296),
   (98374, [(1, -1), (2, 1), (6, -1), (15, -1), (16, 1)], 64457340168596),
   (99458, [(1, -1), (7, 1), (10, 1), (15, -1), (16, 1)], 41402113682711),
   (78340, [(2, -1), (9, -1), (12, -1), (13, 1), (16, -1)], 82719987399851),
   (198914, [(1, -1), (8, 1), (11, 1), (16, 1), (17, -1)], 83811791819245),
   (75266, [(1, -1), (9, 1), (10, 1), (13, -1), (16, 1)], 67249377833406),
   (68644, [(2, -1), (5, 1), (10, -1), (11, -1), (16, -1)], 105317113413908),
   (82438, [(1, -1), (2, 1), (9, 1), (14, -1), (16, 1)], 39641494303448),
   (69928, [(3, -1), (5, 1), (8, -1), (12, -1), (16, -1)], 29078730473581),
   (69676, [(2, -1), (3, -1), (5, 1), (12, -1), (16, -1)], 5592336946636),
   (77836, [(2, -1), (3, -1), (12, -1), (13, 1), (16, -1)], 7711133214547),
   (76802, [(1, 1), (10, 1), (11, 1), (13, -1), (16, 1)], 39171570438615),
   (68641, [(0, -1), (5, 1), (10, -1), (11, -1), (16, -1)], 28852379571459),
   (68656, [(4, -1), (5, 1), (10, -1), (11, -1), (16, -1)], 10730590162600),
   (78084, [(2, -1), (8, -1), (12, -1), (13, 1), (16, -1)], 3351272291243),
   (196629, [(0, -1), (2, -1), (4, -1), (16, -1), (17, 1)], 16973044195982),
   (69924, [(2, -1), (5, 1), (8, -1), (12, -1), (16, -1)], 7672515600614),
   (86274, [(1, 1), (8, -1), (12, -1), (14, 1), (16, -1)], 8118378583783),
   (196636, [(2, -1), (3, -1), (4, -1), (16, -1), (17, 1)], 16059909065535),
   (201730, [(1, 1), (10, -1), (12, -1), (16, 1), (17, -1)], 50583627485594),
   (73749, [(0, -1), (2, -1), (4, -1), (13, 1), (16, -1)], 32836910791281),
   (196621, [(0, -1), (2, -1), (3, -1), (16, -1), (17, 1)], 4714253129523),
   (77827, [(0, 1), (1, -1), (12, -1), (13, 1), (16, -1)], 2526112286100),
   (68614, [(1, 1), (2, -1), (10, -1), (11, -1), (16, -1)], 110285518570286),
   (68673, [(0, -1), (6, 1), (10, -1), (11, -1), (16, -1)], 87464247529654),
   (138242, [(1, 1), (10, -1), (11, -1), (12, -1), (17, -1)], 48087402683773),
   (67112, [(3, -1), (5, 1), (9, -1), (10, -1), (16, -1)], 38318235775842),
   (134162, [(1, 1), (4, -1), (10, -1), (11, -1), (17, -1)], 53102037760166),
   (75781, [(0, 1), (2, -1), (11, -1), (13, 1), (16, -1)], 9922967952351),
   (196610, [(1, 1), (2, 1), (6, -1), (16, 1), (17, -1)], 7883300360442),
   (135175, [(0, -1), (1, 1), (2, -1), (12, -1), (17, -1)], 25115851313317),
   (68611, [(0, -1), (1, 1), (10, -1), (11, -1), (16, -1)], 9157241934979),
   (196610, [(1, 1), (14, -1), (15, -1), (16, 1), (17, -1)], 184809331909275),
   (135170, [(1, 1), (8, -1), (9, -1), (12, -1), (17, -1)], 147110691492817),
   (67075, [(0, -1), (1, 1), (9, -1), (10, -1), (16, -1)], 17452017976910),
   (68928, [(6, 1), (8, -1), (10, -1), (11, -1), (16, -1)], 35437827144137),
   (86050, [(1, 1), (5, -1), (12, 1), (14, -1), (16, 1)], 1659520474738)]),
 (5, (2, 0, 1, 0),
  [(101384, [(3, -1), (10, 1), (11, -1), (15, -1), (16, -1)], 61837140518270),
   (83988, [(2, -1), (4, 1), (11, -1), (14, 1), (16, -1)], 8161448446887),
   (81921, [(0, -1), (10, 1), (12, 1), (14, 1), (16, -1)], 4452467878479),
   (65800, [(3, -1), (8, 1), (10, 1), (12, 1), (16, -1)], 1009026238098525),
   (230408, [(3, -1), (10, 1), (15, -1), (16, -1), (17, 1)], 9120640669320),
   (200713, [(0, -1), (3, 1), (12, -1), (16, 1), (17, -1)], 5754817883496),
   (198785, [(0, 1), (7, -1), (11, -1), (16, -1), (17, 1)], 23430182269047),
   (86040, [(3, 1), (4, -1), (12, -1), (14, -1), (16, 1)], 16230091395599),
   (213250, [(1, 1), (8, -1), (14, -1), (16, 1), (17, -1)], 59562172779252),
   (231428, [(2, 1), (11, -1), (15, -1), (16, -1), (17, 1)], 40227017525583),
   (81945, [(0, -1), (3, 1), (4, -1), (14, -1), (16, 1)], 25912028920423),
   (86028, [(2, -1), (3, 1), (12, -1), (14, -1), (16, 1)], 7910238856537),
   (100364, [(2, 1), (3, -1), (11, -1), (15, -1), (16, -1)], 8569499864638),
   (197665, [(0, 1), (5, -1), (10, -1), (16, 1), (17, -1)], 28653779746259),
   (205832, [(3, 1), (10, -1), (13, -1), (16, 1), (17, -1)], 134166909447201),
   (83971, [(0, 1), (1, -1), (11, -1), (14, 1), (16, -1)], 7880049378080),
   (200776, [(3, 1), (6, -1), (12, -1), (16, 1), (17, -1)], 57916516151029),
   (198788, [(2, 1), (7, -1), (11, -1), (16, -1), (17, 1)], 78084727502612),
   (75812, [(2, 1), (5, -1), (11, -1), (13, 1), (16, -1)], 95771715067194),
   (196652, [(2, 1), (3, -1), (5, -1), (16, -1), (17, 1)], 2105029941592),
   (82465, [(0, 1), (5, -1), (9, -1), (14, 1), (16, -1)], 5145842155429),
   (99848, [(3, -1), (9, -1), (10, 1), (15, -1), (16, -1)], 34540969557147),
   (67077, [(0, 1), (2, 1), (9, 1), (10, -1), (16, 1)], 27957086744197),
   (74944, [(6, -1), (7, -1), (10, 1), (13, -1), (16, -1)], 17184831003234),
   (200710, [(1, 1), (2, -1), (12, -1), (16, 1), (17, -1)], 40533566650187),
   (67208, [(3, -1), (7, -1), (9, -1), (10, 1), (16, -1)], 85197182197091),
   (107528, [(3, -1), (10, 1), (13, 1), (15, -1), (16, -1)], 96454698577138),
   (107522, [(1, 1), (10, -1), (13, -1), (15, 1), (16, 1)], 79708784900578),
   (83016, [(3, 1), (6, -1), (10, -1), (14, -1), (16, 1)], 183101209887536),
   (98342, [(1, -1), (2, 1), (5, -1), (15, -1), (16, -1)], 63404693303200),
   (98311, [(0, -1), (1, -1), (2, 1), (15, -1), (16, -1)], 38649652330301),
   (99368, [(3, -1), (5, 1), (10, 1), (15, -1), (16, -1)], 82956922696965),
   (74824, [(3, 1), (6, -1), (10, -1), (13, -1), (16, 1)], 24360844825681),
   (74762, [(1, 1), (3, -1), (10, 1), (13, 1), (16, -1)], 40074521321311),
   (67089, [(0, -1), (4, -1), (9, -1), (10, 1), (16, -1)], 30866568014866),
   (75328, [(6, -1), (9, -1), (10, 1), (13, -1), (16, -1)], 5798060849108),
   (98318, [(1, -1), (2, 1), (3, -1), (15, -1), (16, -1)], 81517226657297),
   (99361, [(0, 1), (5, -1), (10, -1), (15, 1), (16, 1)], 22584351007352),
   (200769, [(0, 1), (6, -1), (12, -1), (16, 1), (17, -1)], 49629579309917),
   (49153, [(0, 1), (4, 1), (12, -1), (14, -1), (15, -1)], 3354465979502)]),
 (0, (2, 0, 1, 1),
  [(166920, [(10, -1), (15, 1), (17, 1)], 6094779780654),
   (235520, [(11, 1), (12, -1), (15, 1), (16, 1), (17, -1)], 6393160354798),
   (117760, [(10, 1), (11, -1), (14, -1), (15, 1), (16, -1)], 7536860440373)]),
 (3, (0, 1, 0, 1),
  [(69760, [(7, -1), (9, 1), (12, -1), (15, 1), (16, 1)], 183334226107463),
   (103432, [(3, 1), (10, -1), (12, -1), (15, -1), (16, 1)], 23359061591445),
   (137856, [(7, 1), (9, -1), (11, -1), (12, 1), (17, -1)], 4034561929624),
   (230528, [(7, 1), (10, 1), (15, -1), (16, -1), (17, -1)], 22394823540608),
   (45185, [(0, -1), (7, -1), (12, -1), (13, -1), (15, 1)], 24042055322134),
   (86152, [(3, 1), (7, -1), (12, -1), (14, -1), (16, 1)], 67692261954588),
   (213136, [(4, 1), (7, -1), (14, -1), (16, 1), (17, -1)], 86341570920391),
   (198152, [(3, -1), (9, 1), (10, 1), (16, -1), (17, 1)], 8467356777858),
   (204944, [(4, 1), (7, -1), (13, -1), (16, 1), (17, -1)], 22307501607020),
   (70800, [(4, 1), (7, -1), (10, -1), (12, -1), (16, 1)], 51899311640340),
   (68744, [(3, 1), (7, -1), (10, -1), (11, -1), (16, 1)], 64591659739808),
   (37057, [(0, -1), (6, -1), (7, -1), (12, -1), (15, 1)], 47770179523482),
   (196616, [(3, -1), (9, 1), (11, -1), (16, -1), (17, 1)], 59149301252599),
   (37312, [(6, 1), (7, 1), (8, -1), (12, 1), (15, -1)], 32015864052356),
   (65680, [(4, 1), (7, -1), (9, 1), (12, -1), (16, 1)], 281126982416752),
   (135296, [(7, -1), (9, 1), (12, -1), (15, 1), (17, 1)], 234850034452834),
   (98305, [(0, 1), (7, 1), (11, 1), (15, -1), (16, 1)], 344940763861860)]),
 (2, (1, 2, 0, 0),
  [(12032, [(8, 1), (9, -1), (10, -1), (11, 1), (13, -1)], 7879811929755),
   (69376, [(8, 1), (9, 1), (10, -1), (11, -1), (16, -1)], 6872420968001),
   (99200, [(7, 1), (8, -1), (9, -1), (15, -1), (16, 1)], 44775872699523),
   (66304, [(8, 1), (9, 1), (14, 1), (16, -1), (17, 1)], 226409799258788),
   (34562, [(8, -1), (9, 1), (10, 1), (15, -1)], 633597527270)]),
 (5, (1, 2, 1, 1),
  [(98368, [(6, 1), (14, 1), (15, -1), (16, -1), (17, 1)], 404514299026264),
   (36928, [(6, 1), (12, -1), (15, -1), (16, -1), (17, 1)], 686961372357024)]),
 (0, (2, 0, 1, 0),
  [(68800, [(10, -1), (11, 1), (16, 1)], 6031338090297),
   (232448, [(10, 1), (11, -1), (15, -1), (16, -1), (17, 1)], 11681769931223)]),
 (1, (1, 2, 1, 1), [(231425, [(15, 1), (16, 1), (17, -1)], 1738820949700)]),
 (5, (0, 1, 0, 0),
  [(245792, [(5, 1), (14, -1), (15, -1), (16, 1), (17, -1)], 6327560163672),
   (200772, [(2, 1), (6, -1), (12, -1), (16, 1), (17, -1)], 11022621709262),
   (81928, [(3, -1), (14, 1), (15, 1), (16, -1), (17, 1)], 1237025891779744),
   (87048, [(3, -1), (10, -1), (12, -1), (14, 1), (16, -1)], 7843631989793),
   (118792, [(3, 1), (12, -1), (14, -1), (15, -1), (16, 1)], 38919986083018),
   (98323, [(0, -1), (1, 1), (4, 1), (15, -1), (16, 1)], 32677933066587),
   (86400, [(7, 1), (8, 1), (12, 1), (14, 1), (16, -1)], 10439420340448),
   (86532, [(2, 1), (9, -1), (12, -1), (14, -1), (16, 1)], 23427185323805),
   (78849, [(0, 1), (10, -1), (12, -1), (13, -1), (16, 1)], 35294943936199),
   (70209, [(0, -1), (6, 1), (9, 1), (12, 1), (16, -1)], 28974035328338),
   (198662, [(1, 1), (2, -1), (11, 1), (16, -1), (17, 1)], 75909985166032),
   (69826, [(1, -1), (6, 1), (7, 1), (12, 1), (16, -1)], 8131539680200),
   (99424, [(5, -1), (6, 1), (10, 1), (15, 1), (16, -1)], 5231428624570),
   (200992, [(5, -1), (8, -1), (12, -1), (16, 1), (17, -1)], 9553241476486),
   (201280, [(6, -1), (9, -1), (12, -1), (16, 1), (17, -1)], 32528854198916),
   (65584, [(4, -1), (5, 1), (12, 1), (16, -1), (17, 1)], 97211443548336),
   (71752, [(3, 1), (6, -1), (11, -1), (12, -1), (16, 1)], 145964066915129),
   (69765, [(0, -1), (2, -1), (7, 1), (12, 1), (16, -1)], 13936183514426),
   (86145, [(0, 1), (7, -1), (12, -1), (14, -1), (16, 1)], 88322134895000),
   (70216, [(3, -1), (6, 1), (9, 1), (12, 1), (16, -1)], 13704528729208),
   (197126, [(1, -1), (2, 1), (9, -1), (16, 1), (17, -1)], 16905939327958),
   (215072, [(5, -1), (11, -1), (14, -1), (16, 1), (17, -1)], 59377147172611),
   (69699, [(0, -1), (1, 1), (6, -1), (12, -1), (16, 1)], 8511504950294),
   (69669, [(0, -1), (2, -1), (5, 1), (12, 1), (16, -1)], 8117265430684),
   (33794, [(1, -1), (8, 1), (9, -1), (10, -1), (15, 1)], 601597406899826),
   (66337, [(0, -1), (5, 1), (8, -1), (9, -1), (16, 1)], 1960643529854)]),
 (5, (0, 1, 1, 1),
  [(196808, [(3, 1), (6, -1), (7, -1), (16, 1), (17, -1)], 12378308659031),
   (82196, [(2, 1), (4, -1), (8, -1), (14, 1), (16, -1)], 2303918127701)])]


if __name__ == "__main__":
    print(json.dumps({"interval": [str(lower()), str(upper())]}))

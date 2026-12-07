"""Full-space 2D plane Couette global stability certificate.

Verifies global L^2 stability of 2D plane Couette flow at L = 1659/1000
for all 0 < Re <= R using exact rational arithmetic and outward-rounded
integer-grid interval arithmetic (Box, grid unit 1/SCALE).
"""
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

SCALE = 1 << 96
DELTA = F(1, 10000)

# Certified parameters (N=48, K=10, BUFFER=16):
R = F("328")
STAGES = [
    (("0.516100", "-0.332800", "0.085800", "-0.011310", "-0.000464", "-0.033373"), "19.65000", "0.0000", "0.00000", ("1.000000"), "0.000000", ("1.000000"), "0.000000", "0.134330"),
    (("0.329532", "-0.233321", "0.039723", "-0.009601", "-0.013526", "-0.031901"), "14.04220", "89.2053", "0.14526", ("1.000000", "0.136767", "-1.379996", "-1.278794", "0.216201", "0.165157"), "24.047953", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "0.000000", "0.111959"),
    (("0.283632", "-0.201905", "0.032607", "-0.015787", "-0.015023", "-0.014365"), "14.00000", "90.0000", "-0.01758", ("1.000000", "0.179095", "-1.145189", "-1.006594", "0.216201", "0.545087"), "28.792592", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "0.000000", "0.097900"),
    (("0.242056", "-0.185581", "0.022822", "-0.015107", "-0.004182", "-0.007927"), "14.14354", "155.8664", "-0.01789", ("1.000000", "0.324148", "-0.793993", "-0.652601", "0.241040", "0.620958"), "31.985985", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "0.000000", "0.083203"),
    (("0.212404", "-0.169645", "0.019291", "-0.018222", "0.000357", "0.001688"), "13.52491", "163.9518", "-0.00972", ("1.000000", "0.324148", "-0.793993", "-0.652601", "0.238780", "0.364225"), "33.054707", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "0.881174", "0.075408"),
    (("0.202239", "-0.162151", "0.021698", "-0.014498", "0.003927", "0.006098"), "13.50000", "164.5482", "-0.00972", ("1.000000", "0.382911", "-0.793993", "-0.498122", "0.238780", "0.220166"), "33.863950", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "0.881174", "0.072338"),
    (("0.200010", "-0.162442", "0.019945", "-0.011003", "0.011326", "0.007405"), "13.50000", "169.7550", "0.01961", ("1.000000", "0.382911", "-0.793993", "-0.438790", "0.217224", "0.220166"), "33.844041", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "0.881174", "0.071474"),
    (("0.108680", "-0.086566", "0.008367", "-0.004012", "0.006360", "0.004020"), "9.41370", "175.1649", "0.12332", ("1.000000", "0.450000", "-0.614544", "-1.018956", "-0.030338", "0.004726"), "44.961154", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "4.699593", "0.057833"),
    (("0.079492", "-0.065848", "0.005504", "-0.004707", "0.004815", "0.004335"), "10.00000", "175.1649", "0.07024", ("1.000000", "0.472744", "-0.614544", "-0.923092", "0.048066", "0.227171"), "48.344786", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "4.699593", "0.040019"),
    (("0.039173", "-0.037291", "0.002798", "-0.004214", "0.003909", "0.004849"), "10.43015", "181.4669", "0.07024", ("1.000000", "0.463014", "-0.542870", "-1.097901", "-0.146593", "0.227171"), "49.838215", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "8.224287", "0.017841"),
    (("0.000000", "0.000000", "0.000000", "0.000000", "0.000000", "0.000000"), "0.00000", "0.0000", "0.00000", ("1.000000", "0.450000", "-0.800000", "-1.050000", "-0.350000", "-0.070000"), "48.919866", ("1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"), "5.874491", "0.000000"),
]
K = 10
N = 48
BUFFER = 16


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Box:
    """Closed interval [lo/SCALE, hi/SCALE] with exact integer endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        if not isinstance(b, Box):
            b = box(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Box):
            b = box(b)
        lo, hi = self.lo, self.hi
        l2, h2 = b.lo, b.hi
        p1 = lo * l2
        p2 = lo * h2
        p3 = hi * l2
        p4 = hi * h2
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        return Box(mn // SCALE, -((-mx) // SCALE))

    __rmul__ = __mul__


@lru_cache(None)
def box(q):
    q = F(q) * SCALE
    return Box(q.numerator // q.denominator, -((-q.numerator) // q.denominator))


ZERO = box(0)
ONE = box(1)


def atan_inv(d):
    terms = [F((-1) ** j, (2 * j + 1) * d ** (2 * j + 1)) for j in range(45)]
    return Box(box(sum(terms[:-1])).lo, box(sum(terms)).hi)


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
ALPHA = PI * F(2000, 1659)

# Exact rational octagon vertices enclosing the unit upper half-disk {x^2+y^2<=1, y>=0}:
OCT_A = F(1083, 1000)
OCT_B = F(766, 1000)
require((OCT_A * OCT_B) ** 2 > OCT_B ** 2 + (OCT_A - OCT_B) ** 2, "octagon half-disk enclosure")
HALF_OCTAGON = (
    (OCT_A, F(0)),
    (OCT_B, OCT_B),
    (F(0), OCT_A),
    (-OCT_B, OCT_B),
    (-OCT_A, F(0)),
)


@lru_cache(None)
def leg(n):
    """Monomial coefficients of Legendre P_n(z)."""
    if n == 0:
        return (F(1),)
    if n == 1:
        return (F(0), F(1))
    a = [F(0)] + [v * F(2 * n - 1, n) for v in leg(n - 1)]
    for j, v in enumerate(leg(n - 2)):
        a[j] -= F(n - 1, n) * v
    return tuple(a)


@lru_cache(None)
def prim(n, r):
    """Legendre coefficients of I^r P_n for r=0,1,2, I in y."""
    if r == 0:
        return {n: F(1)}
    out = {}
    for j, c in prim(n, r - 1).items():
        require(j >= 1, "primitive touched P0")
        for m, sign in ((j + 1, 1), (j - 1, -1)):
            out[m] = out.get(m, F(0)) + sign * c / (4 * j + 2)
    return out


@lru_cache(None)
def zpower(n, r, d):
    if d == 0:
        return prim(n, r)
    out = {}
    for j, c in zpower(n, r, d - 1).items():
        for m, mul in ((j + 1, j + 1), (j - 1, j)):
            if mul:
                out[m] = out.get(m, F(0)) + c * mul / (2 * j + 1)
    return out


@lru_cache(None)
def moment(i, r, j, t, d=0):
    """Integral (I^r P_i) z^d (I^t P_j) dy."""
    a = zpower(i, r, d)
    return box(sum(a.get(n, 0) * c / (2 * n + 1) for n, c in prim(j, t).items()))


def truncated(i, r, j, t, cut):
    a = prim(i, r)
    return box(sum(a.get(n, 0) * c / (2 * n + 1) for n, c in prim(j, t).items() if n < cut))


def deriv(p):
    return [2 * j * p[j] for j in range(1, len(p))]


def norm2(p):
    return sum(
        a * b / F(i + j + 1)
        for i, a in enumerate(p)
        for j, b in enumerate(p)
        if (i + j) % 2 == 0
    )


def monomial(n, r):
    out = [F(0)] * (n + r + 1)
    for m, c in prim(n, r).items():
        for j, x in enumerate(leg(m)):
            out[j] += c * x
    return out


def horner(p, x):
    v = ZERO
    for c in reversed(p):
        v = x * v + c
    return v


def max_abs_on_unit_interval(poly, n_sub=512):
    """Rigorous rational upper bound on max_{|z|<=1} |poly(z)| via interval Horner."""
    mx = ZERO
    step = F(2, n_sub)
    for j in range(n_sub):
        a = F(-1) + j * step
        b = a + step
        x = Box(box(a).lo, box(b).hi)
        v = horner(poly, x)
        hi = max(-v.lo, v.hi)
        if hi > mx.hi:
            mx = Box(0, hi)
    return F(mx.hi, SCALE)


def build_W_poly(w_coeffs):
    """Construct odd polynomial W(z) = z*(1-z^2)*sum w_j z^{2j} and verify W(+-1)=0."""
    deg = 2 * len(w_coeffs) + 1
    W = [F(0)] * (deg + 1)
    for j, c in enumerate(w_coeffs):
        W[2 * j + 1] += c
        W[2 * j + 3] -= c
    require(sum(W) == 0, "W(1) != 0")
    require(all(W[k] == 0 for k in range(0, len(W), 2)), "W not odd")
    return W


@lru_cache(None)
def stream_polys(profile):
    deg = len(profile) + 3
    real, imag = [F(0)] * (deg + 1), [F(0)] * (deg + 1)
    for n, c in enumerate(profile, 2):
        poly = real if n % 2 == 0 else imag
        sign = (1, 1, -1, -1)[(n - 2) % 4]
        for j, v in enumerate(monomial(n, 2)):
            poly[j] += c * sign * v
    return real, imag


@lru_cache(None)
def strain_weights(k0, profile):
    fr, fi = stream_polys(profile)
    fp, fq = deriv(fr), deriv(fi)
    b0 = k0 * ALPHA
    d = ([-b0 * v for v in fq], [b0 * v for v in fp])

    def shear(p):
        pp = deriv(deriv(p)) + [F(0)] * 2
        return [(x + b0 * b0 * y) * F(1, 2) for x, y in zip(pp, p)]

    sr, si = shear(fr), shear(fi)
    return (
        (d, (sr, si)),
        ((sr, si), ([-v for v in d[0]], [-v for v in d[1]])),
    )


def freeze(p):
    return tuple(c if isinstance(c, Box) else box(c) for c in p)


@lru_cache(None)
def strainpoly(k0, profile):
    return tuple(
        tuple(tuple(freeze(p) for p in pair) for pair in row)
        for row in strain_weights(k0, profile)
    )


@lru_cache(None)
def profile_constants(k0, profile):
    fr, fi = stream_polys(profile)
    b0 = k0 * ALPHA
    mass = box(norm2(deriv(fr)) + norm2(deriv(fi))) + b0 * b0 * (norm2(fr) + norm2(fi))
    sw = strain_weights(k0, profile)
    mx_sq = 0
    for j in range(512):
        x = Box(box(F(j, 256) - 1).lo, box(F(j + 1, 256) - 1).hi)
        sq = ZERO
        for row in sw:
            for entry in row:
                for p in entry:
                    val = horner(p, x)
                    sq += val * val
        if sq.hi > mx_sq:
            mx_sq = sq.hi
    den = 10 ** 9
    strain_bound = F(1 + isqrt(mx_sq * den ** 2 // SCALE), den)
    require((box(strain_bound * strain_bound) - Box(mx_sq, mx_sq)).lo >= 0, "strain square root")
    root_half = F(1 + isqrt(mass.hi * den ** 2 // (2 * SCALE)), den)
    require((2 * root_half * root_half - mass).lo >= 0, "moment square root")
    return mass, root_half, strain_bound


@lru_cache(None)
def weighted(i, r, j, t, poly):
    return sum((c * moment(i, r, j, t, d) for d, c in enumerate(poly) if c.lo or c.hi), ZERO)


def signed_real(v, phase):
    phase %= 4
    return v if phase == 0 else -v if phase == 2 else ZERO


@lru_cache(None)
def basic(k, i, j):
    ph = j - i
    if k == 0:
        return (
            signed_real(moment(i, 1, j, 1), ph),
            signed_real(moment(i, 0, j, 0), ph),
            signed_real(moment(i, 0, j, 0), ph),
            ZERO,
            ZERO,
        )
    b = k * ALPHA
    b2 = b * b
    g = signed_real(moment(i, 1, j, 1) + b2 * moment(i, 2, j, 2), ph)
    d0 = moment(i, 0, j, 0)
    d = signed_real(d0 + 2 * b2 * moment(i, 1, j, 1) + b2 * b2 * moment(i, 2, j, 2), ph)
    dp = (
        d
        if max(i, j) < N - 4
        else signed_real(
            d0 + 2 * b2 * truncated(i, 1, j, 1, N - 1) + b2 * b2 * truncated(i, 2, j, 2, N - 2),
            ph,
        )
    )
    shear = signed_real(b * moment(i, 1, j, 2), ph - 1)
    shearT = signed_real(b * moment(j, 1, i, 2), -ph - 1)
    prod = (shear + shearT) * F(1, 2)
    adv = signed_real(b * F(1, 2) * (moment(i, 1, j, 1, 1) + b2 * moment(i, 2, j, 2, 1)), ph - 1)
    return g, d, dp, prod, adv - shear


@lru_cache(None)
def shear_weight(k, i, j, wpoly):
    ph = j - i
    b = k * ALPHA
    x = signed_real(b * weighted(i, 1, j, 2, wpoly), ph - 1)
    y = signed_real(b * weighted(j, 1, i, 2, wpoly), -ph - 1)
    return (x + y) * F(1, 2)


@lru_cache(None)
def rank_rows(k, re, profile):
    pp = [p * ((-1) ** (n - 2) if k < 0 else 1) for n, p in enumerate(profile, 2)]
    rows = {}
    for j in range(2, N):
        gj, lj = ZERO, ZERO
        for n, p in enumerate(pp, 2):
            g, d, _, _, a = basic(k, n, j)
            gj += p * g
            lj += p * (re * a - d)
        rows[j] = gj, lj
    return rows


@lru_cache(None)
def neighbor(k, k0, i, j, profile):
    """Real matrix entry (e_{k+k0, i}, S_{k0} e_{k, j})."""
    ph = j - i
    result = ZERO
    sp = strainpoly(k0, profile)
    for a in range(1 + (k + k0 != 0)):
        for b in range(1 + (k != 0)):
            scale = ONE
            if a:
                scale = scale * ((k + k0) * ALPHA)
            if b:
                scale = scale * (k * ALPHA)
            phase = (ph + a - b) % 4
            part = phase % 2
            sign = (1, -1, -1, 1)[phase]
            poly = sp[a][b][part]
            result += sign * scale * weighted(i, 1 + a, j, 1 + b, poly)
    return result


def eps(j):
    return (1 + F(4 * (K - 1), 2 * j - 3)) / (2 * j - 1)


class LowerMatrix:
    """Symmetric integer matrix stored as flat upper-row lists with bandwidth tracking."""
    def __init__(self, n, _blank=False):
        self.n = n
        if _blank:
            return
        self.diag = [0] * n
        self.loss = [0] * n
        self.rr = [[0] * n for _ in range(n)]
        self.rmax = list(range(n))

    def clone(self):
        c = LowerMatrix(self.n, _blank=True)
        c.diag = self.diag[:]
        c.loss = self.loss[:]
        c.rr = [r[:] for r in self.rr]
        c.rmax = self.rmax[:]
        return c

    def clone_complex(self):
        n = self.n
        c = ComplexLowerMatrix(n, _blank=True)
        c.diag = self.diag[:]
        c.loss = self.loss[:]
        c.rr = [r[:] for r in self.rr]
        c.ri = [[0] * n for _ in range(n)]
        c.rmax = self.rmax[:]
        return c

    def add(self, i, j, v):
        if j < i:
            i, j = j, i
        if i == j:
            if v.lo or v.hi:
                self.diag[i] += v.lo
                self.loss[i] += v.hi - v.lo
        elif v.lo or v.hi:
            self.rr[i][j] += v.lo
            if j > self.rmax[i]:
                self.rmax[i] = j
            loss = v.hi - v.lo
            self.loss[i] += loss
            self.loss[j] += loss

    def certify(self):
        n = self.n
        diag = self.diag
        rr = self.rr
        rmax = self.rmax
        loss = self.loss
        for i in range(n):
            diag[i] -= loss[i]
        smallest = None
        for i in range(n):
            pivot = diag[i]
            require(pivot > 0, f"nonpositive pivot at {i}: {pivot}/{SCALE}")
            if smallest is None or pivot < smallest:
                smallest = pivot
            rrow = rr[i]
            mx = rmax[i]
            links = [(j, rrow[j]) for j in range(i + 1, mx + 1) if rrow[j]]
            rr[i] = None
            nlinks = len(links)
            if nlinks:
                last_k = links[-1][0]
                for l in range(nlinks):
                    j, a = links[l]
                    diag[j] -= nlinks + (a * a) // pivot
                    if l + 1 < nlinks:
                        tr = rr[j]
                        if last_k > rmax[j]:
                            rmax[j] = last_k
                        for t in range(l + 1, nlinks):
                            k, b = links[t]
                            tr[k] -= (a * b) // pivot
        return smallest


class ComplexLowerMatrix:
    """Hermitian integer matrix stored as flat real/imag upper-row lists."""
    def __init__(self, n, _blank=False):
        self.n = n
        if _blank:
            return
        self.diag = [0] * n
        self.loss = [0] * n
        self.rr = [[0] * n for _ in range(n)]
        self.ri = [[0] * n for _ in range(n)]
        self.rmax = list(range(n))

    def add_real(self, i, j, v):
        if j < i:
            i, j = j, i
        if i == j:
            if v.lo or v.hi:
                self.diag[i] += v.lo
                self.loss[i] += v.hi - v.lo
        elif v.lo or v.hi:
            self.rr[i][j] += v.lo
            if j > self.rmax[i]:
                self.rmax[i] = j
            loss = v.hi - v.lo
            self.loss[i] += loss
            self.loss[j] += loss

    def add_complex(self, row, col, vr, vi):
        if row == col:
            require(vi.lo == 0 and vi.hi == 0, "imaginary diagonal")
            self.add_real(row, col, vr)
            return
        if col < row:
            row, col = col, row
            vi = -vi
        if vr.lo or vr.hi or vi.lo or vi.hi:
            self.rr[row][col] += vr.lo
            self.ri[row][col] += vi.lo
            if col > self.rmax[row]:
                self.rmax[row] = col
            loss = (vr.hi - vr.lo) + (vi.hi - vi.lo)
            self.loss[row] += loss
            self.loss[col] += loss

    def certify(self):
        n = self.n
        diag = self.diag
        rr = self.rr
        ri = self.ri
        rmax = self.rmax
        loss = self.loss
        for i in range(n):
            diag[i] -= loss[i]
        smallest = None
        for i in range(n):
            pivot = diag[i]
            require(pivot > 0, f"nonpositive complex pivot at {i}: {pivot}/{SCALE}")
            if smallest is None or pivot < smallest:
                smallest = pivot
            rrow = rr[i]
            irow = ri[i]
            mx = rmax[i]
            links = [(j, rrow[j], irow[j]) for j in range(i + 1, mx + 1) if rrow[j] or irow[j]]
            rr[i] = None
            ri[i] = None
            nlinks = len(links)
            if nlinks:
                dv2 = 2 * nlinks
                last_k = links[-1][0]
                for l in range(nlinks):
                    j, aj, bj = links[l]
                    diag[j] -= dv2 + (aj * aj + bj * bj) // pivot
                    if l + 1 < nlinks:
                        tr = rr[j]
                        ti = ri[j]
                        if last_k > rmax[j]:
                            rmax[j] = last_k
                        if bj == 0:
                            for t in range(l + 1, nlinks):
                                k, ak, bk = links[t]
                                tr[k] -= (aj * ak) // pivot
                                if bk:
                                    ti[k] -= (aj * bk) // pivot
                        else:
                            for t in range(l + 1, nlinks):
                                k, ak, bk = links[t]
                                tr[k] -= (aj * ak + bj * bk) // pivot
                                ti[k] -= (aj * bk - bj * ak) // pivot
        return smallest


def head_checks(re, ks, W_poly, slope_w, s, h0, c3_psi, m0, psi0_slope,
                p1, h1, m1, strain1, p2, h2, m2, strain2, endpoints,
                constant, delta):
    edge1 = re * m1 * strain1 if h1 else F(0)
    edge2 = re * m2 * OCT_A * strain2 if h2 else F(0)
    base_val = re * (1 + slope_w + 2 * m0 * psi0_slope) / 2 + s / 2 + delta
    norm = base_val + 3 * edge1 + 3 * edge2
    require(((K * ALPHA) * (K * ALPHA) - base_val - 2 * edge1 - 2 * edge2).lo > 0, "horizontal tail")
    require(norm * eps(N) ** 2 < F(1, 2), "vertical tail")
    buf = 2 * (norm * eps(N) * eps(N - BUFFER)) ** 2

    indices = {k: range(1 if k == 0 else 2, N) for k in ks}
    order = [(k, n) for k in ks for n in indices[k]]
    ix = {v: i for i, v in enumerate(order)}
    augmented = bool(any(W_poly) and 0 in ks)
    last = len(ix)
    base_mat = LowerMatrix(last + augmented)

    if augmented:
        base_mat.add(last, last, constant)

    WP = deriv(W_poly)
    wp_frozen = freeze(WP)
    has_wp = any(WP)
    psi0_d_frozen = freeze([F(0), 1 - F(3, 2) * c3_psi, F(0), F(5, 2) * c3_psi]) if (re and m0) else ()

    force = [s * v for v in W_poly]
    for j, v in enumerate(deriv(WP)):
        force[j] += v

    if h0 and 0 in ks:
        g0_vec = {j: basic(0, 1, j)[0] - c3_psi * basic(0, 3, j)[0] for j in range(1, 6)}
        d0_vec = {1: box(F(1, 3)), 3: box(-c3_psi / 7)}

    th0_terms = []
    th2_terms = []

    for k in ks:
        for i in indices[k]:
            idx_ki = ix[k, i]
            if k == 0 and augmented:
                fv = sum((v * moment(i, 1, 0, 0, j) for j, v in enumerate(force)), ZERO)
                base_mat.add(idx_ki, last, signed_real(-fv * F(1, 2), 2 - i))
            for j in range(i, min(N, i + BUFFER + 1)):
                idx_kj = ix[k, j]
                g, _, dp, prod, _ = basic(k, i, j)
                z = dp + re * prod - (s / 2 + delta) * g
                if re and k and has_wp:
                    z -= re * shear_weight(k, i, j, wp_frozen)
                if abs(k) == K - 1:
                    z -= (edge1 + edge2) * g
                elif abs(k) == K - 2:
                    z -= edge2 * g
                if k == 0 and h0 and i <= 5 and j <= 5:
                    gi = g0_vec.get(i, ZERO)
                    gj = g0_vec.get(j, ZERO)
                    di = d0_vec.get(i, ZERO)
                    dj = d0_vec.get(j, ZERO)
                    z += h0 * (gi * dj + gj * di - s * gi * gj)
                if h1 and abs(k) == 1:
                    gr, lr = rank_rows(k, re, p1)[i]
                    gs, ls = rank_rows(k, re, p1)[j]
                    z += h1 / 2 * (gr * ls + gs * lr + s * gr * gs)
                if h2 and abs(k) == 2:
                    gr, lr = rank_rows(k, re, p2)[i]
                    gs, ls = rank_rows(k, re, p2)[j]
                    z += h2 / 2 * (gr * ls + gs * lr + s * gr * gs)
                if i == j and i >= N - BUFFER:
                    z -= box(buf / F(2 * i + 1))
                base_mat.add(idx_ki, idx_kj, z)
                if re and k and m0:
                    sw0 = shear_weight(k, i, j, psi0_d_frozen)
                    if sw0.lo or sw0.hi:
                        th0_terms.append((idx_ki, idx_kj, (-2 * re) * sw0))
            if m1 and re and k + 1 in indices:
                for j in indices[k + 1]:
                    if abs(i - j) <= BUFFER:
                        base_mat.add(idx_ki, ix[k + 1, j], re * m1 * neighbor(k, 1, j, i, p1))
            if h2 and m2 and re and k + 2 in indices:
                for j in indices[k + 2]:
                    if abs(i - j) <= BUFFER:
                        nb = re * neighbor(k, 2, j, i, p2)
                        if nb.lo or nb.hi:
                            th2_terms.append((ix[k + 2, j], idx_ki, nb))

    if len(endpoints) == 1 and endpoints[0] == (F(0), F(0), F(0)):
        return [base_mat.certify()]

    pivs = []
    for th0, th2_re, th2_im in endpoints:
        if th2_im != 0:
            m = base_mat.clone_complex()
            if th0:
                for u, v, w in th0_terms:
                    m.add_real(u, v, th0 * w)
            if th2_re or th2_im:
                for u, v, nb in th2_terms:
                    m.add_complex(u, v, th2_re * nb, (-th2_im) * nb)
            pivs.append(m.certify())
        else:
            m = base_mat.clone()
            if th0:
                for u, v, w in th0_terms:
                    m.add(u, v, th0 * w)
            if th2_re:
                for u, v, nb in th2_terms:
                    m.add(u, v, th2_re * nb)
            pivs.append(m.certify())
    return pivs


def main():
    require(K >= 3 and BUFFER >= 16 and N - BUFFER >= 16, "cutoff hypotheses")
    require(ALPHA.hi < 4 * SCALE and PI.lo > 3 * SCALE, "pi range")
    ks = [k for d in range(K - 1, 0, -1) for k in (-d, d)] + [0]
    zero = F(0)
    # Independent plain-energy verification through Re=177.2
    piv_e = min(
        head_checks(
            F(886, 5), [k], [zero], zero, zero, zero, zero, zero, zero,
            (F(1),), zero, zero, zero, (F(1),), zero, zero, zero, [(zero, zero, zero)], ZERO, DELTA
        )[0]
        for k in range(K)
    )
    print(f"Plain energy through Re=177.2, least integer pivot {piv_e}.", file=sys.stderr, flush=True)

    incoming = zero
    for num, st in enumerate(STAGES, 1):
        w_coeffs, s, h0, c3_psi, p1, h1, p2, h2, out = st
        w_coeffs = tuple(map(F, w_coeffs))
        s, h0, c3_psi, h1, h2, out = map(F, (s, h0, c3_psi, h1, h2, out))
        p1 = (F(p1),) if isinstance(p1, str) else tuple(map(F, p1))
        p2 = (F(p2),) if isinstance(p2, str) else tuple(map(F, p2))

        W_poly = build_W_poly(w_coeffs)
        WP = deriv(W_poly)
        slope_w = max_abs_on_unit_interval(freeze(WP)) if any(WP) else zero

        if h0:
            require(incoming > 0, "h0 requires incoming bound")
            psi0_p = [zero, 1 - F(3, 2) * c3_psi, zero, F(5, 2) * c3_psi]
            psi0_slope = max_abs_on_unit_interval(freeze(psi0_p))
            norm_psi0 = basic(0, 1, 1)[0] - 2 * c3_psi * basic(0, 1, 3)[0] + c3_psi * c3_psi * basic(0, 3, 3)[0]
            require(norm_psi0.lo > 0, "psi0 norm")
            den = 10 ** 9
            g0_root = F(1 + isqrt(norm_psi0.hi * den ** 2 // SCALE), den)
            require((box(g0_root * g0_root) - norm_psi0).lo >= 0, "psi0 root")
            m0 = h0 * incoming * g0_root
        else:
            psi0_slope = zero
            m0 = zero

        gamma_hi = 0
        if h1:
            mass1, root1, strain1 = profile_constants(1, p1)
            require((F(1) - h1 * mass1).lo > 0, "k=1 coercivity")
            require(incoming > 0, "h1 requires incoming bound")
            m1 = h1 * incoming * root1
            gamma_hi = max(gamma_hi, (h1 * mass1).hi)
        else:
            mass1, root1, strain1, m1 = ZERO, zero, zero, zero

        if h2:
            mass2, root2, strain2 = profile_constants(2, p2)
            require((F(1) - h2 * mass2).lo > 0, "k=2 coercivity")
            require(incoming > 0, "h2 requires incoming bound")
            m2 = h2 * incoming * root2
            gamma_hi = max(gamma_hi, (h2 * mass2).hi)
        else:
            mass2, root2, strain2, m2 = ZERO, zero, zero, zero
        gamma_box = Box(gamma_hi, gamma_hi)

        delta = DELTA if not out else zero
        constant = ZERO
        if out:
            require(s > 0 and out > F(1, 10 ** 6), "invalid outgoing radius")
            constant = s / 2 * ((box(1) - gamma_box) * (out - F(1, 10 ** 6)) ** 2 - norm2(W_poly))
            require(constant.lo > 0, "absorbing constant")
        else:
            require(num == len(STAGES) and s == 0 and not any(W_poly) and h0 == 0, "invalid decay stage")

        # Check r=0 (one check; all nonlinear/theta terms vanish)
        pivs = head_checks(
            zero, ks, W_poly, slope_w, s, h0, c3_psi, zero, psi0_slope,
            p1, h1, zero, strain1, p2, h2, zero, strain2,
            [(zero, zero, zero)], constant, delta
        )
        # Check r=R across extremal theta0 in {-m0, m0} and upper-half-octagon vertices for theta2
        th0_list = (-m0, m0) if m0 else (zero,)
        th2_list = [(m2 * vx, m2 * vy) for vx, vy in HALF_OCTAGON] if m2 else [(zero, zero)]
        endpoints = [(th0, th2_re, th2_im) for th0 in th0_list for th2_re, th2_im in th2_list]
        pivs.extend(
            head_checks(
                R, ks, W_poly, slope_w, s, h0, c3_psi, m0, psi0_slope,
                p1, h1, m1, strain1, p2, h2, m2, strain2,
                endpoints, constant, delta
            )
        )
        print(f"Stage {num} (out={out}): {len(pivs)} endpoint checks, min pivot {min(pivs)}.", file=sys.stderr, flush=True)
        incoming = out

    require(STAGES and incoming == 0, "missing final decay stage")
    print(json.dumps({"interval": ["0", str(F(1, R))]}))


if __name__ == "__main__":
    main()

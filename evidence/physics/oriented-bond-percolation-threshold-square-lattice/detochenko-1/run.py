"""Directed square bond percolation: stationary column comparison with a 110-bit window.

Derived from MoistGavin's PR 267266 (commit 33b6e449fe, Apache-2.0), which derives from
nikcron's extinction code, PR 260597 commit 5c0d806638b7a39bdbf6289d91665bcb9daa4d33, and
includes the projected sweep of PR 260497 by nikcron (Apache-2.0).  The prefix error
recursion for cuts of dimension up to 384 follows TheBeems' PR 273406 (Apache-2.0).
See README.md for the argument, the changes and the error analysis.
"""
import json
import os
from fractions import Fraction as R
from math import lcm

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np


def check(test):
    if not test:
        raise ArithmeticError("certificate failed")


# ----------------------------------------------------------------------------------------
# Problem data.  A binary matrix product has one three-index core per position; core[b]
# is the matrix to use if the bit there is b.

N_BITS = 110
P_TEST = R(402, 625)          # 0.6432
CENTERS = (R(-73, 100000), R(-73, 100000))   # centers for a dry and for a wet leading bit


def mix(core, prob):
    return core[0] + prob * (core[1] - core[0])


def drop_advance(t, prob):
    """Float version (search only): the two expected future potentials."""
    both = prob * (2 - prob)
    drop = t[:-2] + [t[-2] @ mix(t[-1], prob / (1 - prob*(1-prob)))]
    first = mix(t[0], prob)
    advance = []
    for i in range(1, len(t)):
        core = t[i]
        a, b, d = core[0], mix(core, prob), mix(core, both)
        if i == 1:
            y = np.stack([first @ b, first @ d])
        else:
            y = np.stack([np.vstack((a, b)), np.vstack((b, d))])
        if i != len(t) - 1:
            k = y.shape[2]
            z = np.zeros((2, y.shape[1], 2*k), dtype=y.dtype)
            z[0, :, :k] = y[0]
            z[1, :, k:] = y[1]
            y = z
        advance.append(y)
    return drop, advance


# ----------------------------------------------------------------------------------------
# Exact integer matrices stored as signed digit planes.
#
# A matrix X is the list of int64 arrays P_0, P_1, ... with X = sum_k P_k 2^(B k).  After
# normalize() every digit satisfies -2^(B-1) <= P_k < 2^(B-1).  Products of planes are
# computed with float64 matrix products: with |digits| <= 2^(B-1) = 2^19 and inner dimension
# at most 384, every product of two digits is an integer of magnitude at most 2^38 and every
# partial sum of at most 384 of them is an integer of magnitude below 2^47 < 2^53, so the
# float64 result is exact for any order of summation (and stays exact even for algorithms that
# add up to 64 such sums before rounding).  Accumulations of plane products use int64 with
# explicit bounds.  Squared norms and comparisons are exact Python integers.


B = 20
BASE = 1 << B
HALF = 1 << (B - 1)


def _check(t):
    check(t)


class Big:
    __slots__ = ("planes",)

    def __init__(self, planes):
        self.planes = planes

    # -- construction ------------------------------------------------------------------
    @staticmethod
    def from_int64(n):
        n = np.asarray(n)
        _check(n.dtype == np.int64)
        _check(int(np.abs(n).max(initial=0)) < (1 << 62))
        return Big([n.copy()]).normalize()

    @staticmethod
    def from_float(f):
        """f: float64 array of integer values (exact), |f| < 2^1000."""
        f = np.asarray(f, dtype=np.float64)
        _check(bool(np.all(np.isfinite(f))) and bool(np.all(f == np.rint(f))))
        sign = np.where(f < 0, -1, 1).astype(np.int64)
        rest = np.abs(f)
        planes = []
        while True:
            q = np.floor(rest / BASE)          # exact: division by a power of two, floor
            r = rest - q * BASE                # exact: an integer in [0, 2^B)
            planes.append(r.astype(np.int64) * sign)
            rest = q
            if not rest.any():
                break
            _check(len(planes) < 60)
        return Big(planes).normalize()

    @staticmethod
    def from_object(o):
        o = np.asarray(o, dtype=object)
        flat = [int(v) for v in o.ravel()]
        sign = np.array([-1 if v < 0 else 1 for v in flat], dtype=np.int64).reshape(o.shape)
        rest = [abs(v) for v in flat]
        planes = []
        while any(rest):
            planes.append(np.array([v & (BASE - 1) for v in rest], dtype=np.int64).reshape(o.shape) * sign)
            rest = [v >> B for v in rest]
            _check(len(planes) < 400)
        if not planes:
            planes = [np.zeros(o.shape, dtype=np.int64)]
        return Big(planes).normalize()

    @staticmethod
    def scalar_eye(k, value):
        """value * I for a Python integer value."""
        e = np.eye(k, dtype=np.int64)
        digits = Big.from_object(np.array([value], dtype=object))
        return Big([e * int(d[0]) for d in digits.planes]).normalize()

    # -- shape --------------------------------------------------------------------------
    @property
    def shape(self):
        return self.planes[0].shape

    def map(self, fn):
        return Big([fn(p) for p in self.planes])

    @staticmethod
    def vstack(xs):
        L = max(len(x.planes) for x in xs)
        return Big([np.vstack([x.planes[k] if k < len(x.planes) else np.zeros_like(x.planes[0])
                               for x in xs]) for k in range(L)])

    @staticmethod
    def hstack(xs):
        L = max(len(x.planes) for x in xs)
        return Big([np.hstack([x.planes[k] if k < len(x.planes) else np.zeros_like(x.planes[0])
                               for x in xs]) for k in range(L)])

    # -- arithmetic -----------------------------------------------------------------------
    def normalize(self):
        """Carry propagation to balanced digits.  Input digits may be any int64 with
        magnitude below 2^61; carries are then below 2^42 and sums stay below 2^62."""
        planes = [p.copy() for p in self.planes]
        k = 0
        while k < len(planes):
            p = planes[k]
            _check(int(np.abs(p).max(initial=0)) < (1 << 61))
            c = (p + HALF) >> B                       # floor((p + 2^(B-1)) / 2^B)
            if c.any():
                p -= c << B
                if k + 1 == len(planes):
                    planes.append(c)
                else:
                    planes[k + 1] = planes[k + 1] + c
            k += 1
        while len(planes) > 1 and not planes[-1].any():
            planes.pop()
        return Big(planes)

    def neg(self):
        return Big([-p for p in self.planes])

    def add(self, other):
        L = max(len(self.planes), len(other.planes))
        out = []
        for k in range(L):
            a = self.planes[k] if k < len(self.planes) else 0
            b = other.planes[k] if k < len(other.planes) else 0
            out.append(a + b)
        return Big(out).normalize()

    def sub(self, other):
        return self.add(other.neg())

    def shift(self, bits):
        """Multiply by 2^bits, bits >= 0."""
        q, r = divmod(bits, B)
        zero = np.zeros_like(self.planes[0])
        return Big([zero] * q + [p << r for p in self.planes]).normalize()

    def mul_int(self, c):
        """Multiply by a Python integer."""
        c = int(c)
        if c == 0:
            return Big([np.zeros_like(self.planes[0])])
        cd = Big.from_object(np.array([c], dtype=object))
        digits = [int(p[0]) for p in cd.planes]
        _check(min(len(self.planes), len(digits)) <= 64)
        out = [np.zeros_like(self.planes[0]) for _ in range(len(self.planes) + len(digits))]
        # each product below 2^38 in magnitude; at most min(len) <= 64 terms per plane
        for i, p in enumerate(self.planes):
            for j, d in enumerate(digits):
                if d:
                    out[i + j] += p * d
        return Big(out).normalize()

    def matmul(self, other):
        a, b = self.planes, other.planes
        k = self.shape[-1]
        _check(len(self.shape) == 2 and len(other.shape) == 2 and k == other.shape[0])
        _check(k <= 384)
        af = [p.astype(np.float64) for p in a]
        bf = [p.astype(np.float64) for p in b]
        out = [None] * (len(a) + len(b) - 1)
        _check(min(len(a), len(b)) <= 64)
        for i, x in enumerate(af):
            for j, y in enumerate(bf):
                z = (x @ y).astype(np.int64)          # exact, magnitude below 2^47
                out[i + j] = z if out[i + j] is None else out[i + j] + z
        return Big(out).normalize()

    def sqnorm(self):
        """Exact sum of squares of all entries, as a Python integer."""
        P = self.planes
        total = 0
        for i in range(len(P)):
            for j in range(i, len(P)):
                # each product below 2^38, at most 2^24 entries: sum below 2^62
                _check(P[i].size < (1 << 24))
                s = int(np.sum(P[i] * P[j], dtype=np.int64))
                total += (s if i == j else 2 * s) << (B * (i + j))
        return total

    def to_float(self):
        v = np.zeros(self.shape)
        for k in reversed(range(len(self.planes))):
            v = v * BASE + self.planes[k]
        return v

    def to_object(self):
        out = np.zeros(self.shape, dtype=object)
        for k in reversed(range(len(self.planes))):
            out = out * BASE + self.planes[k].astype(object)
        return out


# ----------------------------------------------------------------------------------------
# The exact cores of the centered drifts.  The potential has entries N/2^41 with integer N.

def numerators(t):
    out = []
    for core in t:
        n = np.rint(np.asarray(core, dtype=np.float64) * 2.0**41)
        check(bool(np.all(np.abs(n) < 2.0**52)))
        out.append(n.astype(np.int64))
    return out


def as_fractions(n):
    return np.frompyfunc(lambda v: R(int(v), 1 << 41), 1, 1)(n)


def difference_core(x, y, extra, first, last):
    """Exact (m, den) for one core of future - current + extra (Fraction arrays)."""
    a0, a1 = x.shape[1:]
    b0, b1 = y.shape[1:]
    z = np.zeros((2, a0 + b0 + 1, a1 + b1 + 1), dtype=object)
    z[:, :a0, :a1] = x
    z[:, a0:a0+b0, a1:a1+b1] = y
    z[:, -1, -1] = 1
    if first:
        check(a0 == b0 == 1)
        z = z[:, 0:1] - z[:, 1:2] + extra * z[:, 2:3]
    if last:
        check(a1 == b1 == 1)
        z = z.sum(axis=2, keepdims=True)
    den = lcm(*(R(v).denominator for v in z.flat))
    m = np.frompyfunc(lambda v: R(v).numerator * (den // R(v).denominator), 1, 1)(z)
    return Big.from_object(m), den


def exact_cores(N, prob, bit, center):
    """Yield (m, den) for every core of D - center, cores indexed by u where w = bit u."""
    n = len(N)
    reward = R(-1) if bit == 0 else R(1, 2)
    extra = reward - center
    a_col = prob / (1 - prob * (1 - prob))
    both = prob * (2 - prob)
    Q = lcm(prob.denominator, both.denominator)
    P1, P2 = prob * Q, both * Q
    check(P1.denominator == 1 and P2.denominator == 1)
    P1, P2 = int(P1), int(P2)
    F = lambda j: as_fractions(N[j])

    def mixf(core, pr):
        return core[0] + pr * (core[1] - core[0])

    for i in range(n - 1):
        if 0 < i < n - 2:
            if bit == 0:
                # future core T_i, current core T_{i+1}, both over 2^41
                x, y = N[i], N[i + 1]
                a0, a1 = x.shape[1:]
                b0, b1 = y.shape[1:]
                m = np.zeros((2, a0 + b0 + 1, a1 + b1 + 1), dtype=np.int64)
                m[:, :a0, :a1] = x
                m[:, a0:a0+b0, a1:a1+b1] = y
                m[:, -1, -1] = 1 << 41
                yield Big.from_int64(m), 1 << 41
            else:
                # future: the two-block advance core at position j = i + 1, over 2^41 Q
                j = i + 1
                n0, n1 = N[j][0], N[j][1]
                k, l = n0.shape
                B0, B1 = Big.from_int64(n0), Big.from_int64(n1)
                blk_a = B0.mul_int(Q)
                blk_b = B0.mul_int(Q - P1).add(B1.mul_int(P1))
                blk_d = B0.mul_int(Q - P2).add(B1.mul_int(P2))
                cur = N[j]
                c0, c1 = cur.shape[1:]
                rows, cols = 2*k + c0 + 1, 2*l + c1 + 1
                curQ = [Big.from_int64(cur[b]).mul_int(Q) for b in (0, 1)]
                const = Big.from_object(np.array([[(1 << 41) * Q]], dtype=object))
                L = max(len(x.planes) for x in [blk_a, blk_b, blk_d, const] + curQ)
                planes = [np.zeros((2, rows, cols), dtype=np.int64) for _ in range(L)]
                def put(big, letter, r0, c0_):
                    for q, p in enumerate(big.planes):
                        planes[q][letter, r0:r0 + p.shape[0], c0_:c0_ + p.shape[1]] = p
                put(blk_a, 0, 0, 0); put(blk_b, 0, k, 0)          # letter 0: outgoing block 0
                put(blk_b, 1, 0, l); put(blk_d, 1, k, l)          # letter 1: outgoing block 1
                for b in (0, 1):
                    put(curQ[b], b, 2*k, 2*l)
                for b in (0, 1):
                    put(const, b, rows - 1, cols - 1)
                yield Big(planes).normalize(), (1 << 41) * Q
            continue
        # first and last cores: small, exact rational arithmetic
        if bit == 0:
            if i < n - 2:
                x = F(i)
            else:
                last = mixf(F(n - 1), a_col)
                x = np.stack([F(n - 2)[b] @ last for b in (0, 1)])
            y = np.stack([F(0)[0] @ F(1)[b] for b in (0, 1)]) if i == 0 else F(i + 1)
        else:
            j = i + 1
            core = F(j)
            a, bm, dm = core[0], mixf(core, prob), mixf(core, both)
            if j == 1:
                first = mixf(F(0), prob)
                x = np.stack([first @ bm, first @ dm])
            else:
                x = np.stack([np.vstack((a, bm)), np.vstack((bm, dm))])
            if j != n - 1:
                kk = x.shape[2]
                z = np.zeros((2, x.shape[1], 2*kk), dtype=object)
                z[0, :, :kk] = x[0]
                z[1, :, kk:] = x[1]
                x = z
            y = np.stack([F(0)[1] @ F(1)[b] for b in (0, 1)]) if i == 0 else F(i + 1)
        yield difference_core(x, y, extra, i == 0, i == n - 2)


# ----------------------------------------------------------------------------------------
# Certification of one cut, following PR 260597: integer bases G with G_m = [s], s = 2^72.

SCALE = 1 << 72
INV_SCALE = 1 << 33
GRID = 1 << 26
EPS = R(1, 65536)
DELTA = R(1, 2**18) + R(1, 2**19)
SPLIT = 1 << 14


def exact_mm(a, b):
    """Exact product of int64 matrices with entries of magnitude at most 3*2^25 and inner
    dimension at most 384: a = hi*2^14 + lo with |lo| <= 2^13, |hi| <= 3*2^11 + 1, so every
    partial sum of products is an integer below 2^48 and both float64 products are exact;
    the int64 combination stays below 384*(3*2^25)^2 < 2^62."""
    check(a.dtype == np.int64 and b.dtype == np.int64 and a.shape[1] == b.shape[0] <= 384)
    check(int(np.abs(a).max(initial=0)) <= 3 * GRID // 2 and int(np.abs(b).max(initial=0)) <= 3 * GRID // 2)
    lo = ((a + SPLIT // 2) % SPLIT) - SPLIT // 2
    hi = (a - lo) // SPLIT
    bf = b.astype(np.float64)
    return (hi.astype(np.float64) @ bf).astype(np.int64) * SPLIT + (lo.astype(np.float64) @ bf).astype(np.int64)


def certify_norm(x):
    """x: Big, about s K.  Returns integer Z with ||X/s - Z/h||_F < 2^-18 and ||Z/h|| <= 1 + eps."""
    step_bits = 46                                      # s / h = 2^46
    zf = np.rint(x.to_float() / 2.0**step_bits)
    check(bool(np.all(np.abs(zf) <= 3 * GRID // 2)))
    z = zf.astype(np.int64)
    gap = x.sub(Big.from_int64(z).shift(step_bits))
    check(gap.sqnorm() * (1 << 36) < SCALE**2)
    gram = exact_mm(z, np.ascontiguousarray(z.T))
    lam, u = np.linalg.eigh(np.eye(len(gram)) * (1.00001 * GRID**2) - gram.astype(np.float64))
    w = np.rint(u * np.sqrt(np.maximum(0, lam)))
    check(bool(np.all(np.abs(w) <= 3 * GRID // 2)))
    w = w.astype(np.int64)
    total = gram.astype(object) + exact_mm(w, np.ascontiguousarray(w.T)).astype(object)
    check(max(abs(total).sum(axis=1)) <= (GRID + GRID // 65536)**2)
    return z


def certify_core(gf, g, nf, ng, m, den):
    """gf, nf: float copies of the integer bases G, G'.  g, ng, m: Big.  Returns two letters."""
    k = g.shape[0]
    check(max(g.shape + ng.shape) <= 384 and g.shape[0] == g.shape[1] and ng.shape[0] == ng.shape[1])
    check(m.shape == (2, k, ng.shape[0]))
    scale_inv = INV_SCALE * SCALE
    v = Big.from_float(np.rint(np.linalg.inv(gf / float(SCALE)) * INV_SCALE))
    z = v.matmul(g).sub(Big.scalar_eye(k, scale_inv))
    check(4 * z.sqnorm() <= scale_inv**2)
    stacked = m.map(lambda p: p.reshape(2 * k, -1))
    rhs = stacked.matmul(ng)
    rhs = rhs.map(lambda p: np.hstack([p[:k], p[k:]]))
    x = Big.from_float(np.rint(np.linalg.solve(gf, rhs.to_float()) * float(R(SCALE, den))))
    vf = v.to_float()
    for _ in range(4):
        residual = rhs.shift(72).sub(g.matmul(x).mul_int(den))
        if 4 * v.sqnorm() * residual.sqnorm() * (1 << 38) <= (scale_inv * SCALE * den)**2:
            half = ng.shape[0]
            return [certify_norm(x.map(lambda p: p[:, :half])), certify_norm(x.map(lambda p: p[:, half:]))]
        x = x.add(Big.from_float(np.rint((vf @ residual.to_float()) / float(scale_inv * den))))
    raise ArithmeticError("change of basis failed")


# ----------------------------------------------------------------------------------------
# Covering every word.

def cover_prefixes(z, start, c):
    n = len(z)
    delta = DELTA
    eta = R(1, 2**22)
    check(384 < (2 * GRID * eta)**2)     # grid rounding of a row costs at most sqrt(384)/(2h) < eta
    rho = 1 + EPS + delta
    powers = [rho**i for i in range(n+1)]
    check(c < 0 and start > 0)
    rows = np.array([[GRID]], dtype=np.int64)
    error = R(0)
    for i in range(n+1):
        check(abs(rows).max() <= 3 * GRID // 2 and rows.shape[1] <= 384)
        limit = ((-c) / (start * powers[n-i]) - error) * GRID
        check(limit > 0)
        if i == n:
            check(rows.shape[1] == 1)
            check(int(rows.max()) < limit)
            return
        l2 = limit**2
        cut = -(-l2.numerator // l2.denominator)
        if cut > (1 << 62):
            return
        rows = rows[(rows*rows).sum(axis=1) >= cut]
        if len(rows) == 0:
            return
        check(i < n and len(rows) <= 100000)
        letters = [x.astype(np.int64) for x in z[i]]
        parts = []
        for x in letters:
            for r0 in range(0, len(rows), 4096):
                parts.append((exact_mm(rows[r0:r0 + 4096], x) + GRID//2) // GRID)
        rows = np.vstack(parts)
        del parts, letters
        error = (1 + EPS) * error + delta * powers[i] + eta
    raise ArithmeticError("uncovered word")


def float_cores(t, prob, bit, center):
    """Float approximations of the cores (for the proposals only)."""
    p = float(prob)
    fut = drop_advance(t, p)[bit]
    cur = [t[0][bit] @ t[1]] + t[2:]
    extra = float((R(-1) if bit == 0 else R(1, 2)) - center)
    out = []
    for i, (x, y) in enumerate(zip(fut, cur)):
        a0, a1 = x.shape[1:]
        b0, b1 = y.shape[1:]
        z = np.zeros((2, a0 + b0 + 1, a1 + b1 + 1))
        z[:, :a0, :a1] = x
        z[:, a0:a0+b0, a1:a1+b1] = y
        z[:, -1, -1] = 1
        if i == 0:
            z = z[:, 0:1] - z[:, 1:2] + extra * z[:, 2:3]
        if i == len(fut) - 1:
            z = z.sum(axis=2, keepdims=True)
        out.append(z)
    return out


def check_residual(t, N, prob, bit, c):
    h = propose_bases(float_cores(t, prob, bit, c))
    gfl = [np.rint(x * float(SCALE)) for x in h]
    check(len(gfl) == len(t) and gfl[-1].shape == (1, 1) and gfl[-1].item() == float(SCALE))
    check(gfl[0].shape == (1, 1) and gfl[0].item() > 0)
    z = []
    nxt = Big.from_float(gfl[0])
    for i, (m, den) in enumerate(exact_cores(N, prob, bit, c)):
        cur, nxt = nxt, Big.from_float(gfl[i+1])
        z.append([x.astype(np.int32) for x in certify_core(gfl[i], cur, gfl[i+1], nxt, m, den)])
        del m
    cover_prefixes(z, R(int(gfl[0].item()), SCALE), c)


def check_lower(prob, n, centers):
    pot = propose_potential(n, float(prob))
    N = numerators(pot)
    t = [x * 2.0**-41 for x in N]          # exact values of the potential, as floats
    check(len(N) == n >= 3)
    k = 1
    for core in N:
        check(core.ndim == 3 and core.shape[:2] == (2, k))
        k = core.shape[2]
    check(k == 1)
    for bit in (0, 1):
        check_residual(t, N, prob, bit, centers[bit])


# ----------------------------------------------------------------------------------------
# Everything below this line up to the driver is numerical search.
# These routines only propose the potential and the bases for the verifier.

MK00, MK10 = 0.9, 0.15        # prefix Markov chain of the ellipsoid proposal


def propose_bases(mats):
    """Fit quadratic bounds to both continuations, working from the right."""
    f = [np.eye(1)]
    y0 = y1 = np.eye(1) * np.sqrt(0.5)
    for a0, a1 in mats[:-1]:
        def advance(x, u, v):
            stack = np.vstack((np.sqrt(u)*(y0 @ x), np.sqrt(v)*(y1 @ x)))
            return np.linalg.qr(stack, mode="r")
        y0, y1 = advance(a0, MK00, MK10), advance(a1, 1 - MK00, 1 - MK10)
        _, values, axes = np.linalg.svd(np.vstack([y0, y1]), full_matrices=True)
        values = np.pad(values, (0, len(axes) - len(values)))
        f.append(np.maximum(values, values[0]*1.e-8 + 1.e-16)[:, None] * axes)

    h = np.eye(1)
    out = [h]
    for i in reversed(range(len(mats))):
        x, y = f[i] @ (mats[i] @ h)
        a0, a1 = x @ x.T, y @ y.T
        lam, u = np.linalg.eigh(a1 - a0)
        upper = a0 + (u * np.maximum(lam, 0)) @ u.T
        upper += 1.e-6 * np.trace(upper) * np.eye(len(upper))
        h = np.linalg.solve(f[i], np.linalg.cholesky(upper))
        out.append(h)
    out = out[::-1]
    # Normalize the last basis to exactly one (the scalar product of the final letter).
    return out


def total(*products):
    """Sum of equal-length matrix products by block direct sum."""
    ans = []
    for i, cores in enumerate(zip(*products)):
        if i == 0:
            z = np.concatenate(cores, axis=2)
        elif i == len(products[0]) - 1:
            z = np.concatenate(cores, axis=1)
        else:
            z = np.zeros((2, sum(x.shape[1] for x in cores), sum(x.shape[2] for x in cores)))
            j = k = 0
            for x in cores:
                a0, a1 = x.shape[1:]
                z[:, j:j+a0, k:k+a1] = x
                j += a0
                k += a1
        ans.append(z)
    return ans


def combine_transitions(drop, advance):
    # Prepend the bit which selects the two branches.
    joined = total(drop, advance)
    d = drop[0].shape[2]
    first = np.zeros((2, 2, joined[0].shape[2]))
    first[:, 0, :d] = drop[0][:, 0]
    first[:, 1, d:] = advance[0][:, 0]
    return [np.eye(2).reshape(2, 1, 2), first] + joined[1:]


WEIGHTS = np.sqrt([1 - 0.275, 0.275])[:, None, None]


def compress(x, rank):
    """Tensor train rounding with Bernoulli weights, in place on the list x."""
    for i in reversed(range(1, len(x))):
        l = x[i].shape[1]
        orth, tri = np.linalg.qr((x[i]*WEIGHTS).transpose(0, 2, 1).reshape(-1, l))
        x[i] = orth.reshape(2, -1, orth.shape[1]).transpose(0, 2, 1) / WEIGHTS
        x[i-1] = x[i-1] @ tri.T
    for i in range(len(x)-1):
        m = x[i].shape[2]
        u, s, v = np.linalg.svd((x[i]*WEIGHTS).reshape(-1, m), full_matrices=False)
        r = min(rank, max(1, int(sum(s > 1.e-13))))
        x[i] = u[:, :r].reshape(2, -1, r) / WEIGHTS
        x[i+1] = (s[:r, None]*v[:r]) @ x[i+1]
    return x


def sweep(terms, t):
    """Compress a sum by projecting onto the preceding right bases,
    then orthonormalizing updated left bases.
    """
    cores = list(zip(*terms))
    right = np.eye(1)
    env = [np.eye(1)] * len(terms)
    suffix = [None] * len(t)
    for i in reversed(range(1, len(t))):
        x = t[i] @ right
        ortho, r = np.linalg.qr((x*WEIGHTS).transpose(0, 2, 1).reshape(-1, x.shape[1]))
        right = r.T
        v = ortho.reshape(2, -1, ortho.shape[1]) * WEIGHTS
        env = [((a @ b) @ v).sum(axis=0) for a, b in zip(cores[i], env)]
        suffix[i] = env
    left = [np.eye(1)] * len(terms)
    out = []
    for i in range(len(t)-1):
        m0 = [u @ x for u, x in zip(left, cores[i])]
        n = m0[0].shape[1]
        z = sum(u @ v for u, v in zip(m0, suffix[i+1]))
        ortho, _ = np.linalg.qr((z*WEIGHTS).reshape(2*n, -1))
        u = ortho.reshape(2, n, ortho.shape[1])
        out.append(u / WEIGHTS)
        z = (u*WEIGHTS).transpose(0, 2, 1)
        left = [(z @ v).sum(axis=0) for v in m0]
    out.append(sum(u @ x for u, x in zip(left, cores[-1])))
    return out


def iterate(t, prob, ones, reward):
    y = combine_transitions(*drop_advance(t, prob))
    v = np.ones((1, 1))
    for core in y:
        v = v @ core[1]
    return [y, [reward - (v.item() + 0.5)] + ones]


def projected(t, prob, count, rank):
    ones = [np.ones((2, 1, 1))] * (len(t)-1)
    reward = np.array([-1., .5]).reshape(2, 1, 1)
    for step in range(count):
        terms = iterate(t, prob, ones, reward)
        if step in (0, 3, 8, 16, 35, 64, 110):
            x = total(*terms)
            del terms
            t = compress(x, rank)
        else:
            t = sweep(terms, t)
            del terms
    return t


def propose_potential(n, prob):
    """Relative value iteration with extrapolation and increasing ranks."""
    ones = [np.ones((2, 1, 1))] * (n-1)
    t = [np.zeros((2, 1, 1))] + ones
    reward = np.array([-1., .5]).reshape(2, 1, 1)
    stages = [(14, 450, 0.), (18, 200, 1.0), (22, 175, 1.15), (26, 149, 1.4),
              (30, 125, 1.55), (37, 109, 1.75), (44, 144, 0.)]
    for rank, count, factor in stages:
        old = t
        for _ in range(count):
            x = total(*iterate(t, prob, ones, reward))
            t = compress(x, rank)
        if factor:
            t = compress(total([t[0]*(1 + factor)] + t[1:],
                               [old[0]*(-factor)] + old[1:]), rank)
    return projected(t, prob, 220, 120)


if __name__ == "__main__":
    check_lower(P_TEST, N_BITS, CENTERS)
    print(json.dumps({"interval": [str(P_TEST), "1"]}))

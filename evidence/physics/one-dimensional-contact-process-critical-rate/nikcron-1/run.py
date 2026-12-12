"""Two-sided rational certificate for the contact process on Z.
See README.md for the two proofs and error analysis. No files are read.
"""

import json
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


# The two letters A and B have an infinite, eventually constant tridiagonal
# part. All checks use its indicated interior rows and columns.
rate = Q(7, 4)
t, a1, d1, d2 = map(Q, ("0.369392", "0.550742", "-0.07496", "0.008755"))
gamma, tau, theta = map(Q, ("0.462922", "2.665841", "0.032005"))
eta, cap = map(Q, ("0.113761", "0.369859"))
head = list(map(Q, ("0.082934", "0.087486", "0.142433", "0.167023", "0.181179")))
memory = list(map(Q, ("6.435785", "14.805012", "-13.394186")))


def ratio(i):
    return head[i] if i < len(head) else 2 * eta * i / (i + 1)


def bound(g):
    return (memory[0] * g[1] + memory[1] * ratio(1) * g[2]
            + memory[2] * ratio(1) * ratio(2) * g[3])


d0 = 1 - rate * t
H = t * (1 / rate - t)
p0 = H * (rate * a1 - d0 - d1) / t
a2 = a1 + (d1 + d2) / rate
a = a2 + d2 / rate
b1 = (p0 + a1 * d1) / rate
b = b1 + a2 * d2 / rate

size = 21
I = np.eye(size, dtype=object)
e = I[0]
v = I[1] + tau * I[2]
w = np.array([1, H] + [H * b1 * b**i for i in range(size - 2)], dtype=object)


def adj(X):
    return (X.T * w) * np.array([Q(1, x) for x in w], dtype=object)[:, None]


T = a * I
P = 0 * I
T[0, 0], T[1, 1], T[2, 2] = t, a1, a2
P[0, 0], P[1, 1], P[2, 2] = d0, d1, d2
for i in range(size - 1):
    T[i + 1, i] = 1
    T[i, i + 1] = [H, b1, b][min(i, 2)]
    P[i + 1, i] = -rate
    P[i, i + 1] = p0 if i == 0 else rate * T[i, i + 1]

K = P + adj(P)
c = e - K @ e
m = c[0]
E = T + (I - T) @ K
C = E - np.outer(e, c * w) / m
S = -np.outer(c, c * w) / m - adj(E) @ P + rate * K @ T

# Centered operator, initial columns and left linear forms for gaps.
# The additional memory coordinate is first. F incorporates the weights.
J = np.zeros((size + 1, size + 1), dtype=object)
J[0, 0] = gamma
J[0, 1:] = v * w / H
J[1:, 0] = -theta * ((I - T) @ v)
J[1:, 1:] = C
U = np.vstack((0 * e, T))
F = np.empty((size, size + 1), dtype=object)
F[:, 0] = -theta * (v * w) @ (rate * T - (I - T) @ P - gamma * I)
F[:, 1:] = (S + theta * np.outer(v, v * w) / H).T * w


def structure():
    require(min(t, a1, a2, a, H, b1, b, m, gamma, theta, tau) > 0)
    require(np.array_equal(adj(T), T))
    require(not np.any((adj(T @ P) + T @ P)[:12, :12]))
    require(np.array_equal(P @ e, e - rate * T @ e))
    require(not np.any(K[3:, :]))
    # A positive vector V with (I-T)V >= e.
    y = Q(41, 10)
    require(1 + a * y + b * y**2 <= y)
    for i in (2, 1, 0):
        y = 1 / (1 - T[i, i] - T[i, i + 1] * y)
        require(y > 0)
    require((1 + m) / (m + y) >= Q(7, 20))
    # Gap propagation starting at index 5. All more distant columns
    # follow from the constant diagonals as shown in the proof.
    A = F @ U
    for X in (A + A.T, J @ U - U @ T, (F @ J - T.T @ F).T):
        require(not np.any(X[:, 5:13]))


def rays(last):
    # Projections of the context cone through coordinate 'last'.
    yield (1, 0, e)
    g = 0 * e
    g[1] = Q(1)
    for j in range(1, last + 1):
        if j > 1:
            g[j] = g[j - 1] / ratio(j - 1)
        require(bound(g) >= 0)
        for delta in (0, head[0], cap):
            g[0] = max(delta, head[0])
            for p in (0, bound(g)):
                yield (g[0] - delta, p, g.copy())


def extend(s, p, g):
    yield (0, 0, T @ g)
    yield ((w * c) @ g / m, (w * v) @ g / H + gamma * p,
           E @ g + (I - T) @ (s * c - theta * p * v))


def check_cone():
    require(all(x > 0 for x in head) and head[0] <= cap)
    require(0 < 2 * eta <= a and 4 * eta**2 <= b)
    for ray in rays(7):
        for s, p, g in extend(*ray):
            require(s >= 0 and 0 <= p <= bound(g))
            require(0 <= g[0] - s <= cap * g[1])
            for i in range(6):
                require(g[i] >= ratio(i) * g[i + 1])


def clear_rows(X):
    # Positive scaling of each row for faster exact sign checks.
    rows = []
    for row in X:
        den = lcm(*(x.denominator for x in row))
        rows.append([x.numerator * (den // x.denominator) for x in row])
    return np.array(rows, dtype=object)


def check_short_gaps():
    # Up to two exterior letters on each side, padding with B as needed.
    # Only the first six output coordinates enter these two forms.
    cols = list(rays(7))
    for _ in range(2):
        cols = [y for x in cols for y in extend(*x)]
    X = clear_rows(np.array([g[:6] for _, _, g in cols], dtype=object))
    for Y in (U, J @ U):
        A = F @ Y
        R = A + A.T
        require(not np.any(R[6:13, :]))
        W = clear_rows(X @ R[:6, :6])
        require(np.all(W @ X.T >= 0))


def determinant(B, L):
    # Polynomial determinant of I + x B + x^2 L. The identity using
    # this proposed denominator is checked separately.
    @lru_cache(None)
    def minor(cols):
        i = len(B) - len(cols)
        if not cols:
            return np.array([Q(1)], dtype=object)
        result = np.zeros(2 * len(cols) + 1, dtype=object)
        for k, j in enumerate(cols):
            poly = np.array([int(i == j), B[i, j], L[i, j]], dtype=object)
            if np.any(poly):
                result += (-1)**k * np.convolve(poly, minor(cols[:k] + cols[k + 1:]))
        return result

    return np.trim_zeros(minor(tuple(range(len(B)))), "b")


def polynomials():
    # x = z (1 + a x + b x^2). Cut at sequence row 9, retaining
    # the memory coordinate in matrix row 0. Sequence row 10 is x
    # times sequence row 9 in the resolvent on the seven inputs.
    Id = I[:11, :11]
    Z = J @ J @ U[:, :7]
    require(not np.any(Z[11:]))
    require(not np.any(F[:7, 11:]))
    B = a * Id - J[:11, :11]
    L = b * Id
    L[-1, -1] = 0
    D = determinant(B, L)
    require(len(D) == 9 and D[0] == 1)
    rhs = np.convolve(D, np.array([1, a, b], dtype=object))
    Y = np.zeros((26, 11, 7), dtype=object)
    for i in range(len(Y)):
        if i < len(rhs):
            Y[i] = rhs[i] * Z[:11]
        if i >= 1:
            Y[i] -= B @ Y[i - 1]
        if i >= 2:
            Y[i] -= L @ Y[i - 2]
    require(not np.any(Y[-2:]))
    M = F[:7, :11] @ Y
    N = M + M.transpose(0, 2, 1)
    # Change coordinates on the two arguments, folding the infinite tail.
    V = I[:7, :7].copy()
    for i in range(1, 7):
        V[:, i] += ratio(i - 1) * V[:, i - 1]
    N = V.T @ N @ V
    N[1:, 6, :] -= b * N[:-1, 5, :]
    N[1:, :, 6] -= b * N[:-1, :, 5]
    return D, N


def all_gaps(D, N):
    # Strip the first coefficient. The remaining recurrence on w
    # needs a finite positivity check only for its first eight rows.
    require(np.all(N[0] >= 0))
    W = N[1:].copy()
    for i in range(1, len(D)):
        W[i - 1] -= D[i] * N[0]
    require(np.all(W[8:] >= 0))
    A = a * I[:8, :8]
    for j in range(7):
        A[j, j + 1] = 1
        A[j + 1, j] = b
    A[:, 0] -= D[1:]
    # Columns of X are initial states and the input ray from the tail.
    X = np.column_stack((W[:8].reshape(8, -1), I[:8, 7]))
    Q0 = I[:8, :8].copy()
    Q0[3, :3] = [Q(1, 32), Q(1, 12), Q(1, 8)]
    inv = 2 * I[:8, :8] - Q0
    require(np.array_equal(Q0 @ inv, I[:8, :8]))
    period = 16
    powers = [I[:8, :8]]
    for _ in range(2 * period):
        powers.append(A @ powers[-1])
    require(np.all(inv @ powers[period] @ Q0 >= 0))
    require(np.all(inv @ powers[period] @ X >= 0))
    for k in range(2 * period):
        rows = powers[k][[0, 7]]
        require(np.all(rows @ X >= 0))
        if k >= period:
            require(np.all(rows @ Q0 >= 0))


# Extinction bound. A word includes the rightmost site at index zero.
# Each core is a pair of matrices, addressed by the corresponding bit.

def drop(t):
    # Discard the first bit and append 1.
    return t[:-2] + [t[-2] @ t[-1][1]]


def birth(t):
    # Insert 1 before a known leading 1 and discard the last input.
    last = np.ones((2, 1, 1), dtype=t[-1].dtype)
    return [t[0][1] @ t[1][1] @ t[2]] + t[3:] + [last]


def flips(t, lam, diagonal=0):
    """Sum the single-site terms on a word starting with 1.
    The four blocks implement the expansion in Section 9. The
    optional diagonal adds that multiple of the current potential.
    """
    first = t[0][1]
    left = np.hstack([first, first, 0*first, t[0][0] + (diagonal - 1)*first])
    out = []
    for i, x in enumerate(t[1:], 1):
        m, n = x.shape[1:]
        y = np.zeros((2, 4*m, 4*n), dtype=x.dtype)
        y[:, :m, :n] = y[:, 3*m:, 3*n:] = x
        y[1, :m, n:2*n] = y[1, 2*m:3*m, 3*n:] = x[1]
        z = lam * (x[1] - x[0])
        y[0, :m, 2*n:3*n] = y[0, m:2*m, 3*n:] = z
        y[1, :m, 3*n:] = x[0] - x[1]
        if i == len(t) - 1:
            y[0, :m, 3*n:] = z
            y = y[:, :, 3*n:]
        if i == 1:
            y = left @ y
        out.append(y)
    return out


def check_lower(lam, n):
    t0, center = propose_potential(n, float(lam))
    to_q = np.frompyfunc(lambda x: Q(round(float(x) * 2**41), 2**41), 1, 1)
    t = [to_q(x) for x in t0]
    require(len(t) == n >= 3 and center < 0 and type(center) is Q)
    k = 1
    for core in t:
        require(core.ndim == 3 and core.shape[:2] == (2, k))
        k = core.shape[2]
    require(k == 1)

    # Dry leading bit. The factor 3 is just a choice of centering.
    c0 = center / 3
    current = [t[0][0] @ t[1]] + t[2:]
    check_residual(difference(drop(t), current, -1 - c0), c0)

    # Occupied leading bit. Account for the new rightmost site at birth.
    y = birth(t)
    y[0] = -lam * y[0]
    check_residual(difference(flips(t, lam, -lam), y, lam - center), center)


def difference(future, current, extra):
    """Exact cores for future - current + extra, with positive denominators."""
    out = []
    require(len(future) == len(current) >= 2)
    for i, (x, y) in enumerate(zip(future, current)):
        a0, a1 = x.shape[1:]
        b0, b1 = y.shape[1:]
        z = np.zeros((2, a0 + b0 + 1, a1 + b1 + 1), dtype=object)
        z[:, :a0, :a1] = x
        z[:, a0:a0+b0, a1:a1+b1] = y
        z[:, -1, -1] = 1
        if not i:
            require(a0 == b0 == 1)
            z = z[:, 0:1] - z[:, 1:2] + extra * z[:, 2:3]
        if i == len(future) - 1:
            require(a1 == b1 == 1)
            z = z.sum(axis=2, keepdims=True)
        den = lcm(*(v.denominator for v in z.flat))
        m = np.frompyfunc(lambda v: v.numerator * (den // v.denominator), 1, 1)(z)
        require(den > 0 and all(type(v) is int for v in m.flat))
        out.append((m, den))
    return out


def nearest(x):
    return np.frompyfunc(lambda v: int(round(v)), 1, 1)(x)


def digits(x):
    # Signed base 2^26 digits of an arbitrary integer matrix.
    require(x.dtype == object)
    parts = []
    while True:
        t = (x + (1 << 25)) % (1 << 26) - (1 << 25)
        parts.append(t.astype(np.int64))
        x = (x - t) // (1 << 26)
        if not x.any():
            return parts


def multiply(x, y):
    """Exact integer matrix product. Only the small digit products use int64."""
    require(x.ndim == y.ndim == 2 and x.shape[1] == y.shape[0])
    xs, ys = digits(x), digits(y)
    require(x.shape[1] * min(len(xs), len(ys)) * (1 << 50) < (1 << 63))
    out = []
    for i, xi in enumerate(xs):
        for j, yj in enumerate(ys):
            z = np.einsum("ij,jk->ik", xi, yj)
            if i + j == len(out):
                out.append(z)
            else:
                out[i+j] += z
    result = out[-1].astype(object)
    for z in reversed(out[:-1]):
        result = (result << 26) + z.astype(object)
    return result


def squared(x):
    require(x.dtype == object)
    return (x*x).sum()


scale = 1 << 72
inv_scale = 1 << 33
grid = 1 << 26
epsilon = Q(1, 65536)


def small(z):
    require(z.dtype == object and abs(z).max() <= 3 * grid//2)
    return z.astype(np.int64)


def certify_norm(x):
    # x/scale is the high-precision proposal, z/grid its coarse rounding.
    step = scale // grid
    z = small((x + step // 2) // step)
    require(squared(x - step*z.astype(object)) * (1 << 36) < scale**2)
    gram = z @ z.T
    # A proposed square root of the slack in the norm inequality.
    lam, u = np.linalg.eigh(np.eye(len(gram)) * (1.00001*grid**2) - gram)
    w = small(nearest(u * np.sqrt(np.maximum(0, lam))))
    total = gram.astype(object) + (w @ w.T).astype(object)
    require(max(abs(total).sum(axis=1)) <= (grid + grid // 65536)**2)
    return z


def certify_core(g, next_g, m, den):
    """Verify the two changes of basis and their operator norm bounds."""
    require(max(g.shape + next_g.shape) <= 384)
    require(g.shape[0] == g.shape[1] and next_g.shape[0] == next_g.shape[1])
    require(m.shape == (2, len(g), len(next_g)))
    scale_inv = inv_scale * scale
    v = nearest(np.linalg.inv(g.astype(float) / float(scale)) * inv_scale)
    z = multiply(v, g) - scale_inv * np.eye(len(g), dtype=object)
    require(4 * squared(z) <= scale_inv**2)

    # Work with both right-hand sides side by side.
    rhs = multiply(np.vstack(m), next_g)
    rhs = np.hstack(np.split(rhs, 2))
    x = nearest(np.linalg.solve(g.astype(float), rhs.astype(float)) * float(scale / den))
    for _ in range(4):
        residual = scale * rhs - den * multiply(g, x)
        if 4 * squared(v) * squared(residual) * (1 << 38) <= (scale_inv * scale * den)**2:
            return [certify_norm(r) for r in np.hsplit(x, 2)]
        x += nearest((v.astype(float) @ residual.astype(float)) / float(scale_inv * den))
    raise ArithmeticError("change of basis failed")


def cover_prefixes(z, start, c):
    n = len(z)
    rho = 1 + 2 * epsilon
    require(c < 0 and start > 0 and rho**n <= Q(4, 3))
    rows = np.array([[grid]], dtype=np.int64)
    for i in range(n+1):
        require(abs(rows).max() <= 3 * grid//2 and rows.shape[1] <= 384)
        limit = ((-c) / (start * rho**(n-i)) - 4*i*epsilon) * grid
        require(limit > 0)
        # Discard rows strictly below limit. Each such row proves
        # the bound for all possible completions of this prefix.
        l2 = limit**2
        cut = -(-l2.numerator // l2.denominator)
        if cut > (1 << 62):
            return
        rows = rows[(rows*rows).sum(axis=1) >= cut]
        if len(rows) == 0:
            return
        require(i < n and len(rows) <= 100000)
        rows = np.vstack([(np.einsum("ij,jk->ik", rows, x) + grid//2) // grid
                          for x in z[i]])
    raise ArithmeticError("uncovered word")


def check_residual(cores, c):
    # No properties of the proposed bases are assumed.
    g = [nearest(x * float(scale)) for x in propose_bases(cores)]
    require(len(g) == len(cores) + 1 and g[-1].item() == scale)
    z = [certify_core(g[i], g[i+1], m, den)
         for i, (m, den) in enumerate(cores)]
    cover_prefixes(z, Q(abs(g[0].item()), scale), c)


# Everything below this line up to the driver is numerical search.
# These routines only propose a finite list of integers for the verifier.

def propose_bases(cores):
    """Fit quadratic bounds to both continuations, working from the right."""
    mats = [m.astype(float) / float(den) for m, den in cores]
    # Precondition using a Markov distribution on prefixes.
    f = [np.eye(1)]
    y0 = y1 = np.eye(1) * np.sqrt(0.5)
    for a0, a1 in mats[:-1]:
        def advance(x, u, v):
            stack = np.vstack((np.sqrt(u)*(y0 @ x), np.sqrt(v)*(y1 @ x)))
            return np.linalg.qr(stack, mode="r")
        y0, y1 = advance(a0, 1-0.165, 1-0.735), advance(a1, 0.165, 0.735)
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
    return out[::-1]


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


weights = np.sqrt([1 - 0.25, 0.25])[:, None, None]


def compress(t, rank):
    """Tensor train rounding with Bernoulli weights."""
    x = list(t)
    for i in reversed(range(1, len(t))):
        l = x[i].shape[1]
        orth, tri = np.linalg.qr((x[i]*weights).transpose(0, 2, 1).reshape(-1, l))
        x[i] = orth.reshape(2, -1, orth.shape[1]).transpose(0, 2, 1) / weights
        x[i-1] = x[i-1] @ tri.T
    for i in range(len(t)-1):
        m = x[i].shape[2]
        u, s, v = np.linalg.svd((x[i]*weights).reshape(-1, m), full_matrices=False)
        r = min(rank, max(1, int(sum(s > 1.e-13))))
        x[i] = u[:, :r].reshape(2, -1, r) / weights
        x[i+1] = (s[:r, None]*v[:r]) @ x[i+1]
    return x


def scaled(t, factor):
    return [t[0] * factor] + t[1:]


def value(t, bias=1.):
    v = np.ones((1, 1))
    for block in t:
        x = block[1] if bias == 1. else ((1 - bias)*block[0] + bias*block[1])
        v = v @ x
    return v.item()


def iteration(t, old, lam, step, momentum):
    """Terms of the relaxed update. Only a proposal is computed here."""
    first = t[0]*np.array([1+momentum - 3*step, 1+momentum - lam*step])[:, None, None]
    wet = np.array([0., step]).reshape(2, 1, 1)
    dry = np.array([3*step, 0.]).reshape(2, 1, 1)
    reward = [np.array([-3*step, lam*step]).reshape(2, 1, 1)]
    reward += [np.ones((2, 1, 1))] * (len(t)-1)
    terms = [[first] + t[1:], scaled(old, -momentum),
             [wet] + flips(t, lam), [lam*wet] + birth(t), [dry] + drop(t), reward]
    reward[0] = reward[0] - sum(value(x) for x in terms)
    return terms


def sweep(terms, t, weights):
    """Compress a sum by projecting onto the preceding right bases,
    then orthonormalizing updated left bases.
    """
    cores = list(zip(*terms))
    right = np.eye(1)
    env = [np.eye(1)] * len(terms)
    suffix = [None] * len(t)
    for i in reversed(range(1, len(t))):
        x = t[i] @ right
        ortho, r = np.linalg.qr((x*weights).transpose(0, 2, 1).reshape(-1, x.shape[1]))
        right = r.T
        v = ortho.reshape(2, -1, ortho.shape[1]) * weights
        env = [((a @ b) @ v).sum(axis=0) for a, b in zip(cores[i], env)]
        suffix[i] = env
    left = [np.eye(1)] * len(terms)
    out = []
    for i in range(len(t)-1):
        m0 = [u @ x for u, x in zip(left, cores[i])]
        n = m0[0].shape[1]
        z = sum(u @ v for u, v in zip(m0, suffix[i+1]))
        ortho, _ = np.linalg.qr((z*weights).reshape(2*n, -1))
        u = ortho.reshape(2, n, ortho.shape[1])
        out.append(u / weights)
        z = (u*weights).transpose(0, 2, 1)
        left = [(z @ v).sum(axis=0) for v in m0]
    out.append(sum(u @ x for u, x in zip(left, cores[-1])))
    return out


def propose_potential(n, lam):
    # Begin with minus the number of initial vacant sites.
    block = np.array([[[1., 0.], [-1., 1.]], [[1., 0.], [0., 0.]]])
    t = [block[:, 1:]] + [block]*(n-2) + [block[:, :, :1]]
    stages = [(22, 710, 0),
              (25, 380, 0.7),
              (28, 330, 0.88),
              (34, 340, 0.93),
              (40, 270, 1.15),
              (56, 410, 0)]
    for rank, count, factor in stages:
        start = old = t
        for i in range(1, count+1):
            terms = iteration(t, old, lam, 0.0175, 0.715)
            if i in (1, 4, 12, 30, 70) or i % 180 == 0:
                u = compress(total(*terms), rank)
            else:
                u = sweep(terms, t, weights)
            old, t = t, u
        if factor:
            t = compress(total(scaled(t, 1+factor), scaled(start, -factor)), rank)
    # Choose the center from an approximate average drift.
    x = [t[0][0] @ t[1]] + t[2:]
    mu0 = 3 * (value(drop(t), .35) - value(x, .35) - 1)
    mu1 = value(flips(t, lam, -lam), .35) + lam * (1 + value(birth(t), .35))
    return t, Q(round((.65*mu0 + .35*mu1) * 10**7), 10**7)


if __name__ == "__main__":
    structure()
    check_cone()
    check_short_gaps()
    all_gaps(*polynomials())
    lower = Q("81/50")
    check_lower(lower, 75)
    print(json.dumps({"interval": [str(lower), str(rate)]}))

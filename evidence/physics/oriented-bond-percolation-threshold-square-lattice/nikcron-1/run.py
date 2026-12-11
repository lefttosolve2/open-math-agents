"""Two-sided certificate for oriented square-lattice bond percolation.
The proof and finite-section arguments are in README.md.
"""

import json
import os
from fractions import Fraction as R
from functools import lru_cache
from math import lcm

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np


def check(test):
    if not test:
        raise ArithmeticError("certificate failed")


p = R(21, 32)
q = 1 - p
left = list(map(R, ("0.0929", "0.11282", "0.15224", "0.17271",
                    "0.18318", "0.19078", "0.22343")))
right = list(map(R, ("0.05586", "0.09163", "0.13786", "0.1623",
                     "0.17431", "0.1828", "0.2145")))


def ratio(r, i):
    return r[i] if i < 6 else r[6] * (i + 1) / (i + 2)


size = 23
I = np.eye(size, dtype=object)
e = I[0]
d = [1 - q*q] + [1 + R(k, 100000) for k in (1255, 23, -113, 28)] + [R(1)] * (size - 5)
D = np.diag(d)
K = (I - D) / (q*q)


def jacobi():
    # Finite initial rows, uniform from row 5 on.
    t = (q / p)**2
    diag = [t]
    sup = [t*t / d[1]]
    u, v, y = 1 / p**2, (1 + q) / p, 2 * t
    for i in range(1, 5):
        h = (1 - 1 / d[i]) * u
        diag.append(1 + (y - 1 - h) / d[i])
        sup.append((sup[-1] - (1 - 1 / d[i]) * v + (1 - diag[i])*h) / (d[i]*d[i+1]))
        y = diag[i] - h / d[i]
        u, v = u / d[i]**2, v / d[i]
    T = 0 * I
    w = [R(1)]
    for i in range(size):
        T[i, i] = diag[i] if i < 5 else y
        if i + 1 < size:
            T[i, i+1] = sup[min(i, 4)]
            T[i+1, i] = 1
            w.append(w[-1]*T[i, i+1])
    return T, np.array(w, dtype=object)


T, w = jacobi()
a, b = T[5, 5], T[5, 6]
B = T + (I - T) @ K
C = T + (I - T) @ (I - D)
E = T + q * (I - T) @ K


def adj(X):
    return (X.T * w) * np.array([1 / u for u in w], dtype=object)[:, None]


def bridge():
    M = 0 * I
    M[:, 0] = E[:, 0]
    for i in range(7):
        M[:, i+1] = C @ M[:, i] - T[i, i] * M[:, i]
        if i:
            M[:, i+1] -= T[i-1, i] * M[:, i-1]
    alpha = -M[0, 5] / M[0, 4]
    Q = I.copy()
    for i in range(size - 1):
        Q[i, i+1] = alpha
    L = M @ Q
    L[:, 8:] = 0
    for i in range(8, size):
        L[i-1, i], L[i, i], L[i, i-1] = L[6, 7], L[7, 7], L[7, 6]
    inv = I.copy()
    for i in reversed(range(size - 1)):
        inv[i] -= alpha * inv[i+1]
    U, V = inv @ T @ Q, inv @ B @ Q
    # Undo the artificial far boundary of the finite section.
    U[:, -1] = V[:, -1] = T[:, -1]
    return Q, inv, L, U, V


Q, inv, L, U, V = bridge()


def structure():
    check(np.all(T >= 0) and np.all(w > 0) and np.array_equal(T, adj(T)))
    check(np.all(B >= 0) and np.array_equal(B @ e, e))
    check(Q[0, 1]**2 < min(T[i, i+1] for i in range(6)))
    z = R(99999, 100000)
    y = R(197, 50)
    check(1 / y + a + b*y <= z)
    for i in reversed(range(5)):
        y = 1 / (z - T[i, i] - T[i, i+1]*y)
        check(y > 0)
    check(1 / y >= R(41, 100))
    check(np.array_equal(Q @ inv, I))
    check(np.array_equal(L @ e, E @ e))
    for X in (Q @ U - T @ Q, Q @ V - B @ Q, C @ L - L @ U):
        check(not np.any(X[:, :15]))
    check(np.array_equal(p * L[0] @ (q * I + U), (T @ Q)[0]))
    for X in (U, V, B, E, C):
        check(not np.any((X - T)[6:]))
        check(not np.any((X - T)[:, 6:]))
    # L is tridiagonal with constant coefficients in the tail.
    for i in range(6, size-1):
        check(np.array_equal(L[i], np.roll(L[6], i - 6)))
    check(not np.any(L[:6, 7:]))


def rays(r, last):
    X = I[:, :last+1].copy()
    for i in range(1, last+1):
        X[:, i] += ratio(r, i-1) * X[:, i-1]
    return X


def cones():
    for r, letters in ((left, (C, E, B)), (right, (U, V))):
        check(min(r) > 0 and r[-1] <= a and r[-1]**2 <= b)
        X = rays(r, 8)
        for A in letters:
            Y = A @ X
            for i in range(7):
                check(np.all(Y[i] >= ratio(r, i) * Y[i+1]))


Z = D @ L @ inv @ K @ Q
H = Z - (1 - q*q) * K @ L
J = p * (T @ K - K @ T)
R1 = Z @ U - p*q * (K @ L @ U + adj(E) @ K @ L)
R2 = adj(B) @ R1 + H @ V @ U - J @ E @ L


def propagation():
    for X in (R1, H, J):
        check(not np.any(X[6:]))
    for X in (R1, (V - U) @ U, (B @ E - E @ C) @ L):
        check(not np.any(X[:, 7:]))
    check(not np.any(R2[7:]) and not np.any(R2[:, 8:]))


def integer_rows(X):
    # Positive scaling of each row for efficient exact dot products.
    def scale(row):
        m = lcm(*(x.denominator for x in row))
        return [x.numerator * (m // x.denominator) for x in row]
    return np.array([scale(row) for row in X], dtype=object)


def short_gaps():
    # Four exterior letters. A,B here denote whether the previous
    # parent was occupied or vacant. Y follows the unprocessed word.
    A = B0 = rays(left, 10)
    Y = rays(right, 11)
    for _ in range(4):
        A, B0 = (np.hstack((C @ A, E @ B0)),
                 np.hstack((E @ A, B @ B0)))
        Y = np.hstack((U @ Y, V @ Y))
    X = integer_rows(A[:7].T)
    Y = integer_rows(Y[:8].T)
    for Rk in (R1, R2):
        test = integer_rows(X @ (Rk[:7, :8] * w[:7, None]))
        check(np.all(test @ Y.T >= 0))


def determinant(B, L):
    # Polynomial determinant of I + x B + x^2 L. The identity using
    # this proposed denominator is checked separately.
    @lru_cache(None)
    def minor(cols):
        i = len(B) - len(cols)
        if not cols:
            return np.array([R(1)], dtype=object)
        result = np.zeros(2 * len(cols) + 1, dtype=object)
        for k, j in enumerate(cols):
            poly = np.array([int(i == j), B[i, j], L[i, j]], dtype=object)
            if np.any(poly):
                result += (-1)**k * np.convolve(poly, minor(cols[:k] + cols[k + 1:]))
        return result

    return np.trim_zeros(minor(tuple(range(len(B)))), "b")


def shift(X, k=1):
    check(not np.any(X[-k:]))
    return np.roll(X, k, axis=0)


def times(P, X):
    return sum((c * (shift(X, i) if i else X) for i, c in enumerate(P)),
               np.zeros_like(X))


def divide(X, P):
    check(P[0] == 1)
    Y = X.copy()
    for i in range(len(X)):
        for j in range(1, min(i+1, len(P))):
            Y[i] -= P[j] * Y[i-j]
    check(np.array_equal(times(P, Y), X))
    return Y


def polynomials():
    # The two resolvents have a common denominator after composition
    # with z=x/(1+a x+b x^2). The row after the cut equals x times
    # the last retained row. Both finite polynomial identities are
    # verified explicitly, including the high degrees.
    J0 = I[:13, :13]
    tail = b * J0
    tail[-1, -1] = 0
    delta = determinant(a * J0[1:, 1:] - V[1:13, 1:13], tail[1:, 1:])
    check(len(delta) == 10 and delta[0] == 1)
    P = [1, a, b]
    H0 = [1, a-1, b]
    rhs = np.convolve(np.convolve(P, H0), delta)

    def resolvent(X, source):
        check(not np.any(source[13:, :9]))
        Y = np.zeros((36, 13, 9), dtype=object)
        J = a * J0 - X[:13, :13]
        for i in range(len(Y)):
            if i < len(rhs):
                Y[i] = rhs[i] * source[:13, :9]
            if i >= 1:
                Y[i] -= J @ Y[i-1]
            if i >= 2:
                Y[i] -= tail @ Y[i-2]
        check(not np.any(Y[-2:]))
        return Y

    Y = resolvent(V, V @ V @ V @ U)
    Z0 = resolvent(B, B @ B @ E @ L)
    check(not np.any(L[:9, 13:]) and not np.any(E[:9, 13:]))
    rhs0 = L[:9, :13] @ Y - E[:9, :13] @ Z0
    rhs1 = divide(rhs0, H0)
    # Solve (I-T) R on rows 8 down to 1, using row 8 = x row 7 of R.
    D0 = np.zeros_like(rhs1)
    D0[:, 7] = divide(-rhs1[:, 8], H0)
    D0[:, 8] = shift(D0[:, 7])
    for i in range(7, 0, -1):
        D0[:, i-1] = ((1 - T[i, i]) * D0[:, i]
                      - T[i, i+1] * D0[:, i+1] - rhs1[:, i])
    check(np.array_equal((I - T)[:8, :9] @ D0, rhs1[:, :8]))
    # Include the weighted pairing and change coordinates on both sides.
    N = D0[:, :8, :] * w[:8, None]
    N = rays(left, 7)[:8].T @ N @ rays(right, 8)[:9]
    N[:, 7, :] -= b * shift(N[:, 6, :])
    N[:, :, 8] -= b * shift(N[:, :, 7])
    return delta, N


def all_long_gaps(delta, N):
    # Positive weighted partial sums are invariant under the update
    # induced by stripping a coefficient of the series in z.
    check(np.all(N[0] >= 0))
    W = N[1:].copy()
    for i, c in enumerate(delta[1:]):
        W[i] -= c * N[0]
    s = R(1, 4) + 4*b
    v = [R(1), R(10)]
    for i in range(1, len(W)):
        v.append((s*v[i] - v[i-1]) / b)
    check(4*b <= R(1, 4) <= 10*b)
    check(a+s >= 10*b + R(1, 4))
    running = -s + b*v[1]
    for i, c in enumerate(delta[1:]):
        running -= c * v[i]
        check(running >= 0)
    partial = np.zeros_like(W[0])
    for i, X in enumerate(W):
        partial += v[i] * X
        check(np.all(partial >= 0))




# Lower bound. A binary matrix product has one three-index core per
# position. core[b] is the matrix to use if the bit here is b.

def mix(core, prob):
    return core[0] + prob * (core[1] - core[0])


def drop_advance(t, prob):
    # The two expected future potentials, conditional on the leading bit.
    # This same routine works on floats in the search and rationals in the proof.
    both = prob * (2 - prob)
    drop = t[:-2] + [t[-2] @ mix(t[-1], both)]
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


def difference(future, current, extra):
    """Exact cores for future - current + extra, with positive denominators."""
    out = []
    check(len(future) == len(current) >= 2)
    for i, (x, y) in enumerate(zip(future, current)):
        a0, a1 = x.shape[1:]
        b0, b1 = y.shape[1:]
        z = np.zeros((2, a0 + b0 + 1, a1 + b1 + 1), dtype=object)
        z[:, :a0, :a1] = x
        z[:, a0:a0+b0, a1:a1+b1] = y
        z[:, -1, -1] = 1
        if not i:
            check(a0 == b0 == 1)
            z = z[:, 0:1] - z[:, 1:2] + extra * z[:, 2:3]
        if i == len(future) - 1:
            check(a1 == b1 == 1)
            z = z.sum(axis=2, keepdims=True)
        den = lcm(*(v.denominator for v in z.flat))
        m = np.frompyfunc(lambda v: v.numerator * (den // v.denominator), 1, 1)(z)
        check(den > 0 and all(type(v) is int for v in m.flat))
        out.append((m, den))
    return out


def nearest(x):
    return np.frompyfunc(lambda v: int(round(v)), 1, 1)(x)


def digits(x):
    # Signed base 2^26 digits of an arbitrary integer matrix.
    check(x.dtype == object)
    parts = []
    while True:
        t = (x + (1 << 25)) % (1 << 26) - (1 << 25)
        parts.append(t.astype(np.int64))
        x = (x - t) // (1 << 26)
        if not x.any():
            return parts


def multiply(x, y):
    """Exact integer matrix product. Only the small digit products use int64."""
    check(x.ndim == y.ndim == 2 and x.shape[1] == y.shape[0])
    xs, ys = digits(x), digits(y)
    check(x.shape[1] * min(len(xs), len(ys)) * (1 << 50) < (1 << 63))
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
    check(x.dtype == object)
    return (x*x).sum()


scale = 1 << 72
inv_scale = 1 << 33
grid = 1 << 26
epsilon = R(1, 65536)


def small(z):
    check(z.dtype == object and abs(z).max() <= 2 * grid)
    return z.astype(np.int64)


def certify_norm(x):
    # x/scale is the high-precision proposal, z/grid its coarse rounding.
    step = scale // grid
    z = small((x + step // 2) // step)
    check(squared(x - step*z.astype(object)) * (1 << 36) < scale**2)
    gram = z @ z.T
    # A proposed square root of the slack in the norm inequality.
    lam, u = np.linalg.eigh(np.eye(len(gram)) * (1.00001*grid**2) - gram)
    w = small(nearest(u * np.sqrt(np.maximum(0, lam))))
    total = gram.astype(object) + (w @ w.T).astype(object)
    check(max(abs(total).sum(axis=1)) <= (grid + grid // 65536)**2)
    return z


def certify_core(g, next_g, m, den):
    """Verify the two changes of basis and their operator norm bounds."""
    check(max(g.shape + next_g.shape) <= 256)
    check(g.shape[0] == g.shape[1] and next_g.shape[0] == next_g.shape[1])
    check(m.shape == (2, len(g), len(next_g)))
    scale_inv = inv_scale * scale
    v = nearest(np.linalg.inv(g.astype(float) / float(scale)) * inv_scale)
    z = multiply(v, g) - scale_inv * np.eye(len(g), dtype=object)
    check(4 * squared(z) <= scale_inv**2)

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
    check(c < 0 and start > 0 and rho**n <= R(4, 3))
    rows = np.array([[grid]], dtype=np.int64)
    for i in range(n+1):
        check(abs(rows).max() <= 2 * grid and rows.shape[1] <= 256)
        limit = ((-c) / (start * rho**(n-i)) - 4*i*epsilon) * grid
        check(limit > 0)
        # Discard rows strictly below limit. Each such row proves
        # the bound for all possible completions of this prefix.
        l2 = limit**2
        cut = -(-l2.numerator // l2.denominator)
        if cut > (1 << 62):
            return
        rows = rows[(rows*rows).sum(axis=1) >= cut]
        if len(rows) == 0:
            return
        check(i < n and len(rows) <= 100000)
        rows = np.vstack([(np.einsum("ij,jk->ik", rows, x) + grid//2) // grid
                          for x in z[i]])
    raise ArithmeticError("uncovered word")


def check_residual(cores, c):
    # No properties of the proposed bases are assumed.
    g = [nearest(x * float(scale)) for x in propose_bases(cores)]
    check(len(g) == len(cores) + 1 and g[-1].item() == scale)
    z = [certify_core(g[i], g[i+1], m, den)
         for i, (m, den) in enumerate(cores)]
    cover_prefixes(z, R(abs(g[0].item()), scale), c)


def check_lower(prob, n, c):
    # From here onwards all probabilities and all potentials are exact.
    dyadic = np.frompyfunc(lambda x: R(round(float(x) * 2**41), 2**41), 1, 1)
    t = [dyadic(a0) for a0 in propose_potential(n, float(prob))]
    check(len(t) == n >= 3)
    k = 1
    for core in t:
        check(core.ndim == 3 and core.shape[:2] == (2, k))
        k = core.shape[2]
    check(k == 1)
    for bit, future in enumerate(drop_advance(t, prob)):
        current = [t[0][bit] @ t[1]] + t[2:]
        reward = -1 if bit == 0 else R(1, 2)
        check_residual(difference(future, current, reward - c), c)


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
        y0, y1 = advance(a0, 0.8, 0.4), advance(a1, 0.2, 0.6)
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


def combine_transitions(drop, advance):
    # Prepend the bit which selects the two branches.
    joined = total(drop, advance)
    d = drop[0].shape[2]
    first = np.zeros((2, 2, joined[0].shape[2]))
    first[:, 0, :d] = drop[0][:, 0]
    first[:, 1, d:] = advance[0][:, 0]
    return [np.eye(2).reshape(2, 1, 2), first] + joined[1:]


def compress(t, rank):
    """Tensor train rounding with Bernoulli weights."""
    weights = np.sqrt([1 - 0.275, 0.275])[:, None, None]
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


def propose_potential(n, prob):
    """Relative value iteration with extrapolation and increasing ranks."""
    ones = [np.ones((2, 1, 1))] * (n-1)
    t = [np.zeros((2, 1, 1))] + ones
    reward = np.array([-1., .5]).reshape(2, 1, 1)
    stages = [(16, 356, 0.), (20, 161, .9), (24, 149, 1.),
              (30, 115, 1.35), (36, 98, 1.5), (40, 138, 0.), (68, 126, 0.)]
    for rank, count, factor in stages:
        old = t
        for _ in range(count):
            y = combine_transitions(*drop_advance(t, prob))
            v = np.ones((1, 1))
            for core in y:
                v = v @ core[1]
            t = compress(total(y, [reward - (v.item() + 0.5)] + ones), rank)
        if factor:
            t = compress(total([t[0]*(1 + factor)] + t[1:],
                               [old[0]*(-factor)] + old[1:]), rank)
    return t


if __name__ == "__main__":
    structure()
    cones()
    propagation()
    short_gaps()
    all_long_gaps(*polynomials())
    lower = R(2571, 4000)
    check_lower(lower, 80, R("-0.0006607"))
    print(json.dumps({"interval": [str(lower), str(p)]}))

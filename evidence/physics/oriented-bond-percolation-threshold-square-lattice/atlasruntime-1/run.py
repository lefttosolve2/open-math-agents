"""Upper bound for oriented square-lattice bond percolation.

Adapted from nikcron, PR #260597, at 5c0d806638b7a39bdbf6289d91665bcb9daa4d33.
This version retunes the survival parameters and checks exterior contexts
adaptively with exact integer pairings.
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


p = R(26243, 40000)
q = 1 - p
left = list(map(R, ("0.0929", "5621/50000", "0.15224", "0.17271",
                    "0.18318", "0.19078", "0.22343")))
right = list(map(R, ("0.05586", "9063/100000", "0.13786", "0.1623",
                     "0.17431", "0.1828", "0.2145")))


def ratio(r, i):
    return r[i] if i < 6 else r[6] * (i + 1) / (i + 2)


size = 23
I = np.eye(size, dtype=object)
e = I[0]
d = [1 - q*q] + [1 + R(k, 100000) for k in (1279, 23, -113, 28)] + [R(1)] * (size - 5)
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
    z = R(999999, 1000000)
    y = R(4)
    check(1 / y + a + b*y <= z)
    for i in reversed(range(5)):
        y = 1 / (z - T[i, i] - T[i, i+1]*y)
        check(y > 0)
    check(1 / y >= R(1, 10))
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


def scaled_integer_matrix(matrix):
    denominator = lcm(*(value.denominator if hasattr(value, 'denominator') else 1 for value in matrix.flat))
    values = [int(value * denominator) for value in matrix.flat]
    return np.array(values, dtype=object).reshape(matrix.shape)



def adaptive_short_gaps(depth, budget=150_000):
    """Branch only where a cone test still allows a negative pairing."""
    check(6 + depth < size - 1 and 7 + depth < size - 1)
    integer_left = integer_rows(rays(left, 6 + depth).T).T
    integer_right = integer_rows(rays(right, 7 + depth).T).T
    Bi, Ci, Ei, Ui, Vi = (scaled_integer_matrix(letter) for letter in (B, C, E, U, V))
    for letter in (Bi, Ci, Ei, Ui, Vi):
        for index in range(7, 8 + depth):
            check(not np.any(letter[:index, index+1:]))
    predecessors = (((Bi, 0), (Ei, 1)), ((Ei, 0), (Ci, 1)))
    checked = 0
    maximum_depth = [0, 0]
    for residual in (R1, R2):
        check(not np.any(residual[7:, :]) and not np.any(residual[:, 8:]))
        matrix = scaled_integer_matrix(residual[:7, :8] * w[:7, None])
        frontier = [(matrix, 1, 0, 0)]
        while frontier:
            matrix, previous, left_depth, right_depth = frontier.pop()
            checked += 1
            check(checked <= budget)
            maximum_depth[0] = max(maximum_depth[0], left_depth)
            maximum_depth[1] = max(maximum_depth[1], right_depth)
            height = 7 + left_depth
            width = 8 + right_depth
            check(matrix.shape == (height, width))
            test = (integer_left[:height, :height].T @ matrix
                    @ integer_right[:width, :width])
            if np.all(test >= 0):
                continue
            if left_depth <= right_depth and left_depth < depth:
                frontier.extend((letter[:height, :height+1].T @ matrix, state, left_depth + 1, right_depth)
                                for letter, state in predecessors[previous])
            elif right_depth < depth:
                frontier.extend((matrix @ letter[:width, :width+1], previous, left_depth, right_depth + 1)
                                for letter in (Ui, Vi))
            else:
                raise ArithmeticError(f'Uncertified exterior context at depths {left_depth}, {right_depth}')
    print('Adaptive context pairs checked', checked, 'maximum depths', maximum_depth, flush=True)


if __name__ == "__main__":
    structure()
    cones()
    propagation()
    adaptive_short_gaps(10)
    all_long_gaps(*polynomials())
    print(json.dumps({"interval": ["0", str(p)]}))

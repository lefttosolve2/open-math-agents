"""Directed square bond percolation: stationary column comparison.
Derived from nikcron's extinction code, PR 260597 commit 5c0d806638b7a39bdbf6289d91665bcb9daa4d33
(https://github.com/lefttosolve2/open-math-agents, Apache-2.0).
Includes the projected sweep of PR 260497 by nikcron (Apache-2.0).
Modified for a different boundary kernel, length and rank schedule,
and a signed terminal test. See README for the argument and attribution.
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
# Lower bound. A binary matrix product has one three-index core per
# position. core[b] is the matrix to use if the bit here is b.

def mix(core, prob):
    return core[0] + prob * (core[1] - core[0])


def drop_advance(t, prob):
    # The two expected future potentials, conditional on the leading bit.
    # This same routine works on floats in the search and rationals in the proof.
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
        # At the leaves only the upper side matters.
        if i == n:
            check(rows.shape[1] == 1)
            check(int(rows.max()) < limit)
            return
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
    check(g[0].item() > 0)
    cover_prefixes(z, R(g[0].item(), scale), c)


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


def projected(t,prob,count,rank):
    ones = [np.ones((2, 1, 1))] * (len(t)-1)
    reward = np.array([-1., .5]).reshape(2, 1, 1)
    weights=np.sqrt([1 - .275,.275])[:,None,None]
    for step in range(count):
        y = combine_transitions(*drop_advance(t, prob))
        v = np.ones((1, 1))
        for core in y:
            v = v @ core[1]
        terms=[y,[reward - (v.item() + 0.5)] + ones]
        if step in (0,3,8,16,35,64,110):
            t=compress(total(*terms),rank)
        else:
            t=sweep(terms,t,weights)
    return t

def propose_potential(n, prob):
    """Relative value iteration with extrapolation and increasing ranks."""
    ones = [np.ones((2, 1, 1))] * (n-1)
    t = [np.zeros((2, 1, 1))] + ones
    reward = np.array([-1., .5]).reshape(2, 1, 1)
    stages = [(14,450,0.), (18,200,1.0), (22,175,1.15), (26,149,1.4),
              (30,125,1.55), (37,109,1.75), (44,144,0.)]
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
    return projected(t, prob, 143, 80)


if __name__ == "__main__":
    p = R(6429, 10000)
    check_lower(p, 92, R(-97, 100000))
    print(json.dumps({"interval": [str(p), "1"]}))

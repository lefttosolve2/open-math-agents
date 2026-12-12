"""Variational upper bound on the end of the dimer phase in the spin-half
Shastry-Sutherland model. See README.md for proofs and sources.

The use of DMRG on tiled strips follows rmmajor (PR 228826). The staggered
three-site supports follow minimumnz (PR 229151). This implementation
evaluates the full finite rotation by exact local traces after an SU(2)
twirl, using certified two-point functions of a real tensor train.
"""

import os

for key in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[key] = "1"
import json, sys, time, math, itertools
from functools import lru_cache
from fractions import Fraction as F
import numpy as np

start = time.monotonic()


def info(*msg):
    print(round(time.monotonic() - start, 2), *msg, file=sys.stderr, flush=True)


def check(ok, desc):
    if not ok:
        raise ArithmeticError(desc)


# Sites in a tile are 0 <= x < L, 1 <= y <= H. Only absolute parities
# determine bonds. The diagonal of each marked square is enumerated once.
L, H = 60, 6
RANKS = (64, 128, 208)
SEED = 1


def diag(s):
    x, y = s
    return (x + 1 - 2 * (y % 2), y + 1 - 2 * (x % 2))


def bonds():
    for x, y in itertools.product(range(L), range(1, H + 1)):
        s = (x, y)
        yield s, (x + 1, y), 1
        yield s, (x, y + 1), 1
        if x % 2 == 0:
            yield s, diag(s), 0


def tile(s):
    return s[0] // L, (s[1] - 1) // H


def index(s):
    return (s[0] % L) * H + (s[1] - 1) % H


# Search only. All tensors may be treated as arbitrary input to the checks.
def guide(s, t, b):
    # Rounded local search weights estimated from the finite-angle energy.
    # Only the state proposal uses them. Physical bond strengths stay 1, g.
    if gate(s) and set(gate(s)[:2]) == {s, t}:
        return 0.756
    a = sum(bool(gate(p)) for p in (s, t))
    if not b:
        return 1.0 - 0.005 * a
    if s[1] == t[1] and s[1] % H in (0, 1):
        return 0.676
    return 0.688 - 0.005 * a


def proposal_mpo():
    n = L * H
    edges = {}
    for s, t, b in bonds():
        if tile(s) == tile(t):
            edges[tuple(sorted((index(s), index(t))))] = guide(s, t, b)
    I = np.eye(2, dtype=np.float32)
    Z = np.diag([1.0, -1.0])
    R = np.array([[0.0, 1.0], [0.0, 0.0]])
    start, end = -1, -2

    def live(i):
        return (
            [start]
            + [
                (p, d)
                for p in sorted({u for u, v in edges if u < i <= v})
                for d in range(3)
            ]
            + [end]
        )

    mats = []
    for i in range(n):
        l, r = live(i), live(i + 1)
        B = np.zeros((len(l), 2, len(r), 2), dtype=np.float32)
        for j, a in enumerate(l):
            if a in r:
                B[j, :, r.index(a), :] = I
            if a == start:
                for h, p in enumerate((Z, R, R.T)):
                    if (i, h) in r:
                        B[j, :, r.index((i, h)), :] = p
            elif a != end:
                p, h = a
                if (p, i) in edges:
                    B[j, :, r.index(end), :] = edges[p, i] * (Z, 2 * R.T, 2 * R)[h]
        if i == 0:
            B = B[:1]
        if i == n - 1:
            B = B[:, :, -1:]
        mats.append(B)
    return mats


def through(E, A, W):
    l, _, r = A.shape
    # Contract ket, the local physical operator, and bra in succession.
    u = (E @ A.reshape(l, 2 * r)).reshape(-1, l, 2, r).transpose(0, 2, 1, 3)
    v = W.reshape(W.shape[0] * 2, -1).T @ u.reshape(-1, l * r)
    return A.reshape(2 * l, r).T @ v.reshape(-1, 2, l, r).transpose(0, 2, 1, 3).reshape(
        -1, 2 * l, r
    )


def backwards(E, A, W):
    return through(E, A.transpose(2, 1, 0), W.transpose(2, 1, 0, 3))


def local_krylov(x, left, W, V, right):
    l, _, _, r = x.shape
    Wm = W.reshape(2 * W.shape[0], -1).T
    Vm = V.reshape(2 * V.shape[0], -1).T
    R = right.transpose(0, 2, 1).reshape(-1, r)

    def action(t):
        a = (left @ t.reshape(l, 4 * r)).reshape(-1, l, 2, 2 * r).transpose(0, 2, 1, 3)
        b = (
            (Wm @ a.reshape(-1, l * 2 * r))
            .reshape(-1, 2, l, 2, r)
            .transpose(0, 3, 2, 1, 4)
        )
        c = (
            (Vm @ b.reshape(-1, l * 2 * r))
            .reshape(-1, 2, l, 2, r)
            .transpose(2, 3, 1, 0, 4)
        )
        return (c.reshape(4 * l, -1) @ R).reshape(-1)

    q = x.ravel() / np.linalg.norm(x)
    vec = []
    tri = np.zeros((3, 3))
    for j in range(3):
        vec.append(q)
        z = action(q)
        tri[j, j] = q @ z
        if j == 2:
            break
        z -= q * np.float32(tri[j, j])
        if j:
            z -= vec[-2] * np.float32(tri[j, j - 1])
        for w in vec:
            z -= w * (w @ z)
        t = np.linalg.norm(z)
        if t < 1.0e-8:
            break
        tri[j + 1, j] = tri[j, j + 1] = t
        q = z / t
    e, U = np.linalg.eigh(tri[: len(vec), : len(vec)])
    return e[0], sum(w * np.float32(a) for w, a in zip(vec, U[:, 0])).reshape(
        2 * l, 2 * r
    )


def search():
    rng = np.random.default_rng(SEED)
    W = proposal_mpo()
    n = len(W)
    d = [min(1 << min(i, n - i), RANKS[0]) for i in range(n + 1)]
    A = [rng.standard_normal((l, 2, r)).astype(np.float32) for l, r in zip(d, d[1:])]
    for j in range(n - 1, 0, -1):
        q, r = np.linalg.qr(A[j].reshape(d[j], -1).T)
        A[j] = q.T.reshape(-1, 2, d[j + 1])
        A[j - 1] = A[j - 1] @ r.T
        A[j - 1] /= np.linalg.norm(A[j - 1])
    env = [None] * (n + 1)
    env[0] = env[n] = np.ones((1, 1, 1), np.float32)
    # Boundary checkpoints partition each sweep into short windows.
    S = 16
    r = env[n]
    for i in range(n - 1, 0, -1):
        r = backwards(r, A[i], W[i])
        if (i - 1) % S == 0:
            env[i] = r
    del r
    for rank in RANKS:
        for step in (1, -1):
            for j in range(n - 1) if step == 1 else reversed(range(n - 1)):
                if step == 1 and j % S == 0:
                    end = min(j + S, n - 1)
                    for k in range(end, j + 1, -1):
                        env[k] = backwards(env[k + 1], A[k], W[k])
                if step == -1 and (j == n - 2 or j % S == S - 1):
                    for k in range(j // S * S, j):
                        env[k + 1] = through(env[k], A[k], W[k])
                x = (
                    A[j].reshape(-1, A[j].shape[-1])
                    @ A[j + 1].reshape(A[j + 1].shape[0], -1)
                ).reshape(A[j].shape[0], 2, 2, -1)
                e, y = local_krylov(x, env[j], W[j], W[j + 1], env[j + 2])
                u, s, v = np.linalg.svd(y, full_matrices=False)
                m = min(len(s), rank)
                u, v, s = u[:, :m], v[:m], s[:m]
                s = s / np.linalg.norm(s)
                if step == 1:
                    v = s[:, None] * v
                else:
                    u = u * s
                A[j], A[j + 1] = u.reshape(-1, 2, m), v.reshape(m, 2, -1)
                if step == 1:
                    env[j + 1] = through(env[j], A[j], W[j])
                    if j % S:
                        env[j] = None
                else:
                    env[j + 1] = backwards(env[j + 2], A[j + 1], W[j + 1])
                    if (j + 1) % S and j + 2 < n:
                        env[j + 2] = None
        info("search", rank, "trial estimate", e / (4 * n))
    del env
    A = [a.astype(np.float64) for a in A]
    for j in range(n - 1):
        q, r = np.linalg.qr(A[j].reshape(-1, A[j].shape[-1]))
        A[j] = q.reshape(A[j].shape[0], 2, -1)
        A[j + 1] = (r @ A[j + 1].reshape(r.shape[-1], -1)).reshape(q.shape[-1], 2, -1)
    A[-1] /= np.linalg.norm(A[-1])
    return A


@lru_cache(None)
def gate(s):
    x, y = s
    for level in (y // H, y // H + 1):
        h = level * H
        t = (
            ((x, h + 1), (x, h + 2), (x, h))
            if x % 2 == 0
            else ((x, h), (x, h - 1), (x, h + 1))
        )
        if s in t:
            return t
    if y % H in (3, 4):
        for level in (x // L, x // L + 1):
            a = level * L
            t = (
                ((a, y), (a + 1, y), (a - 1, y))
                if y % 2 == 0
                else ((a - 1, y), (a - 2, y), (a, y))
            )
            if s in t:
                return t
    return ()


def support(s, t):
    triples = list(dict.fromkeys(gate(a) for a in (s, t) if gate(a)))
    sites = [a for tri in triples for a in tri] + [a for a in (s, t) if not gate(a)]
    check(len(sites) == len(set(sites)) <= 6, "disjoint triples")
    labels = list(dict.fromkeys(tile(a) for a in sites))
    partition = tuple(labels.index(tile(a)) for a in sites)
    sizes = sorted(partition.count(a) for a in set(partition))
    check(max(sizes) <= 3 or sizes == [1, 1, 4], ("support", sizes, sites))
    return sites, (len(triples), sites.index(s), sites.index(t), partition)


@lru_cache(None)
def perm(n, i, j):
    q = np.arange(1 << n)
    b = ((q >> i) ^ (q >> j)) & 1
    return np.eye(1 << n, dtype=np.int64)[q ^ (b << i) ^ (b << j)]


@lru_cache(None)
def dot4(n, i, j):
    return 2 * perm(n, i, j) - np.eye(1 << n, dtype=np.int64)


def corner_projection(part, terms):
    # If one tile supplies four spins, trace out the two independent
    # singletons and test membership in span{I,Q_ij} over integers.
    if max(part.count(a) for a in part) <= 3:
        return
    keep = [i for i, r in enumerate(part) if part.count(r) == 4]
    drop = [i for i in range(6) if i not in keep]

    def lift(m, sites):
        return sum(((m >> a) & 1) << u for a, u in enumerate(sites))

    ix = [
        np.array([lift(m, keep) + lift(d, drop) for m in range(16)]) for d in range(4)
    ]
    Qs = [dot4(4, i, j) for i, j in itertools.combinations(range(4), 2)]
    for v in terms:
        B = sum(v[np.ix_(a, a)] for a in ix)
        proj = 3 * np.trace(B) * np.eye(16, dtype=np.int64)
        for Q in Qs:
            proj += int((Q * B).sum()) * Q
        check(np.array_equal(proj, 48 * B), "corner projection")


@lru_cache(None)
def polynomial(g, i, j, part):
    # Numerator of V^T (4 S_i.S_j) V for products of Cayley rotations.
    n = len(part)
    I = np.eye(1 << n, dtype=np.int64)
    U = [I]
    for a in range(0, 3 * g, 3):
        P = perm(n, a, a + 2) @ perm(n, a, a + 1)
        D = P - P.T
        check(np.array_equal(D @ D @ D, -3 * D), "generator")
        W = [I, 2 * D, 3 * I + 2 * (D @ D)]
        check(
            all(
                np.array_equal(
                    sum(W[h].T @ W[k - h] for h in range(3) if 0 <= k - h < 3), v * I
                )
                for k, v in enumerate((1, 0, 6, 0, 9))
            ),
            "unitarity polynomial",
        )
        U = [
            sum(X @ W[k - h] for h, X in enumerate(U) if 0 <= k - h < 3)
            for k in range(len(U) + 2)
        ]
    Q = dot4(n, i, j)
    terms = [
        sum(X.T @ Q @ U[k - h] for h, X in enumerate(U) if 0 <= k - h < len(U))
        for k in range(4 * g + 1)
    ]
    corner_projection(part, terms)
    groups = [
        [None]
        + list(itertools.combinations([u for u, r in enumerate(part) if r == b], 2))
        for b in range(max(part) + 1)
    ]
    out = []
    for choice in itertools.product(*groups):
        pairs = tuple(ab for ab in choice if ab is not None)
        M = I
        for a, b in pairs:
            M = M @ dot4(n, a, b)
        coef = tuple(int((M * X).sum()) for X in terms)
        if any(coef):
            out.append((pairs, coef))
    return out


def instructions():
    edges = []
    need = set()
    for s, t, kind in bonds():
        sites, key = support(s, t)
        for pairs, coef in polynomial(*key):
            ij = tuple(
                tuple(sorted((index(sites[i]), index(sites[j])))) for i, j in pairs
            )
            need.update(ij)
            edges.append((kind, key[0], len(sites), ij, coef))
    return edges, need


def integrate(edges, expect, radius):
    # expect contains the finite tile's spin correlations in units of 4/3.
    totals = [[[F() for k in range(4 * g + 1)] for g in range(3)] for kind in range(2)]
    for kind, g, n, ij, coef in edges:
        lo = hi = F(1, 4 << n)
        for edge in ij:
            u = expect[edge]
            candidates = [a * b for a in (lo, hi) for b in (u - radius, u + radius)]
            lo, hi = min(candidates), max(candidates)
        for k, v in enumerate(coef):
            totals[kind][g][k] += v * (lo if v < 0 else hi)
    return totals


def energy(coefs, t):
    return [
        sum(
            sum(b * t**j for j, b in enumerate(poly)) / (1 + 3 * t * t) ** (2 * g)
            for g, poly in enumerate(family)
        )
        / (L * H)
        for family in coefs
    ]


def verify_lattice():
    check(L % 2 == 0 and L >= 6 and H == 6, "tile periods")

    def adjacent(s):
        x, y = s
        return ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))

    for s in itertools.product(range(L), range(1, H + 1)):
        d = diag(s)
        check(
            diag(d) == s and abs(d[0] - s[0]) == abs(d[1] - s[1]) == 1, "perfect dimers"
        )
        check(len(set(adjacent(s)) & set(adjacent(d))) == 2, "apices")
        for u in adjacent(s):
            check((d in adjacent(u)) != (diag(u) in adjacent(s)), "triangle ownership")
        group = gate(s)
        if group:
            check(
                len(set(group)) == 3 and all(gate(u) == group for u in group),
                "layer consistency",
            )
        for a, b in ((L, 0), (0, H)):
            translated = tuple((x + a, y + b) for x, y in group)
            check(gate((s[0] + a, s[1] + b)) == translated, "gate periods")
    check(sum(1 for _ in bonds()) == 5 * L * H // 2, "bond count")
    # Four times the sum of all three pair Hamiltonians plus 3 I is
    # positive: its square is six times itself on the three-spin space.
    Q = sum(dot4(3, i, j) for i, j in itertools.combinations(range(3), 2)) + 3 * np.eye(
        8, dtype=np.int64
    )
    check(np.array_equal(Q, Q.T) and np.array_equal(Q @ Q, 6 * Q), "triangle PSD")


# The four real signed permutation matrices for I, Z, X and iY.
def mul(a, b):
    return np.einsum("ij,jk->ik", a, b, optimize=False)


def transfer(a, b, E):
    return mul(mul(a.T, E), b)


def validate(A):
    check(len(A) == L * H <= 384 and A[0].shape[0] == A[-1].shape[-1] == 1, "length")
    d = 1
    defect = 0.0
    for a in A:
        check(a.dtype == np.float64 and np.isfinite(a).all(), "real finite tensors")
        check(a.shape[:2] == (d, 2) and 1 <= a.shape[2] <= 224, "bond dimension")
        check(float(np.max(np.abs(a))) <= 2, "entry range")
        d = a.shape[2]
        m = a.reshape(-1, d)
        defect = max(defect, float(np.max(np.abs(mul(m.T, m) - np.eye(d)))))
    check(defect <= 2.0**-43, "canonical defect")
    info("Gram max attained", defect)


def insert(A, q, E):
    a, b = A[:, 0, :], A[:, 1, :]
    if q == 0:
        return transfer(a, a, E) + transfer(b, b, E)
    if q == 1:
        return transfer(a, a, E) - transfer(b, b, E)
    if q == 2:
        return transfer(a, b, E) + transfer(b, a, E)
    return transfer(a, b, E) - transfer(b, a, E)


def pairs_of(A, need):
    validate(A)
    n = len(A)
    rights = [None] * (n + 1)
    rights[-1] = np.ones((1, 1))
    for k in range(n - 1, -1, -1):
        rights[k] = insert(A[k].transpose(2, 1, 0), 0, rights[k + 1])
    info(
        "norm check",
        rights[0][0, 0],
        "pairs",
        len(need),
        "span",
        max(j - i for i, j in need),
    )
    result = {}
    for i in sorted({i for i, j in need}):
        ends = {j for a, j in need if a == i}
        for j in ends:
            result[i, j] = F()
        for q in (1, 2, 3):
            X = insert(A[i], q, np.eye(A[i].shape[0]))
            for j in range(i + 1, max(ends) + 1):
                if j in ends:
                    val = float(
                        np.einsum(
                            "ij,ij->", insert(A[j], q, X), rights[j + 1], optimize=False
                        )
                    )
                    check(
                        math.isfinite(val) and abs(val) <= 1.001, "Pauli expectations"
                    )
                    result[i, j] += F(val) * (1 if q != 3 else -1) / 3
                if j != max(ends):
                    X = insert(A[j], 0, X)
    return result


def main():
    check(
        np.finfo(np.float64).nmant == 52 and np.finfo(np.float64).maxexp == 1024,
        "binary64 required",
    )
    verify_lattice()
    edges, needed = instructions()
    check(
        len(needed) == 1109 and max(j - i for i, j in needed) == 12,
        "correlation inventory",
    )
    info("local patterns", polynomial.cache_info().currsize, "pair count", len(needed))
    # Floating warnings in the heuristic are reported. The certificate
    # starts over from the stored tensors with separate arithmetic.
    import warnings

    with warnings.catch_warnings(record=True) as emitted:
        warnings.simplefilter("once", RuntimeWarning)
        A = search()
    for item in emitted:
        info("proposal warning", str(item.message))
    with np.errstate(over="raise", invalid="raise", divide="raise", under="ignore"):
        cor = pairs_of(A, needed)
    # Each ball contains the exact normalized expectation of 4 h_ij / 3.
    coefs = integrate(edges, cor, F(1, 10**6))
    t, g = F(4, 125), F(343, 500)
    hd, hs = energy(coefs, t)
    e = hd + g * hs

    # Decimal diagnostics rounded up, with no floats used for the decision.
    def ceiling(x):
        return -((-x.numerator * 10**12) // x.denominator)

    info(
        "upper bounds in units of 1e-12",
        "dimer",
        ceiling(hd),
        "square",
        ceiling(hs),
        "energy per site",
        ceiling(e),
    )
    check(e < -F(3, 8), "the rotated state must strictly beat the exact dimer energy")
    print(json.dumps({"interval": ["1/2", str(g)]}))


if __name__ == "__main__":
    main()

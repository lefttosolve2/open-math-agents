"""Certified enclosure of g_d for the spin-1/2 Shastry-Sutherland model (https://lefttosolve.com/physics/p/shastry-sutherland-dimer-phase-boundary)."""
import json
import os
import resource
import sys
import time
from fractions import Fraction

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')

import numpy as np  # noqa: E402  (after the thread settings, which BLAS reads at load time)

G_UP = Fraction(6921, 10000)
BLOCK = (48, 6)
OFFSET = (0, 1)
CHI_SCHEDULE = (64, 128, 200)
LANCZOS_STEPS = 3
DMRG_DTYPE = np.float32
SEED = 1
U = 2.0 ** -53
SAFE = 1.0 + 1e-9
UNDERFLOW_SLACK = 2.0 ** -1000
T0 = time.time()


def log(*a):
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f'[{time.time() - T0:7.1f}s {rss / (1 << 20 if sys.platform == "darwin" else 1 << 10):6.0f} MB]', *a, file=sys.stderr, flush=True)


def require(ok, what):
    """Fail closed whatever the interpreter flags (python -O strips assert statements)."""
    if not ok:
        raise SystemExit(f'check failed: {what}')


def partner(s):
    i, j = s
    if i % 2 == 0 and j % 2 == 0:
        return (i + 1, j + 1)
    if i % 2 == 1 and j % 2 == 1:
        return (i - 1, j - 1)
    if i % 2 == 0:
        return (i - 1, j + 1)
    return (i + 1, j - 1)


def neighbours(s):
    i, j = s
    return [(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)]


def check_geometry():
    """Dimers are diagonals covering each site once, (2,0) and (0,2) are symmetries, each square bond is in one triangle, each dimer has two apices."""
    window = [(i, j) for i in range(-8, 9) for j in range(-8, 9)]
    for s in window:
        p = partner(s)
        require(partner(p) == s and abs(p[0] - s[0]) == 1 and abs(p[1] - s[1]) == 1, 'dimer partners')
        for t in ((2, 0), (0, 2)):
            require(partner((s[0] + t[0], s[1] + t[1])) == (p[0] + t[0], p[1] + t[1]), 'translation by 2Z^2')
        for u in neighbours(s):
            require((partner(u) in neighbours(s)) != (partner(s) in neighbours(u)), 'one triangle per square bond')
        if all(abs(c) <= 6 for c in s + p):
            require(len([a for a in window if s in neighbours(a) and p in neighbours(a)]) == 2, 'two triangles per dimer')


def rational_psd(M):
    """Exact positive semidefiniteness of a small symmetric rational matrix by symmetric elimination."""
    M = [row[:] for row in M]
    n = len(M)
    for k in range(n):
        if M[k][k] < 0:
            return False
        if M[k][k] == 0:
            if any(M[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            for j in range(k, n):
                M[i][j] -= f * M[k][j]
    return True


def exact_ss(n, i, j):
    """S_i.S_j on n spins as an exact rational matrix."""
    dim = 2 ** n
    M = [[Fraction(0)] * dim for _ in range(dim)]
    for b in range(dim):
        bi, bj = (b >> i) & 1, (b >> j) & 1
        M[b][b] += Fraction(1, 4) if bi == bj else Fraction(-1, 4)
        if bi != bj:
            M[b ^ (1 << i) ^ (1 << j)][b] += Fraction(1, 2)
    return M


def lower_end():
    """Shastry-Sutherland triangles: S_b1.S_b2/2 + g S_a.(S_b1+S_b2) + 3/8 >= 0 at g = 1/2, spins (a, b1, b2) = (0, 1, 2)."""
    g = Fraction(1, 2)
    base, left, right = exact_ss(3, 1, 2), exact_ss(3, 0, 1), exact_ss(3, 0, 2)
    h = [[base[r][c] / 2 + g * (left[r][c] + right[r][c]) + (Fraction(3, 8) if r == c else 0) for c in range(8)] for r in range(8)]
    require(rational_psd(h), 'triangle term PSD at g = 1/2')
    return g


def block_bonds(lx, ly, x0, y0, gnum, gden):
    """Sites of the open lx x ly block in MPS order and integer couplings gden*J_ij (dimer J = 1, square J = g)."""
    sites = sorted(((x0 + a, y0 + b) for a in range(lx) for b in range(ly)), key=lambda s: (s[0], s[1]))
    idx = {s: k for k, s in enumerate(sites)}
    c = {}
    for s in sites:
        p = partner(s)
        if p in idx and idx[s] < idx[p]:
            c[(idx[s], idx[p])] = c.get((idx[s], idx[p]), 0) + gden
        for u in neighbours(s):
            if u in idx and idx[s] < idx[u]:
                c[(idx[s], idx[u])] = c.get((idx[s], idx[u]), 0) + gnum
    return sites, c


def build_mpo(n, coup):
    """MPO of sum c_ij (sz_i sz_j + 2 sp_i sm_j + 2 sm_i sp_j), sz = diag(1,-1), as tensors (left, right, out, in)."""
    sz = np.array([[1.0, 0.0], [0.0, -1.0]])
    sp = np.array([[0.0, 1.0], [0.0, 0.0]])
    sm = sp.T.copy()
    idm = np.eye(2)
    chans = [['start'] + [(i, a) for i in sorted({i for (i, j) in coup if i < k <= j}) for a in 'z+-'] + ['end'] for k in range(n + 1)]
    W = []
    for k in range(n):
        li = {c: x for x, c in enumerate(chans[k])}
        ri = {c: x for x, c in enumerate(chans[k + 1])}
        T = np.zeros((len(li), len(ri), 2, 2))
        T[li['start'], ri['start']] = idm
        T[li['end'], ri['end']] = idm
        if any(i == k for (i, j) in coup):
            T[li['start'], ri[(k, 'z')]] = sz
            T[li['start'], ri[(k, '+')]] = sp
            T[li['start'], ri[(k, '-')]] = sm
        for ch in chans[k][1:-1]:
            i, a = ch
            if ch in ri:
                T[li[ch], ri[ch]] = idm
            cij = coup.get((i, k))
            if cij is not None:
                T[li[ch], ri['end']] = {'z': cij * sz, '+': 2 * cij * sm, '-': 2 * cij * sp}[a]
        W.append(T)
    W[0] = W[0][:1]
    W[-1] = W[-1][:, -1:]
    return W


def check_mpo(lx, ly):
    """The MPO builder reproduces the operator exactly on a small block (integer dense comparison)."""
    sites, coup = block_bonds(lx, ly, OFFSET[0], OFFSET[1], 3, 4)
    n = len(sites)
    W = build_mpo(n, coup)
    cur = W[0][0]
    for k in range(1, n):
        cur = np.einsum('aij,abkl->bikjl', cur, W[k]).reshape(W[k].shape[1], 2 ** (k + 1), 2 ** (k + 1))
    sz = np.array([[1, 0], [0, -1]])
    sp = np.array([[0, 1], [0, 0]])
    sm = sp.T

    def op(o, k):
        m = np.eye(1, dtype=np.int64)
        for s in range(n):
            m = np.kron(m, o if s == k else np.eye(2, dtype=np.int64))
        return m
    direct = sum(c * (op(sz, i) @ op(sz, j) + 2 * op(sp, i) @ op(sm, j) + 2 * op(sm, i) @ op(sp, j)) for (i, j), c in coup.items())
    require(np.array_equal(cur[0], direct), 'MPO equals the dense Hamiltonian')


def left_env(E, A, W):
    T = np.tensordot(E, A, axes=(2, 0))
    T = np.tensordot(T, W, axes=([1, 2], [0, 3]))
    return np.tensordot(A, T, axes=([0, 1], [0, 3])).transpose(0, 2, 1)


def right_env(R, B, W):
    T = np.tensordot(B, R, axes=(2, 2))
    T = np.tensordot(T, W, axes=([1, 3], [3, 1]))
    return np.tensordot(B, T, axes=([1, 2], [3, 1])).transpose(0, 2, 1)


def lanczos_lowest(matvec, x0, iters):
    V = [x0 / np.linalg.norm(x0)]
    alphas, betas = [], []
    w = matvec(V[0])
    for j in range(iters):
        a = float(V[j] @ w)
        alphas.append(a)
        w = w - a * V[j] - (betas[-1] * V[j - 1] if j > 0 else 0)
        for v in V:
            w -= (v @ w) * v
        b = float(np.linalg.norm(w))
        if b < 1e-12 or j == iters - 1:
            break
        betas.append(b)
        V.append(w / b)
        w = matvec(V[-1])
    m = len(alphas)
    T = np.diag(alphas) + np.diag(betas[:m - 1], 1) + np.diag(betas[:m - 1], -1)
    e, u = np.linalg.eigh(T)
    x = sum(c * v for c, v in zip(u[:, 0], V[:m]))
    return e[0], x / np.linalg.norm(x)


def two_site_matvec(L, W1, W2, R, shape):
    def mv(v):
        t = np.tensordot(L, v.reshape(shape), axes=(2, 0))
        t = np.tensordot(t, W1, axes=([1, 2], [0, 3]))
        t = np.tensordot(t, W2, axes=([3, 1], [0, 3]))
        return np.tensordot(t, R, axes=([1, 3], [2, 1])).reshape(-1)
    return mv


def dmrg(W, chis):
    """Heuristic two-site DMRG: only the state it returns matters, and that state is evaluated rigorously afterwards."""
    n = len(W)
    W = [w.astype(DMRG_DTYPE) for w in W]
    rng = np.random.default_rng(SEED)
    dims = [1] + [min(2 ** min(k, n - k), chis[0]) for k in range(1, n)] + [1]
    A = [rng.standard_normal((dims[k], 2, dims[k + 1])).astype(DMRG_DTYPE) for k in range(n)]
    for k in range(n - 1, 0, -1):
        q, r = np.linalg.qr(A[k].reshape(A[k].shape[0], -1).T)
        A[k] = q.T.reshape(-1, 2, A[k].shape[2])
        A[k - 1] = np.tensordot(A[k - 1], r.T, axes=(2, 0))
        A[k - 1] /= np.linalg.norm(A[k - 1])
    Ls = [np.ones((1, 1, 1), DMRG_DTYPE)] + [None] * n
    Rs = [None] * n + [np.ones((1, 1, 1), DMRG_DTYPE)]
    for k in range(n - 1, 0, -1):
        Rs[k] = right_env(Rs[k + 1], A[k], W[k])
    for sweep, chi in enumerate(chis):
        for forward in (True, False):
            for k in (range(n - 1) if forward else range(n - 2, -1, -1)):
                theta = np.tensordot(A[k], A[k + 1], axes=(2, 0))
                shape = theta.shape
                e, x = lanczos_lowest(two_site_matvec(Ls[k], W[k], W[k + 1], Rs[k + 2], shape), theta.reshape(-1), LANCZOS_STEPS)
                u, s, vt = np.linalg.svd(x.astype(DMRG_DTYPE).reshape(shape[0] * 2, -1), full_matrices=False)
                m = min(chi, int((s > 1e-14).sum()))
                if forward:
                    A[k] = u[:, :m].reshape(shape[0], 2, m)
                    A[k + 1] = (s[:m, None] * vt[:m]).reshape(m, 2, shape[3])
                    A[k + 1] /= np.linalg.norm(A[k + 1])
                    Ls[k + 1] = left_env(Ls[k], A[k], W[k])
                    Rs[k + 1] = None
                else:
                    A[k + 1] = vt[:m].reshape(m, 2, shape[3])
                    A[k] = (u[:, :m] * s[:m]).reshape(shape[0], 2, m)
                    A[k] /= np.linalg.norm(A[k])
                    Rs[k + 1] = right_env(Rs[k + 2], A[k + 1], W[k + 1])
                    Ls[k + 1] = None
        log(f'sweep {sweep}: chi {chi}, Lanczos value {e:.6f} (units of 4*gden*H)')
    del Ls, Rs
    A = [a.astype(np.float64) for a in A]
    for k in range(n - 1):
        q, r = np.linalg.qr(A[k].reshape(-1, A[k].shape[2]))
        A[k] = q.reshape(A[k].shape[0], 2, -1)
        A[k + 1] = np.tensordot(r, A[k + 1], axes=(1, 0))
    A[-1] /= np.linalg.norm(A[-1])
    return A


def gamma(k):
    return k * U / (1 - k * U)


def isometry_norm_sq(Ak):
    """Upper bound on ||M||_2^2 for M = A as a (2 chil) x chir matrix: row-sum norm of M^T M plus its rounding bound."""
    M = Ak.transpose(1, 0, 2).reshape(-1, Ak.shape[2])
    err = gamma(M.shape[0] + 1) * (np.abs(M).T @ np.abs(M)) * SAFE
    return float((np.abs(M.T @ M) + err).sum(axis=1).max()) * SAFE


def spectral_norms(Wk):
    """Upper bounds on the spectral norm of every 2x2 block Wk[w, w'] (closed form, inflated for rounding)."""
    a, b, c, d = Wk[..., 0, 0], Wk[..., 0, 1], Wk[..., 1, 0], Wk[..., 1, 1]
    fro2 = a * a + b * b + c * c + d * d
    det = a * d - b * c
    disc = np.sqrt(np.maximum(fro2 * fro2 - 4 * det * det, 0.0))
    return np.sqrt((fro2 + disc) / 2) * SAFE + 1e-300


def certified_value(A, W):
    """Float value of <A|W|A> with a rigorous bound on its distance to the exact value (normwise error propagation)."""
    E = np.ones((1, 1, 1))
    err = np.zeros(1)
    for Ak, Wk in zip(A, W):
        K = 3 * Ak.shape[0] + 2 * Wk.shape[0] + 3
        local = left_env(np.abs(E), np.abs(Ak), np.abs(Wk)) * (gamma(K) * SAFE) + K * UNDERFLOW_SLACK
        delta = np.sqrt((local ** 2).sum(axis=(0, 2))) * SAFE
        err = isometry_norm_sq(Ak) * (spectral_norms(Wk).T @ err) * SAFE + delta
        E = left_env(E, Ak, Wk)
    require(np.isfinite(E).all() and np.isfinite(err).all(), 'finite environments')
    return Fraction(float(E.reshape(-1)[0])), Fraction(float(err[0]) * SAFE)


def upper_end():
    """A product of twirled block states has energy per site <H_block>/(N <psi|psi>); certify it is below -3/8 at g = G_UP."""
    gnum, gden = G_UP.numerator, G_UP.denominator
    lx, ly = BLOCK
    require(lx % 2 == 0 and ly % 2 == 0, 'even block sides')
    sites, coup = block_bonds(lx, ly, OFFSET[0], OFFSET[1], gnum, gden)
    n = len(sites)
    W = build_mpo(n, coup)
    log(f'block {lx}x{ly}: {n} sites, {len(coup)} bonds, g = {G_UP}, largest MPO bond {max(w.shape[1] for w in W)}')
    A = dmrg(W, CHI_SCHEDULE)
    require(all(np.isfinite(Ak).all() for Ak in A), 'finite MPS')
    vh, eh = certified_value(A, W)
    vn, en = certified_value(A, [np.eye(2).reshape(1, 1, 2, 2)] * n)
    num_hi = vh + eh
    require(num_hi < 0 and vn - en > 0, 'signs of the enclosures')
    per_site = num_hi / (vn + en) / (4 * gden) / n
    log(f'energy per site <= {float(per_site):.10f} (dimer state: -0.375); rounding bounds {float(eh):.2e}, {float(en):.2e}')
    require(per_site < Fraction(-3, 8), 'energy per site below -3/8')
    return G_UP


check_geometry()
check_mpo(4, 2)
check_mpo(2, 4)
lo = lower_end()
hi = upper_end()
log(f'certified: {lo} <= g_d < {hi}')
print(json.dumps({"interval": [str(lo), str(hi)]}))

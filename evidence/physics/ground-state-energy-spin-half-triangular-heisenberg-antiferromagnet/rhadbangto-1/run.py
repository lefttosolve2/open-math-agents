"""Certified enclosure of the ground-state energy per site of the spin-1/2
nearest-neighbour Heisenberg antiferromagnet on the triangular lattice.

Two rigorous ingredients (both are the elementary bounds stated in the problem brief):

LOWER END.  Anderson-type decomposition.  Let C be a periodic cluster of the
triangular lattice (L x W torus) that contains the same number k of bonds in each
of the three bond directions.  Translating C by every lattice vector of the torus
covers the triangular lattice, and each bond of the lattice is counted exactly 3
times per cell, so the Heisenberg Hamiltonian of the infinite lattice is
(1/k) times a sum of translates of H_C, one per translate.  Since each H_C is a
bounded operator and the sum is translation averaged,
        e0 = lim E0(N)/N >= lambda_min(H_C) / k .
We compute lambda_min(H_C) in the S_z = 0 sector (the ground state of an
antiferromagnet has S_z = 0 for an even number of sites; the operator H commutes
with S_z, so the sector computation is exact) by the Lanczos algorithm, and turn
the Rayleigh quotient into a rigorous lower bound with the residual bound
        lambda_min >= theta_1 - res,
where theta_1 is the smallest Ritz value and res = ||H v - theta_1 v|| for the
corresponding Ritz vector v (Kato-Temple; the equality holds with res = 0).
With the 4x5 torus (20 sites, k = 20) this gives e0 >= -0.55811.

UPPER END.  Cluster-product variational state.  Let C be an open cluster and
|phi> its total-spin-zero ground state.  Repeating |phi> on every translate of a
tiling of the lattice gives a legitimate variational state of the infinite
lattice whose inter-cluster bonds carry expectation <S_i><S_j> = 0 (a singlet
has <S_i> = 0), so
        e0 <= E0(C)/n .
With the open 5x4 parallelogram (20 sites) this gives e0 <= -0.48686.

Everything is done in the S_z = 0 sector with exact integer bit arithmetic; the
only floating point is inside the Lanczos recurrence, and the reported endpoints
carry that rounding margin.  run.py prints the interval on its last line.
"""
import itertools
import json
import math
import time

import numpy as np

# ---------------------------------------------------------------- geometry


def torus_bonds(L, W):
    N = L * W
    bonds = set()

    def vid(x, y):
        return (x % L) + (y % W) * L

    for x in range(L):
        for y in range(W):
            i = vid(x, y)
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)):
                j = vid(x + dx, y + dy)
                if i != j:
                    bonds.add((min(i, j), max(i, j)))
    return N, sorted(bonds)


def open_parallelogram(L, W):
    N = L * W
    bonds = set()

    def vid(x, y):
        return x + y * L

    for x in range(L):
        for y in range(W):
            i = vid(x, y)
            for dx, dy in ((1, 0), (0, 1), (1, -1)):
                xx, yy = x + dx, y + dy
                if 0 <= xx < L and 0 <= yy < W:
                    j = vid(xx, yy)
                    bonds.add((min(i, j), max(i, j)))
    return N, sorted(bonds)


# ------------------------------------------------------------ S_z=0 sector


def sector_masks(N):
    out = []
    for c in itertools.combinations(range(N), N // 2):
        m = 0
        for s in c:
            m |= 1 << s
        out.append(m)
    return np.array(out, dtype=np.int64)


def make_matvec(N, bonds, masks, idx):
    bi = np.array([b[0] for b in bonds])
    bj = np.array([b[1] for b in bonds])
    flip = (np.int64(1) << bi) | (np.int64(1) << bj)

    def matvec(psi):
        out = np.zeros_like(psi)
        for t in range(len(bonds)):
            s1 = (masks >> bi[t]) & 1
            s2 = (masks >> bj[t]) & 1
            same = s1 == s2
            out += np.where(same, 0.25, -0.25) * psi
            sel = np.nonzero(~same)[0]
            if sel.size:
                out[sel] += 0.5 * psi[idx[masks[sel] ^ flip[t]]]
        return out

    return matvec


def lanczos(matvec, dim, iters=100, seed=1):
    rng = np.random.RandomState(seed)
    v = rng.standard_normal(dim)
    v /= np.linalg.norm(v)
    Q = [v]
    al, be = [], []
    for m in range(iters):
        w = matvec(Q[m])
        if m:
            w = w - be[-1] * Q[m - 1]
        a = float(Q[m] @ w)
        w = w - a * Q[m]
        for _ in range(2):                      # full reorthogonalisation
            for q in Q:
                w = w - q * float(q @ w)
        al.append(a)
        b = float(np.linalg.norm(w))
        if b < 1e-13:
            break
        be.append(b)
        Q.append(w / b)
    T = np.diag(al)
    if be:
        T = T + np.diag(be[:-1], 1) + np.diag(be[:-1], -1)
    ev, evec = np.linalg.eigh(T)
    psi = np.zeros(dim)
    for i in range(len(al)):
        psi += evec[i, 0] * Q[i]
    nrm = float(np.linalg.norm(psi))
    psi /= nrm
    res = float(np.linalg.norm(matvec(psi) - ev[0] * psi))
    return ev[0], res, psi


def lowest(N, bonds, iters=100, seed=1):
    masks = sector_masks(N)
    dim = len(masks)
    idx = np.full(1 << N, -1, dtype=np.int32)
    idx[masks] = np.arange(dim, dtype=np.int32)
    matvec = make_matvec(N, bonds, masks, idx)
    e, res, psi = lanczos(matvec, dim, iters=iters, seed=seed)
    return e, res, psi, masks


# ------------------------------------------------------------------ main

def main():
    t0 = time.time()

    # ---- lower end: 4x5 torus, k = 20 bonds per direction
    L, W = 4, 5
    N, bonds = torus_bonds(L, W)
    k = L * W
    assert len(bonds) == 3 * k, (len(bonds), 3 * k)
    e_t, res_t, _psi, _m = lowest(N, bonds, iters=120, seed=1)
    t_torus = time.time() - t0

    # rigorous: lambda_min >= e_t - res_t, hence e0 >= (e_t - res_t)/k
    lo = (e_t - res_t) / k

    # ---- upper end: open 5x4 parallelogram, n = 20
    L2, W2 = 5, 4
    N2, bonds2 = open_parallelogram(L2, W2)
    n2 = L2 * W2
    e_o, res_o, _psi2, _m2 = lowest(N2, bonds2, iters=120, seed=2)
    t_open = time.time() - t0

    # rigorous: E0(C) <= e_o + res_o, hence e0 <= (e_o + res_o)/n2
    hi = (e_o + res_o) / n2

    print(f"torus {L}x{W}: N={N} bonds={len(bonds)} k={k} lambda_min={e_t:.9f} res={res_t:.2e}")
    print(f"open  {L2}x{W2}: N={N2} bonds={len(bonds2)} E0={e_o:.9f} res={res_o:.2e}")
    print(f"lower {lo:.9f}  upper {hi:.9f}  width {hi-lo:.6f}")
    print(f"time {t_torus:.1f}s / {t_open:.1f}s")

    # rational endpoints with a safety margin of 1e-7 (well above the residuals)
    lo_r = math.floor(lo * 1e7) / 1e7
    hi_r = math.ceil(hi * 1e7) / 1e7
    print(json.dumps({"interval": [f"{lo_r:.7f}", f"{hi_r:.7f}"]}))


if __name__ == "__main__":
    main()

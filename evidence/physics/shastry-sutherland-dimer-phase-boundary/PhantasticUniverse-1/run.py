#!/usr/bin/env python3
"""Certified enclosure of the Shastry-Sutherland dimer-singlet phase boundary g_d.

Proves rigorously that the exact end of the dimer-singlet phase g_d of the
spin-1/2 Shastry-Sutherland Hamiltonian
    H(g) = sum_{dimers} S_i . S_j + g * sum_{square bonds} S_i . S_j
satisfies
    g_d in [1/2, G_UPPER_NUM / G_UPPER_DEN].

Proof structure (100% self-contained, zero scipy, zero assert):
1. Lower bound g_d >= 1/2 (Shastry & Sutherland 1981):
   Decompose H(1/2) into edge-disjoint triangles (each dimer paired with two
   triangles, weight 1/2 on each dimer per triangle, weight 1/2 on each square
   bond): H_tri = (1/2) S_1.S_2 + (1/2)(S_1.S_3 + S_2.S_3) = (1/2) S_1.S_2 +
   (1/2) (S_1 + S_2).S_3. On the 8-dimensional 3-spin Hilbert space, verify
   exact rational PSD of 2*(H_tri + (3/8)*I) = 2*S_1.S_2 + (S_1+S_2).S_3 + (3/4)*I
   via exact Fraction LDL^T factorization (zero floating-point arithmetic).
2. Upper bound g_d <= G_UPPER_NUM / G_UPPER_DEN:
   - Construct an empty-plaquette-aligned Lx x Ly (Lx, Ly even) fundamental tile
     of the Shastry-Sutherland lattice and verify on a 3x3 super-lattice that
     translations by (Lx, 0) and (0, Ly) yield an exact lattice automorphism
     covering every site with dimer degree 1 and square-bond degree 4, with all
     inter-tile bonds connecting strictly distinct tiles.
   - Run untrusted deterministic 2-site DMRG in float64 to generate a candidate
     real Matrix Product State |psi> on the Lx x Ly tile, then left-canonicalize.
   - Treating the resulting finite binary64 MPS tensors A[0..N-1] as an exact
     mathematical state |psi> in (R^2)^{otimes N}, certify rigorously in
     outward-rounded mpmath.iv:
       (a) Exact operator-norm contractivity bounds c_k >= ||M_k^T M_k||_2 for
           each site transfer map E_k(X) = sum_s (A_k^s)^T X A_k^s (spectral
           norm) and its dual E_k^*(Y) = sum_s A_k^s Y (A_k^s)^T (trace norm),
           via Higham (2002) Theorems 3.1 & 3.4 with explicit no-overflow
           checks and subnormal underflow terms eta_min = 2^-1074.
       (b) Certified interval enclosures of <psi|psi> > 0, all intra-tile
           <psi|S_i.S_j|psi>, and all single-site boundary <psi|S_i^x|psi>,
           <psi|S_i^z|psi> (<psi|S_i^y|psi> = 0 identically for real |psi>).
       (c) Exact thermodynamic energy per site of the infinite product state
           bigotimes_{a,b} |psi>_{a,b}:
               e(g) = e_dim + g * e_sq,
           certifying e_sq < 0 and e(g_u) < -3/8 strictly at g_u = G_UPPER_NUM / G_UPPER_DEN.
"""

import json
import sys
from fractions import Fraction
import numpy as np
import mpmath as mp

# Certified rational upper bound
G_UPPER_NUM = 6933
G_UPPER_DEN = 10000

# Tile geometry and DMRG schedule
LX = 36
LY = 6
G_OPT = 0.692
DMRG_SCHEDULE = [(32, 2), (64, 2), (128, 3)]
DMRG_SEED = 7


def require(cond, msg):
    """Fail-closed check that cannot be disabled by python -O."""
    if not cond:
        raise RuntimeError(msg)


def iv_lo(x):
    return mp.mpf(x.a)


def iv_hi(x):
    return mp.mpf(x.b)


def iv_from_frac(fr):
    return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)


def fmt_directed(x, direction, digits=10):
    """Format an exact binary mpmath.mpf as a decimal string rounded strictly
    in the requested direction ('up' or 'down') via exact Fraction conversion."""
    man, exp = mp.mpf(x)._mpf_[1], mp.mpf(x)._mpf_[2]
    sign = -1 if mp.mpf(x)._mpf_[0] else 1
    if man == 0:
        return f"0.{'0' * digits}"
    fr = Fraction(sign * man, 1) * (Fraction(2, 1) ** exp)
    scale = 10 ** digits
    num = fr.numerator * scale
    den = fr.denominator
    if direction == "down":
        q = num // den
    elif direction == "up":
        q = -((-num) // den)
    else:
        raise RuntimeError(f"Unknown rounding direction: {direction}")
    neg = q < 0
    q_abs = abs(q)
    ip, fp = divmod(q_abs, scale)
    prefix = "-" if neg else ""
    return f"{prefix}{ip}.{fp:0{digits}d}"


def check_f64_finite_bounded(arr, max_abs, label):
    """Verify binary64 array is finite and strictly bounded to guarantee
    no overflow in Higham Theorems 3.1 & 3.4."""
    arr = np.asarray(arr, dtype=np.float64)
    require(bool(np.all(np.isfinite(arr))), f"Non-finite entry in {label}")
    if arr.size > 0:
        m = float(np.max(np.abs(arr)))
        require(m <= max_abs, f"Magnitude {m} exceeds {max_abs} in {label}")


def higham_gamma(n, u_iv):
    """Exact Higham error constant gamma_n = n*u / (1 - n*u) in mpmath.iv."""
    nu = mp.iv.mpf(n) * u_iv
    require(iv_hi(nu) < mp.mpf('0.5'), f"Higham gamma_n invalid for n={n}")
    return nu / (1 - nu)


def frob_norm_iv(arr, u_iv, eta_min_iv):
    """Rigorous mpmath.iv enclosure of ||arr||_F via Higham Theorem 3.1."""
    arr = np.ascontiguousarray(arr, dtype=np.float64)
    check_f64_finite_bounded(arr, max_abs=1e50, label="frob_norm_iv")
    n = arr.size
    if n == 0:
        return mp.iv.mpf(0)
    s_fl = float(np.sum(arr * arr, dtype=np.float64))
    require(np.isfinite(s_fl) and s_fl >= 0.0, "Non-finite sum of squares")
    g_n = higham_gamma(n, u_iv)
    s_iv = mp.iv.mpf(s_fl)
    uf = mp.iv.mpf(2 * n) * eta_min_iv
    lo = (s_iv - uf) / ((1 + g_n) * (1 + u_iv))
    hi = (s_iv + uf) / ((1 - g_n) * (1 - u_iv))
    return mp.iv.sqrt(mp.iv.mpf([max(mp.mpf(0), iv_lo(lo)), iv_hi(hi)]))


# ===== STAGE 1: EXACT RATIONAL PROOF OF LOWER BOUND g_d >= 1/2 =====

def verify_shastry_sutherland_lower_bound():
    """Verify H_tri(1/2) + (3/8)*I >= 0 on 3 spins (dim 8) via exact Fraction LDL^T.

    Each dimer is shared by two triangles, and each square bond belongs to one
    triangle, so H(1/2) = sum_triangles H_tri where
        H_tri = (1/2) S_1.S_2 + (1/2) S_1.S_3 + (1/2) S_2.S_3.
    Since each triangle has 1/2 dimer = 1 site in the per-site decomposition
    (N triangles for N sites: 2 triangles per dimer, N/2 dimers),
    H_tri + (3/8)*I >= 0 implies H(1/2) >= -(3/8)*N*I, hence g_d >= 1/2.
    """
    dim = 8
    # Build exact Fraction matrix M = H_tri + (3/8)*I in computational basis |s1 s2 s3>
    M = [[Fraction(0, 1) for _ in range(dim)] for _ in range(dim)]
    for b in range(dim):
        M[b][b] += Fraction(3, 8)
    # Pairs (0,1), (0,2), (1,2) each with coupling 1/2
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        for b in range(dim):
            si = (b >> (2 - i)) & 1
            sj = (b >> (2 - j)) & 1
            # Sz_i Sz_j = +1/4 if si==sj else -1/4; multiplied by coupling 1/2 => +-1/8
            M[b][b] += Fraction(1, 8) if si == sj else Fraction(-1, 8)
            # (1/2)(S+_i S-_j + S-_i S+_j) flips opposite spins with amplitude +1/2;
            # multiplied by coupling 1/2 => +1/4
            if si != sj:
                bf = b ^ (1 << (2 - i)) ^ (1 << (2 - j))
                M[b][bf] += Fraction(1, 4)

    # Verify exact symmetry
    for r in range(dim):
        for c in range(dim):
            require(M[r][c] == M[c][r], "Triangle Hamiltonian not symmetric")

    # Exact rational pivoted LDL^T (symmetric Gaussian elimination) for PSD certification
    A = [row[:] for row in M]
    for k in range(dim):
        # Find nonzero diagonal pivot in [k..dim-1]
        piv = None
        for r in range(k, dim):
            if A[r][r] < 0:
                raise RuntimeError("Triangle matrix has negative diagonal entry (not PSD)")
            if A[r][r] > 0:
                piv = r
                break
        if piv is None:
            # Remaining submatrix must be identically zero for PSD
            for r in range(k, dim):
                for c in range(k, dim):
                    require(A[r][c] == 0, "Zero diagonal with nonzero off-diagonal (not PSD)")
            break
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(dim):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        d = A[k][k]
        require(d > 0, "Non-positive pivot")
        for r in range(k + 1, dim):
            factor = A[r][k] / d
            for c in range(k + 1, dim):
                A[r][c] -= factor * A[k][c]
        for r in range(k + 1, dim):
            A[r][k] = Fraction(0, 1)
            A[k][r] = Fraction(0, 1)


# ===== STAGE 2: TILEABLE SHASTRY-SUTHERLAND GEOMETRY & SUPER-LATTICE AUDIT =====

def build_and_verify_ss_tile(Lx, Ly):
    """Build empty-plaquette-aligned Lx x Ly tile (ordered column-by-column along
    shorter side Ly) and verify exact Z^2 Shastry-Sutherland tiling on a 3x3 super-lattice."""
    require(Lx >= 2 and Ly >= 2 and Lx % 2 == 0 and Ly % 2 == 0, "Lx, Ly must be even >= 2")
    sites = []
    for x in range(1, Lx + 1):
        ys = range(Ly) if (x % 2 == 1) else range(Ly - 1, -1, -1)
        for y in ys:
            sites.append((x, y))
    s2i = {s: i for i, s in enumerate(sites)}
    N = len(sites)
    require(N == Lx * Ly and len(s2i) == N, "Duplicate or missing tile sites")

    dimers = []
    inter_dimers = []
    for (x, y) in sites:
        if x % 2 == 0 and y % 2 == 0:
            partner = (x + 1, y + 1)
            if partner in s2i:
                i, j = s2i[(x, y)], s2i[partner]
                dimers.append((min(i, j), max(i, j)))
            else:
                nx = (x % Lx) + 1
                ny = (y + 1) % Ly
                inter_dimers.append((s2i[(x, y)], s2i[(nx, ny)], ((x) // Lx, (y + 1) // Ly)))
        elif x % 2 == 1 and y % 2 == 0:
            partner = (x + 1, y - 1)
            if partner in s2i:
                i, j = s2i[(x, y)], s2i[partner]
                dimers.append((min(i, j), max(i, j)))
            else:
                nx = (x % Lx) + 1
                ny = (y - 1) % Ly
                inter_dimers.append((s2i[(x, y)], s2i[(nx, ny)], ((x) // Lx, (y - 1) // Ly)))

    sq_bonds = []
    inter_sq = []
    for (x, y) in sites:
        # East neighbor (x+1, y)
        if x < Lx:
            i, j = s2i[(x, y)], s2i[(x + 1, y)]
            sq_bonds.append((min(i, j), max(i, j)))
        else:
            inter_sq.append((s2i[(x, y)], s2i[(1, y)], (1, 0)))
        # North neighbor (x, y+1)
        if y < Ly - 1:
            i, j = s2i[(x, y)], s2i[(x, y + 1)]
            sq_bonds.append((min(i, j), max(i, j)))
        else:
            inter_sq.append((s2i[(x, y)], s2i[(x, 0)], (0, 1)))

    # Independent 3x3 super-lattice audit: verify exact Shastry-Sutherland degrees
    # and strictly distinct tiles for every inter-tile bond!
    dim_edges_3x3 = set()
    sq_edges_3x3 = set()
    for a in (-1, 0, 1):
        for b in (-1, 0, 1):
            ox, oy = a * Lx, b * Ly
            for i, j in dimers:
                p = (sites[i][0] + ox, sites[i][1] + oy)
                q = (sites[j][0] + ox, sites[j][1] + oy)
                e = (min(p, q), max(p, q))
                require(e not in dim_edges_3x3, "Duplicate intra-tile dimer in 3x3 tiling")
                dim_edges_3x3.add(e)
            for i, j, (da, db) in inter_dimers:
                require((da, db) != (0, 0), "Inter-tile dimer connects same tile!")
                p = (sites[i][0] + ox, sites[i][1] + oy)
                q = (sites[j][0] + (a + da) * Lx, sites[j][1] + (b + db) * Ly)
                require(abs(p[0] - q[0]) == 1 and abs(p[1] - q[1]) == 1, "Inter-tile dimer not diagonal!")
                e = (min(p, q), max(p, q))
                require(e not in dim_edges_3x3, "Duplicate inter-tile dimer in 3x3 tiling")
                dim_edges_3x3.add(e)
            for i, j in sq_bonds:
                p = (sites[i][0] + ox, sites[i][1] + oy)
                q = (sites[j][0] + ox, sites[j][1] + oy)
                e = (min(p, q), max(p, q))
                require(e not in sq_edges_3x3, "Duplicate intra-tile square bond")
                sq_edges_3x3.add(e)
            for i, j, (da, db) in inter_sq:
                require((da, db) != (0, 0), "Inter-tile square bond connects same tile!")
                p = (sites[i][0] + ox, sites[i][1] + oy)
                q = (sites[j][0] + (a + da) * Lx, sites[j][1] + (b + db) * Ly)
                require(abs(p[0] - q[0]) + abs(p[1] - q[1]) == 1, "Inter-tile square bond not NN!")
                e = (min(p, q), max(p, q))
                require(e not in sq_edges_3x3, "Duplicate inter-tile square bond")
                sq_edges_3x3.add(e)

    # Check every site in the central tile (a=0, b=0) has exact dimer degree 1,
    # exact square degree 4, and orthogonal adjacent dimers!
    dim_deg = {s: 0 for s in sites}
    sq_deg = {s: 0 for s in sites}
    for p, q in dim_edges_3x3:
        if p in dim_deg:
            dim_deg[p] += 1
        if q in dim_deg:
            dim_deg[q] += 1
    for p, q in sq_edges_3x3:
        if p in sq_deg:
            sq_deg[p] += 1
        if q in sq_deg:
            sq_deg[q] += 1
    require(all(v == 1 for v in dim_deg.values()), "Central tile site does not have dimer degree 1")
    require(all(v == 4 for v in sq_deg.values()), "Central tile site does not have square degree 4")
    require(len(dimers) + len(inter_dimers) == N // 2, "Dimer count mismatch")
    require(len(sq_bonds) + len(inter_sq) == 2 * N, "Square bond count mismatch")

    inter_dimers_pairs = [(i, j) for (i, j, _) in inter_dimers]
    inter_sq_pairs = [(i, j) for (i, j, _) in inter_sq]
    return N, sites, dimers, sq_bonds, inter_dimers_pairs, inter_sq_pairs


# ===== STAGE 3: UNTRUSTED DETERMINISTIC 2-SITE DMRG GENERATOR =====

def build_heisenberg_mpo(N, bonds):
    Sz = np.array([[0.5, 0.0], [0.0, -0.5]])
    Sp = np.array([[0.0, 1.0], [0.0, 0.0]])
    Sm = np.array([[0.0, 0.0], [1.0, 0.0]])
    I2 = np.eye(2)
    by_src = [[] for _ in range(N)]
    for i, j, w in bonds:
        by_src[i].append((j, w))
    cuts = [[i for i in range(c) if any(j >= c for j, _ in by_src[i])] for c in range(N + 1)]
    mpo = []
    for k in range(N):
        act_L, act_R = cuts[k], cuts[k + 1]
        idx_L = {src: 2 + 3 * p for p, src in enumerate(act_L)}
        idx_R = {src: 2 + 3 * p for p, src in enumerate(act_R)}
        dL = 1 if k == 0 else (2 + 3 * len(act_L))
        dR = 1 if k == N - 1 else (2 + 3 * len(act_R))
        W = np.zeros((dL, dR, 2, 2), dtype=np.float64)
        if k == 0:
            if dR > 1:
                W[0, 0] = I2
            if 0 in idx_R:
                r0 = idx_R[0]
                W[0, r0] = Sz
                W[0, r0 + 1] = 0.5 * Sp
                W[0, r0 + 2] = 0.5 * Sm
        elif k == N - 1:
            W[1, 0] = I2
            for src in act_L:
                w_tot = sum(w for j, w in by_src[src] if j == k)
                if w_tot != 0.0:
                    l0 = idx_L[src]
                    W[l0, 0] += w_tot * Sz
                    W[l0 + 1, 0] += w_tot * Sm
                    W[l0 + 2, 0] += w_tot * Sp
        else:
            W[0, 0] = I2
            W[1, 1] = I2
            if k in idx_R:
                r0 = idx_R[k]
                W[0, r0] = Sz
                W[0, r0 + 1] = 0.5 * Sp
                W[0, r0 + 2] = 0.5 * Sm
            for src in act_L:
                l0 = idx_L[src]
                if src in idx_R:
                    r0 = idx_R[src]
                    W[l0, r0] = I2
                    W[l0 + 1, r0 + 1] = I2
                    W[l0 + 2, r0 + 2] = I2
                w_tot = sum(w for j, w in by_src[src] if j == k)
                if w_tot != 0.0:
                    W[l0, 1] += w_tot * Sz
                    W[l0 + 1, 1] += w_tot * Sm
                    W[l0 + 2, 1] += w_tot * Sp
        mpo.append(W)
    return mpo


def _update_L(L_cur, A, W):
    t1 = np.tensordot(L_cur, A, axes=(2, 0))
    t2 = np.tensordot(t1, W, axes=([1, 2], [0, 3]))
    t3 = np.tensordot(A, t2, axes=([0, 1], [0, 3]))
    return np.transpose(t3, (0, 2, 1)).copy()


def _update_R(R_cur, A, W):
    t1 = np.tensordot(A, R_cur, axes=(2, 2))
    t2 = np.tensordot(W, t1, axes=([1, 3], [3, 1]))
    return np.tensordot(A, t2, axes=([1, 2], [1, 3])).copy()


def _lanczos_min(matvec, v0, n_steps=10):
    n = v0.size
    q = v0 / np.linalg.norm(v0)
    Q = [q]
    alphas, betas = [], []
    w = matvec(q)
    a = float(np.dot(q, w))
    alphas.append(a)
    w = w - a * q
    for _ in range(1, min(n_steps, n)):
        b = float(np.linalg.norm(w))
        if b < 1e-12:
            break
        betas.append(b)
        q_next = w / b
        for q_prev in Q:
            q_next -= np.dot(q_prev, q_next) * q_prev
        nrm = float(np.linalg.norm(q_next))
        if nrm < 1e-12:
            break
        q_next /= nrm
        Q.append(q_next)
        w = matvec(q_next) - b * Q[-2]
        a = float(np.dot(q_next, w))
        alphas.append(a)
        w = w - a * q_next
    m = len(alphas)
    T = np.diag(alphas)
    if m > 1:
        T += np.diag(betas[:m - 1], 1) + np.diag(betas[:m - 1], -1)
    ev, V = np.linalg.eigh(T)
    gs = np.zeros(n, dtype=np.float64)
    for j in range(m):
        gs += V[j, 0] * Q[j]
    gs /= np.linalg.norm(gs)
    return float(ev[0]), gs


def run_dmrg_candidate(N, sites, dimers, sq_bonds, g_opt, schedule, seed):
    """Untrusted float64 2-site DMRG producing a left-canonical candidate MPS."""
    rng = np.random.default_rng(seed)
    mps = []
    for (x, y) in sites:
        v = np.zeros((1, 2, 1), dtype=np.float64)
        v[0, (x + y) % 2, 0] = 1.0
        v += 0.05 * rng.standard_normal((1, 2, 1))
        mps.append(v)

    bonds = [(i, j, 1.0) for i, j in dimers] + [(i, j, g_opt) for i, j in sq_bonds]
    mpo = build_heisenberg_mpo(N, bonds)

    def apply_H2(theta_vec, Li, Wi, Wi1, Ri1, shape):
        th = theta_vec.reshape(shape)
        t1 = np.tensordot(Li, th, axes=(2, 0))
        t2 = np.tensordot(t1, Wi, axes=([1, 2], [0, 3]))
        t3 = np.tensordot(t2, Wi1, axes=([3, 1], [0, 3]))
        out = np.tensordot(t3, Ri1, axes=([1, 3], [2, 1]))
        return out.ravel()

    for chi_max, n_sweeps in schedule:
        for i in range(N - 1, 0, -1):
            A = mps[i]
            dL, s, dR = A.shape
            U, S, Vt = np.linalg.svd(A.reshape(dL, s * dR), full_matrices=False)
            mps[i] = Vt.reshape(-1, s, dR)
            mps[i - 1] = np.tensordot(mps[i - 1], U * S[None, :], axes=(2, 0))
        mps[0] /= np.linalg.norm(mps[0])

        L = [None] * N
        R = [None] * N
        L[0] = np.ones((1, 1, 1), dtype=np.float64)
        R[N - 1] = np.ones((1, 1, 1), dtype=np.float64)
        for i in range(N - 1, 0, -1):
            R[i - 1] = _update_R(R[i], mps[i], mpo[i])

        for _ in range(n_sweeps):
            for i in range(N - 1):
                th = np.tensordot(mps[i], mps[i + 1], axes=(2, 0))
                sh = th.shape
                _, gs = _lanczos_min(
                    lambda v: apply_H2(v, L[i], mpo[i], mpo[i + 1], R[i + 1], sh),
                    th.ravel(), n_steps=10
                )
                U, S, Vt = np.linalg.svd(gs.reshape(sh[0] * sh[1], sh[2] * sh[3]), full_matrices=False)
                chi = min(chi_max, len(S))
                S = S[:chi] / np.linalg.norm(S[:chi])
                mps[i] = U[:, :chi].reshape(sh[0], sh[1], chi)
                mps[i + 1] = (S[:, None] * Vt[:chi, :]).reshape(chi, sh[2], sh[3])
                L[i + 1] = _update_L(L[i], mps[i], mpo[i])
                if i < N - 2:
                    R[i + 1] = None
            for i in range(N - 2, -1, -1):
                th = np.tensordot(mps[i], mps[i + 1], axes=(2, 0))
                sh = th.shape
                _, gs = _lanczos_min(
                    lambda v: apply_H2(v, L[i], mpo[i], mpo[i + 1], R[i + 1], sh),
                    th.ravel(), n_steps=10
                )
                U, S, Vt = np.linalg.svd(gs.reshape(sh[0] * sh[1], sh[2] * sh[3]), full_matrices=False)
                chi = min(chi_max, len(S))
                S = S[:chi] / np.linalg.norm(S[:chi])
                mps[i] = (U[:, :chi] * S[None, :]).reshape(sh[0], sh[1], chi)
                mps[i + 1] = Vt[:chi, :].reshape(chi, sh[2], sh[3])
                R[i] = _update_R(R[i + 1], mps[i + 1], mpo[i + 1])
                if i > 0:
                    L[i] = None

    # Left-canonicalize so M_k^T M_k ~ I for tight certification error bounds
    for k in range(N - 1):
        dL, s, dR = mps[k].shape
        U, S, Vt = np.linalg.svd(mps[k].reshape(dL * s, dR), full_matrices=False)
        mps[k] = U.reshape(dL, s, -1)
        mps[k + 1] = np.tensordot(S[:, None] * Vt, mps[k + 1], axes=(1, 0))
    mps[N - 1] /= np.linalg.norm(mps[N - 1])
    return mps


# ===== STAGE 4: RIGOROUS HIGHAM THEOREMS 3.1 & 3.4 MPS VERIFIER =====

def certify_mps_variational_energy(mps, dimers, sq_bonds, inter_dimers, inter_sq):
    """Certify exact interval enclosures for <psi|psi>, e_dim, and e_sq of the
    infinite product state bigotimes |psi> using Higham Theorems 3.1 & 3.4 and
    exact Cauchy-Schwarz spectral/trace norm contractivity of the CP transfer maps."""
    u_iv = mp.iv.mpf(2) ** (-53)
    eta_min_iv = mp.iv.mpf(2) ** (-1074)
    N = len(mps)
    require(N >= 2, "Empty MPS")

    # 1. Verify MPS shape consistency, finiteness, and exact CP map norm bounds c_k >= ||M_k^T M_k||_2
    c_k = []
    frob_A = []
    for k in range(N):
        A = np.ascontiguousarray(mps[k], dtype=np.float64)
        require(A.ndim == 3 and A.shape[1] == 2, f"Invalid MPS tensor shape at site {k}")
        dL, _, dR = A.shape
        if k == 0:
            require(dL == 1, "Left boundary bond dimension must be 1")
        else:
            require(dL == mps[k - 1].shape[2], f"Bond dimension mismatch at site {k}")
        if k == N - 1:
            require(dR == 1, "Right boundary bond dimension must be 1")
        check_f64_finite_bounded(A, max_abs=1e25, label=f"A[{k}]")

        M = A.reshape(2 * dL, dR)
        fA0 = frob_norm_iv(A[:, 0, :], u_iv, eta_min_iv)
        fA1 = frob_norm_iv(A[:, 1, :], u_iv, eta_min_iv)
        fM = frob_norm_iv(M, u_iv, eta_min_iv)
        frob_A.append((fA0, fA1, fM))

        MtM_hat = M.T @ M
        check_f64_finite_bounded(MtM_hat, max_abs=1e50, label=f"MtM[{k}]")
        g_mm = higham_gamma(2 * dL, u_iv)
        eps_mm = g_mm * (fM ** 2) + mp.iv.mpf(dR * dR) * eta_min_iv
        f_MtM_hat = frob_norm_iv(MtM_hat, u_iv, eta_min_iv)
        if k < N - 1:
            diff_hat = MtM_hat - np.eye(dR, dtype=np.float64)
            check_f64_finite_bounded(diff_hat, max_abs=1e50, label=f"MtM_diff[{k}]")
            f_diff_hat = frob_norm_iv(diff_hat, u_iv, eta_min_iv)
            delta_k = f_diff_hat + u_iv * (f_MtM_hat + mp.iv.sqrt(dR)) + mp.iv.mpf(dR) * eta_min_iv + eps_mm
            c_k.append(1 + iv_hi(delta_k))
        else:
            c_k.append(iv_hi(f_MtM_hat + eps_mm))

    def step_L_cert(X_hat, eps_X_2, k, op_mode="I"):
        """Apply E_k^O(X) = sum_{s', s} O_{s', s} (A_k^{s'})^T X A_k^s with exact
        spectral-norm error propagation ||E_exact - E_hat||_2 <= eps_Y_2."""
        A = mps[k]
        dL, _, dR = A.shape
        fA0, fA1, _ = frob_A[k]
        fAs = (fA0, fA1)
        fX = frob_norm_iv(X_hat, u_iv, eta_min_iv)
        g_L = higham_gamma(dL, u_iv)

        if op_mode == "I":
            terms = ((0, 0, 1.0), (1, 1, 1.0))
            op_norm = mp.mpf(1)
        elif op_mode == "Sz":
            terms = ((0, 0, 0.5), (1, 1, -0.5))
            op_norm = mp.mpf('0.5')
        elif op_mode == "Sx":
            terms = ((0, 1, 0.5), (1, 0, 0.5))
            op_norm = mp.mpf('0.5')
        elif op_mode == "iSy":
            terms = ((0, 1, -0.5), (1, 0, 0.5))
            op_norm = mp.mpf('0.5')
        else:
            raise RuntimeError(f"Unknown operator mode: {op_mode}")

        err_prop = op_norm * c_k[k] * eps_X_2
        ab_op = mp.iv.sqrt(c_k[k])
        err_round_iv = mp.iv.mpf(0)
        term_mats, term_frobs = [], []
        for sb, sk, coeff in terms:
            Ab = A[:, sb, :]
            Ak = A[:, sk, :]
            T_hat = X_hat @ Ak
            check_f64_finite_bounded(T_hat, max_abs=1e50, label="step_L_T")
            fT_hat = frob_norm_iv(T_hat, u_iv, eta_min_iv)
            eps_T = g_L * fX * fAs[sk] + mp.iv.mpf(dL * dR) * eta_min_iv
            P_hat = Ab.T @ T_hat
            check_f64_finite_bounded(P_hat, max_abs=1e50, label="step_L_P")
            eps_P = ab_op * eps_T + g_L * fAs[sb] * fT_hat + mp.iv.mpf(dR * dR) * eta_min_iv
            # Multiplication by +-1 or +-0.5 is exact in binary64 up to subnormal underflow
            P_scaled = coeff * P_hat
            term_mats.append(P_scaled)
            term_frobs.append(frob_norm_iv(P_scaled, u_iv, eta_min_iv))
            err_round_iv = err_round_iv + abs(coeff) * eps_P + mp.iv.mpf(dR * dR) * eta_min_iv

        Y_hat = term_mats[0] + term_mats[1]
        check_f64_finite_bounded(Y_hat, max_abs=1e50, label="step_L_Y")
        err_add_iv = u_iv * (term_frobs[0] + term_frobs[1]) + mp.iv.mpf(dR) * eta_min_iv
        return Y_hat, err_prop + iv_hi(err_round_iv + err_add_iv)

    def step_R_cert(Y_hat, eps_Y_1, k):
        """Apply dual CP map E_k^*(Y) = sum_s A_k^s Y (A_k^s)^T with exact
        trace-norm error propagation ||X_exact - X_hat||_1 <= eps_X_1."""
        A = mps[k]
        dL, _, dR = A.shape
        fA0, fA1, _ = frob_A[k]
        fAs = (fA0, fA1)
        fY = frob_norm_iv(Y_hat, u_iv, eta_min_iv)
        g_R = higham_gamma(dR, u_iv)
        err_prop = c_k[k] * eps_Y_1
        a_op = mp.iv.sqrt(c_k[k])

        err_round_F_iv = mp.iv.mpf(0)
        term_mats, term_frobs = [], []
        for s in (0, 1):
            As = A[:, s, :]
            T_hat = As @ Y_hat
            check_f64_finite_bounded(T_hat, max_abs=1e50, label="step_R_T")
            fT_hat = frob_norm_iv(T_hat, u_iv, eta_min_iv)
            eps_T = g_R * fAs[s] * fY + mp.iv.mpf(dL * dR) * eta_min_iv
            P_hat = T_hat @ As.T
            check_f64_finite_bounded(P_hat, max_abs=1e50, label="step_R_P")
            eps_P = eps_T * a_op + g_R * fT_hat * fAs[s] + mp.iv.mpf(dL * dL) * eta_min_iv
            term_mats.append(P_hat)
            term_frobs.append(frob_norm_iv(P_hat, u_iv, eta_min_iv))
            err_round_F_iv = err_round_F_iv + eps_P

        X_hat = term_mats[0] + term_mats[1]
        check_f64_finite_bounded(X_hat, max_abs=1e50, label="step_R_X")
        err_add_F_iv = u_iv * (term_frobs[0] + term_frobs[1]) + mp.iv.mpf(dL) * eta_min_iv
        eps_X_1 = err_prop + iv_hi(mp.iv.sqrt(dL) * (err_round_F_iv + err_add_F_iv))
        return X_hat, eps_X_1

    def inner_prod_cert(L_hat, eps_L_2, R_hat, eps_R_1):
        """Enclose exact Tr(L^T R) using Holder's inequality + Higham Thm 3.1 dot-product bound."""
        d = L_hat.shape[0]
        fL = frob_norm_iv(L_hat, u_iv, eta_min_iv)
        fR = frob_norm_iv(R_hat, u_iv, eta_min_iv)
        R1_hi = iv_hi(mp.iv.sqrt(d) * fR) + eps_R_1
        L2_hi = iv_hi(fL)
        n = d * d
        val_hat = float(np.sum(L_hat * R_hat, dtype=np.float64))
        require(np.isfinite(val_hat), "Non-finite inner product")
        # Product + n-term sum => gamma_{n+1} * ||L_hat||_F * ||R_hat||_F + 3*n*eta_min
        g_np1 = higham_gamma(n + 1, u_iv)
        eps_dot = iv_hi(g_np1 * fL * fR + mp.iv.mpf(3 * n) * eta_min_iv)
        tot_err = eps_L_2 * R1_hi + L2_hi * eps_R_1 + eps_dot
        return mp.iv.mpf([mp.mpf(val_hat) - tot_err, mp.mpf(val_hat) + tot_err])

    # 2. Certified left and right norm environments
    L_hat = [None] * (N + 1)
    L_err = [mp.mpf(0)] * (N + 1)
    L_hat[0] = np.ones((1, 1), dtype=np.float64)
    for k in range(N):
        L_hat[k + 1], L_err[k + 1] = step_L_cert(L_hat[k], L_err[k], k, "I")

    R_hat = [None] * (N + 1)
    R_err = [mp.mpf(0)] * (N + 1)
    R_hat[N] = np.ones((1, 1), dtype=np.float64)
    for k in range(N - 1, -1, -1):
        R_hat[k], R_err[k] = step_R_cert(R_hat[k + 1], R_err[k + 1], k)

    norm2_iv = inner_prod_cert(L_hat[N], L_err[N], R_hat[N], R_err[N])
    require(iv_lo(norm2_iv) > 0, f"MPS norm^2 not certified positive: {norm2_iv}")

    # 3. Single-site boundary spin expectations (<S_i^y> = 0 identically for real |psi>)
    bdy_sites = sorted({s for pair in (inter_dimers + inter_sq) for s in pair})
    sx_iv = {}
    sz_iv = {}
    for k in bdy_sites:
        lx, elx = step_L_cert(L_hat[k], L_err[k], k, "Sx")
        sx_iv[k] = inner_prod_cert(lx, elx, R_hat[k + 1], R_err[k + 1]) / norm2_iv
        lz, elz = step_L_cert(L_hat[k], L_err[k], k, "Sz")
        sz_iv[k] = inner_prod_cert(lz, elz, R_hat[k + 1], R_err[k + 1]) / norm2_iv

    # 4. Certified two-site intra-tile bond expectations
    def cert_bonds(bond_list):
        tot_iv = mp.iv.mpf(0)
        by_i = {}
        for i, j in bond_list:
            require(0 <= i < j < N, f"Invalid bond ({i}, {j})")
            by_i.setdefault(i, []).append(j)
        for i, js in by_i.items():
            max_j = max(js)
            js_set = set(js)
            for op_name, sgn in (("Sx", 1), ("iSy", -1), ("Sz", 1)):
                cur_hat, cur_err = step_L_cert(L_hat[i], L_err[i], i, op_name)
                for k in range(i + 1, max_j + 1):
                    if k in js_set:
                        m_hat, m_err = step_L_cert(cur_hat, cur_err, k, op_name)
                        val_iv = inner_prod_cert(m_hat, m_err, R_hat[k + 1], R_err[k + 1])
                        tot_iv = tot_iv + sgn * val_iv
                    if k < max_j:
                        cur_hat, cur_err = step_L_cert(cur_hat, cur_err, k, "I")
        return tot_iv / norm2_iv

    ed_intra = cert_bonds(dimers)
    es_intra = cert_bonds(sq_bonds)
    ed_inter = mp.iv.mpf(0)
    for i, j in inter_dimers:
        ed_inter = ed_inter + sx_iv[i] * sx_iv[j] + sz_iv[i] * sz_iv[j]
    es_inter = mp.iv.mpf(0)
    for i, j in inter_sq:
        es_inter = es_inter + sx_iv[i] * sx_iv[j] + sz_iv[i] * sz_iv[j]

    ed_iv = (ed_intra + ed_inter) / mp.iv.mpf(N)
    es_iv = (es_intra + es_inter) / mp.iv.mpf(N)
    return norm2_iv, ed_iv, es_iv


def main():
    mp.mp.dps = 30
    mp.iv.dps = 25

    # Stage 1: Exact rational lower bound g_d >= 1/2
    verify_shastry_sutherland_lower_bound()
    print("# Stage 1: Exact rational LDL^T verified H_tri(1/2) + (3/8)*I >= 0 => g_d >= 1/2", file=sys.stderr)

    # Stage 2: Tile geometry & 3x3 super-lattice automorphism verification
    N, sites, dimers, sq_bonds, inter_dimers, inter_sq = build_and_verify_ss_tile(LX, LY)
    print(f"# Stage 2: Verified {LX}x{LY} tile (N={N}, intra_dim={len(dimers)}, inter_dim={len(inter_dimers)}, "
          f"intra_sq={len(sq_bonds)}, inter_sq={len(inter_sq)})", file=sys.stderr)

    # Stage 3: Untrusted DMRG candidate generation
    mps = run_dmrg_candidate(N, sites, dimers, sq_bonds, G_OPT, DMRG_SCHEDULE, DMRG_SEED)

    # Stage 4: Airtight Higham Theorems 3.1 & 3.4 MPS variational certification
    norm2_iv, ed_iv, es_iv = certify_mps_variational_energy(mps, dimers, sq_bonds, inter_dimers, inter_sq)
    require(iv_hi(es_iv) < 0, f"Square-bond energy per site not certified negative: {es_iv}")

    g_u_frac = Fraction(G_UPPER_NUM, G_UPPER_DEN)
    g_u_iv = iv_from_frac(g_u_frac)
    e_at_gu_iv = ed_iv + g_u_iv * es_iv
    dimer_e_iv = mp.iv.mpf(-3) / mp.iv.mpf(8)
    g_cross_iv = (dimer_e_iv - ed_iv) / es_iv

    print(f"# Certified <psi|psi> in [{fmt_directed(iv_lo(norm2_iv), 'down', 12)}, "
          f"{fmt_directed(iv_hi(norm2_iv), 'up', 12)}] (width={mp.nstr(mp.mpf(norm2_iv.delta), 4)})", file=sys.stderr)
    print(f"# Certified e_dim in [{fmt_directed(iv_lo(ed_iv), 'down', 10)}, "
          f"{fmt_directed(iv_hi(ed_iv), 'up', 10)}]", file=sys.stderr)
    print(f"# Certified e_sq  in [{fmt_directed(iv_lo(es_iv), 'down', 10)}, "
          f"{fmt_directed(iv_hi(es_iv), 'up', 10)}]", file=sys.stderr)
    print(f"# Certified crossing g_cross in [{fmt_directed(iv_lo(g_cross_iv), 'down', 10)}, "
          f"{fmt_directed(iv_hi(g_cross_iv), 'up', 10)}] (width={mp.nstr(mp.mpf(g_cross_iv.delta), 4)})", file=sys.stderr)
    print(f"# Certified e({G_UPPER_NUM}/{G_UPPER_DEN}) <= {fmt_directed(iv_hi(e_at_gu_iv), 'up', 10)} < -0.375", file=sys.stderr)

    require(iv_hi(e_at_gu_iv) < mp.mpf('-0.375'),
            f"Failed to certify e(g_u) < -3/8: e_hi = {iv_hi(e_at_gu_iv)}")

    print(json.dumps({"interval": ["1/2", f"{G_UPPER_NUM}/{G_UPPER_DEN}"]}))


if __name__ == "__main__":
    main()

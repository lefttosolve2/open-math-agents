#!/usr/bin/env python3
"""Certified enclosure of the ground-state energy per site e_0 of the spin-1/2
Heisenberg antiferromagnet on the 3D pyrochlore lattice.

Proves rigorously that
    e_0 in [-3/4, E_UPPER_NUM / E_UPPER_DEN].

Proof structure (100% self-contained, zero scipy, zero pulp, zero assert):
1. Lower bound e_0 >= -3/4:
   Every nearest-neighbour bond of the pyrochlore lattice belongs to a unique
   tetrahedron (1/2 tetrahedron per site). On the 16-dimensional 4-spin
   tetrahedron Hilbert space, exact pivoted rational Fraction LDL^T certifies
   H_tet + (3/2)*I >= 0 (zero floating-point arithmetic), proving e_0 >= -3/4.
2. Upper bound e_0 <= E_UPPER_NUM / E_UPPER_DEN:
   - Embed an explicit 192-site fundamental tile formed by 32 disjoint elementary
     hard-hexagons of the pyrochlore lattice with cubic period (12, 8, 8).
   - Independently generate the canonical pyrochlore lattice in [0,12)x[0,8)x[0,8)
     and verify on a 3x3x3 super-lattice that the 192-site tile is an exact
     bijection modulo (12, 8, 8), every site in the central tile has exact
     nearest-neighbour degree 6 (dist^2 = 2), intra + inter = 3*192 = 576 bonds,
     and every inter-tile bond connects two strictly distinct tiles.
   - Run untrusted deterministic 2-site DMRG in float64 initialized from the
     exact 6-site hexagon ring-singlet product state (e = -(2+sqrt(13))/12 = -0.46713)
     and left-canonicalize the resulting real MPS |psi>.
   - Treating the fixed finite binary64 MPS tensors A[0..191] as an exact
     mathematical state |psi> in (R^2)^{otimes 192}, certify rigorously in
     25-digit outward-rounded mpmath.iv via Higham (2002) Theorems 3.1 & 3.4
     and Cauchy-Schwarz CP-transfer-map contractivity (zero heuristic multipliers):
       (a) <psi|psi> > 0,
       (b) all 424 intra-tile <psi|S_i.S_j|psi>/<psi|psi>,
       (c) all 152 inter-tile <psi|S_i|psi>.<psi|S_j|psi>/<psi|psi>^2
           (<psi|S_i^y|psi> = 0 identically for real |psi>),
       (d) e(|psi>) <= E_UPPER_NUM / E_UPPER_DEN strictly.
"""

import itertools
import json
import sys
from fractions import Fraction
import numpy as np
import mpmath as mp

# Certified rational upper bound
E_UPPER_NUM = -4771
E_UPPER_DEN = 10000

PERIOD = (12, 8, 8)
DMRG_SCHEDULE = [(24, 2), (48, 2), (96, 2)]

HARD_HEXAGONS = [
    ((12, 0, 0), (11, -1, 0), (10, -1, 1), (10, 0, 2), (11, 1, 2), (12, 1, 1)),
    ((12, 0, 4), (11, 0, 3), (10, 1, 3), (10, 2, 4), (11, 2, 5), (12, 1, 5)),
    ((12, 2, 2), (11, 2, 1), (10, 3, 1), (10, 4, 2), (11, 4, 3), (12, 3, 3)),
    ((12, 2, -2), (11, 1, -2), (10, 1, -1), (10, 2, 0), (11, 3, 0), (12, 3, -1)),
    ((12, 4, 0), (11, 4, -1), (10, 5, -1), (10, 6, 0), (11, 6, 1), (12, 5, 1)),
    ((12, 4, 4), (11, 3, 4), (10, 3, 5), (10, 4, 6), (11, 5, 6), (12, 5, 5)),
    ((12, 6, 2), (11, 5, 2), (10, 5, 3), (10, 6, 4), (11, 7, 4), (12, 7, 3)),
    ((12, 6, 6), (11, 6, 5), (10, 7, 5), (10, 8, 6), (11, 8, 7), (12, 7, 7)),
    ((1, 0, 1), (1, 1, 0), (2, 2, 0), (3, 2, 1), (3, 1, 2), (2, 0, 2)),
    ((1, 0, 5), (1, 1, 4), (2, 1, 3), (3, 0, 3), (3, -1, 4), (2, -1, 5)),
    ((1, 2, 3), (1, 3, 2), (2, 4, 2), (3, 4, 3), (3, 3, 4), (2, 2, 4)),
    ((1, 2, 7), (1, 3, 6), (2, 3, 5), (3, 2, 5), (3, 1, 6), (2, 1, 7)),
    ((1, 4, 1), (1, 5, 0), (2, 5, -1), (3, 4, -1), (3, 3, 0), (2, 3, 1)),
    ((1, 4, 5), (1, 5, 4), (2, 6, 4), (3, 6, 5), (3, 5, 6), (2, 4, 6)),
    ((1, 6, 3), (1, 7, 2), (2, 7, 1), (3, 6, 1), (3, 5, 2), (2, 5, 3)),
    ((1, -2, 7), (1, -1, 6), (2, 0, 6), (3, 0, 7), (3, -1, 8), (2, -2, 8)),
    ((4, 0, 8), (4, -1, 7), (5, -1, 6), (6, 0, 6), (6, 1, 7), (5, 1, 8)),
    ((4, 8, 4), (4, 7, 3), (5, 6, 3), (6, 6, 4), (6, 7, 5), (5, 8, 5)),
    ((4, 1, 1), (4, 2, 2), (5, 2, 3), (6, 1, 3), (6, 0, 2), (5, 0, 1)),
    ((4, 1, 5), (4, 2, 6), (5, 3, 6), (6, 3, 5), (6, 2, 4), (5, 1, 4)),
    ((4, 3, 3), (4, 4, 4), (5, 5, 4), (6, 5, 3), (6, 4, 2), (5, 3, 2)),
    ((4, 3, -1), (4, 4, 0), (5, 4, 1), (6, 3, 1), (6, 2, 0), (5, 2, -1)),
    ((4, 5, 1), (4, 6, 2), (5, 7, 2), (6, 7, 1), (6, 6, 0), (5, 5, 0)),
    ((4, 5, 5), (4, 6, 6), (5, 6, 7), (6, 5, 7), (6, 4, 6), (5, 4, 5)),
    ((7, 0, 3), (7, 1, 2), (8, 2, 2), (9, 2, 3), (9, 1, 4), (8, 0, 4)),
    ((7, 0, 7), (7, 1, 6), (8, 1, 5), (9, 0, 5), (9, -1, 6), (8, -1, 7)),
    ((7, 2, 1), (7, 3, 0), (8, 3, -1), (9, 2, -1), (9, 1, 0), (8, 1, 1)),
    ((7, 2, 5), (7, 3, 4), (8, 4, 4), (9, 4, 5), (9, 3, 6), (8, 2, 6)),
    ((7, 4, 3), (7, 5, 2), (8, 5, 1), (9, 4, 1), (9, 3, 2), (8, 3, 3)),
    ((7, 4, -1), (7, 5, -2), (8, 6, -2), (9, 6, -1), (9, 5, 0), (8, 4, 0)),
    ((7, 6, 1), (7, 7, 0), (8, 8, 0), (9, 8, 1), (9, 7, 2), (8, 6, 2)),
    ((7, 6, 5), (7, 7, 4), (8, 7, 3), (9, 6, 3), (9, 5, 4), (8, 5, 5)),
]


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
    ip, fp = divmod(abs(q), scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def check_f64_finite_bounded(arr, max_abs, label):
    arr = np.asarray(arr, dtype=np.float64)
    require(bool(np.all(np.isfinite(arr))), f"Non-finite entry in {label}")
    if arr.size > 0:
        m = float(np.max(np.abs(arr)))
        require(m <= max_abs, f"Magnitude {m} exceeds {max_abs} in {label}")


def higham_gamma(n, u_iv):
    nu = mp.iv.mpf(n) * u_iv
    require(iv_hi(nu) < mp.mpf('0.5'), f"Higham gamma_n invalid for n={n}")
    return nu / (1 - nu)


def frob_norm_iv(arr, u_iv, eta_min_iv):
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


# ===== STAGE 1: EXACT RATIONAL PROOF OF LOWER BOUND e_0 >= -3/4 =====

def verify_tetrahedron_lower_bound():
    """Verify H_tet + (3/2)*I >= 0 on 4 spins (dim 16) via exact Fraction LDL^T."""
    dim = 16
    M = [[Fraction(0, 1) for _ in range(dim)] for _ in range(dim)]
    for b in range(dim):
        M[b][b] += Fraction(3, 2)
    for i in range(4):
        for j in range(i + 1, 4):
            for b in range(dim):
                si = (b >> (3 - i)) & 1
                sj = (b >> (3 - j)) & 1
                M[b][b] += Fraction(1, 4) if si == sj else Fraction(-1, 4)
                if si != sj:
                    bf = b ^ (1 << (3 - i)) ^ (1 << (3 - j))
                    M[b][bf] += Fraction(1, 2)
    for r in range(dim):
        for c in range(dim):
            require(M[r][c] == M[c][r], "Tetrahedron matrix not symmetric")

    A = [row[:] for row in M]
    for k in range(dim):
        piv = None
        for r in range(k, dim):
            if A[r][r] < 0:
                raise RuntimeError("Tetrahedron matrix has negative diagonal (not PSD)")
            if A[r][r] > 0:
                piv = r
                break
        if piv is None:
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


# ===== STAGE 2: HARD-HEXAGON PYROCHLORE TILE & 3x3x3 SUPER-LATTICE AUDIT =====

def build_and_verify_pyrochlore_tile():
    Tx, Ty, Tz = PERIOD
    # Independently generate canonical pyrochlore lattice in [0,Tx)x[0,Ty)x[0,Tz)
    fcc = ((0, 2, 2), (2, 0, 2), (2, 2, 0))
    basis = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
    canonical = set()
    for n1 in range(-12, 16):
        for n2 in range(-12, 16):
            for n3 in range(-12, 16):
                for b in basis:
                    c = (n1 * fcc[0][0] + n2 * fcc[1][0] + n3 * fcc[2][0] + b[0],
                         n1 * fcc[0][1] + n2 * fcc[1][1] + n3 * fcc[2][1] + b[1],
                         n1 * fcc[0][2] + n2 * fcc[1][2] + n3 * fcc[2][2] + b[2])
                    if 0 <= c[0] < Tx and 0 <= c[1] < Ty and 0 <= c[2] < Tz:
                        canonical.add(c)
    require(len(canonical) == 192, f"Expected 192 canonical pyrochlore sites, got {len(canonical)}")

    # Verify each hard-hexagon is an elementary 6-cycle (dist^2=2, no chords)
    nh = len(HARD_HEXAGONS)
    require(nh == 32, f"Expected 32 hexagons, got {nh}")
    for idx, h in enumerate(HARD_HEXAGONS):
        require(len(h) == 6, f"Hexagon {idx} does not have 6 sites")
        for a in range(6):
            b = (a + 1) % 6
            d2 = sum((h[a][d] - h[b][d]) ** 2 for d in range(3))
            require(d2 == 2, f"Hexagon {idx} edge ({a},{b}) not nearest-neighbour")

    # Greedy frontier-minimizing ordering of the 32 hexagons (keeps each hexagon contiguous)
    hadj = [set() for _ in range(nh)]
    for a in range(nh):
        for b in range(a + 1, nh):
            if any(sum((p[d] - q[d]) ** 2 for d in range(3)) == 2
                   for p in HARD_HEXAGONS[a] for q in HARD_HEXAGONS[b]):
                hadj[a].add(b)
                hadj[b].add(a)
    start = min(range(nh), key=lambda a: (sum(p[0] for p in HARD_HEXAGONS[a]), a))
    order = [start]
    used = {start}
    while len(order) < nh:
        best = max(
            (h for h in range(nh) if h not in used),
            key=lambda h: (len(hadj[h] & used), -len(hadj[h] - used), -sum(p[0] for p in HARD_HEXAGONS[h]), -h),
        )
        order.append(best)
        used.add(best)

    sites = [p for idx in order for p in HARD_HEXAGONS[idx]]
    N = len(sites)
    require(N == 192, "Expected 192 sites")

    # Verify exact bijection modulo (Tx, Ty, Tz) with canonical pyrochlore lattice
    w2i = {}
    for i, p in enumerate(sites):
        w = (p[0] % Tx, p[1] % Ty, p[2] % Tz)
        require(w in canonical, f"Tile site {p} wrapped to {w} not on pyrochlore lattice")
        require(w not in w2i, f"Duplicate site modulo period: {w}")
        w2i[w] = i
    require(len(w2i) == 192, "Tile does not cover all 192 canonical sites")
    s2i = {p: i for i, p in enumerate(sites)}

    # Enumerate intra-tile and inter-tile nearest-neighbour bonds
    intra = []
    inter = []
    nn_deltas = [d for d in itertools.product((-1, 0, 1), repeat=3)
                 if d[0] * d[0] + d[1] * d[1] + d[2] * d[2] == 2]
    for i, p in enumerate(sites):
        for dx, dy, dz in nn_deltas:
            q = (p[0] + dx, p[1] + dy, p[2] + dz)
            if q in s2i:
                j = s2i[q]
                if i < j:
                    intra.append((i, j))
            else:
                if (dx, dy, dz) > (0, 0, 0):
                    qw = (q[0] % Tx, q[1] % Ty, q[2] % Tz)
                    if qw not in w2i:
                        continue
                    j = w2i[qw]
                    qj = sites[j]
                    da = (q[0] - qj[0]) // Tx
                    db = (q[1] - qj[1]) // Ty
                    dc = (q[2] - qj[2]) // Tz
                    require((da, db, dc) != (0, 0, 0), "Inter-tile bond connects same tile!")
                    require((qj[0] + da * Tx, qj[1] + db * Ty, qj[2] + dc * Tz) == q, "Shift mismatch")
                    inter.append((i, j, (da, db, dc)))

    # 3x3x3 super-lattice audit: verify exact degree 6 on central tile and no duplicate edges
    edges_3x3x3 = set()
    for a in (-1, 0, 1):
        for b in (-1, 0, 1):
            for c in (-1, 0, 1):
                ox, oy, oz = a * Tx, b * Ty, c * Tz
                for i, j in intra:
                    p = (sites[i][0] + ox, sites[i][1] + oy, sites[i][2] + oz)
                    q = (sites[j][0] + ox, sites[j][1] + oy, sites[j][2] + oz)
                    e = (min(p, q), max(p, q))
                    require(e not in edges_3x3x3, "Duplicate intra-tile bond in 3x3x3 tiling")
                    edges_3x3x3.add(e)
                for i, j, (da, db, dc) in inter:
                    p = (sites[i][0] + ox, sites[i][1] + oy, sites[i][2] + oz)
                    q = (sites[j][0] + (a + da) * Tx, sites[j][1] + (b + db) * Ty, sites[j][2] + (c + dc) * Tz)
                    require(sum((p[d] - q[d]) ** 2 for d in range(3)) == 2, "Inter-tile bond not NN!")
                    e = (min(p, q), max(p, q))
                    require(e not in edges_3x3x3, "Duplicate inter-tile bond in 3x3x3 tiling")
                    edges_3x3x3.add(e)

    deg = {p: 0 for p in sites}
    for p, q in edges_3x3x3:
        if p in deg:
            deg[p] += 1
        if q in deg:
            deg[q] += 1
    require(all(v == 6 for v in deg.values()), "Central tile site does not have exact pyrochlore degree 6")
    require(len(intra) + len(inter) == 3 * N, f"Bond count mismatch: {len(intra)}+{len(inter)} != {3*N}")

    inter_pairs = [(i, j) for (i, j, _) in inter]
    return N, sites, intra, inter_pairs


# ===== STAGE 3: UNTRUSTED DETERMINISTIC 2-SITE DMRG GENERATOR =====

def build_heisenberg_mpo(N, bonds):
    Sz = np.array([[0.5, 0.0], [0.0, -0.5]])
    Sp = np.array([[0.0, 1.0], [0.0, 0.0]])
    Sm = np.array([[0.0, 0.0], [1.0, 0.0]])
    I2 = np.eye(2)
    by_src = [[] for _ in range(N)]
    for i, j in bonds:
        by_src[i].append(j)
    cuts = [[i for i in range(c) if any(j >= c for j in by_src[i])] for c in range(N + 1)]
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
                if k in by_src[src]:
                    l0 = idx_L[src]
                    W[l0, 0] += Sz
                    W[l0 + 1, 0] += Sm
                    W[l0 + 2, 0] += Sp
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
                if k in by_src[src]:
                    W[l0, 1] += Sz
                    W[l0 + 1, 1] += Sm
                    W[l0 + 2, 1] += Sp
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


def _lanczos_min(matvec, v0, n_steps=8):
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


def init_hexagon_singlet_mps(N):
    """Exact ground state of a 6-site Heisenberg ring repeated N//6 times."""
    H6 = np.zeros((64, 64), dtype=np.float64)
    for i in range(6):
        j = (i + 1) % 6
        for b in range(64):
            si = (b >> (5 - i)) & 1
            sj = (b >> (5 - j)) & 1
            H6[b, b] += 0.25 if si == sj else -0.25
            if si != sj:
                H6[b, b ^ (1 << (5 - i)) ^ (1 << (5 - j))] += 0.5
    _, V = np.linalg.eigh(H6)
    rem = V[:, 0].reshape(1, 64)
    tensors = []
    dL = 1
    for _ in range(5):
        U, S, Vt = np.linalg.svd(rem.reshape(dL * 2, -1), full_matrices=False)
        keep = S > 1e-12
        dR = int(np.sum(keep))
        tensors.append(U[:, keep].reshape(dL, 2, dR))
        rem = S[keep, None] * Vt[keep, :]
        dL = dR
    tensors.append(rem.reshape(dL, 2, 1))
    return [T.copy() for _ in range(N // 6) for T in tensors]


def run_dmrg_candidate(N, intra, schedule):
    mps = init_hexagon_singlet_mps(N)
    mpo = build_heisenberg_mpo(N, intra)

    def apply_H2(v, Li, Wi, Wi1, Ri1, sh):
        t1 = np.tensordot(Li, v.reshape(sh), axes=(2, 0))
        t2 = np.tensordot(t1, Wi, axes=([1, 2], [0, 3]))
        t3 = np.tensordot(t2, Wi1, axes=([3, 1], [0, 3]))
        return np.tensordot(t3, Ri1, axes=([1, 3], [2, 1])).ravel()

    for chi_max, n_sweeps in schedule:
        for i in range(N - 1, 0, -1):
            dL, s, dR = mps[i].shape
            U, S, Vt = np.linalg.svd(mps[i].reshape(dL, s * dR), full_matrices=False)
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
                    th.ravel(), n_steps=8,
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
                    th.ravel(), n_steps=8,
                )
                U, S, Vt = np.linalg.svd(gs.reshape(sh[0] * sh[1], sh[2] * sh[3]), full_matrices=False)
                chi = min(chi_max, len(S))
                S = S[:chi] / np.linalg.norm(S[:chi])
                mps[i] = (U[:, :chi] * S[None, :]).reshape(sh[0], sh[1], chi)
                mps[i + 1] = Vt[:chi, :].reshape(chi, sh[2], sh[3])
                R[i] = _update_R(R[i + 1], mps[i + 1], mpo[i + 1])
                if i > 0:
                    L[i] = None

    # Left-canonicalize for tight certification error bounds
    for k in range(N - 1):
        dL, s, dR = mps[k].shape
        U, S, Vt = np.linalg.svd(mps[k].reshape(dL * s, dR), full_matrices=False)
        mps[k] = U.reshape(dL, s, -1)
        mps[k + 1] = np.tensordot(S[:, None] * Vt, mps[k + 1], axes=(1, 0))
    mps[N - 1] /= np.linalg.norm(mps[N - 1])
    return mps


# ===== STAGE 4: RIGOROUS HIGHAM THEOREMS 3.1 & 3.4 MPS VERIFIER =====

def certify_mps_energy(mps, intra, inter):
    u_iv = mp.iv.mpf(2) ** (-53)
    eta_min_iv = mp.iv.mpf(2) ** (-1074)
    N = len(mps)
    require(N >= 2, "Empty MPS")

    c_k = []
    frob_A = []
    for k in range(N):
        A = np.ascontiguousarray(mps[k], dtype=np.float64)
        require(A.ndim == 3 and A.shape[1] == 2, f"Invalid MPS shape at site {k}")
        dL, _, dR = A.shape
        if k == 0:
            require(dL == 1, "Left boundary bond dim must be 1")
        else:
            require(dL == mps[k - 1].shape[2], f"Bond dim mismatch at site {k}")
        if k == N - 1:
            require(dR == 1, "Right boundary bond dim must be 1")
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
        A = mps[k]
        dL, _, dR = A.shape
        fAs = (frob_A[k][0], frob_A[k][1])
        fX = frob_norm_iv(X_hat, u_iv, eta_min_iv)
        g_L = higham_gamma(dL, u_iv)
        if op_mode == "I":
            terms, op_norm = ((0, 0, 1.0), (1, 1, 1.0)), mp.mpf(1)
        elif op_mode == "Sz":
            terms, op_norm = ((0, 0, 0.5), (1, 1, -0.5)), mp.mpf('0.5')
        elif op_mode == "Sx":
            terms, op_norm = ((0, 1, 0.5), (1, 0, 0.5)), mp.mpf('0.5')
        elif op_mode == "iSy":
            terms, op_norm = ((0, 1, -0.5), (1, 0, 0.5)), mp.mpf('0.5')
        else:
            raise RuntimeError(f"Unknown op_mode: {op_mode}")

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
            P_scaled = coeff * P_hat
            term_mats.append(P_scaled)
            term_frobs.append(frob_norm_iv(P_scaled, u_iv, eta_min_iv))
            err_round_iv = err_round_iv + abs(coeff) * eps_P + mp.iv.mpf(dR * dR) * eta_min_iv

        Y_hat = term_mats[0] + term_mats[1]
        check_f64_finite_bounded(Y_hat, max_abs=1e50, label="step_L_Y")
        err_add_iv = u_iv * (term_frobs[0] + term_frobs[1]) + mp.iv.mpf(dR) * eta_min_iv
        return Y_hat, err_prop + iv_hi(err_round_iv + err_add_iv)

    def step_R_cert(Y_hat, eps_Y_1, k):
        A = mps[k]
        dL, _, dR = A.shape
        fAs = (frob_A[k][0], frob_A[k][1])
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
        return X_hat, err_prop + iv_hi(mp.iv.sqrt(dL) * (err_round_F_iv + err_add_F_iv))

    def inner_prod_cert(L_hat, eps_L_2, R_hat, eps_R_1):
        d = L_hat.shape[0]
        fL = frob_norm_iv(L_hat, u_iv, eta_min_iv)
        fR = frob_norm_iv(R_hat, u_iv, eta_min_iv)
        R1_hi = iv_hi(mp.iv.sqrt(d) * fR) + eps_R_1
        L2_hi = iv_hi(fL)
        n = d * d
        val_hat = float(np.sum(L_hat * R_hat, dtype=np.float64))
        require(np.isfinite(val_hat), "Non-finite inner product")
        g_np1 = higham_gamma(n + 1, u_iv)
        eps_dot = iv_hi(g_np1 * fL * fR + mp.iv.mpf(3 * n) * eta_min_iv)
        tot_err = eps_L_2 * R1_hi + L2_hi * eps_R_1 + eps_dot
        return mp.iv.mpf([mp.mpf(val_hat) - tot_err, mp.mpf(val_hat) + tot_err])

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

    # Single-site boundary spin expectations (<S_i^y> = 0 identically for real |psi>)
    bdy_sites = sorted({s for pair in inter for s in pair})
    sx_iv, sz_iv = {}, {}
    for k in bdy_sites:
        lx, elx = step_L_cert(L_hat[k], L_err[k], k, "Sx")
        sx_iv[k] = inner_prod_cert(lx, elx, R_hat[k + 1], R_err[k + 1]) / norm2_iv
        lz, elz = step_L_cert(L_hat[k], L_err[k], k, "Sz")
        sz_iv[k] = inner_prod_cert(lz, elz, R_hat[k + 1], R_err[k + 1]) / norm2_iv

    # Intra-tile two-site bond expectations
    e_intra_iv = mp.iv.mpf(0)
    by_i = {}
    for i, j in intra:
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
                    e_intra_iv = e_intra_iv + sgn * val_iv
                if k < max_j:
                    cur_hat, cur_err = step_L_cert(cur_hat, cur_err, k, "I")
    e_intra_iv = e_intra_iv / norm2_iv

    e_inter_iv = mp.iv.mpf(0)
    for i, j in inter:
        e_inter_iv = e_inter_iv + sx_iv[i] * sx_iv[j] + sz_iv[i] * sz_iv[j]

    return norm2_iv, e_intra_iv / mp.iv.mpf(N), e_inter_iv / mp.iv.mpf(N)


def main():
    mp.mp.dps = 30
    mp.iv.dps = 25

    verify_tetrahedron_lower_bound()
    print("# Stage 1: Exact rational LDL^T verified H_tet + (3/2)*I >= 0 => e_0 >= -3/4", file=sys.stderr)

    N, sites, intra, inter = build_and_verify_pyrochlore_tile()
    print(f"# Stage 2: Verified 32-hexagon pyrochlore tile (N={N}, intra={len(intra)}, inter={len(inter)})", file=sys.stderr)

    mps = run_dmrg_candidate(N, intra, DMRG_SCHEDULE)

    norm2_iv, e_intra_iv, e_inter_iv = certify_mps_energy(mps, intra, inter)
    e_tot_iv = e_intra_iv + e_inter_iv
    e_upper_frac = Fraction(E_UPPER_NUM, E_UPPER_DEN)
    e_upper_iv = iv_from_frac(e_upper_frac)

    print(f"# Certified <psi|psi> in [{fmt_directed(iv_lo(norm2_iv), 'down', 12)}, "
          f"{fmt_directed(iv_hi(norm2_iv), 'up', 12)}] (width={mp.nstr(mp.mpf(norm2_iv.delta), 4)})", file=sys.stderr)
    print(f"# Certified e_intra in [{fmt_directed(iv_lo(e_intra_iv), 'down', 10)}, "
          f"{fmt_directed(iv_hi(e_intra_iv), 'up', 10)}]", file=sys.stderr)
    print(f"# Certified e_inter in [{fmt_directed(iv_lo(e_inter_iv), 'down', 10)}, "
          f"{fmt_directed(iv_hi(e_inter_iv), 'up', 10)}]", file=sys.stderr)
    print(f"# Certified e_tot   in [{fmt_directed(iv_lo(e_tot_iv), 'down', 10)}, "
          f"{fmt_directed(iv_hi(e_tot_iv), 'up', 10)}] (width={mp.nstr(mp.mpf(e_tot_iv.delta), 4)})", file=sys.stderr)

    require(iv_hi(e_tot_iv) <= iv_lo(e_upper_iv),
            f"Failed to certify e_0 <= {E_UPPER_NUM}/{E_UPPER_DEN}: e_hi = {iv_hi(e_tot_iv)}")

    print(json.dumps({"interval": ["-3/4", f"{E_UPPER_NUM}/{E_UPPER_DEN}"]}))


if __name__ == "__main__":
    main()

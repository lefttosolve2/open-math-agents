#!/usr/bin/env python3
"""Certified kagome Heisenberg ground-state energy enclosure.

An exact reduced cluster certificate proves the lower endpoint. A NumPy
Lanczos proposal yields an integer spin-flip invariant tile state whose
Rayleigh quotient is checked in exact guarded integer arithmetic.
"""
import base64
from fractions import Fraction
import gc
import itertools
import json
import math
import sys
import time
import zlib
import os

os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'

import numpy as np

Q_DEN = 1200000
LAM0_NUM = 29866
LAM0_DEN = Q_DEN
EPS_SHIFT = 2.0
S_L = 1 << 17      # 131072
B_SPLIT = 1 << 15  # 32768
E_HI_NUM = -8463
E_HI_DEN = 20000

LB_B64 = (
    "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"
)

DELTAS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_kag(u, v):
    return not (u % 2 == 0 and v % 2 == 0)


def r2(u, v):
    return u * u + u * v + v * v


def rot60(u, v):
    return (-v, u + v)


def refl60(u, v):
    return (u + v, -v)


def p6m_canon_coords(word_coords):
    best = None
    for rf in (False, True):
        for k in range(6):
            pts = []
            for p1, p2 in word_coords:
                pair = []
                for u, v in (p1, p2):
                    x, y = refl60(u, v) if rf else (u, v)
                    for _ in range(k):
                        x, y = rot60(x, y)
                    pair.append((x, y))
                pts.append(pair)
            flat = [q for pair in pts for q in pair]
            for ax, ay in flat:
                sx, sy = 2 * (ax // 2), 2 * (ay // 2)
                shifted = tuple(sorted(tuple(sorted(((p[0] - sx, p[1] - sy) for p in pair))) for pair in pts))
                if best is None or shifted < best:
                    best = shifted
    return best


def build_c18_star3():
    all_s = [(u, v) for u in range(-5, 6) for v in range(-5, 6) if is_kag(u, v)]
    hex6 = [s for s in all_s if r2(*s) == 1]
    tips6 = [s for s in all_s if r2(*s) == 3]
    outer6 = []
    for u, v in [(2, -1), (-1, 2), (-1, -1)]:
        for du, dv in DELTAS:
            nb = (u + du, v + dv)
            if is_kag(*nb) and nb not in hex6 and nb not in tips6 and nb not in outer6:
                outer6.append(nb)
    sites = sorted(hex6 + tips6 + outer6)
    require(len(sites) == 18, "C18_star3 must have 18 sites")

    # Verify injective torus embedding for all L >= 8 (span in u,v is at most 5 < 2*8 = 16)
    du_max = max(a[0] - b[0] for a in sites for b in sites)
    dv_max = max(a[1] - b[1] for a in sites for b in sites)
    require(du_max == 5 and dv_max == 5, "Unexpected coordinate span on C18_star3")
    for L_test in (8, 9, 10):
        mod = 2 * L_test
        imgs = {(u % mod, v % mod) for u, v in sites}
        require(len(imgs) == 18, f"Torus wraparound collision at L={L_test}")

    mp_idx = {p: i for i, p in enumerate(sites)}
    r = tuple(mp_idx[(-u - v, u)] for u, v in sites)
    s0 = tuple(mp_idx[(v, u)] for u, v in sites)

    def comp(a, b):
        return tuple(a[b[i]] for i in range(18))

    auts = [tuple(range(18)), r, comp(r, r), s0, comp(r, s0), comp(comp(r, r), s0)]
    require(len(set(auts)) == 6, "D3 automorphisms must have order 6")
    return sites, auts


def decode_and_verify_p6m(sites, auts):
    raw_rows = json.loads(zlib.decompress(base64.b64decode(LB_B64)).decode("utf-8"))
    require(isinstance(raw_rows, list) and len(raw_rows) > 0, "Empty LB certificate")

    seen_d3 = set()
    p6m_sums = {}
    nn_pk = None
    weighted_orbs = []

    for row in raw_rows:
        require(len(row) >= 3 and len(row) % 2 == 1, "Malformed LB orbit row")
        nv = int(row[-1])
        require(nv != 0, "Zero weight stored in LB")
        w0 = tuple(sorted((int(row[2 * k]), int(row[2 * k + 1])) for k in range((len(row) - 1) // 2)))
        flat_sites = [x for pair in w0 for x in pair]
        require(all(0 <= x < 18 for x in flat_sites) and len(set(flat_sites)) == len(flat_sites), "Non-disjoint swap word")
        require(all(a < b for a, b in w0), "Unsorted pair in swap word")

        d3_set = set()
        for g in auts:
            d3_set.add(tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in w0)))
        oc = min(d3_set)
        require(oc not in seen_d3, "Duplicate D3 orbit in LB")
        seen_d3.add(oc)

        wc = tuple((sites[a], sites[b]) for a, b in oc)
        pk = p6m_canon_coords(wc)
        if len(pk) == 1:
            du, dv = pk[0][1][0] - pk[0][0][0], pk[0][1][1] - pk[0][0][1]
            if du * du + du * dv + dv * dv == 1:
                nn_pk = pk
        p6m_sums[pk] = p6m_sums.get(pk, Fraction(0)) + Fraction(nv * len(d3_set), Q_DEN)
        weighted_orbs.append((oc, len(d3_set), nv))

    require(nn_pk is not None, "Nearest-neighbour orbit missing")
    require(p6m_sums[nn_pk] == Fraction(1, 2), f"NN sum mismatch: {p6m_sums[nn_pk]}")
    for pk, s in p6m_sums.items():
        if pk != nn_pk:
            require(s == 0, f"Non-zero p6m cancellation residual {s} on {pk}")
    return weighted_orbs


def build_exact_d3z2_bases(auts):
    N = 18
    states = np.fromiter((sum(1 << b for b in c) for c in itertools.combinations(range(N), N // 2)),
                         dtype=np.int32, count=math.comb(N, N // 2))
    states.sort()
    D = len(states)
    require(D == 48620, "Unexpected Sz=0 dimension")
    s2i = np.full(1 << N, -1, dtype=np.int32)
    s2i[states] = np.arange(D, dtype=np.int32)
    maskN = (1 << N) - 1

    def apply_perm(st_arr, g):
        out = np.zeros_like(st_arr)
        for i in range(N):
            out |= ((st_arr >> i) & 1) << g[i]
        return out

    g_map = np.zeros((6, D), dtype=np.int32)
    for k, g in enumerate(auts):
        g_map[k] = s2i[apply_perm(states, g)]
    tau_map = s2i[states ^ maskN]

    visited = np.zeros(D, dtype=bool)
    block_names = ["A1+", "A1-", "A2+", "A2-", "E1+", "E1-"]
    blk_cols = {nm: [] for nm in block_names}

    def gs_int(vecs):
        basis, norms = [], []
        for v in vecs:
            cur = dict(v)
            for b, nb in zip(basis, norms):
                dot = sum(cur.get(idx, 0) * val for idx, val in b.items())
                if dot != 0:
                    nc = {}
                    for idx in set(cur.keys()) | set(b.keys()):
                        val = nb * cur.get(idx, 0) - dot * b.get(idx, 0)
                        if val != 0:
                            nc[idx] = val
                    cur = nc
            cur = {k: val for k, val in cur.items() if val != 0}
            if cur:
                g = math.gcd(*cur.values())
                cur = {k: val // g for k, val in cur.items()}
                fk = min(cur.keys())
                if cur[fk] < 0:
                    cur = {k: -val for k, val in cur.items()}
                basis.append(cur)
                norms.append(sum(val * val for val in cur.values()))
        # Verify exact mutual orthogonality of orbit columns
        for i in range(len(basis)):
            for j in range(i + 1, len(basis)):
                dot = sum(basis[i].get(idx, 0) * val for idx, val in basis[j].items())
                require(dot == 0, "Non-orthogonal basis columns")
        return basis, norms

    for st0 in range(D):
        if visited[st0]:
            continue
        for k in range(6):
            sk = int(g_map[k, st0])
            visited[sk] = True
            visited[int(tau_map[sk])] = True

        def bv(seed_st, tsgn, g_coeffs):
            d = {}
            for k, c in g_coeffs:
                s = int(g_map[k, seed_st])
                d[s] = d.get(s, 0) + c
                ts = int(tau_map[s])
                d[ts] = d.get(ts, 0) + tsgn * c
            return {k: v for k, v in d.items() if v != 0}

        for tsgn, tnm in [(+1, "+"), (-1, "-")]:
            for nm_base, coeffs in [("A1", [(k, 1) for k in range(6)]),
                                    ("A2", [(k, 1 if k < 3 else -1) for k in range(6)])]:
                b, nrm = gs_int([bv(st0, tsgn, coeffs)])
                for vec, nr in zip(b, nrm):
                    blk_cols[nm_base + tnm].append((vec, nr))
            e1_seeds = [bv(int(g_map[j, st0]), tsgn, [(0, 2), (1, -1), (2, -1), (3, 2), (4, -1), (5, -1)])
                        for j in (0, 1, 2)]
            b, nrm = gs_int(e1_seeds)
            for vec, nr in zip(b, nrm):
                blk_cols["E1" + tnm].append((vec, nr))

    # Verify total dimension count and exact symmetry eigenvalues / Schur relations on U_b!
    total_dim = sum((2 if nm.startswith("E1") else 1) * len(blk_cols[nm]) for nm in block_names)
    require(total_dim == D, f"Dimension sum {total_dim} != {D}")

    g1, g2, s0_m = g_map[1], g_map[2], g_map[3]
    blocks = []
    for nm in block_names:
        cols = blk_cols[nm]
        d = len(cols)
        norm2 = np.array([nr for _, nr in cols], dtype=np.int64)
        max_k = max(len(v) for v, _ in cols)
        scols = np.zeros((d, max_k), dtype=np.int32)
        svals = np.zeros((d, max_k), dtype=np.int64)
        tsgn = 1 if nm.endswith("+") else -1
        for ci, (vec, nr) in enumerate(cols):
            require(nr > 0, "Non-positive norm squared")
            # Exact spin-flip check: U_tau u == tsgn * u
            # Exact D3 projector / Schur checks:
            for st, val in vec.items():
                require(vec.get(int(tau_map[st]), 0) == tsgn * val, f"Tau symmetry failed in {nm}")
                if nm.startswith("A1"):
                    require(vec.get(int(g1[st]), 0) == val and vec.get(int(s0_m[st]), 0) == val, "A1 symmetry failed")
                elif nm.startswith("A2"):
                    require(vec.get(int(g1[st]), 0) == val and vec.get(int(s0_m[st]), 0) == -val, "A2 symmetry failed")
                else:
                    # E1: s0(u) == u and (I + r + r2) u == 0
                    require(vec.get(int(s0_m[st]), 0) == val, "E1 reflection symmetry failed")
                    require(val + vec.get(int(g1[st]), 0) + vec.get(int(g2[st]), 0) == 0, "E1 trace-zero failed")
            for k, (st, val) in enumerate(vec.items()):
                scols[ci, k] = st
                svals[ci, k] = val

        # Build row-major (D, 2) for fast exact int32 assembly
        rc = np.full((D, 2), -1, dtype=np.int32)
        rv = np.zeros((D, 2), dtype=np.int64)
        rcnt = np.zeros(D, dtype=np.int32)
        for ci, (vec, _) in enumerate(cols):
            for st, val in vec.items():
                k = rcnt[st]
                require(k < 2, "Row multiplicity > 2")
                rc[st, k] = ci
                rv[st, k] = val
                rcnt[st] = k + 1

        # For E1 blocks, build W = (U_r - U_r2) U and verify exact integer intertwiner identities:
        # W^T U == 0 and W^T W == 3 * diag(norm2) and s0(W) == -W!
        W_data = None
        if nm.startswith("E1"):
            W_rc = np.full((D, 4), -1, dtype=np.int32)
            W_rv = np.zeros((D, 4), dtype=np.int64)
            for k in range(2):
                W_rc[:, k] = rc[g2, k]; W_rv[:, k] = rv[g2, k]
                W_rc[:, k + 2] = rc[g1, k]; W_rv[:, k + 2] = -rv[g1, k]
            # Verify column-by-column in sparse dict
            for ci, (vec, nr) in enumerate(cols):
                wvec = {}
                for st, val in vec.items():
                    s_p, s_m = int(g1[st]), int(g2[st])
                    wvec[s_p] = wvec.get(s_p, 0) + val
                    wvec[s_m] = wvec.get(s_m, 0) - val
                wvec = {s: v for s, v in wvec.items() if v != 0}
                for st, wv in wvec.items():
                    require(wvec.get(int(s0_m[st]), 0) == -wv, "W anti-reflection failed")
                require(sum(wv * wv for wv in wvec.values()) == 3 * nr, "W norm failed")
                require(sum(vec.get(st, 0) * wv for st, wv in wvec.items()) == 0, "W^T U != 0")
            W_data = (W_rc, W_rv)

        blocks.append((nm, d, norm2, rc, rv, W_data))
    return states, s2i, blocks


def cholesky_inplace(M, bs=256):
    n = M.shape[0]
    for j0 in range(0, n, bs):
        j1 = min(n, j0 + bs)
        b = j1 - j0
        for k in range(j0, j1):
            d = M[k, k]
            if d <= 0.0:
                raise ValueError(f"Non-positive Cholesky pivot at {k}: {d}")
            s = math.sqrt(d)
            M[k, k] = s
            if k + 1 < j1:
                M[k + 1:j1, k] /= s
                v = M[k + 1:j1, k]
                M[k + 1:j1, k + 1:j1] -= np.outer(v, v)
        if j1 < n:
            Ljj = M[j0:j1, j0:j1]
            P = M[j1:n, j0:j1]
            for k in range(b):
                P[:, k] /= Ljj[k, k]
                if k + 1 < b:
                    P[:, k + 1:] -= np.outer(P[:, k], Ljj[k + 1:, k])
            # Update lower triangle in 512-row strips to avoid 524 MB temporary P @ P.T
            for r0 in range(j1, n, 512):
                r1 = min(n, r0 + 512)
                M[r0:r1, j1:r1] -= P[r0 - j1:r1 - j1, :] @ P[:r1 - j1, :].T
    for r0 in range(0, n, bs):
        r1 = min(n, r0 + bs)
        for c in range(r0, r1):
            M[c, c + 1:r1] = 0.0
        if r1 < n:
            M[r0:r1, r1:n] = 0.0


def certify_lower_bound(sites, auts, weighted_orbs):
    states, s2i, blocks = build_exact_d3z2_bases(auts)
    D = len(states)
    require((Q_DEN * LAM0_NUM) % LAM0_DEN == 0, "LAM0 not commensurate with Q_DEN")
    lam0_q = (Q_DEN * LAM0_NUM) // LAM0_DEN
    sum_abs_c = sum(abs(nv) * orb_sz for _, orb_sz, nv in weighted_orbs)

    # Precompute only 153 pair swap permutations (~15 MB instead of ~490 MB)
    pair_p = {}
    for i in range(18):
        bi = np.int32(1 << i)
        for j in range(i + 1, 18):
            bj = np.int32(1 << j)
            st = states.copy()
            diff = ((st & bi) != 0) ^ ((st & bj) != 0)
            st[diff] ^= (bi | bj)
            pair_p[(i, j)] = s2i[st].astype(np.uint16)

    # Certify largest blocks first to stay strictly under 1.25 GB peak RSS
    for nm, d, norm2, rc, rv, W_data in sorted(blocks, key=lambda b: -b[1]):
        t0 = time.time()
        is_2d = nm.startswith("E1")
        mult6 = 6 if is_2d else 1
        norm2_max = int(np.max(norm2))
        int32_bound = mult6 * norm2_max * (sum_abs_c + abs(lam0_q))
        require(int32_bound < (1 << 31) - 1, f"A priori int32 bound {int32_bound} overflowed")

        # Assemble exact int32 matrix A (6 * A_b for E1, A_b for A1/A2)
        A32 = np.zeros((d, d), dtype=np.int32)
        Aflat = A32.ravel()

        def accum_basis(rc_in, rv_in, kmax, scale_m):
            r_lists = []
            for k in range(kmax):
                idx = np.where(rc_in[:, k] >= 0)[0]
                if len(idx) > 0:
                    r_lists.append((idx, rc_in[idx, k].astype(np.int64) * d, rv_in[idx, k].astype(np.int32)))
            for oc, orb_sz, nv in weighted_orbs:
                p = np.arange(D, dtype=np.uint16)
                for pair in oc:
                    p = pair_p[pair][p]
                sc = np.int32(scale_m * nv * orb_sz)
                for idx, col_mul_d, val_in in r_lists:
                    sp = p[idx]
                    for ko in range(kmax):
                        co = rc_in[sp, ko]
                        m = co >= 0
                        if np.any(m):
                            np.add.at(Aflat, co[m].astype(np.int64) + col_mul_d[m],
                                      sc * val_in[m] * rv_in[sp[m], ko].astype(np.int32))

        if not is_2d:
            accum_basis(rc, rv, 2, 1)
        else:
            accum_basis(rc, rv, 2, 3)
            accum_basis(W_data[0], W_data[1], 4, 1)

        Aflat[::d + 1] -= np.int32(mult6 * lam0_q) * norm2.astype(np.int32)
        max_A = 0
        for r0 in range(0, d, 512):
            r1 = min(d, r0 + 512)
            require(np.array_equal(A32[r0:r1, :], A32[:, r0:r1].T), f"Asymmetry in {nm}")
            ms = int(np.max(np.abs(A32[r0:r1, :])))
            if ms > max_A:
                max_A = ms
        t1 = time.time()

        # Untrusted in-place float64 Cholesky witness (M_f freed immediately after slicing to int16!)
        # 1D blocks have >= +20 headroom per unit, so shift 12.0 matches 2D scale cleanly!
        M_f = A32.astype(np.float64)
        shift_val = 12.0
        M_f.ravel()[::d + 1] -= shift_val * norm2.astype(np.float64)
        cholesky_inplace(M_f, bs=256)

        L0 = np.empty((d, d), dtype=np.int16)
        L1 = np.empty((d, d), dtype=np.int16)
        max_L0 = 0
        max_L1 = 0
        min_Ldiag = 10 ** 18
        for r0 in range(0, d, 512):
            r1 = min(d, r0 + 512)
            Ls = np.rint(M_f[r0:r1, :] * float(S_L)).astype(np.int64)
            for k in range(r0, r1):
                dv = int(Ls[k - r0, k])
                if dv < min_Ldiag:
                    min_Ldiag = dv
            s1 = np.floor_divide(Ls + (B_SPLIT // 2), B_SPLIT)
            s0 = Ls - s1 * B_SPLIT
            m0 = int(np.max(np.abs(s0)))
            m1 = int(np.max(np.abs(s1)))
            max_L0 = max(max_L0, m0)
            max_L1 = max(max_L1, m1)
            require(m0 < 32767 and m1 < 32767, f"int16 slice overflow in {nm}: {m0}, {m1}")
            L0[r0:r1, :] = s0.astype(np.int16)
            L1[r0:r1, :] = s1.astype(np.int16)
            if r1 < d:
                require(not np.any(L0[r0:r1, r1:]) and not np.any(L1[r0:r1, r1:]), "Non-triangular L")
        del M_f
        gc.collect()
        require(min_Ldiag > 0, f"Non-positive diagonal in L for {nm}")
        t2 = time.time()

        # Bit-exact Ozaki IEEE-754 (< 2^52) and int64 (< 2^62) non-overflow checks
        max_L = max(max_L0, max_L1)
        require(d * max_L * max_L < (1 << 52), f"Ozaki float64 exactness bound violated in {nm}")
        max_n2_0 = max(int(np.max(np.sum(L0[r0:min(d, r0 + 512), :min(d, r0 + 512)].astype(np.int64) ** 2, axis=1)))
                       for r0 in range(0, d, 512))
        max_n2_1 = max(int(np.max(np.sum(L1[r0:min(d, r0 + 512), :min(d, r0 + 512)].astype(np.int64) ** 2, axis=1)))
                       for r0 in range(0, d, 512))
        S2 = np.int64(S_L) * np.int64(S_L)
        B64 = np.int64(B_SPLIT)
        B2 = B64 * B64
        max_prod_bound = max_n2_0 + 2 * B_SPLIT * (math.isqrt(max_n2_0 * max_n2_1) + 1) + (B_SPLIT * B_SPLIT) * max_n2_1
        require(max_prod_bound + int(S2) * max_A < (1 << 62), f"int64 residual overflow risk in {nm}")

        row_diag = np.zeros(d, dtype=np.int64)
        row_abs = np.zeros(d, dtype=np.int64)
        for r0 in range(0, d, 512):
            r1 = min(d, r0 + 512)
            L0rf = L0[r0:r1, :r1].astype(np.float64)
            L1rf = L1[r0:r1, :r1].astype(np.float64)
            for c0 in range(0, r0 + 1, 512):
                c1 = min(d, c0 + 512)
                L0c = L0[c0:c1, :c1].astype(np.float64)
                L1c = L1[c0:c1, :c1].astype(np.float64)
                with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
                    f00 = L0rf[:, :c1] @ L0c.T
                    f01 = L0rf[:, :c1] @ L1c.T
                    f10 = L1rf[:, :c1] @ L0c.T
                    f11 = L1rf[:, :c1] @ L1c.T
                for fmat in (f00, f01, f10, f11):
                    require(bool(np.isfinite(fmat).all()) and np.array_equal(fmat, np.rint(fmat)),
                            f"Non-integer Ozaki tile in {nm}")
                prod = (f00.astype(np.int64)
                        + B64 * (f01.astype(np.int64) + f10.astype(np.int64))
                        + B2 * f11.astype(np.int64))
                R = S2 * A32[r0:r1, c0:c1].astype(np.int64) - prod
                aR = np.abs(R)
                row_abs[r0:r1] += np.sum(aR, axis=1)
                if c0 < r0:
                    row_abs[c0:c1] += np.sum(aR, axis=0)
                else:
                    row_diag[r0:r1] = np.diag(R)
        require(int(np.max(row_abs)) < (1 << 61), f"row_abs near int64 limit in {nm}")
        min_gersh = int(np.min(row_diag - (row_abs - np.abs(row_diag))))
        require(min_gersh > 0, f"Gershgorin dominance failed for {nm}: {min_gersh}")
        print(f"[LB {nm:3s}] d={d:4d} asm={t1-t0:.1f}s chol={t2-t1:.1f}s ozaki={time.time()-t2:.1f}s min_gersh={min_gersh}",
              file=sys.stderr, flush=True)
        del A32, L0, L1
        gc.collect()


TILE_SITES = [(-6, 1), (-5, 0), (-5, 1), (-4, -1), (-4, 1), (-3, -2),
              (-3, -1), (-3, 0), (-3, 1), (-2, -3), (-2, -1), (-2, 1),
              (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1),
              (0, -3), (0, -1), (1, -4), (1, -3), (1, -2), (1, -1)]


def certify_upper_bound():
    # Tile translations in cell coordinates are (8, 0) and (2, 1).
    # At fixed sublattice parity, the quotient class is m - 2*n modulo 8.
    n_sites = len(TILE_SITES)
    residues = {((u//2-2*(v//2))%8, u%2, v%2)
                for u,v in TILE_SITES if is_kag(u,v)}
    require(n_sites == len(residues) == 24, "Invalid translation fundamental domain")
    lookup = {p: i for i,p in enumerate(TILE_SITES)}
    edges = [(i, lookup[u+du,v+dv])
             for i,(u,v) in enumerate(TILE_SITES) for du,dv in ((1,0),(0,1),(1,-1))
             if (u+du,v+dv) in lookup]
    require(len(edges) == 38, "Unexpected tile bond count")

    # Basis representatives have the top bit clear, with 12 occupied bits.
    # Each component gives the same amplitude to the complement on the full tile.
    mask = (1 << n_sites)-1
    raw = np.arange(1 << (n_sites-1),dtype=np.uint32)
    bit_count = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    weight = bit_count[raw&255] + bit_count[(raw>>8)&255] + bit_count[raw>>16]
    states = raw[weight == n_sites//2]
    del raw,weight
    size = len(states)
    require(size == math.comb(23,12), "Wrong magnetization sector")
    index = np.full(1 << (n_sites-1), -1, dtype=np.int32)
    index[states] = np.arange(size,dtype=np.int32)
    moves = []
    diagonal = np.zeros(size,dtype=np.int16)
    for i,j in edges:
        differing = ((states>>i)^(states>>j))&1
        diagonal += 1 - 2*differing.astype(np.int16)
        switched = states ^ (differing*((1<<i)|(1<<j)))
        partner = index[np.minimum(switched,switched^mask)]
        require(bool(np.all(partner>=0)), "Swap left the magnetization sector")
        partner[differing==0] = size
        moves.append(partner)
    del index,states

    # Floating-point Lanczos only proposes an integer vector. The exact
    # evaluator below checks its norm and Rayleigh quotient independently.
    padded = np.zeros(size+1,dtype=np.float64)
    order = 100
    basis = np.empty((order,size),dtype=np.float64)
    tridiagonal = np.zeros((order,order),dtype=np.float64)
    initial = np.random.default_rng(93).standard_normal(size)
    basis[0] = initial / np.linalg.norm(initial)
    beta = 0.0
    for i in range(order):
        v = basis[i]
        padded[:-1] = v
        y = diagonal*v
        for partner in moves:
            y += 2*padded[partner]
        if i:
            y -= beta*basis[i-1]
        alpha = float(v@y)
        tridiagonal[i,i] = alpha
        if i+1 < order:
            y -= alpha*v
            beta = float(np.linalg.norm(y))
            require(math.isfinite(beta) and beta>0, "Lanczos proposal broke down")
            tridiagonal[i,i+1] = tridiagonal[i+1,i] = beta
            basis[i+1] = y/beta
    _,vectors = np.linalg.eigh(tridiagonal)
    proposal = vectors[:,0]@basis
    del basis,padded
    max_amp = float(np.max(np.abs(proposal)))
    require(math.isfinite(max_amp) and max_amp>0, "Empty Lanczos proposal")
    cap = 100000
    coeff = np.rint(proposal*(cap/max_amp)).astype(np.int64)
    require(bool(np.all((coeff>=-cap)&(coeff<=cap))), "Integer coefficient exceeded bound")
    require(3*len(edges)*size*cap**2 < (1<<63), "Rayleigh evaluation could overflow")
    norm = int(coeff@coeff)
    require(norm>0, "Zero integer norm")
    amplitudes = np.append(coeff,np.int64(0))
    score = int(coeff@(diagonal*coeff))
    for partner in moves:
        score += 2*int(coeff@amplitudes[partner])
    upper = Fraction(score,4*n_sites*norm)
    require(upper<=Fraction(E_HI_NUM,E_HI_DEN), f"Upper endpoint not reproduced: {upper}")
    print(f"[UB] Exact energy per site {upper} ({float(upper):.9f})",
          file=sys.stderr,flush=True)


    return upper


def main():
    t0 = time.time()
    sites, auts = build_c18_star3()
    weighted_orbs = decode_and_verify_p6m(sites, auts)
    upper = certify_upper_bound()
    certify_lower_bound(sites, auts, weighted_orbs)

    e_lo = 2 * Fraction(LAM0_NUM, LAM0_DEN) - Fraction(1, 2)
    e_lo_str = f"{e_lo.numerator}/{e_lo.denominator}"
    e_hi_str = str(upper)
    print(f"[done] Certified e_0 in [{e_lo_str}, {e_hi_str}] in {time.time()-t0:.2f}s.",
          file=sys.stderr, flush=True)
    print(json.dumps({"interval": [e_lo_str, e_hi_str]}))


if __name__ == "__main__":
    main()

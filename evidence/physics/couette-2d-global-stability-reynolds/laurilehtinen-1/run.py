"""
Rigorous infinite-dimensional Lyapunov stability certificate for 2D plane Couette flow
at streamwise period L = 1659/1000, proving global L^2 stability for all 0 < Re <= 310
(hence kappa(1659/1000) = 1 / Re_G(1659/1000) in [0, 1/310]).

Self-contained verifier using ONLY Python 3.12 stdlib + numpy + mpmath.
All diagnostics print to stderr; last non-empty stdout line is strictly
  {"interval": ["0", "1/310"]}
"""
import itertools
import json
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from mpmath import iv, mp

iv.dps = 40
mp.dps = 40

L_FRAC = F(1659, 1000)
PI_IV = iv.pi
ALPHA_IV = (iv.mpf(2000) * PI_IV) / iv.mpf(1659)
ZERO_IV = iv.mpf(0)
ONE_IV = iv.mpf(1)
HALF_IV = iv.mpf(1) / iv.mpf(2)


def iv_from_frac(q):
    if isinstance(q, int):
        return iv.mpf(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_sqrt_upper(x_iv):
    """Guaranteed upper-bound mpmath.iv interval enclosing sqrt(x) for x_iv >= 0."""
    if x_iv.a < 0:
        raise ArithmeticError(f"Negative argument to iv_sqrt: {x_iv}")
    return iv.sqrt(x_iv)


# ---------------------------------------------------------------------------
# 1. Exact rational Legendre polynomials, primitives, and moments
# ---------------------------------------------------------------------------
@lru_cache(None)
def leg_poly(n):
    """Exact Fraction monomial coefficients of P_n(z)."""
    if n == 0:
        return (F(1),)
    if n == 1:
        return (F(0), F(1))
    p1 = leg_poly(n - 1)
    p2 = leg_poly(n - 2)
    out = [F(0)] + [c * F(2 * n - 1, n) for c in p1]
    for j, c in enumerate(p2):
        out[j] -= F(n - 1, n) * c
    return tuple(out)


@lru_cache(None)
def prim_leg(n, r):
    """Exact Fraction dict {m: coeff} of I^r P_n(2y) = sum coeff * P_m(2y), I = int_{-1/2}^y."""
    if r == 0:
        return ((n, F(1)),)
    prev = prim_leg(n, r - 1)
    acc = {}
    for j, c in prev:
        if j < 1:
            raise ArithmeticError("Primitive applied to P_0")
        d = F(1, 2 * (2 * j + 1))
        acc[j + 1] = acc.get(j + 1, F(0)) + c * d
        acc[j - 1] = acc.get(j - 1, F(0)) - c * d
    return tuple((m, c) for m, c in sorted(acc.items()) if c != 0)


@lru_cache(None)
def zmul_leg(n, r, d):
    """Exact Fraction tuple ((m, c), ...) of z^d * (I^r P_n)(2y) in Legendre basis."""
    if d == 0:
        return prim_leg(n, r)
    prev = zmul_leg(n, r, d - 1)
    acc = {}
    for j, c in prev:
        # z P_j = ((j+1)/(2j+1)) P_{j+1} + (j/(2j+1)) P_{j-1}
        acc[j + 1] = acc.get(j + 1, F(0)) + c * F(j + 1, 2 * j + 1)
        if j > 0:
            acc[j - 1] = acc.get(j - 1, F(0)) + c * F(j, 2 * j + 1)
    return tuple((m, c) for m, c in sorted(acc.items()) if c != 0)


@lru_cache(None)
def moment_frac(i, r, j, t, d=0):
    """Exact Fraction int_{-1/2}^{1/2} (I^r P_i)(2y) * (2y)^d * (I^t P_j)(2y) dy."""
    a = dict(zmul_leg(i, r, d))
    tot = F(0)
    for m, c in prim_leg(j, t):
        am = a.get(m)
        if am is not None:
            tot += am * c / F(2 * m + 1)
    return tot


@lru_cache(None)
def moment_proj_frac(i, r, j, t, cut):
    """Exact Fraction int_{-1/2}^{1/2} (Pi_{<cut} I^r P_i) * (Pi_{<cut} I^t P_j) dy."""
    a = dict(prim_leg(i, r))
    tot = F(0)
    for m, c in prim_leg(j, t):
        if m < cut:
            am = a.get(m)
            if am is not None:
                tot += am * c / F(2 * m + 1)
    return tot


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [F(0)] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_deriv_y(p):
    """d/dy of polynomial p(2y) = sum p[j] (2y)^j -> 2 * d/dz."""
    if len(p) <= 1:
        return [F(0)]
    return [F(2 * j) * p[j] for j in range(1, len(p))]


def leg_combo_to_monomial(terms):
    """Convert list of (n, r, coeff_F) representing sum coeff * I^r P_n(2y) to monomial coeffs in z=2y."""
    out = [F(0)]
    for n, r, c in terms:
        if c == 0:
            continue
        for m, cm in prim_leg(n, r):
            lm = leg_poly(m)
            if len(lm) > len(out):
                out.extend([F(0)] * (len(lm) - len(out)))
            for j, cj in enumerate(lm):
                out[j] += c * cm * cj
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_norm2_frac(p):
    """Exact Fraction int_{-1/2}^{1/2} p(2y)^2 dy = (1/2) int_{-1}^1 p(z)^2 dz."""
    tot = F(0)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(p):
            if b != 0 and (i + j) % 2 == 0:
                tot += a * b / F(i + j + 1)
    return tot


def poly_ip_frac(p, q):
    """Exact Fraction int_{-1/2}^{1/2} p(2y) q(2y) dy."""
    tot = F(0)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0 and (i + j) % 2 == 0:
                tot += a * b / F(i + j + 1)
    return tot


def iv_horner(poly_iv, x_iv):
    res = ZERO_IV
    for c in reversed(poly_iv):
        res = res * x_iv + c
    return res


def iv_sup_abs_poly(poly_iv, n_sub=512):
    """Rigorous mpmath.iv upper bound on sup_{z in [-1, 1]} |p(z)|."""
    mx = mp.mpf(0)
    for j in range(n_sub):
        lo = iv.mpf(2 * j - n_sub) / iv.mpf(n_sub)
        hi = iv.mpf(2 * j + 2 - n_sub) / iv.mpf(n_sub)
        z_iv = iv.mpf([lo.a, hi.b])
        val = iv_horner(poly_iv, z_iv)
        b = max(abs(val.a), abs(val.b))
        if b > mx:
            mx = b
    return iv.mpf([mx, mx])


# ---------------------------------------------------------------------------
# 2. Exact Fraction Outer Polytope Construction + Self-Proof
# ---------------------------------------------------------------------------
def solve_frac_linear(A, b):
    """Exact Fraction Gaussian elimination for small d x d system A x = b; returns tuple or None if singular."""
    d = len(b)
    M = [list(A[i]) + [b[i]] for i in range(d)]
    for col in range(d):
        piv = None
        for r in range(col, d):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, d + 1):
            M[col][j] /= pv
        for r in range(d):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, d + 1):
                    M[r][j] -= fac * M[col][j]
    return tuple(M[i][d] for i in range(d))


def verify_and_build_polytope_frac(active_0, active_1, active_2):
    """
    Construct and PROVE in exact Fraction arithmetic an outer polytope V of
      {sum_{j in active} x_j^2 <= 1, x1 >= 0, x2i >= 0}.
    Every bounding half-space (n, c) (except x1 >= 0, x2i >= 0) is strictly verified to satisfy
    c > 0 and c^2 >= sum_j n_j^2 in exact Fraction, guaranteeing the quarter-ball lies inside conv(V)!
    Returns list of 4-tuples (x0, x1, x2r, x2i) of exact Fractions.
    """
    if not active_0 and not active_1 and not active_2:
        return [(F(0), F(0), F(0), F(0))]
    if active_1 and not active_0 and not active_2:
        return [(F(0), F(1), F(0), F(0))]
    if active_0 and not active_1 and not active_2:
        return [(F(-1), F(0), F(0), F(0)), (F(1), F(0), F(0), F(0))]

    def build_from_halfspaces(d, hs_list, nonneg_axes):
        # Verify EVERY tangent half-space (n, c) has c > 0 and c^2 >= ||n||_2^2!
        all_hs = []
        for n_vec, c in hs_list:
            n_sq = sum(v * v for v in n_vec)
            if not (c > 0 and c * c >= n_sq):
                raise ArithmeticError(f"Half-space not outer tangent: n={n_vec}, c={c}")
            all_hs.append((tuple(n_vec), c))
        for ax in nonneg_axes:
            nv = [F(0)] * d
            nv[ax] = F(-1)
            all_hs.append((tuple(nv), F(0)))
        # Enumerate exact vertices via d-subsets of halfspaces
        verts = []
        seen = set()
        for comb in itertools.combinations(range(len(all_hs)), d):
            A = [all_hs[idx][0] for idx in comb]
            b = [all_hs[idx][1] for idx in comb]
            pt = solve_frac_linear(A, b)
            if pt is None or pt in seen:
                continue
            # Check feasibility against ALL halfspaces
            ok = True
            for n_vec, c in all_hs:
                if sum(n_vec[k] * pt[k] for k in range(d)) > c:
                    ok = False
                    break
            if ok:
                seen.add(pt)
                verts.append(pt)
        if not verts:
            raise ArithmeticError("Empty polytope")
        return verts

    # 2D half-disk (12-gon: 13 tangent lines at angles k*pi/12 -> max norm ~1.0086!)
    # Exact rational approximations (n_x, n_y, c) with c^2 >= n_x^2 + n_y^2:
    # Angles 0, 15, 30, 45, 60, 75, 90, 105, 120, 135, 150, 165, 180 deg!
    def half_disk_2d():
        # Exact rational normal vectors (a, b) with integer norm bound c: ceil_sqrt(a^2+b^2)!
        # (1,0)->1; (966,259)->1001; (866,500)->1000; (707,707)->1000; (500,866)->1000; (259,966)->1001; (0,1)->1
        # Check: 966^2+259^2 = 933156+67081 = 1000237 <= 1001^2 = 1002001!
        #        866^2+500^2 = 749956+250000 = 999956 <= 1000^2!
        #        707^2+707^2 = 999698 <= 1000^2!
        pairs = [
            (F(1), F(0), F(1)),
            (F(966), F(259), F(1001)),
            (F(866), F(500), F(1000)),
            (F(707), F(707), F(1000)),
            (F(500), F(866), F(1000)),
            (F(259), F(966), F(1001)),
            (F(0), F(1), F(1)),
            (F(-259), F(966), F(1001)),
            (F(-500), F(866), F(1000)),
            (F(-707), F(707), F(1000)),
            (F(-866), F(500), F(1000)),
            (F(-966), F(259), F(1001)),
            (F(-1), F(0), F(1)),
        ]
        hs = [((a, b), c) for a, b, c in pairs]
        return build_from_halfspaces(2, hs, nonneg_axes=[1])

    if active_0 and active_1 and not active_2:
        return [(p[0], p[1], F(0), F(0)) for p in half_disk_2d()]
    if not active_0 and not active_1 and active_2:
        return [(F(0), F(0), p[0], p[1]) for p in half_disk_2d()]

    # 3D quarter-ball (x1, x2r, x2i) with x1>=0, x2i>=0 -> exact 11 tangent facets (22 verts, norm <= 1.13!)
    s2 = F(1415, 1000)  # 1.415^2 = 2.002225 > 2
    s3 = F(1733, 1000)  # 1.733^2 = 3.003289 > 3
    if not active_0 and active_1 and active_2:
        hs3 = [
            ((F(1), F(0), F(0)), F(1)),
            ((F(0), F(1), F(0)), F(1)),
            ((F(0), F(-1), F(0)), F(1)),
            ((F(0), F(0), F(1)), F(1)),
            ((F(1), F(1), F(0)), s2),
            ((F(1), F(-1), F(0)), s2),
            ((F(1), F(0), F(1)), s2),
            ((F(0), F(1), F(1)), s2),
            ((F(0), F(-1), F(1)), s2),
            ((F(1), F(1), F(1)), s3),
            ((F(1), F(-1), F(1)), s3),
        ]
        return [(F(0), p[0], p[1], p[2]) for p in build_from_halfspaces(3, hs3, nonneg_axes=[0, 2])]

    # 4D quarter-ball (x0, x1, x2r, x2i) with x1>=0, x2i>=0 -> exact 24-cell + 7 axis-pair cuts (62 verts, self-proved!)
    hs4 = [
        ((F(1), F(0), F(0), F(0)), F(1)),
        ((F(-1), F(0), F(0), F(0)), F(1)),
        ((F(0), F(1), F(0), F(0)), F(1)),
        ((F(0), F(0), F(1), F(0)), F(1)),
        ((F(0), F(0), F(-1), F(0)), F(1)),
        ((F(0), F(0), F(0), F(1)), F(1)),
        ((F(1), F(1), F(0), F(0)), s2),
        ((F(-1), F(1), F(0), F(0)), s2),
        ((F(0), F(1), F(1), F(0)), s2),
        ((F(0), F(1), F(-1), F(0)), s2),
        ((F(0), F(1), F(0), F(1)), s2),
        ((F(0), F(0), F(1), F(1)), s2),
        ((F(0), F(0), F(-1), F(1)), s2),
    ]
    for sg0 in (F(-1), F(1)):
        for sg2r in (F(-1), F(1)):
            hs4.append(((sg0, F(1), sg2r, F(1)), F(2)))
    return build_from_halfspaces(4, hs4, nonneg_axes=[1, 3])


# ---------------------------------------------------------------------------
# 3. Exact Integer-Split BLAS SPD Certifier (directly from exact int M_A, E_A!)
# ---------------------------------------------------------------------------
CHUNK_BITS = 17
CHUNK_BASE = 1 << CHUNK_BITS
CHUNK_HALF = 1 << (CHUNK_BITS - 1)
MAX_SAFE_SUM = 1 << 51


def split_balanced_int64_auto(X):
    rem = X.copy()
    chunks = []
    while True:
        mx = int(np.max(np.abs(rem)))
        if mx <= CHUNK_HALF:
            chunks.append(rem.astype(np.float64))
            break
        c = ((rem + CHUNK_HALF) & (CHUNK_BASE - 1)) - CHUNK_HALF
        chunks.append(c.astype(np.float64))
        rem = (rem - c) >> CHUNK_BITS
    return chunks


def split_nonneg_mat_17(X):
    rem = X.copy()
    chunks = []
    mask = CHUNK_BASE - 1
    while np.any(rem != 0):
        chunks.append((rem & mask).astype(np.float64))
        rem = rem >> CHUNK_BITS
    return chunks if chunks else [np.zeros_like(X, dtype=np.float64)]


def split_pyint_vec_17(vec):
    rem = [int(v) for v in vec]
    chunks = []
    mask = CHUNK_BASE - 1
    while any(rem):
        chunks.append(np.array([v & mask for v in rem], dtype=np.float64))
        rem = [v >> CHUNK_BITS for v in rem]
    return chunks if chunks else [np.zeros(len(vec), dtype=np.float64)]


def exact_matmul_chunks(A_chunks, B_chunks, shift_out_chunks=0):
    d_rows = A_chunks[0].shape[0]
    d_cols = B_chunks[0].shape[1]
    nA, nB = len(A_chunks), len(B_chunks)
    max_deg = nA + nB - 2
    row_max_A = [int(np.max(np.sum(np.abs(Ar).astype(np.int64), axis=1))) for Ar in A_chunks]
    col_max_B = [int(np.max(np.abs(Bs).astype(np.int64))) for Bs in B_chunks]
    by_deg = [None] * (max_deg + 1)
    for r in range(nA):
        if row_max_A[r] == 0:
            continue
        Ar = A_chunks[r]
        for s in range(nB):
            if col_max_B[s] == 0:
                continue
            if row_max_A[r] * col_max_B[s] > MAX_SAFE_SUM:
                raise ArithmeticError("Dot product exceeded exact 2^51 bound")
            P_f = Ar @ B_chunks[s]
            if not np.array_equal(P_f, np.trunc(P_f)):
                raise ArithmeticError("Non-integer BLAS result")
            P_i = P_f.astype(np.int64)
            deg = r + s
            by_deg[deg] = P_i if by_deg[deg] is None else (by_deg[deg] + P_i)

    carry = np.zeros((d_rows, d_cols), dtype=np.int64)
    lo_bound = 0
    for deg in range(shift_out_chunks):
        val = carry if by_deg[deg] is None else (by_deg[deg] + carry)
        c = ((val + CHUNK_HALF) & (CHUNK_BASE - 1)) - CHUNK_HALF
        carry = (val - c) >> CHUNK_BITS
        lo_bound += CHUNK_HALF * (CHUNK_BASE ** deg)

    rem_chunks = []
    cur = carry
    for deg in range(shift_out_chunks, max_deg + 1):
        val = cur if by_deg[deg] is None else (by_deg[deg] + cur)
        c = ((val + CHUNK_HALF) & (CHUNK_BASE - 1)) - CHUNK_HALF
        rem_chunks.append(c.astype(np.float64))
        cur = (val - c) >> CHUNK_BITS
    while np.any(cur != 0):
        c = ((cur + CHUNK_HALF) & (CHUNK_BASE - 1)) - CHUNK_HALF
        rem_chunks.append(c.astype(np.float64))
        cur = (cur - c) >> CHUNK_BITS
    return rem_chunks, lo_bound


def exact_nonneg_matvec_chunks(M_chunks, v_chunks):
    d = M_chunks[0].shape[0]
    row_max_M = [int(np.max(np.sum(Mr.astype(np.int64), axis=1))) for Mr in M_chunks]
    max_v = [int(np.max(vs.astype(np.int64))) for vs in v_chunks]
    out = [0] * d
    for r, Mr in enumerate(M_chunks):
        if row_max_M[r] == 0:
            continue
        for s, vs in enumerate(v_chunks):
            if max_v[s] == 0:
                continue
            if row_max_M[r] * max_v[s] > MAX_SAFE_SUM:
                raise ArithmeticError("Matvec dot bound exceeded 2^51")
            pf = Mr @ vs
            if not np.array_equal(pf, np.trunc(pf)):
                raise ArithmeticError("Non-integer matvec")
            shift = (r + s) * CHUNK_BITS
            pi = pf.astype(np.int64)
            for i in range(d):
                val = int(pi[i])
                if val:
                    out[i] += val << shift
    return out


def certify_spd_from_exact_int(M_A, E_A, B_A=40, B_R=26):
    """
    Certify A >> 0 where |A_ij - M_A[i,j]*2^{-B_A}| <= E_A[i,j]*2^{-B_A}, M_A symmetric int64, E_A >= 0 int64!
    Uses ONLY ~12 exact-integer BLAS dgemms + exact O(d^2) Python big-int error matvec |U|^T E_A (|U| 1).
    ZERO floating-point rounding error in the proof!
    """
    d = M_A.shape[0]
    As_f64 = M_A.astype(np.float64) * np.ldexp(1.0, -B_A)
    L_f = np.linalg.cholesky(0.5 * (As_f64 + As_f64.T))
    R_f = np.triu(np.linalg.inv(L_f).T)
    U_f = np.round(R_f * np.ldexp(1.0, B_R))
    if np.max(np.abs(U_f)) >= float(1 << 50):
        raise ArithmeticError(f"U overflow: {np.max(np.abs(U_f)):.2e}")
    U = U_f.astype(np.int64)
    if not (np.all(np.tril(U, -1) == 0) and np.all(np.diag(U) != 0)):
        raise ArithmeticError("U is not nonsingular upper-triangular")

    M_ch = split_balanced_int64_auto(M_A)
    U_ch = split_balanced_int64_auto(U)
    UT_ch = [c.T.copy() for c in U_ch]

    W_ch, w_lo = exact_matmul_chunks(M_ch, U_ch, shift_out_chunks=2)
    P_ch, p_lo = exact_matmul_chunks(UT_ch, W_ch, shift_out_chunks=2)
    P_int = np.zeros((d, d), dtype=np.int64)
    for deg, ch in enumerate(P_ch):
        P_int += ch.astype(np.int64) * (CHUNK_BASE ** deg)

    abs_U = np.abs(U)
    col_sum_U = np.sum(abs_U, axis=0, dtype=np.int64)
    v1_row_sum_U = np.sum(abs_U, axis=1, dtype=np.int64)
    E_ch_nn = split_nonneg_mat_17(E_A)
    abs_UT_nn = split_nonneg_mat_17(abs_U.T.copy())
    v2_py = exact_nonneg_matvec_chunks(E_ch_nn, split_pyint_vec_17(v1_row_sum_U))
    ueu_row_py = exact_nonneg_matvec_chunks(abs_UT_nn, split_pyint_vec_17(v2_py))

    target_unit = 1 << (B_A + 2 * B_R)
    diag_P = np.diag(P_int)
    off_P = np.sum(np.abs(P_int), axis=1, dtype=np.int64) - np.abs(diag_P)

    min_ratio = 1e9
    for i in range(d):
        lhs = (int(diag_P[i]) - int(off_P[i])) << (4 * CHUNK_BITS)
        err_p = d * int(p_lo) << (2 * CHUNK_BITS)
        err_w = d * int(col_sum_U[i]) * int(w_lo)
        margin = lhs - err_p - err_w - ueu_row_py[i]
        if margin <= 0:
            raise ArithmeticError(f"Gershgorin failed at row {i}: ratio={margin / target_unit:.4e}")
        ratio = margin / target_unit
        if ratio < min_ratio:
            min_ratio = ratio
    return min_ratio


# ---------------------------------------------------------------------------
# 4. Exact mpmath.iv Realified Head Matrix & Infinite-Dimensional Tail Verifier
# ---------------------------------------------------------------------------
def quantize_dict_with_exps(A_iv_dict, exps, B_A=40):
    """
    Quantize a sparse symmetric mpmath.iv dictionary using fixed power-of-2 equilibration exps
    into exact int64 COO arrays (rows, cols, M_vals, E_vals) at unit 2^{-B_A} (ZERO float64!).
    Symmetric entries (i != j) stored once with i <= j.
    """
    rows, cols, m_vals, e_vals = [], [], [], []
    for (i, j), val in A_iv_dict.items():
        if val.a == 0 and val.b == 0:
            continue
        sh = int(B_A + exps[i] + exps[j])
        a_mpf, b_mpf = mp.mpf(val._mpi_[0]), mp.mpf(val._mpi_[1])
        lo_i = int(mp.floor(mp.ldexp(a_mpf, sh)))
        hi_i = int(mp.ceil(mp.ldexp(b_mpf, sh)))
        mid_i = (lo_i + hi_i) // 2
        rad_i = max(mid_i - lo_i, hi_i - mid_i)
        if abs(mid_i) >= (1 << 50):
            raise ArithmeticError(f"Quantized entry overflow at ({i},{j}): {mid_i}")
        rows.append(i); cols.append(j); m_vals.append(mid_i); e_vals.append(rad_i)
    return (np.array(rows, dtype=np.int64), np.array(cols, dtype=np.int64),
            np.array(m_vals, dtype=np.int64), np.array(e_vals, dtype=np.int64))


def quantize_iv_matrix_equilibrated(A_iv_dict, dim, B_A=40):
    """
    Given sparse symmetric dictionary A_iv_dict[(i, j)] = mpmath.iv (storing i <= j),
    equilibrate by exact powers of 2 so diag in [0.5, 2.0) and quantize directly to int64 (M_A, E_A).
    """
    exps = np.zeros(dim, dtype=np.int64)
    for i in range(dim):
        d_iv = A_iv_dict.get((i, i), ZERO_IV)
        if d_iv.a <= 0:
            raise ArithmeticError(f"Non-positive interval diagonal at i={i}: {d_iv}")
        mid = float(d_iv.mid)
        exps[i] = int(round(-0.5 * np.log2(mid)))
    r, c, mv, ev = quantize_dict_with_exps(A_iv_dict, exps, B_A=B_A)
    M_A = np.zeros((dim, dim), dtype=np.int64)
    E_A = np.zeros((dim, dim), dtype=np.int64)
    M_A[r, c] = mv; M_A[c, r] = mv
    E_A[r, c] = ev; E_A[c, r] = ev
    return M_A, E_A, exps


def add_scaled_coo_exact(M_acc, E_acc, coo, c_iv, S_x=20):
    """
    Exact integer accumulation: (M_acc, E_acc) += c_iv * coo using fixed-point integer c at 2^{-S_x}.
    ZERO floating-point rounding error; explicitly checks int64 non-overflow!
    """
    r, c, mv, ev = coo
    if len(r) == 0 or (c_iv.a == 0 and c_iv.b == 0):
        return
    a_mpf, b_mpf = mp.mpf(c_iv._mpi_[0]), mp.mpf(c_iv._mpi_[1])
    lo_c = int(mp.floor(mp.ldexp(a_mpf, S_x)))
    hi_c = int(mp.ceil(mp.ldexp(b_mpf, S_x)))
    cm = (lo_c + hi_c) // 2
    cr = max(cm - lo_c, hi_c - cm)
    # Overflow guard: ensure max(|cm|+cr) * max(|mv|+ev) < 2^{62}
    max_term = (abs(cm) + cr) * int(np.max(np.abs(mv) + ev))
    if max_term >= (1 << 62):
        raise ArithmeticError(f"add_scaled_coo_exact overflow risk: {max_term}")
    # Exact product shift: cm * mv = q * 2^{S_x} + rem, |rem| < 2^{S_x} -> shift right by S_x and add +1 to error!
    prod_m = (cm * mv) >> S_x
    err_add = ((abs(cm) * ev + cr * (np.abs(mv) + ev)) >> S_x) + 2
    # Add symmetrically (careful: diagonal r==c added once!)
    diag_mask = (r == c)
    off_mask = ~diag_mask
    if np.any(diag_mask):
        rd = r[diag_mask]
        M_acc[rd, rd] += prod_m[diag_mask]
        E_acc[rd, rd] += err_add[diag_mask]
    if np.any(off_mask):
        ro, co = r[off_mask], c[off_mask]
        pmo, ero = prod_m[off_mask], err_add[off_mask]
        M_acc[ro, co] += pmo; M_acc[co, ro] += pmo
        E_acc[ro, co] += ero; E_acc[co, ro] += ero


def build_stage_matrices_iv(K, N, B_buf, Re_iv, w_fracs, s_iv, s0_iv, chi_fracs, s1_iv, p1_fracs, s2_iv, p2_fracs,
                            q_star_iv=None, delta_iv=ZERO_IV):
    """
    Assemble ALL exact mpmath.iv realified base & nonlinear matrices for a stage on head |k| < K, n < N,
    using exact rational Legendre moments and exact projected vertical-tail diffusion!
    Realified state layout:
      k = 0:  n = 1..N-1 (size N0 = N - 1)
      k = 1..K-1: real cosine c_k (n = 2..N-1, size Nk = N - 2) and real sine s_k (size Nk = N - 2)
      optional last slot (index dim_u): scalar 1 for augmented forcing matrix!
    Returns dict of sparse symmetric dicts: (base_zero, base_re, N0_dict, N1_dict, N2r_dict, N2i_dict,
    G_diag_blocks, offsets, dim_tot, tail_constants).
    """
    N0 = N - 1
    Nk = N - 2
    # Offsets in realified state vector
    off_0 = 0
    off_c = {}
    off_s = {}
    cur = N0
    for k in range(1, K):
        off_c[k] = cur; cur += Nk
        off_s[k] = cur; cur += Nk
    dim_u = cur
    augmented = (q_star_iv is not None)
    dim_tot = dim_u + (1 if augmented else 0)

    def add_sym(d, i, j, val):
        if val.a == 0 and val.b == 0:
            return
        if i > j:
            i, j = j, i
        prev = d.get((i, j))
        d[(i, j)] = val if prev is None else (prev + val)

    def add_complex_2x2(d, kp, i_idx, kq, j_idx, h_pq_re, h_pq_im, h_pmq_re=ZERO_IV, h_pmq_im=ZERO_IV):
        """
        Realify Hermitian entry H[+kp, +kq] = h_pq and H[+kp, -kq] = h_pmq (for kp > 0, kq > 0)
        using the exact unitary cosine/sine identity:
          (c_p, c_q) += Re(h_pq + h_pmq)
          (c_p, s_q) += -Im(h_pq - h_pmq)
          (s_p, c_q) += +Im(h_pq + h_pmq)
          (s_p, s_q) += Re(h_pq - h_pmq)
        Note: for (kp, i_idx) == (kq, j_idx), only add upper triangle (avoid double-adding diagonal)!
        """
        cp, sp = off_c[kp] + i_idx, off_s[kp] + i_idx
        cq, sq = off_c[kq] + j_idx, off_s[kq] + j_idx
        a00 = h_pq_re + h_pmq_re
        a01 = -(h_pq_im - h_pmq_im)
        a10 = h_pq_im + h_pmq_im
        a11 = h_pq_re - h_pmq_re
        if cp == cq:
            # Diagonal block of a single index: a00 on (cp,cp), a11 on (sp,sp), a01 on (cp,sp) (and a10==a01!)
            add_sym(d, cp, cp, a00)
            add_sym(d, sp, sp, a11)
            add_sym(d, cp, sp, a01)
        else:
            add_sym(d, cp, cq, a00)
            add_sym(d, cp, sq, a01)
            add_sym(d, sp, cq, a10)
            add_sym(d, sp, sq, a11)

    def add_0_k(d, i_idx, kq, j_idx, h_0q_re, h_0q_im):
        """Realify Hermitian entry H[0, +kq] (kq > 0): sqrt(2) * (Re H -> c_q, -Im H -> s_q)."""
        s2 = iv.sqrt(iv.mpf(2))
        add_sym(d, off_0 + i_idx, off_c[kq] + j_idx, s2 * h_0q_re)
        add_sym(d, off_0 + i_idx, off_s[kq] + j_idx, -s2 * h_0q_im)

    # Exact polynomials in z = 2y for W, W', chi, chi', phi1, phi2!
    W_poly_f = leg_combo_to_monomial([(2 * (m + 1), 1, w_fracs[m]) for m in range(len(w_fracs))])
    Wp_poly_f = poly_deriv_y(W_poly_f)
    W_norm2_iv = iv_from_frac(poly_norm2_frac(W_poly_f))
    # Effective shear in unshifted formulation: 1 + W'(y) (since our w_vec has W_eff = +sum w_m IP_{2m}, check sign!)
    Usp_poly_f = poly_add([F(1)], Wp_poly_f)
    Usp_poly_iv = [iv_from_frac(c) for c in Usp_poly_f]
    MW_iv = iv_sup_abs_poly(Usp_poly_iv)

    # chi (even, unit-normalized via iv!): raw chi = sum c_j I P_{2j+1}
    chi_terms = [(2 * j + 1, 1, chi_fracs[j]) for j in range(len(chi_fracs))]
    chi_poly_f = leg_combo_to_monomial(chi_terms)
    chip_poly_f = poly_deriv_y(chi_poly_f)
    chi_norm2_f = poly_norm2_frac(chi_poly_f)
    chi_norm_iv = iv.sqrt(iv_from_frac(chi_norm2_f)) if chi_norm2_f > 0 else ONE_IV
    # Unit-normalized chi' polynomial in iv
    chip_u_iv = [iv_from_frac(c) / chi_norm_iv for c in chip_poly_f]
    M_chip_iv = iv_sup_abs_poly(chip_u_iv) if s0_iv.b > 0 else ZERO_IV

    # Complex streamfunctions phi_k (k=1, 2): phi_k(2y) = sum_j (i^j * p_j) * I^2 P_{j+2}(2y)!
    def build_phi_data(k_pos, p_fracs):
        re_terms = [(j + 2, 2, p_fracs[j] * (1 if (j % 4 == 0) else -1)) for j in range(len(p_fracs)) if j % 2 == 0]
        im_terms = [(j + 2, 2, p_fracs[j] * (1 if (j % 4 == 1) else -1)) for j in range(len(p_fracs)) if j % 2 == 1]
        pr_f = leg_combo_to_monomial(re_terms)
        pi_f = leg_combo_to_monomial(im_terms)
        dpr_f = poly_deriv_y(pr_f); dpi_f = poly_deriv_y(pi_f)
        d2pr_f = poly_deriv_y(dpr_f); d2pi_f = poly_deriv_y(dpi_f)
        # Exact G_k norm squared = ||phi'||^2 + (k*alpha)^2 ||phi||^2!
        n_d1 = iv_from_frac(poly_norm2_frac(dpr_f) + poly_norm2_frac(dpi_f))
        n_0 = iv_from_frac(poly_norm2_frac(pr_f) + poly_norm2_frac(pi_f))
        kx = iv.mpf(k_pos) * ALPHA_IV
        M_k = n_d1 + (kx * kx) * n_0
        norm_k = iv.sqrt(M_k) if M_k.a > 0 else ONE_IV

        # Strain components S11 = i kx phi' = (-kx dpi + i kx dpr), S12 = 0.5*(phi'' + kx^2 phi) (UNIT-NORMALIZED!)
        def pad_add_iv(a_f, b_f, sc_a, sc_b):
            nn = max(len(a_f), len(b_f))
            out = []
            for idx in range(nn):
                va = iv_from_frac(a_f[idx]) if idx < len(a_f) else ZERO_IV
                vb = iv_from_frac(b_f[idx]) if idx < len(b_f) else ZERO_IV
                out.append((sc_a * va + sc_b * vb) / norm_k)
            return out

        s11_re = [(-kx * iv_from_frac(c)) / norm_k for c in dpi_f]
        s11_im = [(kx * iv_from_frac(c)) / norm_k for c in dpr_f]
        s12_re = pad_add_iv(d2pr_f, pr_f, HALF_IV, HALF_IV * kx * kx)
        s12_im = pad_add_iv(d2pi_f, pi_f, HALF_IV, HALF_IV * kx * kx)
        # Sup ||S_k(z)||_F = sup sqrt(2 * (|S11|^2 + |S12|^2)) over 512 subintervals!
        mx_sq = mp.mpf(0)
        for j in range(512):
            lo = iv.mpf(2 * j - 512) / iv.mpf(512)
            hi = iv.mpf(2 * j + 2 - 512) / iv.mpf(512)
            z_iv = iv.mpf([lo.a, hi.b])
            v1r = iv_horner(s11_re, z_iv); v1i = iv_horner(s11_im, z_iv)
            v2r = iv_horner(s12_re, z_iv); v2i = iv_horner(s12_im, z_iv)
            sq = iv.mpf(2) * (v1r * v1r + v1i * v1i + v2r * v2r + v2i * v2i)
            if sq.b > mx_sq:
                mx_sq = sq.b
        strain_F = iv.sqrt(iv.mpf([mx_sq, mx_sq]))
        # Complex basis vector phi_u_c (entries n=2..len+1) divided by norm_k!
        phi_u_re = []
        phi_u_im = []
        for j, c in enumerate(p_fracs):
            val = iv_from_frac(c) / norm_k
            if j % 4 == 0: phi_u_re.append(val); phi_u_im.append(ZERO_IV)
            elif j % 4 == 1: phi_u_re.append(ZERO_IV); phi_u_im.append(val)
            elif j % 4 == 2: phi_u_re.append(-val); phi_u_im.append(ZERO_IV)
            else: phi_u_re.append(ZERO_IV); phi_u_im.append(-val)
        return {
            "norm_k": norm_k, "M_k": M_k, "strain_F": strain_F,
            "s11_re": s11_re, "s11_im": s11_im, "s12_re": s12_re, "s12_im": s12_im,
            "phi_u_re": phi_u_re, "phi_u_im": phi_u_im, "len": len(p_fracs),
            "pr_f": pr_f, "pi_f": pi_f, "dpr_f": dpr_f, "dpi_f": dpi_f,
        }

    phi1_d = build_phi_data(1, p1_fracs) if s1_iv.a < 0 else None
    phi2_d = build_phi_data(2, p2_fracs) if s2_iv.a < 0 else None

    # Precompute weighted integral helper for polynomial poly_iv (list of iv coeffs of z^d)
    def w_int(i, r, j, t, poly_iv):
        tot = ZERO_IV
        for d, c in enumerate(poly_iv):
            if c.a == 0 and c.b == 0:
                continue
            mf = moment_frac(i, r, j, t, d)
            if mf != 0:
                tot += c * iv_from_frac(mf)
        return tot

    # Build sparse symmetric realified dicts:
    # A_zero (Re = 0) and A_lin (Re = Re_iv)
    A_zero = {}
    A_lin = {}
    G_diag = {}  # plain mass matrix G_k per k >= 0 (for edge deductions on |k|=K-1, K-2!)

    # (a) Diagonal k = 0 block (n = 1..N-1)
    half_sd = HALF_IV * (s_iv + delta_iv)
    for i in range(1, N):
        for j in range(i, min(N, i + 3)):
            g = iv_from_frac(moment_frac(i, 1, j, 1, 0))
            d_val = iv_from_frac(F(1, 2 * i + 1)) if i == j else ZERO_IV
            z = d_val - half_sd * g
            add_sym(A_zero, i - 1, j - 1, z)
            add_sym(A_lin, i - 1, j - 1, z)

    # (b) Rank-1 s0 term on k = 0 (n = 1..2*len(chi_fracs)+2)
    if s0_iv.b > 0:
        # chi_u = sum c_j / chi_norm * I P_{2j+1}
        n_c_max = 2 * len(chi_fracs) + 2
        g0_vec = [ZERO_IV] * N0
        d0_vec = [ZERO_IV] * N0
        for j, cj in enumerate(chi_fracs):
            if cj == 0:
                continue
            m_idx = 2 * j + 1
            cu = iv_from_frac(cj) / chi_norm_iv
            d0_vec[m_idx - 1] += cu * iv_from_frac(F(1, 2 * m_idx + 1))
            for i in range(max(1, m_idx - 2), min(N, m_idx + 3)):
                mf = moment_frac(m_idx, 1, i, 1, 0)
                if mf != 0:
                    g0_vec[i - 1] += cu * iv_from_frac(mf)
        for i in range(min(N0, n_c_max)):
            gi, di = g0_vec[i], d0_vec[i]
            if gi.a == 0 and gi.b == 0 and di.a == 0 and di.b == 0:
                continue
            for j in range(i, min(N0, n_c_max)):
                gj, dj = g0_vec[j], d0_vec[j]
                if gj.a == 0 and gj.b == 0 and dj.a == 0 and dj.b == 0:
                    continue
                z0 = s0_iv * (gi * dj + gj * di - s_iv * gi * gj)
                add_sym(A_zero, i, j, z0)
                add_sym(A_lin, i, j, z0)

    # (c) Diagonal k = 1..K-1 blocks (projected diffusion + linear shear 1 + W'(y)!)
    for k in range(1, K):
        kx = iv.mpf(k) * ALPHA_IV
        kx2 = kx * kx
        kx4 = kx2 * kx2
        for i in range(2, N):
            for j in range(i, min(N, i + B_buf + 1)):
                # Plain mass G_k (bandwidth <= 4)
                m11 = moment_frac(i, 1, j, 1, 0) if j - i <= 2 else F(0)
                m22 = moment_frac(i, 2, j, 2, 0) if j - i <= 4 else F(0)
                g_re = iv_from_frac(m11) + kx2 * iv_from_frac(m22)
                if g_re.a != 0 or g_re.b != 0:
                    add_complex_2x2(G_diag, k, i - 2, k, j - 2, g_re, ZERO_IV)
                # EXACT PROJECTED DIFFUSION (zero head-tail cross-term!):
                # ||psi''||^2 full diagonal 1/(2i+1); 2 kx^2 ||Pi_{<N-1} psi'||^2 + kx^4 ||Pi_{<N-2} psi||^2!
                d0 = iv_from_frac(F(1, 2 * i + 1)) if i == j else ZERO_IV
                dp11 = moment_proj_frac(i, 1, j, 1, N - 1) if j - i <= 2 else F(0)
                dp22 = moment_proj_frac(i, 2, j, 2, N - 2) if j - i <= 4 else F(0)
                dp_re = d0 + (iv.mpf(2) * kx2) * iv_from_frac(dp11) + kx4 * iv_from_frac(dp22)
                z_re = dp_re - half_sd * g_re
                add_complex_2x2(A_zero, k, i - 2, k, j - 2, z_re, ZERO_IV)

                # Linear shear L_mat[k] = -0.5*(L_as + L_as^H) where L_as has +1j*kx*(DPSI * Usp * PSI^T)
                # Wait: (i, j) entry of L_mat[k] is:
                #   -0.5 * 1j * kx * ( int (I P_i) Usp (I^2 P_j) - int (I^2 P_i) Usp (I P_j) )  [PURELY IMAGINARY!]
                # Check sign! L_as[i, j] = +1j*kx * int (I P_i) Usp (I^2 P_j),
                # so L_as^H[i, j] = -1j*kx * int (I^2 P_i) Usp (I P_j),
                # so L_mat[i, j] = -0.5*(L_as + L_as^H)[i, j] = -0.5*1j*kx * (I_ij - I_ji)!
                I_ij = w_int(i, 1, j, 2, Usp_poly_iv)
                I_ji = w_int(j, 1, i, 2, Usp_poly_iv)
                sh_im = -HALF_IV * Re_iv * kx * (I_ij - I_ji)
                add_complex_2x2(A_lin, k, i - 2, k, j - 2, z_re, sh_im)

    # (d) Rank-1 s1, s2 linear terms on k = 1, 2 (USING LAMINAR y ONLY - exact unshifted!)
    y_poly_iv = [ZERO_IV, HALF_IV]  # y = 0.5 * z
    one_poly_iv = [ONE_IV]
    for k_pos, sk_iv, pd in ((1, s1_iv, phi1_d), (2, s2_iv, phi2_d)):
        if pd is None or k_pos >= K:
            continue
        kx = iv.mpf(k_pos) * ALPHA_IV
        kx2 = kx * kx
        kx4 = kx2 * kx2
        n_p = pd["len"]
        # Compute v = G_k phi, dv = D_k phi, lv = L_y^H phi for indices i = 2..n_p+6 (exact finite support!)
        # Wait: check support of v, dv, lv: phi has n in 2..n_p+1; y*DPSI*DPSI has bandwidth 3;
        # so i up to n_p + 6 covers 100% of nonzero entries EXACTLY!
        i_max = min(N, n_p + 7)
        v_re = [ZERO_IV] * Nk; v_im = [ZERO_IV] * Nk
        dv_re = [ZERO_IV] * Nk; dv_im = [ZERO_IV] * Nk
        lv_re = [ZERO_IV] * Nk; lv_im = [ZERO_IV] * Nk
        for j_idx in range(n_p):
            j = j_idx + 2
            pr, pi_ = pd["phi_u_re"][j_idx], pd["phi_u_im"][j_idx]
            if pr.a == 0 and pr.b == 0 and pi_.a == 0 and pi_.b == 0:
                continue
            for i in range(max(2, j - 5), min(i_max, j + 6)):
                i_idx = i - 2
                # G_k[i, j] (real)
                m11 = moment_frac(i, 1, j, 1, 0)
                m22 = moment_frac(i, 2, j, 2, 0)
                g_ij = iv_from_frac(m11) + kx2 * iv_from_frac(m22)
                v_re[i_idx] += g_ij * pr
                v_im[i_idx] += g_ij * pi_
                # D_k[i, j] (full exact D_k since phi has support << N-4!)
                d0 = iv_from_frac(F(1, 2 * i + 1)) if i == j else ZERO_IV
                d_ij = d0 + (iv.mpf(2) * kx2) * iv_from_frac(m11) + kx4 * iv_from_frac(m22)
                dv_re[i_idx] += d_ij * pr
                dv_im[i_idx] += d_ij * pi_
                # L_y^H[i, j] = conj(L_y[j, i])!
                # Remember L_y[j, i] = -i kx [ int y (I P_j)(I P_i) + kx^2 int y (I^2 P_j)(I^2 P_i) ] + i kx int (I P_j)(I^2 P_i)
                # It is PURELY IMAGINARY: L_y[j, i] = i * b_ji, so L_y^H[i, j] = -i * b_ji!
                a1 = w_int(j, 1, i, 1, y_poly_iv)
                a2 = w_int(j, 2, i, 2, y_poly_iv)
                sh_ji = w_int(j, 1, i, 2, one_poly_iv)
                b_ji = kx * (sh_ji - a1 - kx2 * a2)
                # (-i * b_ji) * (pr + i pi_) = (b_ji * pi_) + i * (-b_ji * pr)!
                lv_re[i_idx] += b_ji * pi_
                lv_im[i_idx] -= b_ji * pr

        # Add rank-1 Hermitian matrices:
        #   blk_z = 0.5*sk*(v dv^H + dv v^H) - 0.5*s*sk*(v v^H)
        #   blk_l = -0.5*Re*sk*(v lv^H + lv v^H)
        for i_idx in range(i_max - 2):
            vr_i, vi_i = v_re[i_idx], v_im[i_idx]
            dr_i, di_i = dv_re[i_idx], dv_im[i_idx]
            lr_i, li_i = lv_re[i_idx], lv_im[i_idx]
            for j_idx in range(i_idx, i_max - 2):
                vr_j, vi_j = v_re[j_idx], v_im[j_idx]
                dr_j, di_j = dv_re[j_idx], dv_im[j_idx]
                lr_j, li_j = lv_re[j_idx], lv_im[j_idx]
                # (v dv^H + dv v^H)[i, j]
                vd_re = (vr_i * dr_j + vi_i * di_j) + (dr_i * vr_j + di_i * vi_j)
                vd_im = (vi_i * dr_j - vr_i * di_j) + (di_i * vr_j - dr_i * vi_j)
                vv_re = vr_i * vr_j + vi_i * vi_j
                vv_im = vi_i * vr_j - vr_i * vi_j
                vl_re = (vr_i * lr_j + vi_i * li_j) + (lr_i * vr_j + li_i * vi_j)
                vl_im = (vi_i * lr_j - vr_i * li_j) + (li_i * vr_j - lr_i * vi_j)
                bz_re = HALF_IV * sk_iv * (vd_re - s_iv * vv_re)
                bz_im = HALF_IV * sk_iv * (vd_im - s_iv * vv_im)
                bl_re = -HALF_IV * Re_iv * sk_iv * vl_re
                bl_im = -HALF_IV * Re_iv * sk_iv * vl_im
                add_complex_2x2(A_zero, k_pos, i_idx, k_pos, j_idx, bz_re, bz_im)
                add_complex_2x2(A_lin, k_pos, i_idx, k_pos, j_idx, bz_re + bl_re, bz_im + bl_im)

    # (e) Augmented forcing row/col (slot dim_u) if not final stage!
    if augmented:
        last = dim_u
        const_iv = s_iv * (q_star_iv - HALF_IV * W_norm2_iv)
        if const_iv.a <= 0:
            raise ArithmeticError(f"Non-positive augmented constant: {const_iv}")
        add_sym(A_zero, last, last, const_iv)
        add_sym(A_lin, last, last, const_iv)
        # f_unsh = 0.5 * (D0 - s * G0) @ w_full
        for m in range(len(w_fracs)):
            wm = w_fracs[m]
            if wm == 0:
                continue
            m_idx = 2 * (m + 1)
            wm_iv = iv_from_frac(wm)
            # D0 contribution at i = m_idx
            fd = HALF_IV * wm_iv * iv_from_frac(F(1, 2 * m_idx + 1))
            add_sym(A_zero, m_idx - 1, last, fd)
            add_sym(A_lin, m_idx - 1, last, fd)
            # -s * G0 contribution at i in [m_idx - 2, m_idx + 2]
            for i in range(max(1, m_idx - 2), min(N, m_idx + 3)):
                mf = moment_frac(m_idx, 1, i, 1, 0)
                if mf != 0:
                    fg = -HALF_IV * s_iv * wm_iv * iv_from_frac(mf)
                    add_sym(A_zero, i - 1, last, fg)
                    add_sym(A_lin, i - 1, last, fg)

    # (f) Build nonlinear strain matrices N_0, N_1, N_2r, N_2i in exact mpmath.iv realified form!
    N0_d, N1_d, N2r_d, N2i_d = {}, {}, {}, {}

    # N_0: diagonal in k >= 1, purely real or imaginary!
    # Entry H[+k, +k][i, j] = int conj(u_k)^T S_0 u_k = (-i kx) * int (I P_i) chi_u' (I^2 P_j) + (+i kx) * int (I^2 P_i) chi_u' (I P_j)
    # Wait: check sign vs coupled_proto!
    # In coupled_proto: blk = (DPSI * s12) @ (-1j*kx*PSI)^T + (+1j*kx*PSI * s12) @ DPSI^T
    #                       = -1j * kx * (int (I P_i) chi_u' (I^2 P_j) - int (I^2 P_i) chi_u' (I P_j))!
    # So h_re = 0, h_im = -kx * (I_ij - I_ji)!
    if s0_iv.b > 0:
        bw0 = len(chip_u_iv) + 4
        for k in range(1, K):
            kx = iv.mpf(k) * ALPHA_IV
            for i in range(2, N):
                for j in range(i, min(N, i + bw0 + 1)):
                    I_ij = w_int(i, 1, j, 2, chip_u_iv)
                    I_ji = w_int(j, 1, i, 2, chip_u_iv)
                    h_im = -kx * (I_ij - I_ji)
                    add_complex_2x2(N0_d, k, i - 2, k, j - 2, ZERO_IV, h_im)

    # Helper to assemble N_m for m_pos in {1, 2} and unit theta = 1 or 1j!
    def build_Nm(m_pos, pd, is_imag_th):
        out = {}
        # Remember in coupled_proto: c = conj(th_unit) = 1 (if real) or -1j (if imag)!
        # So S_p = c * (S_re + i S_im):
        #   if real: (s11_r, s11_i) = (pd.s11_re, pd.s11_im)
        #   if imag: (-i)*(r + i im) = im - i r -> (s11_r, s11_i) = (pd.s11_im, -pd.s11_re)!
        if not is_imag_th:
            s11r, s11i = pd["s11_re"], pd["s11_im"]
            s12r, s12i = pd["s12_re"], pd["s12_im"]
        else:
            s11r = pd["s11_im"]; s11i = [-v for v in pd["s11_re"]]
            s12r = pd["s12_im"]; s12i = [-v for v in pd["s12_re"]]
        s22r = [-v for v in s11r]; s22i = [-v for v in s11i]
        bw = max(len(s11r), len(s12r)) + 4

        def block_entry(p, i, q, j, use_conj_S):
            """Compute complex (re, im) of H[p, q][i, j] = int conj(u_p,i)^T S u_{q,j} dy."""
            # If use_conj_S: S = conj(S_p) (for p - q == -m_pos)!
            sgn_i = -ONE_IV if use_conj_S else ONE_IV
            kxp = iv.mpf(p) * ALPHA_IV
            kxq = iv.mpf(q) * ALPHA_IV
            # Term 1: u1p^* s11 u1q = (I P_i) * (s11r + i sgn s11i) * (I P_j)
            r1 = w_int(i, 1, j, 1, s11r)
            i1 = sgn_i * w_int(i, 1, j, 1, s11i)
            re_t, im_t = r1, i1
            # Term 2: u1p^* s12 u2q (only if q != 0): u2q = -i kxq (I^2 P_j)
            # (s12r + i sgn s12i) * (-i kxq) = (sgn kxq s12i) + i (-kxq s12r)
            if q != 0:
                re_t += (sgn_i * kxq) * w_int(i, 1, j, 2, s12i)
                im_t -= kxq * w_int(i, 1, j, 2, s12r)
            # Term 3: u2p^* s12 u1q (only if p != 0): u2p^* = +i kxp (I^2 P_i)
            # (+i kxp) * (s12r + i sgn s12i) = (-sgn kxp s12i) + i (+kxp s12r)
            if p != 0:
                re_t -= (sgn_i * kxp) * w_int(i, 2, j, 1, s12i)
                im_t += kxp * w_int(i, 2, j, 1, s12r)
            # Term 4: u2p^* s22 u2q (only if p != 0 and q != 0): (+i kxp)(-i kxq) = +kxp kxq!
            if p != 0 and q != 0:
                kpq = kxp * kxq
                re_t += kpq * w_int(i, 2, j, 2, s22r)
                im_t += (sgn_i * kpq) * w_int(i, 2, j, 2, s22i)
            return re_t, im_t

        # 1) Couple p = 0 to q = m_pos (p - q = -m_pos => use_conj_S = True!)
        if m_pos < K:
            for i in range(1, N):
                for j in range(max(2, i - bw), min(N, i + bw + 1)):
                    hr, hi = block_entry(0, i, m_pos, j, use_conj_S=True)
                    add_0_k(out, i - 1, m_pos, j - 2, hr, hi)

        # 2) Couple p > 0 to q = p + m_pos < K (p - q = -m_pos => use_conj_S = True!)
        for p in range(1, K - m_pos):
            q = p + m_pos
            for i in range(2, N):
                for j in range(max(2, i - bw), min(N, i + bw + 1)):
                    hr, hi = block_entry(p, i, q, j, use_conj_S=True)
                    add_complex_2x2(out, p, i - 2, q, j - 2, hr, hi)

        # 3) Special self/cross negative coupling p + q = m_pos (for m_pos == 2: p = 1, q = 1 -> H[+1, -1] with p - (-q) = +2 => use_conj_S = False!)
        if m_pos == 2 and K > 1:
            for i in range(2, N):
                for j in range(i, min(N, i + bw + 1)):
                    hr, hi = block_entry(1, i, -1, j, use_conj_S=False)
                    add_complex_2x2(out, 1, i - 2, 1, j - 2, ZERO_IV, ZERO_IV, hr, hi)
        return out

    if phi1_d is not None:
        N1_d = build_Nm(1, phi1_d, is_imag_th=False)
    if phi2_d is not None:
        N2r_d = build_Nm(2, phi2_d, is_imag_th=False)
        N2i_d = build_Nm(2, phi2_d, is_imag_th=True)

    return {
        "A_zero": A_zero, "A_lin": A_lin, "G_diag": G_diag,
        "N0": N0_d, "N1": N1_d, "N2r": N2r_d, "N2i": N2i_d,
        "off_0": off_0, "off_c": off_c, "off_s": off_s, "dim_u": dim_u, "dim_tot": dim_tot,
        "MW": MW_iv, "M_chip": M_chip_iv,
        "phi1_d": phi1_d, "phi2_d": phi2_d,
        "chi_norm": chi_norm_iv, "chi_poly_f": chi_poly_f,
    }


def compute_sherman_morrison_iv(b_prev_iv, prev_state, s0_iv, chi_poly_f, chi_norm_iv,
                                s1_iv, phi1_d, s2_iv, phi2_d):
    """Exact mpmath.iv Sherman-Morrison incoming radii (m0, m1, m2) from 2 Q_prev <= b_prev^2."""
    # Mode 0e
    if s0_iv.b == 0:
        m0_iv = ZERO_IV
    else:
        s0p = prev_state["s0_iv"]
        if s0p.b == 0:
            mu0_sq = ONE_IV
        else:
            ip = iv_from_frac(poly_ip_frac(chi_poly_f, prev_state["chi_poly_f"])) / (chi_norm_iv * prev_state["chi_norm"])
            denom = ONE_IV + iv.mpf(2) * s0p
            if denom.a <= 0:
                raise ArithmeticError(f"Prev Q0e not coercive: {denom}")
            mu0_sq = ONE_IV - (iv.mpf(2) * s0p * ip * ip) / denom
        if mu0_sq.a < 0:
            mu0_sq = iv.mpf([0, mu0_sq.b])
        m0_iv = abs(s0_iv) * iv.sqrt(mu0_sq) * b_prev_iv

    # Modes 1, 2
    ms = []
    for k_pos, sk_iv, pd, key_s, key_d in ((1, s1_iv, phi1_d, "s1_iv", "phi1_d"), (2, s2_iv, phi2_d, "s2_iv", "phi2_d")):
        if pd is None or sk_iv.a == 0:
            ms.append(ZERO_IV)
            continue
        skp = prev_state[key_s]
        pdp = prev_state[key_d]
        if pdp is None or skp.a == 0:
            mu_sq = HALF_IV
        else:
            kx = iv.mpf(k_pos) * ALPHA_IV
            kx2 = kx * kx
            # Inner product <phi_u, phi_prev_u>_{nabla_k} = int (conj(phi') phi_p' + kx^2 conj(phi) phi_p) dy
            ip_re = (
                iv_from_frac(poly_ip_frac(pd["dpr_f"], pdp["dpr_f"]) + poly_ip_frac(pd["dpi_f"], pdp["dpi_f"]))
                + kx2 * iv_from_frac(poly_ip_frac(pd["pr_f"], pdp["pr_f"]) + poly_ip_frac(pd["pi_f"], pdp["pi_f"]))
            ) / (pd["norm_k"] * pdp["norm_k"])
            ip_im = (
                iv_from_frac(poly_ip_frac(pd["dpr_f"], pdp["dpi_f"]) - poly_ip_frac(pd["dpi_f"], pdp["dpr_f"]))
                + kx2 * iv_from_frac(poly_ip_frac(pd["pr_f"], pdp["pi_f"]) - poly_ip_frac(pd["pi_f"], pdp["pr_f"]))
            ) / (pd["norm_k"] * pdp["norm_k"])
            ip_sq = ip_re * ip_re + ip_im * ip_im
            denom = ONE_IV + skp
            if denom.a <= 0:
                raise ArithmeticError(f"Prev Q{k_pos} not coercive: {denom}")
            mu_sq = HALF_IV * (ONE_IV - (skp * ip_sq) / denom)
        if mu_sq.a < 0:
            mu_sq = iv.mpf([0, mu_sq.b])
        ms.append(abs(sk_iv) * iv.sqrt(mu_sq) * b_prev_iv)
    return m0_iv, ms[0], ms[1]


def verify_full_chain_rigorous(Re_frac, stages, K=9, N=46, B_buf=18, delta_frac=F(1, 10000)):
    """
    Full infinite-dimensional rigorous certification of a multi-stage chain for ALL 0 < Re <= Re_frac!
    """
    t0 = time.time()
    Re_iv = iv_from_frac(Re_frac)
    delta_iv = iv_from_frac(delta_frac)
    beta_max_iv = iv.mpf(K - 1) * ALPHA_IV

    def eps_iv(J):
        # Exact proved bound: sqrt(1 + beta_max^2 / ((2J-3)*(2J+1))) / sqrt((2J-1)*(2J+3))
        num = iv.sqrt(ONE_IV + (beta_max_iv * beta_max_iv) / iv.mpf((2 * J - 3) * (2 * J + 1)))
        den = iv.sqrt(iv.mpf((2 * J - 1) * (2 * J + 3)))
        return num / den

    eps_N = eps_iv(N)
    eps_S = eps_iv(N - B_buf)
    K_alpha_sq = (iv.mpf(K) * ALPHA_IV) ** 2

    prev_state = {"s0_iv": ZERO_IV, "chi_poly_f": [F(0)], "chi_norm": ONE_IV,
                  "s1_iv": ZERO_IV, "phi1_d": None, "s2_iv": ZERO_IV, "phi2_d": None}
    b_prev_iv = ZERO_IV
    min_gersh_all = 1e9

    for idx_st, st in enumerate(stages):
        ts = time.time()
        w_f = [F(x) for x in st["w"]]
        s_f = F(st["s"])
        s0_f = F(st["s0"])
        chi_f = [F(x) for x in st["c_chi"]]
        s1_f = F(st["s1"])
        p1_f = [F(x) for x in st["c_phi1"]]
        s2_f = F(st["s2"])
        p2_f = [F(x) for x in st["c_phi2"]]
        b_out_f = F(st["b_out"])
        is_final = (b_out_f == 0)

        s_iv = iv_from_frac(s_f)
        s0_iv = iv_from_frac(s0_f)
        s1_iv = iv_from_frac(s1_f)
        s2_iv = iv_from_frac(s2_f)
        # Coercivity check: 1 + 2*s0 > 0, 1 + s1 > 0, 1 + s2 > 0!
        if not ((ONE_IV + iv.mpf(2) * s0_iv).a > 0 and (ONE_IV + s1_iv).a > 0 and (ONE_IV + s2_iv).a > 0):
            raise ArithmeticError(f"Stage {idx_st} coercivity failed!")

        if is_final:
            if not (s_f == 0 and s0_f == 0 and all(v == 0 for v in w_f)):
                raise ArithmeticError("Final stage must have W=0, s=0, s0=0")
            q_star_iv = None
            del_st = delta_iv
        else:
            b_safe = b_out_f - F(1, 10 ** 6)
            if b_safe <= 0:
                raise ArithmeticError("Invalid b_out")
            q_star_iv = HALF_IV * iv_from_frac(b_safe * b_safe)
            del_st = ZERO_IV

        # Check polynomial bandwidth <= B_buf!
        max_w_deg = 2 * len(w_f)
        if max_w_deg + 4 > B_buf:
            raise ArithmeticError(f"W bandwidth {max_w_deg + 4} > B_buf={B_buf}")
        if max(2 * len(w_f) + 2, len(p1_f) + 6, len(p2_f) + 6) >= N - B_buf:
            raise ArithmeticError("Support overlaps vertical tail shell!")

        mat_d = build_stage_matrices_iv(
            K, N, B_buf, Re_iv, w_f, s_iv, s0_iv, chi_f, s1_iv, p1_f, s2_iv, p2_f,
            q_star_iv=q_star_iv, delta_iv=del_st
        )

        # Compute exact Sherman-Morrison incoming radii
        m0_iv, m1_iv, m2_iv = compute_sherman_morrison_iv(
            b_prev_iv, prev_state, s0_iv, mat_d["chi_poly_f"], mat_d["chi_norm"],
            s1_iv, mat_d["phi1_d"], s2_iv, mat_d["phi2_d"]
        )

        # Build exact Fraction outer polytope!
        verts = verify_and_build_polytope_frac(s0_f != 0, s1_f != 0, s2_f != 0)
        dim_tot = mat_d["dim_tot"]

        # Pre-quantize base & nonlinear matrices ONCE per stage with shared power-of-2 equilibration!
        B_A = 40
        M_zero_base, E_zero_base, exps_z = quantize_iv_matrix_equilibrated(mat_d["A_zero"], dim_tot, B_A=B_A)
        M_lin_base, E_lin_base, exps_r = quantize_iv_matrix_equilibrated(mat_d["A_lin"], dim_tot, B_A=B_A)

        def scale_dict_iv(d_src, sc_iv):
            if sc_iv.a == 0 and sc_iv.b == 0:
                return {}
            return {k: sc_iv * v for k, v in d_src.items()}

        coo_N0 = quantize_dict_with_exps(scale_dict_iv(mat_d["N0"], -Re_iv * m0_iv), exps_r, B_A=B_A)
        coo_N1 = quantize_dict_with_exps(scale_dict_iv(mat_d["N1"], -Re_iv * m1_iv), exps_r, B_A=B_A)
        coo_N2r = quantize_dict_with_exps(scale_dict_iv(mat_d["N2r"], -Re_iv * m2_iv), exps_r, B_A=B_A)
        coo_N2i = quantize_dict_with_exps(scale_dict_iv(mat_d["N2i"], -Re_iv * m2_iv), exps_r, B_A=B_A)

        # Split G_diag for boundary blocks |k| = K-1 and |k| = K-2
        off_c, off_s, Nk = mat_d["off_c"], mat_d["off_s"], N - 2
        c1_lo, c1_hi = off_c[K - 1], off_s[K - 1] + Nk
        c2_lo, c2_hi = off_c[K - 2], off_s[K - 2] + Nk
        G_km1 = {key: val for key, val in mat_d["G_diag"].items() if c1_lo <= key[0] < c1_hi and c1_lo <= key[1] < c1_hi}
        G_km2 = {key: val for key, val in mat_d["G_diag"].items() if c2_lo <= key[0] < c2_hi and c2_lo <= key[1] < c2_hi}
        coo_G1 = quantize_dict_with_exps(G_km1, exps_r, B_A=B_A)
        coo_G2 = quantize_dict_with_exps(G_km2, exps_r, B_A=B_A)

        # Shell deduction sparse template: diag 1/(2n+1) on outer shell n in [N - B_buf, N - 1]!
        shell_d = {}
        for n in range(N - B_buf, N):
            inv_n = iv_from_frac(F(1, 2 * n + 1))
            shell_d[(n - 1, n - 1)] = inv_n
            for k in range(1, K):
                ic = off_c[k] + (n - 2); is_ = off_s[k] + (n - 2)
                shell_d[(ic, ic)] = inv_n; shell_d[(is_, is_)] = inv_n
        coo_sh_z = quantize_dict_with_exps(shell_d, exps_z, B_A=B_A)
        coo_sh_r = quantize_dict_with_exps(shell_d, exps_r, B_A=B_A)

        def check_endpoint(is_zero_re, x0_f, x1_f, x2r_f, x2i_f):
            r_iv = ZERO_IV if is_zero_re else Re_iv
            th0_iv = iv_from_frac(x0_f) * m0_iv
            th1_iv = iv_from_frac(x1_f) * m1_iv
            th2r_iv = iv_from_frac(x2r_f) * m2_iv
            th2i_iv = iv_from_frac(x2i_f) * m2_iv
            th2_abs = iv.sqrt(th2r_iv * th2r_iv + th2i_iv * th2i_iv)

            C_b = HALF_IV * (s_iv + del_st) + r_iv * (HALF_IV * mat_d["MW"] + abs(th0_iv) * mat_d["M_chip"])
            C_1 = r_iv * abs(th1_iv) * mat_d["phi1_d"]["strain_F"] if mat_d["phi1_d"] is not None else ZERO_IV
            C_2 = r_iv * th2_abs * mat_d["phi2_d"]["strain_F"] if mat_d["phi2_d"] is not None else ZERO_IV

            if (K_alpha_sq - C_b - iv.mpf(2) * C_1 - iv.mpf(2) * C_2).a <= 0:
                raise ArithmeticError(f"Horizontal tail check failed at stage {idx_st}")
            C_tot = C_b + iv.mpf(3) * C_1 + iv.mpf(3) * C_2
            if (HALF_IV - C_tot * eps_N * eps_N).a <= 0:
                raise ArithmeticError(f"Vertical tail check failed at stage {idx_st}")
            shell_c = iv.mpf(2) * (C_tot * eps_N * eps_S) ** 2

            if is_zero_re:
                M_v = M_zero_base.copy(); E_v = E_zero_base.copy()
                add_scaled_coo_exact(M_v, E_v, coo_sh_z, -shell_c, S_x=18)
            else:
                M_v = M_lin_base.copy(); E_v = E_lin_base.copy()
                if x0_f != 0:
                    add_scaled_coo_exact(M_v, E_v, coo_N0, iv_from_frac(x0_f), S_x=18)
                if x1_f != 0:
                    add_scaled_coo_exact(M_v, E_v, coo_N1, iv_from_frac(x1_f), S_x=18)
                if x2r_f != 0:
                    add_scaled_coo_exact(M_v, E_v, coo_N2r, iv_from_frac(x2r_f), S_x=18)
                if x2i_f != 0:
                    add_scaled_coo_exact(M_v, E_v, coo_N2i, iv_from_frac(x2i_f), S_x=18)
                e_km1 = C_1 + C_2
                if e_km1.b > 0:
                    add_scaled_coo_exact(M_v, E_v, coo_G1, -e_km1, S_x=16)
                if C_2.b > 0:
                    add_scaled_coo_exact(M_v, E_v, coo_G2, -C_2, S_x=16)
                add_scaled_coo_exact(M_v, E_v, coo_sh_r, -shell_c, S_x=18)

            return certify_spd_from_exact_int(M_v, E_v, B_A=B_A, B_R=26)

        # Check Re = 0 endpoint ONCE!
        g0 = check_endpoint(True, F(0), F(0), F(0), F(0))
        # Check Re = R across ALL exact outer polytope vertices!
        g_min = g0
        for (x0_f, x1_f, x2r_f, x2i_f) in verts:
            gv = check_endpoint(False, x0_f, x1_f, x2r_f, x2i_f)
            if gv < g_min:
                g_min = gv
        if g_min < min_gersh_all:
            min_gersh_all = g_min

        print(f"  [CERT] St {idx_st:2d} (K={K},N={N},dim={dim_tot},V={len(verts):2d}): "
              f"b_out={float(b_out_f):.6f} m=({float(m0_iv.b):.4f},{float(m1_iv.b):.4f},{float(m2_iv.b):.4f}) "
              f"min_gersh={g_min:.6f} ({time.time()-ts:.2f}s)", file=sys.stderr, flush=True)

        prev_state = {
            "s0_iv": s0_iv, "chi_poly_f": mat_d["chi_poly_f"], "chi_norm": mat_d["chi_norm"],
            "s1_iv": s1_iv, "phi1_d": mat_d["phi1_d"],
            "s2_iv": s2_iv, "phi2_d": mat_d["phi2_d"],
        }
        b_prev_iv = iv_from_frac(b_out_f)

    print(f"[CERT] ALL {len(stages)} STAGES CERTIFIED FOR 0 < Re <= {Re_frac} in {time.time()-t0:.2f}s! "
          f"(worst Gershgorin ratio = {min_gersh_all:.6f})", file=sys.stderr, flush=True)
    return min_gersh_all


# ---------------------------------------------------------------------------
# 6. Embedded 8-Stage Certificate for All 0 < Re <= 310 (L = 1659/1000)
# ---------------------------------------------------------------------------
R_MAX = F(310)
K_CUT = 9
N_CUT = 46
B_BUF = 18
DELTA = F(1, 10000)

STAGES = [
  {
    "w": [
      "1.441524",
      "-0.441377",
      "-0.244098",
      "0.173086",
      "0.013565",
      "-0.029311",
      "0.003061"
    ],
    "s": "19.50000",
    "s0": "0.000000",
    "c_chi": [
      "1.000000",
      "0.000000",
      "0.000000"
    ],
    "s1": "0.000000",
    "c_phi1": [
      "1"
    ],
    "s2": "0",
    "c_phi2": [
      "1"
    ],
    "b_out": "0.122810"
  },
  {
    "w": [
      "1.022055",
      "-0.356102",
      "-0.122250",
      "0.125429",
      "0.002360",
      "-0.011842",
      "0.004513"
    ],
    "s": "11.50073",
    "s0": "1.503872",
    "c_chi": [
      "1.000000",
      "0.728475",
      "-0.361105"
    ],
    "s1": "-0.169003",
    "c_phi1": [
      "1.000000",
      "-0.190571",
      "-1.097194",
      "0.201123",
      "0.135511",
      "0.580361",
      "0.945186"
    ],
    "s2": "0",
    "c_phi2": [
      "1"
    ],
    "b_out": "0.108760"
  },
  {
    "w": [
      "0.651723",
      "-0.449696",
      "0.042187",
      "0.021526",
      "-0.043704",
      "-0.002845",
      "0.002996"
    ],
    "s": "6.70080",
    "s0": "2.735780",
    "c_chi": [
      "1.000000",
      "0.679026",
      "-0.399590"
    ],
    "s1": "-0.269235",
    "c_phi1": [
      "1.000000",
      "-0.008871",
      "-0.342006",
      "-0.323652",
      "-0.253140",
      "0.815570",
      "0.885033"
    ],
    "s2": "0",
    "c_phi2": [
      "1"
    ],
    "b_out": "0.096960"
  },
  {
    "w": [
      "0.416838",
      "-0.282182",
      "0.053512",
      "-0.002700",
      "-0.001479",
      "-0.000221",
      "0.001010"
    ],
    "s": "4.00080",
    "s0": "3.942458",
    "c_chi": [
      "1.000000",
      "0.626051",
      "-0.459910"
    ],
    "s1": "-0.400291",
    "c_phi1": [
      "1.000000",
      "0.303195",
      "-0.278863",
      "-0.775162",
      "-0.046351",
      "0.501267",
      "0.432370"
    ],
    "s2": "-0.047895",
    "c_phi2": [
      "1.000000",
      "0.712702",
      "-1.751143",
      "-0.422889",
      "-1.065748",
      "0.758832"
    ],
    "b_out": "0.085850"
  },
  {
    "w": [
      "0.272163",
      "-0.082123",
      "0.067925",
      "-0.013211",
      "0.002121",
      "-0.005203",
      "0.002910"
    ],
    "s": "2.21462",
    "s0": "4.423928",
    "c_chi": [
      "1.000000",
      "0.660853",
      "-0.380342"
    ],
    "s1": "-0.469848",
    "c_phi1": [
      "1.000000",
      "0.412828",
      "-0.578672",
      "-0.772942",
      "-0.249253",
      "0.342987",
      "0.654172"
    ],
    "s2": "-0.063497",
    "c_phi2": [
      "1.000000",
      "1.384039",
      "-0.992018",
      "-2.589436",
      "-0.339889",
      "1.327638"
    ],
    "b_out": "0.074065"
  },
  {
    "w": [
      "0.270970",
      "-0.066333",
      "0.030131",
      "-0.006526",
      "0.004039",
      "-0.004128",
      "0.001766"
    ],
    "s": "4.50937",
    "s0": "5.214978",
    "c_chi": [
      "1.000000",
      "0.542987",
      "-0.340491"
    ],
    "s1": "-0.474760",
    "c_phi1": [
      "1.000000",
      "0.442554",
      "-0.592160",
      "-0.742417",
      "-0.265908",
      "0.151390",
      "0.462166"
    ],
    "s2": "-0.088010",
    "c_phi2": [
      "1.000000",
      "0.999137",
      "-0.920582",
      "-1.377949",
      "-0.646938",
      "0.563119"
    ],
    "b_out": "0.051944"
  },
  {
    "w": [
      "0.036036",
      "-0.001073",
      "0.004054",
      "-0.000989",
      "0.000245",
      "-0.000378",
      "0.000210"
    ],
    "s": "2.52625",
    "s0": "4.549904",
    "c_chi": [
      "1.000000",
      "0.673347",
      "-0.344414"
    ],
    "s1": "-0.570550",
    "c_phi1": [
      "1.000000",
      "0.447723",
      "-0.558958",
      "-0.766640",
      "-0.248504",
      "0.343065",
      "0.591315"
    ],
    "s2": "-0.154657",
    "c_phi2": [
      "1.000000",
      "1.792790",
      "-0.973194",
      "-1.844324",
      "-0.531833",
      "0.003351"
    ],
    "b_out": "0.008670"
  },
  {
    "w": [
      "0.000000",
      "0.000000",
      "0.000000",
      "0.000000",
      "0.000000",
      "0.000000",
      "0.000000"
    ],
    "s": "0",
    "s0": "0",
    "c_chi": [
      "1.000000",
      "0.000000",
      "0.000000"
    ],
    "s1": "-0.601882",
    "c_phi1": [
      "1.000000",
      "0.324655",
      "-0.368122",
      "-0.921310",
      "0.053437",
      "0.514444",
      "0.345195"
    ],
    "s2": "-0.256959",
    "c_phi2": [
      "1.000000",
      "0.693820",
      "-0.264783",
      "-2.214756",
      "1.034560",
      "-1.461182"
    ],
    "b_out": "0"
  }
]


def main():
    min_gersh = verify_full_chain_rigorous(
        R_MAX, STAGES, K=K_CUT, N=N_CUT, B_buf=B_BUF, delta_frac=DELTA
    )
    if not (min_gersh > 0.0):
        raise ArithmeticError(f"Non-positive Gershgorin margin: {min_gersh}")
    out = {"interval": ["0", f"1/{R_MAX.numerator}"]}
    print(json.dumps(out))


if __name__ == "__main__":
    main()

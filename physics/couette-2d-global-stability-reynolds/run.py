#!/usr/bin/env python3
"""
Certified infinite-dimensional global L^2 stability proof for 2D plane Couette
flow at streamwise period L = 1659/1000 for all Re in (0, 275].

Proves kappa(1659/1000) = 1 / Re_G(1659/1000) in [0, 1/275].

Verification architecture (zero floating-point trust):
  1. All parameters and Legendre moments are computed via exact 3-term Legendre
     recurrences in mpmath interval arithmetic (mpmath.iv, 40 decimal digits)
     with zero numerical quadrature.
  2. Polynomial supremum norms ||1 - W'||_inf, ||chi'||_inf, ||S_1||_inf,
     ||S_2||_inf on [-1, 1] are rigorously upper-bounded by mpmath.iv interval
     subdivision across 256 subintervals covering [-1, 1].
  3. Horizontal tail (|k| >= K = 8) is bounded in velocity norm via the
     symmetric strain-rate tensor S_m of the divergence-free test velocity v_m,
     deducting cross-boundary terms from head modes k = K-2, K-1.
  4. Vertical tail (n > N = 48 inside 0 <= k <= K-1) is eliminated by exact
     Legendre Poincare inequalities and a Schur-complement deduction on the
     outer vertical boundary shell.
  5. Positive definiteness of every augmented matrix M_aug(Re=0, 0) and
     M_aug(Re=275, theta) across all symmetry-reduced vertices is certified via
     Rump's theorem (||I - R M R^T||_inf < 1) using Higham's unconditional
     IEEE-754 binary64 rounding + subnormal + interval-radius error bound.
"""

from fractions import Fraction
import json
import math
import numpy as np
from mpmath import iv

iv.dps = 40

# =============================================================================
# 1. Exact Problem Constants & Certified 8-Stage Certificate (Re <= 275)
# =============================================================================

L_FRAC = Fraction(1659, 1000)
RE_NUM = 275
RE_FRAC = Fraction(RE_NUM, 1)

K_CUT = 8          # Head harmonics k = 1..K_CUT-1 (7 modes); tail is k >= 8
N_VERT = 48        # Head vertical modes per field: U in I P_1..I P_N, psi in I^2 P_2..I^2 P_{N+1}
D_POLY = 14        # Max degree in z of (1 - W'), chi', S_1, S_2
SHELL_U = N_VERT - D_POLY - 2   # 0-based start of U outer shell
SHELL_P = N_VERT - D_POLY - 4   # 0-based start of psi outer shell
SUP_SUBDIV = 256   # Interval subdivisions of [-1, 1] for supremum norms

# Half-octagon enclosing upper half of unit disk {z in C : |z| <= 1, Im z >= 0}
OCT_T = Fraction(4143, 10000)
HALF_OCT_FRAC = (
    (Fraction(1), Fraction(0)),
    (Fraction(1), OCT_T),
    (OCT_T, Fraction(1)),
    (-OCT_T, Fraction(1)),
    (Fraction(-1), OCT_T),
    (Fraction(-1), Fraction(0)),
)

# 8-stage absorbing-ball + final exponential decay certificate at Re = 275.
# Each stage has exact decimal rational parameters; b_out_claim is the
# certified upper bound on the outgoing invariant ball radius (strictly < next b_in).
STAGES = [
    {
        "w": ["0.396581", "-0.211637", "0.037116", "-0.066506", "0.01686", "-0.054451", "0.051641"],
        "s": "19.34946",
        "h0": "0",
        "c3": "0",
        "c5": "0",
        "p1": ["1"],
        "h1": "0",
        "p2": ["1"],
        "h2": "0",
        "b_in": "0",
        "b_out_claim": "0.10580",
        "delta": "0",
    },
    {
        "w": ["0.286325", "-0.15443", "0.021926", "-0.067549", "0.001349", "-0.005481", "0.045967"],
        "s": "12.00681",
        "h0": "9.9883",
        "c3": "1.2538",
        "c5": "0.1764",
        "p1": ["1", "-0.0066", "-0.52957", "-2.54136", "-0.00275", "0.50602", "0.50553"],
        "h1": "10.4447",
        "p2": ["1"],
        "h2": "0",
        "b_in": "0.10582",
        "b_out_claim": "0.09810",
        "delta": "0",
    },
    {
        "w": ["0.264257", "-0.158232", "-0.044216", "-0.089458", "0.004923", "-0.027609", "0.121618"],
        "s": "12.21813",
        "h0": "20.2954",
        "c3": "1.03961",
        "c5": "0.06129",
        "p1": ["1", "0.1101", "-0.94428", "-1.53991", "-0.9583", "0.62909", "0.95499"],
        "h1": "15.8586",
        "p2": ["1"],
        "h2": "0",
        "b_in": "0.09812",
        "b_out_claim": "0.08798",
        "delta": "0",
    },
    {
        "w": ["0.182825", "-0.139893", "0.004255", "-0.053763", "-0.011625", "0.036971", "0.033738"],
        "s": "9.78107",
        "h0": "22.9969",
        "c3": "0.88819",
        "c5": "-0.28902",
        "p1": ["1", "0.14253", "-0.9044", "-1.19632", "-0.54564", "0.59457", "0.43884"],
        "h1": "27.5647",
        "p2": ["1"],
        "h2": "0",
        "b_in": "0.08800",
        "b_out_claim": "0.07005",
        "delta": "0",
    },
    {
        "w": ["0.143608", "-0.105978", "0.016332", "-0.054293", "-0.000002", "0.055323", "-0.007548"],
        "s": "9.63718",
        "h0": "22.7591",
        "c3": "1.12015",
        "c5": "-0.04609",
        "p1": ["1", "0.25249", "-0.55807", "-1.68305", "-0.75231", "-0.38561", "0.97373"],
        "h1": "27.7864",
        "p2": ["1"],
        "h2": "0",
        "b_in": "0.07007",
        "b_out_claim": "0.05743",
        "delta": "0",
    },
    {
        "w": ["0.120696", "-0.103113", "0.010164", "-0.033244", "-0.001621", "0.043006", "-0.018999"],
        "s": "9.61814",
        "h0": "39.7139",
        "c3": "1.07802",
        "c5": "-0.15583",
        "p1": ["1", "0.02918", "-0.17848", "-1.27658", "-0.49989", "-0.24466", "1.23347"],
        "h1": "31.5868",
        "p2": ["1"],
        "h2": "0",
        "b_in": "0.05745",
        "b_out_claim": "0.04806",
        "delta": "0",
    },
    {
        "w": ["0.012773", "-0.044335", "0.047561", "-0.025974", "0.017047", "0.036035", "-0.041569"],
        "s": "9.96275",
        "h0": "44.7568",
        "c3": "0.55493",
        "c5": "-0.48762",
        "p1": ["1", "0.22921", "-0.70226", "-1.13026", "-0.06985", "0.38121", "0.26559"],
        "h1": "51.2891",
        "p2": ["1", "-0.03962", "0.42508", "-0.3564", "-0.65013", "-1.22535", "-0.46761"],
        "h2": "4.0832",
        "b_in": "0.04808",
        "b_out_claim": "0.00440",
        "delta": "0",
    },
    {
        "w": ["0"],
        "s": "0",
        "h0": "0",
        "c3": "0",
        "c5": "0",
        "p1": ["1", "-0.05289", "-0.31851", "-1.31466", "-0.09647", "0.33699", "1.36144"],
        "h1": "62.6993",
        "p2": ["1", "-0.20772", "-0.03553", "0.47545", "-0.12234", "-1.66013", "-1.40921"],
        "h2": "13.4145",
        "b_in": "0.00442",
        "b_out_claim": "0",
        "delta": "0.01",
    },
]


# =============================================================================
# 2. Interval Helpers & Exact Legendre-Basis Sparse Algebra
# =============================================================================

IV_ZERO = iv.mpf(0)
IV_ONE = iv.mpf(1)
IV_TWO = iv.mpf(2)


def frac_to_iv(fr):
    if isinstance(fr, str):
        fr = Fraction(fr)
    elif isinstance(fr, int):
        return iv.mpf(fr)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"Certificate verification failed: {msg}")


def iv_to_mid_rad(x):
    """Convert mpmath.iv interval x = [a, b] to float64 (mid, rad) with
    exact outward-rounded radius so [mid - rad, mid + rad] contains [a, b]."""
    lo = float(x.a)
    hi = float(x.b)
    if not (math.isfinite(lo) and math.isfinite(hi)):
        raise RuntimeError("Non-finite interval endpoint encountered")
    # Outward-round lo down and hi up by 1 ulp to absorb mpf->float64 conversion
    lo_out = math.nextafter(lo, -math.inf) if iv.mpf(lo) > x.a else lo
    hi_out = math.nextafter(hi, math.inf) if iv.mpf(hi) < x.b else hi
    mid = 0.5 * (lo_out + hi_out)
    # Radius must strictly cover both endpoints in exact arithmetic
    r1 = hi_out - mid
    r2 = mid - lo_out
    rad = math.nextafter(max(r1, r2), math.inf)
    # Extra 2-ulp guard for float64 subtraction above
    rad = math.nextafter(math.nextafter(rad, math.inf), math.inf)
    return mid, rad


def mul_z_sparse(vec):
    """Multiply Legendre-basis sparse dict {n: coeff} by z using
    z P_n = ((n+1)/(2n+1)) P_{n+1} + (n/(2n+1)) P_{n-1}."""
    out = {}
    for n, c in vec.items():
        if c == IV_ZERO:
            continue
        denom = iv.mpf(2 * n + 1)
        c_up = c * iv.mpf(n + 1) / denom
        out[n + 1] = out.get(n + 1, IV_ZERO) + c_up
        if n > 0:
            c_dn = c * iv.mpf(n) / denom
            out[n - 1] = out.get(n - 1, IV_ZERO) + c_dn
    return out


def mul_poly_z_sparse(monomials, vec):
    """Multiply sparse Legendre vector by polynomial sum_d monomials[d] z^d
    via Horner's rule."""
    # Find highest nonzero degree
    deg = len(monomials) - 1
    while deg >= 0 and monomials[deg] == IV_ZERO:
        deg -= 1
    if deg < 0:
        return {}
    acc = {n: c * monomials[deg] for n, c in vec.items()}
    for d in range(deg - 1, -1, -1):
        acc = mul_z_sparse(acc)
        cd = monomials[d]
        if cd != IV_ZERO:
            for n, c in vec.items():
                acc[n] = acc.get(n, IV_ZERO) + c * cd
    return acc


def mul_legendre_poly_sparse(leg_coeffs, vec):
    """Multiply sparse Legendre vector by f(z) = sum_m leg_coeffs[m] P_m(z).
    Converts leg_coeffs to monomials in z (deg <= 14) and applies Horner."""
    # Exact Legendre P_m(z) in monomial basis up to len(leg_coeffs)-1
    deg = len(leg_coeffs) - 1
    if deg < 0:
        return {}
    P_mono = [[IV_ONE]]
    if deg >= 1:
        P_mono.append([IV_ZERO, IV_ONE])
    for n in range(1, deg):
        prev = P_mono[n - 1]
        curr = P_mono[n]
        nxt = [IV_ZERO] * (n + 2)
        c1 = iv.mpf(2 * n + 1) / iv.mpf(n + 1)
        c2 = iv.mpf(n) / iv.mpf(n + 1)
        for k, v in enumerate(curr):
            nxt[k + 1] = nxt[k + 1] + c1 * v
        for k, v in enumerate(prev):
            nxt[k] = nxt[k] - c2 * v
        P_mono.append(nxt)
    mono = [IV_ZERO] * (deg + 1)
    for m, cm in enumerate(leg_coeffs):
        if cm != IV_ZERO:
            for k, v in enumerate(P_mono[m]):
                mono[k] = mono[k] + cm * v
    return mul_poly_z_sparse(mono, vec)


def leg_inner(v1, v2):
    """Exact L^2(-1/2, 1/2) inner product of two sparse Legendre vectors:
    int_{-1/2}^{1/2} P_m(2y) P_n(2y) dy = delta_{mn} / (2n + 1)."""
    if len(v1) > len(v2):
        v1, v2 = v2, v1
    acc = IV_ZERO
    for n, c1 in v1.items():
        c2 = v2.get(n)
        if c2 is not None:
            acc = acc + (c1 * c2) / iv.mpf(2 * n + 1)
    return acc


def build_basis_sparse():
    """Exact sparse Legendre representations of U0=I P_n, U1=P_n (n=1..N)
    and B0=I^2 P_n, B1=I P_n, B2=P_n (n=2..N+1)."""
    def IP_vec(n):
        fac = IV_ONE / iv.mpf(2 * (2 * n + 1))
        return {n + 1: fac, n - 1: -fac}

    def I2P_vec(n):
        fac = IV_ONE / iv.mpf(2 * (2 * n + 1))
        up = IP_vec(n + 1)
        dn = IP_vec(n - 1)
        out = {}
        for k, v in up.items():
            out[k] = out.get(k, IV_ZERO) + fac * v
        for k, v in dn.items():
            out[k] = out.get(k, IV_ZERO) - fac * v
        return out

    U0 = [IP_vec(n) for n in range(1, N_VERT + 1)]
    U1 = [{n: IV_ONE} for n in range(1, N_VERT + 1)]
    B0 = [I2P_vec(n) for n in range(2, N_VERT + 2)]
    B1 = [IP_vec(n) for n in range(2, N_VERT + 2)]
    B2 = [{n: IV_ONE} for n in range(2, N_VERT + 2)]
    return U0, U1, B0, B1, B2


def gram_matrix(A_vecs, B_vecs):
    """Exact N x N interval Gram matrix <A_i, B_j>."""
    nA, nB = len(A_vecs), len(B_vecs)
    M = [[IV_ZERO] * nB for _ in range(nA)]
    for i in range(nA):
        vi = A_vecs[i]
        for j in range(nB):
            val = leg_inner(vi, B_vecs[j])
            if val != IV_ZERO:
                M[i][j] = val
    return M


def weighted_gram(A_vecs, B_vecs, mono_weight):
    """Exact N x N interval matrix int_{-1/2}^{1/2} A_i(y) f(2y) B_j(y) dy."""
    WA = [mul_poly_z_sparse(mono_weight, v) for v in A_vecs]
    return gram_matrix(WA, B_vecs)


# =============================================================================
# 3. Exact Interval Supremum Bounds on z in [-1, 1]
# =============================================================================

def eval_legendre_iv(z_iv, max_n):
    P = [IV_ONE, z_iv]
    for n in range(1, max_n):
        P.append((iv.mpf(2 * n + 1) * z_iv * P[n] - iv.mpf(n) * P[n - 1]) / iv.mpf(n + 1))
    return P


def eval_W_monomials(w_iv):
    """Return exact z-monomials for W(z), W'(y) = 2 dW/dz, W''(y) = 4 d^2W/dz^2."""
    max_deg = 2 * len(w_iv) + 1
    W_m = [IV_ZERO] * (max_deg + 1)
    Wp_m = [IV_ZERO] * max_deg
    Wpp_m = [IV_ZERO] * max(1, max_deg - 1)
    for j, cj in enumerate(w_iv):
        p1 = 2 * j + 1
        p2 = 2 * j + 3
        W_m[p1] = W_m[p1] + cj
        W_m[p2] = W_m[p2] - cj
        Wp_m[p1 - 1] = Wp_m[p1 - 1] + IV_TWO * iv.mpf(p1) * cj
        Wp_m[p2 - 1] = Wp_m[p2 - 1] - IV_TWO * iv.mpf(p2) * cj
        if p1 >= 2:
            Wpp_m[p1 - 2] = Wpp_m[p1 - 2] + iv.mpf(4 * p1 * (p1 - 1)) * cj
        Wpp_m[p2 - 2] = Wpp_m[p2 - 2] - iv.mpf(4 * p2 * (p2 - 1)) * cj
    return W_m, Wp_m, Wpp_m


def horner_iv(monos, z_iv):
    acc = IV_ZERO
    for c in reversed(monos):
        acc = acc * z_iv + c
    return acc


def sup_abs_poly_iv(monos):
    """Rigorous upper bound on sup_{z in [-1, 1]} |poly(z)| via interval subdivision."""
    hi = IV_ZERO
    step = IV_TWO / iv.mpf(SUP_SUBDIV)
    for j in range(SUP_SUBDIV):
        a = iv.mpf(-1) + iv.mpf(j) * step
        b = iv.mpf(-1) + iv.mpf(j + 1) * step
        z_iv = iv.mpf([a.a, b.b])
        val = abs(horner_iv(monos, z_iv))
        if val.b > hi.b:
            hi = iv.mpf(val.b)
    return hi


def sup_strain_tensor_iv(p_iv, m, alpha_iv):
    """Rigorous upper bound on sup_{y in [-1/2, 1/2]} ||S_m(y)||_2 where
    S_m = [[p, q], [q, -p]], p = i*m*alpha*phi_m', q = (phi_m'' + m^2*alpha^2*phi_m)/2,
    ||S_m||_2 = sqrt(|p|^2 + |q|^2 + 2*|Im(conj(p)*q)|)."""
    kam = iv.mpf(m) * alpha_iv
    kam2 = kam * kam
    max_deg = len(p_iv) + 3
    hi = IV_ZERO
    step = IV_TWO / iv.mpf(SUP_SUBDIV)
    for j in range(SUP_SUBDIV):
        a = iv.mpf(-1) + iv.mpf(j) * step
        b = iv.mpf(-1) + iv.mpf(j + 1) * step
        z_iv = iv.mpf([a.a, b.b])
        P = eval_legendre_iv(z_iv, max_deg)
        IP = [IV_ZERO] + [(P[n + 1] - P[n - 1]) / iv.mpf(2 * (2 * n + 1)) for n in range(1, max_deg)]
        I2P = [IV_ZERO, IV_ZERO] + [(IP[n + 1] - IP[n - 1]) / iv.mpf(2 * (2 * n + 1)) for n in range(2, max_deg - 1)]
        p0_r, p0_i = IV_ZERO, IV_ZERO
        p1_r, p1_i = IV_ZERO, IV_ZERO
        p2_r, p2_i = IV_ZERO, IV_ZERO
        for idx, c in enumerate(p_iv):
            n = idx + 2
            rem = idx % 4
            if rem == 0:
                p0_r = p0_r + c * I2P[n]; p1_r = p1_r + c * IP[n]; p2_r = p2_r + c * P[n]
            elif rem == 1:
                p0_i = p0_i + c * I2P[n]; p1_i = p1_i + c * IP[n]; p2_i = p2_i + c * P[n]
            elif rem == 2:
                p0_r = p0_r - c * I2P[n]; p1_r = p1_r - c * IP[n]; p2_r = p2_r - c * P[n]
            else:
                p0_i = p0_i - c * I2P[n]; p1_i = p1_i - c * IP[n]; p2_i = p2_i - c * P[n]
        # p = i * kam * (p1_r + i*p1_i) = (-kam*p1_i) + i*(kam*p1_r)
        pr = -kam * p1_i
        pi = kam * p1_r
        qr = (p2_r + kam2 * p0_r) / IV_TWO
        qi = (p2_i + kam2 * p0_i) / IV_TWO
        # |p|^2 + |q|^2 + 2*|Im(conj(p)*q)|, where Im(conj(p)*q) = pr*qi - pi*qr
        im_pq = pr * qi - pi * qr
        norm2 = (pr ** 2) + (pi ** 2) + (qr ** 2) + (qi ** 2) + IV_TWO * abs(im_pq)
        val = iv.sqrt(iv.mpf(norm2.b))
        if val.b > hi.b:
            hi = iv.mpf(val.b)
    return hi


# =============================================================================
# 4. Rump / Higham Certified SPD Verification (Zero Floating-Point Trust)
# =============================================================================

EPS_F64 = float(np.finfo(np.float64).eps)
require(EPS_F64 == 2.0 ** -52, "IEEE-754 binary64 machine epsilon mismatch")
U_F64 = 0.5 * EPS_F64


def certify_spd_rump(M_mid, M_rad, label):
    """Certify that EVERY symmetric matrix M in [M_mid - M_rad, M_mid + M_rad]
    is strictly positive definite via Rump's theorem:
      If ||I - R M R^T||_inf < 1 for all M in [M_mid - M_rad, M_mid + M_rad],
      then R M R^T is strictly diagonally dominant with positive diagonal,
      hence symmetric positive definite, hence M > 0.

    All IEEE-754 binary64 matrix-product errors are rigorously bounded by
    Higham (2002) Lemma 3.5 with unconditional subnormal guard.
    """
    d = M_mid.shape[0]
    require(M_mid.shape == (d, d) and M_rad.shape == (d, d), f"{label}: bad shape")
    require(np.all(np.isfinite(M_mid)) and np.all(np.isfinite(M_rad)), f"{label}: non-finite entries")
    require(np.all(M_rad >= 0.0), f"{label}: negative interval radius")
    require(np.array_equal(M_mid, M_mid.T) and np.array_equal(M_rad, M_rad.T), f"{label}: asymmetric matrix")

    # Compute untrusted approximate inverse Cholesky factor R via diagonal scaling
    diag_m = np.diag(M_mid)
    require(np.all(diag_m > 0.0), f"{label}: non-positive diagonal")
    s_inv = 1.0 / np.sqrt(diag_m)
    M_scaled = (M_mid * s_inv[:, None]) * s_inv[None, :]
    M_scaled = 0.5 * (M_scaled + M_scaled.T)
    try:
        L = np.linalg.cholesky(M_scaled)
    except np.linalg.LinAlgError as exc:
        raise RuntimeError(f"{label}: Cholesky factorization failed ({exc})") from exc
    R = np.linalg.solve(L, np.diag(s_inv))
    require(np.all(np.isfinite(R)), f"{label}: non-finite R")

    # Higham gamma_d = d*u / (1 - d*u), rounded outward
    du = d * U_F64
    require(du < 0.01, f"{label}: dimension too large for gamma_d")
    gamma_d = math.nextafter(du / (1.0 - du), math.inf)
    # Unconditional subnormal guard per inner product of length d
    sub_guard = d * 1e-300

    # Floating-point products A = fl(M_mid @ R^T), B = fl(R @ A), E0 = fl(I - B)
    RT = R.T
    A = M_mid @ RT
    B = R @ A
    E0 = np.eye(d, dtype=np.float64) - B
    require(np.all(np.isfinite(A)) and np.all(np.isfinite(B)) and np.all(np.isfinite(E0)), f"{label}: non-finite product")

    # Exact elementwise bound:
    # |I - R M R^T| <= (1+u)|E0| + |R| M_rad |R^T| + gamma_d |R| |A| + gamma_d |R| |M_mid| |R^T| + subnormal terms
    absR = np.abs(R)
    absRT = absR.T
    absM = np.abs(M_mid)
    absA = np.abs(A)
    absE0 = np.abs(E0)
    ones = np.ones(d, dtype=np.float64)

    # Row-sum upper bounds (each mat-vec has relative error <= gamma_d)
    f_mv = math.nextafter(1.0 + 2.0 * gamma_d, math.inf)
    v1 = f_mv * (absRT @ ones) + sub_guard
    v_rad = f_mv * (M_rad @ v1) + sub_guard
    v_M = f_mv * (absM @ v1) + sub_guard
    v_A = f_mv * (absA @ ones) + sub_guard
    v_rhs = v_rad + gamma_d * v_M + gamma_d * v_A + sub_guard
    row_R = f_mv * (absR @ v_rhs) + sub_guard
    row_E0 = f_mv * (1.0 + 2.0 * U_F64) * (absE0 @ ones) + sub_guard

    row_total = f_mv * (row_E0 + row_R) + sub_guard
    norm_inf = float(np.max(row_total))
    require(math.isfinite(norm_inf) and norm_inf < 1.0, f"{label}: Rump SPD bound {norm_inf:.6e} >= 1")
    return norm_inf


# =============================================================================
# 5. Sparse-Block Assembly into (Mid, Rad) Real-Symmetric Matrices
# =============================================================================

K_MODES = K_CUT - 1
DIM = (1 + 2 * K_MODES) * N_VERT


def sl_U():
    return slice(0, N_VERT)


def sl_R(k):
    return slice((2 * k - 1) * N_VERT, (2 * k) * N_VERT)


def sl_I(k):
    return slice((2 * k) * N_VERT, (2 * k + 1) * N_VERT)


def block_iv_to_mid_rad(mat_iv):
    nr, nc = len(mat_iv), len(mat_iv[0])
    mid = np.zeros((nr, nc), dtype=np.float64)
    rad = np.zeros((nr, nc), dtype=np.float64)
    for i in range(nr):
        row = mat_iv[i]
        for j in range(nc):
            v = row[j]
            if v != IV_ZERO:
                m, r = iv_to_mid_rad(v)
                mid[i, j] = m
                rad[i, j] = r
    return mid, rad


def add_iv_block_sym(mid_M, rad_M, r_sl, c_sl, B_mid, B_rad):
    """Add symmetric block to (mid_M, rad_M) with outward float64 addition guard."""
    s_mid = mid_M[r_sl, c_sl] + B_mid
    # Addition rounding error <= u * |s_mid| (plus tiny subnormal guard)
    add_err = (2.0 * U_F64) * np.abs(s_mid) + 1e-300
    mid_M[r_sl, c_sl] = s_mid
    rad_M[r_sl, c_sl] = rad_M[r_sl, c_sl] + B_rad + add_err


def add_hermitian_iv(mid_M, rad_M, k1, k2, Hr_iv, Hi_iv):
    """Add Hermitian block H = Hr + i*Hi between mode k1 and mode k2."""
    Hr_m, Hr_r = block_iv_to_mid_rad(Hr_iv)
    Hi_m, Hi_r = block_iv_to_mid_rad(Hi_iv)
    r1, i1 = sl_R(k1), sl_I(k1)
    r2, i2 = sl_R(k2), sl_I(k2)
    if k1 == k2:
        add_iv_block_sym(mid_M, rad_M, r1, r1, Hr_m, Hr_r)
        add_iv_block_sym(mid_M, rad_M, i1, i1, Hr_m, Hr_r)
        add_iv_block_sym(mid_M, rad_M, r1, i1, -Hi_m, Hi_r)
        add_iv_block_sym(mid_M, rad_M, i1, r1, Hi_m, Hi_r)
    else:
        add_iv_block_sym(mid_M, rad_M, r1, r2, Hr_m, Hr_r)
        add_iv_block_sym(mid_M, rad_M, r2, r1, Hr_m.T, Hr_r.T)
        add_iv_block_sym(mid_M, rad_M, i1, i2, Hr_m, Hr_r)
        add_iv_block_sym(mid_M, rad_M, i2, i1, Hr_m.T, Hr_r.T)
        add_iv_block_sym(mid_M, rad_M, r1, i2, -Hi_m, Hi_r)
        add_iv_block_sym(mid_M, rad_M, i2, r1, -Hi_m.T, Hi_r.T)
        add_iv_block_sym(mid_M, rad_M, i1, r2, Hi_m, Hi_r)
        add_iv_block_sym(mid_M, rad_M, r2, i1, Hi_m.T, Hi_r.T)


def add_bilinear_sym_psi1_iv(mid_M, rad_M, Cr_iv, Ci_iv):
    """Add 2 * Re(psi_1^T (Cr + i*Ci) psi_1) after symmetrizing C."""
    Cr_m, Cr_r = block_iv_to_mid_rad(Cr_iv)
    Ci_m, Ci_r = block_iv_to_mid_rad(Ci_iv)
    # Symmetrize cleanly
    Cr_sm = 0.5 * (Cr_m + Cr_m.T)
    Cr_sr = 0.5 * (Cr_r + Cr_r.T) + (2.0 * U_F64) * np.abs(Cr_sm) + 1e-300
    Ci_sm = 0.5 * (Ci_m + Ci_m.T)
    Ci_sr = 0.5 * (Ci_r + Ci_r.T) + (2.0 * U_F64) * np.abs(Ci_sm) + 1e-300
    rk, ik = sl_R(1), sl_I(1)
    add_iv_block_sym(mid_M, rad_M, rk, rk, 2.0 * Cr_sm, 2.0 * Cr_sr)
    add_iv_block_sym(mid_M, rad_M, ik, ik, -2.0 * Cr_sm, 2.0 * Cr_sr)
    add_iv_block_sym(mid_M, rad_M, rk, ik, -2.0 * Ci_sm, 2.0 * Ci_sr)
    add_iv_block_sym(mid_M, rad_M, ik, rk, -2.0 * Ci_sm.T, 2.0 * Ci_sr.T)


def mat_scale_add(A, sA, B, sB):
    n = len(A)
    return [[A[i][j] * sA + B[i][j] * sB for j in range(n)] for i in range(n)]


def mat_add3(A, sA, B, sB, C, sC):
    n = len(A)
    return [[A[i][j] * sA + B[i][j] * sB + C[i][j] * sC for j in range(n)] for i in range(n)]


def mat_sub_t(A):
    """Return A - A^T."""
    n = len(A)
    return [[A[i][j] - A[j][i] for j in range(n)] for i in range(n)]


def mat_vec_iv(M, v):
    n = len(M)
    out = [IV_ZERO] * n
    for i in range(n):
        acc = IV_ZERO
        row = M[i]
        for j, vj in enumerate(v):
            if vj != IV_ZERO and row[j] != IV_ZERO:
                acc = acc + row[j] * vj
        out[i] = acc
    return out


# =============================================================================
# 6. Main Verification Pipeline
# =============================================================================

def verify_all():
    alpha_iv = IV_TWO * iv.pi / frac_to_iv(L_FRAC)
    Re_iv = frac_to_iv(RE_FRAC)

    # Verify HALF_OCT strictly encloses upper half of unit disk:
    # Sloping edges x + y = 1 + t and -x + y = 1 + t have distance (1 + t)/sqrt(2) from origin.
    oct_t_iv = frac_to_iv(OCT_T)
    edge_dist = (IV_ONE + oct_t_iv) / iv.sqrt(IV_TWO)
    require(edge_dist.a > IV_ONE, "HALF_OCT does not strictly enclose unit disk")
    oct_r_iv = iv.sqrt(IV_ONE + oct_t_iv * oct_t_iv)

    # Precompute exact sparse Legendre basis & base Gram matrices
    U0, U1, B0, B1, B2 = build_basis_sparse()
    MU0 = gram_matrix(U0, U0)
    MU1 = gram_matrix(U1, U1)
    M0 = gram_matrix(B0, B0)
    M1 = gram_matrix(B1, B1)
    M2 = gram_matrix(B2, B2)
    C01 = gram_matrix(B0, B1)
    Y_mono = [IV_ZERO, IV_ONE / IV_TWO]  # y = z / 2
    Y00 = weighted_gram(B0, B0, Y_mono)
    Y11 = weighted_gram(B1, B1, Y_mono)

    # Precompute vertical Poincare constants in mpmath.iv
    eps0_T = IV_ONE / iv.sqrt(iv.mpf((2 * N_VERT + 1) * (2 * N_VERT + 5)))
    eps0_S = IV_ONE / iv.sqrt(iv.mpf((2 * SHELL_U + 1) * (2 * SHELL_U + 5)))
    eps1_T = IV_ONE / iv.sqrt(iv.mpf((2 * N_VERT + 3) * (2 * N_VERT + 7)))
    eps1_S = IV_ONE / iv.sqrt(iv.mpf((2 * (SHELL_P + 1) + 1) * (2 * (SHELL_P + 1) + 5)))
    eps2_T = eps1_T / iv.sqrt(iv.mpf((2 * N_VERT + 1) * (2 * N_VERT + 5)))
    eps2_S = eps1_S / iv.sqrt(iv.mpf((2 * (SHELL_P + 1) - 1) * (2 * (SHELL_P + 1) + 3)))

    eps_T_max = eps0_T
    eps_S_max = eps0_S
    for k in range(1, K_MODES + 1):
        ka = iv.mpf(k) * alpha_iv
        et_k = iv.sqrt(eps1_T * eps1_T + ka * ka * eps2_T * eps2_T) / iv.sqrt(IV_TWO)
        es_k = iv.sqrt(eps1_S * eps1_S + ka * ka * eps2_S * eps2_S) / iv.sqrt(IV_TWO)
        if et_k.b > eps_T_max.b:
            eps_T_max = iv.mpf(et_k.b)
        if es_k.b > eps_S_max.b:
            eps_S_max = iv.mpf(es_k.b)
    ka_max = iv.mpf(K_MODES) * alpha_iv
    D_cross = IV_TWO * ka_max * ka_max * eps1_S * eps1_T + (ka_max ** 4) * eps2_S * eps2_T

    # Check stage-to-stage ball chaining strictly in exact Fraction arithmetic
    prev_b_out = Fraction(0)
    for idx, st in enumerate(STAGES):
        b_in_f = Fraction(st["b_in"])
        b_out_f = Fraction(st["b_out_claim"])
        if idx == 0:
            require(b_in_f == 0, "Stage 1 must be global (b_in == 0)")
            require(Fraction(st["h0"]) == 0 and Fraction(st["h1"]) == 0 and Fraction(st["h2"]) == 0,
                    "Stage 1 must have h0 = h1 = h2 = 0")
        else:
            require(b_in_f > prev_b_out, f"Stage {idx+1}: b_in={b_in_f} not strictly > prev b_out={prev_b_out}")
        if idx < len(STAGES) - 1:
            require(Fraction(st["s"]) > 0 and b_out_f > 0, f"Stage {idx+1}: absorbing stage needs s > 0, b_out > 0")
        else:
            require(Fraction(st["s"]) == 0 and Fraction(st["h0"]) == 0 and all(Fraction(x) == 0 for x in st["w"]),
                    "Final stage must have W = 0, s = 0, h0 = 0")
            require(Fraction(st["delta"]) > 0, "Final stage must have delta > 0")
        prev_b_out = b_out_f

    # Verify every stage at Re = 0 (apex) and Re = 275 (all symmetry-reduced vertices)
    max_rump_all = 0.0
    for idx, st in enumerate(STAGES, 1):
        w_iv = [frac_to_iv(x) for x in st["w"]]
        s_iv = frac_to_iv(st["s"])
        h0_iv = frac_to_iv(st["h0"])
        c3_iv = frac_to_iv(st["c3"])
        c5_iv = frac_to_iv(st["c5"])
        p1_iv = [frac_to_iv(x) for x in st["p1"]]
        h1_iv = frac_to_iv(st["h1"])
        p2_iv = [frac_to_iv(x) for x in st["p2"]]
        h2_iv = frac_to_iv(st["h2"])
        b_in_iv = frac_to_iv(st["b_in"])
        b_out_iv = frac_to_iv(st["b_out_claim"])
        delta_iv = frac_to_iv(st["delta"])

        # Polynomials W, 1 - W', W'' + s*W
        W_m, Wp_m, Wpp_m = eval_W_monomials(w_iv)
        one_minus_Wp = [IV_ONE - Wp_m[0]] + [-c for c in Wp_m[1:]]
        W_sup = sup_abs_poly_iv(one_minus_Wp)

        # W^2 norm (exact Legendre inner product of W with W)
        W_leg = mul_poly_z_sparse(W_m, {0: IV_ONE})
        W_norm2 = leg_inner(W_leg, W_leg)

        # chi = I P_1 + c3 I P_3 + c5 I P_5 (even -> <chi, W> = 0 identically!)
        chi_vec = [IV_ZERO] * N_VERT
        chi_vec[0] = IV_ONE
        chi_vec[2] = c3_iv
        chi_vec[4] = c5_iv
        u_chi0 = mat_vec_iv(MU0, chi_vec)
        u_chi1 = mat_vec_iv(MU1, chi_vec)
        chi_n2 = sum(chi_vec[i] * u_chi0[i] for i in (0, 2, 4))
        require(chi_n2.a > IV_ZERO, f"Stage {idx}: chi_n2 <= 0")
        # chi'(y) = P_1(z) + c3 P_3(z) + c5 P_5(z) in z-monomials:
        # P_1 = z, P_3 = (5 z^3 - 3 z)/2, P_5 = (63 z^5 - 70 z^3 + 15 z)/8
        chi1_mono = [
            IV_ZERO,
            IV_ONE - iv.mpf(3) / IV_TWO * c3_iv + iv.mpf(15) / iv.mpf(8) * c5_iv,
            IV_ZERO,
            iv.mpf(5) / IV_TWO * c3_iv - iv.mpf(70) / iv.mpf(8) * c5_iv,
            IV_ZERO,
            iv.mpf(63) / iv.mpf(8) * c5_iv,
        ]
        chi_sup = sup_abs_poly_iv(chi1_mono)

        # Phased test functions phi_1, phi_2 and exact Mk1, Mk2, ||S_m||_inf
        def prep_phi(p_list, m):
            kam = iv.mpf(m) * alpha_iv
            G_m = mat_scale_add(M1, IV_ONE, M0, kam * kam)
            cr = [IV_ZERO] * N_VERT
            ci = [IV_ZERO] * N_VERT
            for j, c in enumerate(p_list):
                rem = j % 4
                if rem == 0: cr[j] = c
                elif rem == 1: ci[j] = c
                elif rem == 2: cr[j] = -c
                else: ci[j] = -c
            G_cr = mat_vec_iv(G_m, cr)
            G_ci = mat_vec_iv(G_m, ci)
            Mk = sum(cr[j] * G_cr[j] + ci[j] * G_ci[j] for j in range(len(p_list)))
            require(Mk.a > IV_ZERO, f"Stage {idx}: Mk_{m} <= 0")
            S_sup = sup_strain_tensor_iv(p_list, m, alpha_iv)
            # Sparse Legendre vectors of Re(phi_m), Im(phi_m), Re(phi_m'), Im(phi_m')
            p0_r, p0_i, p1_r, p1_i = {}, {}, {}, {}
            for j in range(len(p_list)):
                if cr[j] != IV_ZERO:
                    for n, v in B0[j].items(): p0_r[n] = p0_r.get(n, IV_ZERO) + cr[j] * v
                    for n, v in B1[j].items(): p1_r[n] = p1_r.get(n, IV_ZERO) + cr[j] * v
                if ci[j] != IV_ZERO:
                    for n, v in B0[j].items(): p0_i[n] = p0_i.get(n, IV_ZERO) + ci[j] * v
                    for n, v in B1[j].items(): p1_i[n] = p1_i.get(n, IV_ZERO) + ci[j] * v
            return cr, ci, G_m, G_cr, G_ci, Mk, S_sup, p0_r, p0_i, p1_r, p1_i

        c1r, c1i, G1, v1r, v1i, Mk1, S1_sup, p10r, p10i, p11r, p11i = prep_phi(p1_iv, 1)
        c2r, c2i, G2, v2r, v2i, Mk2, S2_sup, p20r, p20i, p21r, p21i = prep_phi(p2_iv, 2)

        gam1 = h1_iv * Mk1
        gam2 = h2_iv * Mk2
        gam_hi = iv.mpf(max(gam1.b, gam2.b))
        require(gam_hi.b < IV_ONE, f"Stage {idx}: gamma = {float(gam_hi.b):.6f} >= 1")

        # Parameter bounds m0, m1, m2 (upper endpoints -> strictly conservative!)
        m0_iv = iv.mpf((h0_iv * b_in_iv * iv.sqrt(chi_n2)).b) if h0_iv != IV_ZERO else IV_ZERO
        m1_iv = iv.mpf((h1_iv * b_in_iv * iv.sqrt(Mk1 / IV_TWO)).b) if h1_iv != IV_ZERO else IV_ZERO
        m2_iv = iv.mpf((h2_iv * b_in_iv * iv.sqrt(Mk2 / IV_TWO)).b) if h2_iv != IV_ZERO else IV_ZERO

        # 1. Horizontal tail inequality (k >= K_CUT)
        c1_h = iv.mpf((IV_TWO * Re_iv * m1_iv * S1_sup).b)
        c2_h = iv.mpf((IV_TWO * Re_iv * m2_iv * oct_r_iv * S2_sup).b)
        rhs_horiz = s_iv + delta_iv + Re_iv * W_sup + IV_TWO * Re_iv * m0_iv * chi_sup + IV_TWO * c1_h + IV_TWO * c2_h
        lhs_horiz = IV_TWO * ((iv.mpf(K_CUT) * alpha_iv) ** 2 + iv.pi * iv.pi)
        require(lhs_horiz.a > rhs_horiz.b, f"Stage {idx}: horizontal tail check failed")

        # 2. Vertical tail Schur-complement deduction (n > N_VERT inside 0 <= k < K_CUT)
        # Non-overlapping uniform bound C_B across all non-diffusion + horizontal-boundary terms:
        C_B = iv.mpf((s_iv + delta_iv + Re_iv * W_sup + IV_TWO * Re_iv * m0_iv * chi_sup
                      + iv.mpf(3) * c1_h + iv.mpf(4) * c2_h).b)
        rem_T = IV_ONE - C_B * eps_T_max * eps_T_max
        require(rem_T.a > IV_ZERO, f"Stage {idx}: vertical tail rem_T <= 0")
        cross_c = C_B * eps_S_max * eps_T_max + D_cross
        eta_shell = iv.mpf(((cross_c * cross_c) / rem_T).b)

        # Build Re-independent part M_0 and Re-linear part M_Re1 of M_lin
        # (so M_lin(Re) = M_0 + Re * M_Re1, with SAME worst-case tail deductions at Re=0 and Re=275!)
        def build_Mlin(Re_val):
            mid_M = np.zeros((DIM, DIM), dtype=np.float64)
            rad_M = np.zeros((DIM, DIM), dtype=np.float64)

            # Mean U block
            MU_blk = mat_scale_add(MU1, IV_ONE, MU0, -(s_iv + delta_iv) / IV_TWO)
            if h0_iv != IV_ZERO:
                for i in range(N_VERT):
                    for j in range(N_VERT):
                        MU_blk[i][j] = (MU_blk[i][j]
                                        + h0_iv * (u_chi0[i] * u_chi1[j] + u_chi1[i] * u_chi0[j])
                                        - s_iv * h0_iv * (u_chi0[i] * u_chi0[j]))
            for j in range(SHELL_U, N_VERT):
                MU_blk[j][j] = MU_blk[j][j] - eta_shell * MU1[j][j]
            mU, rU = block_iv_to_mid_rad(MU_blk)
            add_iv_block_sym(mid_M, rad_M, sl_U(), sl_U(), mU, rU)

            # Shear matrix C_sh = int (1 - W') (B0 B1^T - B1 B0^T) dy (skew-symmetric, real)
            if Re_val != IV_ZERO:
                W01 = weighted_gram(B0, B1, one_minus_Wp)
                C_sh = mat_sub_t(W01)
            else:
                C_sh = None

            for k in range(1, K_MODES + 1):
                ka = iv.mpf(k) * alpha_iv
                ka2 = ka * ka
                Gk = mat_scale_add(M1, IV_ONE, M0, ka2)
                Dk = mat_add3(M2, IV_ONE, M1, IV_TWO * ka2, M0, ka2 * ka2)
                h_ded = IV_ZERO
                if k == K_CUT - 1:
                    h_ded = h_ded + c1_h + c2_h
                if k == K_CUT - 2:
                    h_ded = h_ded + c2_h
                Hr = mat_scale_add(Dk, IV_TWO, Gk, -(s_iv + delta_iv + h_ded))
                for j in range(SHELL_P, N_VERT):
                    Hr[j][j] = Hr[j][j] - eta_shell * IV_TWO * M2[j][j]
                if Re_val != IV_ZERO:
                    Hi = [[Re_val * ka * C_sh[i][j] for j in range(N_VERT)] for i in range(N_VERT)]
                else:
                    Hi = [[IV_ZERO] * N_VERT for _ in range(N_VERT)]

                # Harmonic quartic linear terms for k = 1, 2
                if (k == 1 and h1_iv != IV_ZERO) or (k == 2 and h2_iv != IV_ZERO):
                    hm = h1_iv if k == 1 else h2_iv
                    cmr, cmi = (c1r, c1i) if k == 1 else (c2r, c2i)
                    vmr, vmi = (v1r, v1i) if k == 1 else (v2r, v2i)
                    # w = (Dk + Re * S_k^*) c_k, where S_k = i*ka*(C01 + Y11 + ka^2*Y00)
                    # => S_k^* = -i*ka*(C01^T + Y11 + ka^2*Y00) (real symmetric Y11, Y00!)
                    Dc_r = mat_vec_iv(Dk, cmr)
                    Dc_i = mat_vec_iv(Dk, cmi)
                    if Re_val != IV_ZERO:
                        # A_sk = C01^T + Y11 + ka^2 * Y00
                        A_sk = [[C01[j][i] + Y11[i][j] + ka2 * Y00[i][j] for j in range(N_VERT)] for i in range(N_VERT)]
                        Ac_r = mat_vec_iv(A_sk, cmr)
                        Ac_i = mat_vec_iv(A_sk, cmi)
                        # (-i * Re * ka) * (Ac_r + i*Ac_i) = (Re*ka*Ac_i) + i*(-Re*ka*Ac_r)
                        wmr = [Dc_r[i] + Re_val * ka * Ac_i[i] for i in range(N_VERT)]
                        wmi = [Dc_i[i] - Re_val * ka * Ac_r[i] for i in range(N_VERT)]
                    else:
                        wmr, wmi = Dc_r, Dc_i
                    # Add -hm * (v w^* + w v^*) + s * hm * (v v^*)
                    # Re(v w^* + w v^*) = 2*(vr wr^T + vi wi^T)
                    # Im(v w^* + w v^*) = (vi wr^T - vr wi^T) + (wi vr^T - wr vi^T)
                    for i in range(N_VERT):
                        for j in range(N_VERT):
                            re_vw = (vmr[i] * wmr[j] + vmi[i] * wmi[j]) + (wmr[i] * vmr[j] + wmi[i] * vmi[j])
                            im_vw = (vmi[i] * wmr[j] - vmr[i] * wmi[j]) + (wmi[i] * vmr[j] - wmr[i] * vmi[j])
                            re_vv = vmr[i] * vmr[j] + vmi[i] * vmi[j]
                            im_vv = vmi[i] * vmr[j] - vmr[i] * vmi[j]
                            Hr[i][j] = Hr[i][j] - hm * re_vw + s_iv * hm * re_vv
                            Hi[i][j] = Hi[i][j] - hm * im_vw + s_iv * hm * im_vv

                add_hermitian_iv(mid_M, rad_M, k, k, Hr, Hi)
            return mid_M, rad_M

        # Build forcing f0 (exact Legendre inner product <U0_i, W'' + s*W>)
        max_len = max(len(W_m), len(Wpp_m))
        f0_mono = [IV_ZERO] * max_len
        for j in range(len(W_m)):
            f0_mono[j] = f0_mono[j] + s_iv * W_m[j]
        for j in range(len(Wpp_m)):
            f0_mono[j] = f0_mono[j] + Wpp_m[j]
        f0_leg = mul_poly_z_sparse(f0_mono, {0: IV_ONE})
        f0_mid = np.zeros(DIM, dtype=np.float64)
        f0_rad = np.zeros(DIM, dtype=np.float64)
        for i in range(N_VERT):
            v = leg_inner(U0[i], f0_leg)
            if v != IV_ZERO:
                f0_mid[i], f0_rad[i] = iv_to_mid_rad(v)

        # Augment helper: for s > 0, append [-0.5*f0; c_lo] where c = s*(q* - 0.5*||W||^2)
        if s_iv != IV_ZERO:
            q_star = (IV_ONE - gam_hi) * b_out_iv * b_out_iv / IV_TWO
            c_iv = s_iv * (q_star - W_norm2 / IV_TWO)
            require(c_iv.a > IV_ZERO, f"Stage {idx}: augmented corner c <= 0")
            c_mid, c_rad = iv_to_mid_rad(c_iv)

        def check_aug(M_m, M_r, tag):
            if s_iv != IV_ZERO:
                Am = np.zeros((DIM + 1, DIM + 1), dtype=np.float64)
                Ar = np.zeros((DIM + 1, DIM + 1), dtype=np.float64)
                Am[:DIM, :DIM] = M_m
                Ar[:DIM, :DIM] = M_r
                Am[:DIM, DIM] = -0.5 * f0_mid
                Am[DIM, :DIM] = -0.5 * f0_mid
                Ar[:DIM, DIM] = 0.5 * f0_rad
                Ar[DIM, :DIM] = 0.5 * f0_rad
                Am[DIM, DIM] = c_mid
                Ar[DIM, DIM] = c_rad
                return certify_spd_rump(Am, Ar, tag)
            return certify_spd_rump(M_m, M_r, tag)

        # (A) Check Re = 0 apex (theta = 0)
        M0_mid, M0_rad = build_Mlin(IV_ZERO)
        r0 = check_aug(M0_mid, M0_rad, f"Stage {idx} Re=0")
        max_rump_all = max(max_rump_all, r0)

        # (B) Build Re = RE_NUM linear + nonlinear matrices
        Mlin_mid, Mlin_rad = build_Mlin(Re_iv)

        # Nonlinear M_th0 (when m0 > 0)
        if m0_iv != IV_ZERO:
            chi_neg2 = [-IV_TWO * c for c in chi1_mono]
            C_chi = mat_sub_t(weighted_gram(B0, B1, chi_neg2))
            Mth0_mid = np.zeros((DIM, DIM), dtype=np.float64)
            Mth0_rad = np.zeros((DIM, DIM), dtype=np.float64)
            Z_blk = [[IV_ZERO] * N_VERT for _ in range(N_VERT)]
            for k in range(1, K_MODES + 1):
                ka = iv.mpf(k) * alpha_iv
                Hi = [[Re_iv * ka * C_chi[i][j] for j in range(N_VERT)] for i in range(N_VERT)]
                add_hermitian_iv(Mth0_mid, Mth0_rad, k, k, Z_blk, Hi)
        else:
            Mth0_mid = Mth0_rad = None

        # Nonlinear M_thm builder in exact mpmath.iv (only when m_m > 0)
        def build_Mthm_iv(m, pm0_r, pm0_i, pm1_r, pm1_i, need_im):
            Mre_m = np.zeros((DIM, DIM), dtype=np.float64)
            Mre_r = np.zeros((DIM, DIM), dtype=np.float64)
            Mim_m = np.zeros((DIM, DIM), dtype=np.float64) if need_im else None
            Mim_r = np.zeros((DIM, DIM), dtype=np.float64) if need_im else None
            kam = iv.mpf(m) * alpha_iv
            # Convert conj(phi_m) = pm0_r - i*pm0_i and conj(phi_m') = pm1_r - i*pm1_i to z-monomials
            def leg_dict_to_list(d):
                mx = max(d.keys(), default=0)
                return [d.get(k, IV_ZERO) for k in range(mx + 1)]
            # Multiply basis vectors by conj(phi_m) and conj(phi_m') via exact Legendre product
            l0r = leg_dict_to_list(pm0_r)
            l0i = [-x for x in leg_dict_to_list(pm0_i)]
            l1r = leg_dict_to_list(pm1_r)
            l1i = [-x for x in leg_dict_to_list(pm1_i)]

            def wgram_c(A_v, B_v, lr, li):
                Wr = [mul_legendre_poly_sparse(lr, v) for v in A_v]
                Wi = [mul_legendre_poly_sparse(li, v) for v in A_v]
                return gram_matrix(Wr, B_v), gram_matrix(Wi, B_v)

            # Helper for Om_k = ka^2 * B0 - B2
            def make_Om(k):
                ka2 = (iv.mpf(k) * alpha_iv) ** 2
                out = []
                for j in range(N_VERT):
                    d = {n: ka2 * v for n, v in B0[j].items()}
                    for n, v in B2[j].items():
                        d[n] = d.get(n, IV_ZERO) - v
                    out.append(d)
                return out

            # (a) Coupling U with psi_m:
            # H_Um = i*kam*( <U0*c_pm0, Om_m> - <U1*c_pm0, B1> - <U1*c_pm1, B0> )
            Om_m = make_Om(m)
            A1r, A1i = wgram_c(U0, Om_m, l0r, l0i)
            A2r, A2i = wgram_c(U1, B1, l0r, l0i)
            A3r, A3i = wgram_c(U1, B0, l1r, l1i)
            # Inside parens: (A1 - A2 - A3); multiply by i*kam -> real = -kam*(im), imag = +kam*(re)
            HUm_r = [[-kam * (A1i[i][j] - A2i[i][j] - A3i[i][j]) for j in range(N_VERT)] for i in range(N_VERT)]
            HUm_i = [[kam * (A1r[i][j] - A2r[i][j] - A3r[i][j]) for j in range(N_VERT)] for i in range(N_VERT)]
            HUm_rm, HUm_rr = block_iv_to_mid_rad([[Re_iv * HUm_r[i][j] for j in range(N_VERT)] for i in range(N_VERT)])
            HUm_im, HUm_ir = block_iv_to_mid_rad([[Re_iv * HUm_i[i][j] for j in range(N_VERT)] for i in range(N_VERT)])

            add_iv_block_sym(Mre_m, Mre_r, sl_U(), sl_R(m), -HUm_rm, HUm_rr)
            add_iv_block_sym(Mre_m, Mre_r, sl_R(m), sl_U(), -HUm_rm.T, HUm_rr.T)
            add_iv_block_sym(Mre_m, Mre_r, sl_U(), sl_I(m), HUm_im, HUm_ir)
            add_iv_block_sym(Mre_m, Mre_r, sl_I(m), sl_U(), HUm_im.T, HUm_ir.T)
            if need_im:
                add_iv_block_sym(Mim_m, Mim_r, sl_U(), sl_R(m), -HUm_im, HUm_ir)
                add_iv_block_sym(Mim_m, Mim_r, sl_R(m), sl_U(), -HUm_im.T, HUm_ir.T)
                add_iv_block_sym(Mim_m, Mim_r, sl_U(), sl_I(m), -HUm_rm, HUm_rr)
                add_iv_block_sym(Mim_m, Mim_r, sl_I(m), sl_U(), -HUm_rm.T, HUm_rr.T)

            # (b) m == 2: psi_1 with psi_1
            if m == 2:
                Om_1 = make_Om(1)
                C1r, C1i = wgram_c(B1, Om_1, l0r, l0i)
                C2r, C2i = wgram_c(B0, Om_1, l1r, l1i)
                # C11 = i*(2*alpha*C1 + alpha*C2)
                C11_r = [[-(IV_TWO * alpha_iv * C1i[i][j] + alpha_iv * C2i[i][j]) for j in range(N_VERT)] for i in range(N_VERT)]
                C11_i = [[(IV_TWO * alpha_iv * C1r[i][j] + alpha_iv * C2r[i][j]) for j in range(N_VERT)] for i in range(N_VERT)]
                # M_re uses -Re * C11; M_im uses -Re * (-i) * C11 = +i * Re * C11 = Re * (-C11_i + i*C11_r)
                add_bilinear_sym_psi1_iv(
                    Mre_m, Mre_r,
                    [[-Re_iv * C11_r[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                    [[-Re_iv * C11_i[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                )
                if need_im:
                    add_bilinear_sym_psi1_iv(
                        Mim_m, Mim_r,
                        [[-Re_iv * C11_i[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                        [[Re_iv * C11_r[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                    )

            # (c) Mode pairs (k1, k2) with k2 - k1 = m
            for k1 in range(1, K_MODES - m + 1):
                k2 = k1 + m
                ka_1 = iv.mpf(k1) * alpha_iv
                ka_2 = iv.mpf(k2) * alpha_iv
                Om_1 = make_Om(k1)
                Om_2 = make_Om(k2)
                T1r, T1i = wgram_c(Om_1, B1, l0r, l0i)
                T2r, T2i = wgram_c(B1, Om_2, l0r, l0i)
                T3r, T3i = wgram_c(Om_1, B0, l1r, l1i)
                T4r, T4i = wgram_c(B0, Om_2, l1r, l1i)
                # H12 = i*(kam*(T1 + T2) + ka_2*T3 - ka_1*T4)
                H12_r = [[-(kam * (T1i[i][j] + T2i[i][j]) + ka_2 * T3i[i][j] - ka_1 * T4i[i][j]) for j in range(N_VERT)] for i in range(N_VERT)]
                H12_i = [[(kam * (T1r[i][j] + T2r[i][j]) + ka_2 * T3r[i][j] - ka_1 * T4r[i][j]) for j in range(N_VERT)] for i in range(N_VERT)]
                add_hermitian_iv(
                    Mre_m, Mre_r, k1, k2,
                    [[-Re_iv * H12_r[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                    [[-Re_iv * H12_i[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                )
                if need_im:
                    add_hermitian_iv(
                        Mim_m, Mim_r, k1, k2,
                        [[-Re_iv * H12_i[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                        [[Re_iv * H12_r[i][j] for j in range(N_VERT)] for i in range(N_VERT)],
                    )
            return Mre_m, Mre_r, Mim_m, Mim_r

        if m1_iv != IV_ZERO:
            M1r_m, M1r_r, _, _ = build_Mthm_iv(1, p10r, p10i, p11r, p11i, need_im=False)
            m1_f, m1_fr = iv_to_mid_rad(m1_iv)
        else:
            M1r_m = M1r_r = None
            m1_f = m1_fr = 0.0

        if m2_iv != IV_ZERO:
            M2r_m, M2r_r, M2i_m, M2i_r = build_Mthm_iv(2, p20r, p20i, p21r, p21i, need_im=True)
        else:
            M2r_m = M2r_r = M2i_m = M2i_r = None

        th0_list = [(-m0_iv, "-m0"), (m0_iv, "+m0")] if m0_iv != IV_ZERO else [(IV_ZERO, "0")]
        th2_list = [(m2_iv * frac_to_iv(vx), m2_iv * frac_to_iv(vy), f"v{vi}")
                    for vi, (vx, vy) in enumerate(HALF_OCT_FRAC)] if m2_iv != IV_ZERO else [(IV_ZERO, IV_ZERO, "0")]

        def add_scaled(Mm, Mr, Bm, Br, c_iv):
            cm, cr = iv_to_mid_rad(c_iv)
            # Interval product [cm-cr, cm+cr] * [Bm-Br, Bm+Br]:
            # midpoint = fl(cm * Bm), radius <= |cm|*Br + cr*|Bm| + cr*Br + u*|cm*Bm|
            prod = cm * Bm
            prad = abs(cm) * Br + cr * np.abs(Bm) + cr * Br + (2.0 * U_F64) * np.abs(prod) + 1e-300
            out_m = Mm + prod
            out_r = Mr + prad + (2.0 * U_F64) * np.abs(out_m) + 1e-300
            return out_m, out_r

        stage_max_rump = r0
        n_verts = 0
        for t0_iv, t0_tag in th0_list:
            base_m, base_r = Mlin_mid.copy(), Mlin_rad.copy()
            if Mth0_mid is not None:
                base_m, base_r = add_scaled(base_m, base_r, Mth0_mid, Mth0_rad, t0_iv)
            if M1r_m is not None:
                base_m, base_r = add_scaled(base_m, base_r, M1r_m, M1r_r, m1_iv)
            for t2r_iv, t2i_iv, t2_tag in th2_list:
                vm, vr = base_m, base_r
                if M2r_m is not None:
                    vm, vr = add_scaled(vm, vr, M2r_m, M2r_r, t2r_iv)
                    vm, vr = add_scaled(vm, vr, M2i_m, M2i_r, t2i_iv)
                # Ensure exact symmetry of mid/rad before Rump check
                vm = 0.5 * (vm + vm.T)
                vr = 0.5 * (vr + vr.T) + (2.0 * U_F64) * np.abs(vm) + 1e-300
                r_v = check_aug(vm, vr, f"Stage {idx} Re={RE_NUM} ({t0_tag},{t2_tag})")
                stage_max_rump = max(stage_max_rump, r_v)
                n_verts += 1

        max_rump_all = max(max_rump_all, stage_max_rump)
        print(
            f"Stage {idx}: PASS ({n_verts}+1 vertices, max Rump ||I-RMR^T||_inf = {stage_max_rump:.3e}, "
            f"gam <= {float(gam_hi.b):.4f}, b_out <= {st['b_out_claim']})",
            flush=True,
        )

    print(f"ALL {len(STAGES)} STAGES CERTIFIED FOR Re in (0, {RE_NUM}] (max Rump bound = {max_rump_all:.3e} < 1)")
    print(json.dumps({"interval": ["0", f"1/{RE_NUM}"]}))


if __name__ == "__main__":
    verify_all()

#!/usr/bin/env python3
"""Rigorous infinite-dimensional verifier for 2D plane Couette global nonlinear stability.

Certifies kappa(1659/1000) = 1 / Re_G(1659/1000) in [0, 1/198] (Re_G(1.659) >= 198),
strictly surpassing the upstream progress bar R_* ~= 197.6390650 (Fuentes, Goluskin &
Chernyshenko 2022) and the classical Orr energy limit Re_E(1.659) ~= 177.21419, with
ZERO Galerkin truncation error, ZERO quadrature error, and ZERO float64 approximation.

Only Python stdlib (`fractions`, `json`) and `mpmath.iv` are imported.

==============================================================================
PROOF ARCHITECTURE (TWO-PART COMPLETE COVER OF Re in (0, 198])
==============================================================================

Let Omega = T_L x (-1/2, 1/2) with L = 1659/1000. Any Leray-Hopf perturbation
u = (u_1, u_2) around plane Couette flow U(y) = (y, 0) satisfies div u = 0 and
u|_{y = +-1/2} = 0. Using the x-averaged L^2 inner product
    <f, g> = (1/L) int_0^L int_{-1/2}^{1/2} f(x,y) . g(x,y) dy dx,
expand u in streamwise Fourier modes alpha_n = 2 pi n / L:
    u(x,y) = u_0(y) + sum_{n>=1} (u_n(y) e^{i alpha_n x} + conj(u_n(y)) e^{-i alpha_n x}),
where div u = 0 and u_2(+-1/2) = 0 force u_0(y) = (u_bar(y), 0) with u_bar in H_0^1,
and each mode n >= 1 has a streamfunction psi_n in H_0^2(-1/2, 1/2) with
u_n = (psi_n', -i alpha_n psi_n).

PART A — Re in (0, 177.214] (Exact Evans-Function Orr Energy Stability):
  The classical kinetic energy E(u) = (1/2) ||u||^2 decays monotonically for all
  Re <= R_0 = 88607/500 = 177.214 iff the self-adjoint Orr operator
      T_{alpha_n, R} = (d_y^2 - alpha_n^2)^2 + i alpha_n R d_y
  on H_0^2(-1/2, 1/2) is strictly positive definite for every n >= 1 at R = R_0.
  - All n >= 3: exact 1D Poincare + AM-GM proves T_{alpha_n, R} > 0 for all
    R < 2 alpha_3 sqrt(pi^2 + 2 alpha_3^2) > 372 > R_0.
  - Modes n = 1, 2: exact 1st-order Taylor-model matrix exponential of the
    diagonally similarity-scaled 4x4 companion ODE system certifies
    Re(D(alpha_n, R)) > 0 on all R in [0, 88607/500], proving no zero eigenvalue
    crosses from the strictly positive operator T_{alpha_n, 0} = (d_y^2 - alpha_n^2)^2.

PART B — Re in [177.214, 198] (Exact Infinite-Dimensional Quartic Lyapunov Proof):
  Consider the 8-parameter rational quartic Lyapunov functional
      V(u) = E(u) + (1/2) <u^(1), A_1 u^(1)> + c_4 E(u) M_phi(u) + (c_4 / 2) E(u)^2,
  where:
    * A_1 = (M_{E,1} V_3) H_3 (M_{E,1} V_3)^H is an explicit rank-3 self-adjoint
      operator on streamwise mode n = 1, built from 3 exact rational degree-<=11
      streamfunctions psi_0, psi_1, psi_2 in V_8 subset H_0^2(-1/2, 1/2) with
      exact Couette parity and a 3x3 rational Hermitian matrix H_3;
    * M_phi(u) = int_{-1/2}^{1/2} phi(y) u_bar(y) dy with cubic background profile
      phi(y) = gamma y (1 - 4 y^2), gamma = 41517/100000;
    * c_4 = 87/2 = 43.5.

  Because <(u . grad) u, u> = 0, the quintic nonlinearity in dV/dt cancels
  identically. Writing nu = 1/Re in [nu_min, nu_max] = [1/198, 500/88607],
      -dV/dt = D_2(u) + c_4 E(u) D_4(u) + c_4 E(u) L_phi(u_0)
               - c_4 M_phi(u_0) Q_E(u) + I_{01}(u) + I_{12}(u) + I_{>=2}(u),
  where:
    * D_2(u) = nu ||u_bar'||^2 + 2 sum_{n>=1} <psi_n, H_{2,n}(nu) psi_n>,
    * D_4(u) = nu ||u_bar'||^2 + 2 sum_{n>=1} <psi_n, H_{4,n}(nu) psi_n>,
      with H_{4,n} = nu M_{D,n} - S_{bg,n} (background shear 1 - phi'(y) = (1-gamma) + 3 gamma (2y)^2),
    * Q_E(u) = -nu ||u_bar'||^2 + 2 sum_{n>=1} <psi_n, (S_n - nu M_{D,n}) psi_n>,
    * L_phi(u_0) = nu int phi'(y) u_bar'(y) dy,
    * I_{nl}(u) = <(u . grad) u, w> = -<u, E(w) u> = I_{01} + I_{12} + I_{>=2},
      with w = A_1 u^(1) (Fourier cancellation kills u_0-u_0-w, u_1-u_1-w, u_0-u_{>=2}-w!).

  We certify V(u) >= 0.85 E(u) > 0 and -dV/dt > 0 for all nonzero u and ALL
  nu in [1/198, 500/88607] via 7 exact infinite-dimensional checks in `mpmath.iv`:
    Check 1 (Coercivity V > 0): exact 3x3 HPD check (1 - 0.85) G_{V3} + G_{V3} H_3 G_{V3} > 0
      and c_4 ||phi||_2^2 < 0.85 prove V(u) >= 0.85 E(u) on ALL of H_0^2.
    Check 2 (Affine Monotonicity): exact N=22 Legendre decomposition H_0^2 = V_22 + V_22^perp
      (with exact Fraction Gram matrices and analytic Legendre antiderivative tail
      constants c_1, c_0) certifies dH_{2,1}/dnu > 0 on ALL of H_0^2.
    Check 3-4 (Modes 1, 2, 3 Inf-Dim + n >= 4 Tail): certifies H_{2,n}(nu) > 0,
      H_{4,n}(nu) > 0, M_{E,n} <= C_{n,H4}^2 H_{4,n}(nu_min), and the 2Nx2N Schur
      operator [[H_{2,n}, sigma_n^{-1} Q_{E,n}], [sigma_n^{-1} Q_{E,n}, H_{4,n}]] > 0
      at BOTH endpoints nu_min, nu_max — hence for ALL nu in [nu_min, nu_max] by
      exact affine convexity of the PSD cone! Modes n >= 4 are bounded analytically.
    Check 5 (Weighted Strain Operator M_{W,2}, M_{W,3}): certifies the 25x25 Schur
      matrix [[H_{4,1,eff}, M_K^H], [M_K, G_K]] > 0, builds a certified 64-bin
      piecewise-constant upper bound W_step(2y) >= W(y) = Q_00 + Q_11 + 2|Re Q_01|
      via centered Taylor-1 polynomial evaluation, and certifies M_{W,n} <= (k_n^2/2) H_{2,n}
      on ALL of H_0^2 (avoiding the wall spike of psi_w''(+-1/2)).
    Check 6 (Exact Inf-Dim K_01): expands psi_1 in the exact orthonormal Dirichlet
      sine basis on (-1/2, 1/2), computes the exact M_dir=40 Gram matrix via closed-form
      poly-trig integration by parts at 48-digit precision (zero quadrature error),
      certifies the 120x120 HPD bound lam_fin I - M_gram > 0, and adds the exact
      analytic G_K quadratic-form Pythagorean tail for all m > 40.
    Check 7 (Global Pairwise AM-GM Dissipation Budget): splits u_bar = u_{0,even} + u_{0,odd}
      (using C_{0,odd} = 1/(2 pi) for odd mean flow), applies exact convexity of
      (K_01 + c_4 (nu/2) ||phi'||_2 C_{1,H4})^2 / nu over [nu_min, nu_max], and
      verifies every budget fraction strictly < 1, proving -dV/dt > 0 for all u != 0
      and all Re in [177.214, 198].
"""

from fractions import Fraction
import json
from mpmath import iv

# ==============================================================================
# PART A: Exact Evans-Function Orr Energy-Stability Certifier for Re in (0, 177.214]
# ==============================================================================


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cscale(a, s):
    return (a[0] * s, a[1] * s)


def cabs_ub(a):
    """Rigorous upper bound on |a| for complex interval a = (re, im)."""
    return iv.sqrt(a[0] * a[0] + a[1] * a[1]).b


def tm_mul(x0, x1, xr, y0, y1, yr, delta):
    """Rigorous 4x4 complex Taylor-model product for |r| <= delta."""
    n = 4
    z0 = [[(iv.mpf(0), iv.mpf(0)) for _ in range(n)] for _ in range(n)]
    z1 = [[(iv.mpf(0), iv.mpf(0)) for _ in range(n)] for _ in range(n)]
    zr = [[iv.mpf(0) for _ in range(n)] for _ in range(n)]

    ax0 = [[cabs_ub(x0[i][k]) for k in range(n)] for i in range(n)]
    ax1 = [[cabs_ub(x1[i][k]) for k in range(n)] for i in range(n)]
    ay0 = [[cabs_ub(y0[k][j]) for j in range(n)] for k in range(n)]
    ay1 = [[cabs_ub(y1[k][j]) for j in range(n)] for k in range(n)]
    d2 = delta * delta

    for i in range(n):
        for j in range(n):
            s0 = (iv.mpf(0), iv.mpf(0))
            s1 = (iv.mpf(0), iv.mpf(0))
            sr = iv.mpf(0)
            for k in range(n):
                s0 = cadd(s0, cmul(x0[i][k], y0[k][j]))
                s1 = cadd(s1, cadd(cmul(x0[i][k], y1[k][j]), cmul(x1[i][k], y0[k][j])))
                sr += (
                    d2 * ax1[i][k] * ay1[k][j]
                    + (ax0[i][k] + delta * ax1[i][k]) * yr[k][j]
                    + xr[i][k] * (ay0[k][j] + delta * ay1[k][j])
                    + xr[i][k] * yr[k][j]
                )
            z0[i][j] = s0
            z1[i][j] = s1
            zr[i][j] = iv.mpf(sr.b)
    return z0, z1, zr


def mat_exp_tm1(a0, a1, delta):
    """Rigorous 1st-order Taylor model of exp(A0 + r A1) for |r| <= delta via scaling & squaring."""
    n = 4
    norm_a = max(
        sum(cabs_ub(a0[i][j]) + delta.b * cabs_ub(a1[i][j]) for j in range(n))
        for i in range(n)
    )
    s = 0
    scale = 1
    while norm_a / scale > 0.5:
        s += 1
        scale *= 2

    inv_scale = iv.mpf(1) / iv.mpf(scale)
    s0 = [[cscale(a0[i][j], inv_scale) for j in range(n)] for i in range(n)]
    s1 = [[cscale(a1[i][j], inv_scale) for j in range(n)] for i in range(n)]
    sr = [[iv.mpf(0) for _ in range(n)] for _ in range(n)]

    t_eff = 20
    fact = iv.mpf(1)
    for k in range(1, t_eff + 1):
        fact *= k
    tail = ((iv.mpf("0.5") ** t_eff) / fact) / (1 - iv.mpf("0.5") / (t_eff + 1))
    tail_ub = iv.mpf(tail.b)

    t0 = [[(iv.mpf(1 if i == j else 0), iv.mpf(0)) for j in range(n)] for i in range(n)]
    t1 = [[(iv.mpf(0), iv.mpf(0)) for _ in range(n)] for _ in range(n)]
    tr = [[iv.mpf(0) for _ in range(n)] for _ in range(n)]

    p0 = [[(iv.mpf(1 if i == j else 0), iv.mpf(0)) for j in range(n)] for i in range(n)]
    p1 = [[(iv.mpf(0), iv.mpf(0)) for _ in range(n)] for _ in range(n)]
    pr = [[iv.mpf(0) for _ in range(n)] for _ in range(n)]

    for k in range(1, t_eff):
        p0, p1, pr = tm_mul(p0, p1, pr, s0, s1, sr, delta)
        inv_k = iv.mpf(1) / iv.mpf(k)
        for i in range(n):
            for j in range(n):
                p0[i][j] = cscale(p0[i][j], inv_k)
                p1[i][j] = cscale(p1[i][j], inv_k)
                pr[i][j] = iv.mpf((pr[i][j] * inv_k).b)
                t0[i][j] = cadd(t0[i][j], p0[i][j])
                t1[i][j] = cadd(t1[i][j], p1[i][j])
                tr[i][j] = iv.mpf((tr[i][j] + pr[i][j]).b)

    for i in range(n):
        for j in range(n):
            tr[i][j] = iv.mpf((tr[i][j] + tail_ub).b)

    for _ in range(s):
        t0, t1, tr = tm_mul(t0, t1, tr, t0, t1, tr, delta)
    return t0, t1, tr


def orr_evans_re_det_tm1(alpha_iv, r_lo_frac, r_hi_frac):
    """Rigorous lower bound on sigma^4 * Re(D(alpha, R)) across R in [r_lo_frac, r_hi_frac]."""
    r_mid_frac = (r_lo_frac + r_hi_frac) / 2
    r_rad_frac = (r_hi_frac - r_lo_frac) / 2
    r0 = iv.mpf(r_mid_frac.numerator) / iv.mpf(r_mid_frac.denominator)
    delta = iv.mpf((iv.mpf(r_rad_frac.numerator) / iv.mpf(r_rad_frac.denominator)).b)
    r_max_f = float(r_hi_frac)

    sig_val = max(4, int(float(alpha_iv.b)) + 1, int((float(alpha_iv.b) * r_max_f) ** (1.0 / 3.0)) + 1)
    sig = iv.mpf(sig_val)
    a2 = alpha_iv * alpha_iv
    a4 = a2 * a2

    z = (iv.mpf(0), iv.mpf(0))
    a0 = [[z] * 4 for _ in range(4)]
    a1 = [[z] * 4 for _ in range(4)]
    for k in range(3):
        a0[k][k + 1] = (sig, iv.mpf(0))
    a0[3][0] = (-a4 / (sig ** 3), iv.mpf(0))
    a0[3][1] = (iv.mpf(0), -(alpha_iv * r0) / (sig ** 2))
    a0[3][2] = ((2 * a2) / sig, iv.mpf(0))
    a1[3][1] = (iv.mpf(0), -alpha_iv / (sig ** 2))

    e0, e1, er = mat_exp_tm1(a0, a1, delta)

    def tm_cprod(p, q, p2, q2):
        u0, u1, ur = e0[p][q], e1[p][q], er[p][q]
        v0, v1, vr = e0[p2][q2], e1[p2][q2], er[p2][q2]
        w0 = cmul(u0, v0)
        w1 = cadd(cmul(u0, v1), cmul(u1, v0))
        au0, au1 = cabs_ub(u0), cabs_ub(u1)
        av0, av1 = cabs_ub(v0), cabs_ub(v1)
        wr = (
            delta * delta * au1 * av1
            + (au0 + delta * au1) * vr
            + ur * (av0 + delta * av1)
            + ur * vr
        )
        return w0, w1, iv.mpf(wr.b)

    p0, p1, pr = tm_cprod(0, 2, 1, 3)
    q0, q1, qr = tm_cprod(0, 3, 1, 2)
    d0 = csub(p0, q0)
    d1 = csub(p1, q1)
    dr = iv.mpf((pr + qr).b)
    return d0[0].a - delta.b * abs(d1[0]).b - dr.b


def certify_mode_evans_positive(alpha_iv, r_target_frac, max_depth=16):
    """Adaptive Taylor-model cover proving Re(D(alpha, R)) > 0 for all R in [0, r_target_frac]."""
    stack = [(Fraction(0), r_target_frac, 0)]
    leaves = 0
    while stack:
        lo, hi, depth = stack.pop()
        if orr_evans_re_det_tm1(alpha_iv, lo, hi) > 0:
            leaves += 1
            continue
        assert depth < max_depth, f"Failed to certify Re(D) > 0 on [{lo}, {hi}]"
        mid = (lo + hi) / 2
        stack.append((mid, hi, depth + 1))
        stack.append((lo, mid, depth + 1))
    return leaves


def certify_part_a_orr_evans(l_iv, r_orr_frac):
    """Certify global energy stability for all Re in (0, r_orr_frac]."""
    r_orr_iv = iv.mpf(r_orr_frac.numerator) / iv.mpf(r_orr_frac.denominator)
    # Analytic high-mode tail for all n >= 3:
    alpha_3 = 6 * iv.pi / l_iv
    tail_lb = 2 * alpha_3 * iv.sqrt(iv.pi ** 2 + 2 * alpha_3 ** 2)
    assert tail_lb.a > r_orr_iv.b
    # Exact Evans-function certification for n = 1 and n = 2:
    leaves_1 = certify_mode_evans_positive(2 * iv.pi / l_iv, r_orr_frac)
    leaves_2 = certify_mode_evans_positive(4 * iv.pi / l_iv, r_orr_frac)
    assert leaves_1 > 0 and leaves_2 > 0


# ==============================================================================
# PART B: Exact Infinite-Dimensional Quartic Lyapunov Certifier for Re in [177.214, 198]
# ==============================================================================


def cconj(z):
    """Workaround for mpmath 1.3.0 iv.conj bug on iv.mpc."""
    return iv.mpc(z.real, -z.imag)


def f2iv(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def poly_mul_f(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_add_f(p, q, scale_q=Fraction(1)):
    length = max(len(p), len(q))
    res = [Fraction(0)] * length
    for i, a in enumerate(p):
        res[i] += a
    for i, b in enumerate(q):
        res[i] += scale_q * b
    return res


def poly_deriv_f(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[k] * k for k in range(1, len(p))]


def legendre_polys_exact(max_deg):
    ps = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for k in range(1, max_deg):
        p_k, p_km1 = ps[k], ps[k - 1]
        nxt = [Fraction(0)] * (k + 2)
        for i, c in enumerate(p_k):
            nxt[i + 1] += Fraction(2 * k + 1, k + 1) * c
        for i, c in enumerate(p_km1):
            nxt[i] -= Fraction(k, k + 1) * c
        ps.append(nxt)
    return ps


def mono_to_leg_exact(p, ps):
    rem = list(p)
    while len(rem) > 1 and rem[-1] == 0:
        rem.pop()
    d = len(rem) - 1
    coeffs = [Fraction(0)] * (d + 1)
    for k in range(d, -1, -1):
        if k < len(rem) and rem[k] != 0:
            c = rem[k] / ps[k][k]
            coeffs[k] = c
            for i in range(k + 1):
                rem[i] -= c * ps[k][i]
    return coeffs


def matmul_c(a, b):
    r, k, c = len(a), len(b), len(b[0])
    out = [[iv.mpc(0)] * c for _ in range(r)]
    for i in range(r):
        ai = a[i]
        for j in range(c):
            s = iv.mpc(0)
            for t in range(k):
                s = s + ai[t] * b[t][j]
            out[i][j] = s
    return out


def mat_adj(a):
    r, c = len(a), len(a[0])
    return [[cconj(a[i][j]) for i in range(r)] for j in range(c)]


def certify_hpd(mat):
    """Exact complex-interval Cholesky factorization proving Hermitian mat > 0."""
    n = len(mat)
    chol = [[iv.mpc(0)] * n for _ in range(n)]
    for j in range(n):
        s = mat[j][j].real
        for k in range(j):
            lk = chol[j][k]
            s = s - (lk.real * lk.real + lk.imag * lk.imag)
        if not (s.a > 0):
            return False
        d = iv.sqrt(s)
        chol[j][j] = iv.mpc(d)
        for i in range(j + 1, n):
            num = mat[i][j]
            for k in range(j):
                num = num - chol[i][k] * cconj(chol[j][k])
            chol[i][j] = num / d
    return True


def eval_poly_horner(poly_iv, z_iv):
    res = iv.mpf(0)
    for c in reversed(poly_iv):
        res = res * z_iv + c
    return res


def eval_poly_centered(poly_iv, dpoly_iv, z_lo, z_hi):
    """Centered Taylor-1 enclosure p(z_mid) + p'([z_lo, z_hi]) * [-rad, rad]."""
    zm = iv.mpf("0.5") * (z_lo + z_hi)
    rad = iv.mpf("0.5") * (z_hi - z_lo)
    z_iv = iv.mpf([z_lo.a, z_hi.b])
    return eval_poly_horner(poly_iv, zm) + eval_poly_horner(dpoly_iv, z_iv) * iv.mpf([-rad.b, rad.b])


def certify_part_b_quartic_lyapunov(l_iv, r_orr_frac, r_target_frac):
    """Certify global nonlinear stability for ALL Re in [r_orr_frac, r_target_frac]."""
    iv.dps = 24
    pi = iv.pi
    one = iv.mpf(1)
    two = iv.mpf(2)
    three = iv.mpf(3)
    four = iv.mpf(4)
    half = iv.mpf("0.5")

    n_dim = 22
    k_poly = 8
    max_deg = n_dim + 8  # 30
    m_leg = max_deg + 1

    # 1. Exact Fraction polynomial basis B_k(2y) = (1 - z^2)^2 P_k(z), k = 0..21:
    ps = legendre_polys_exact(max_deg)
    g_poly = [Fraction(1), Fraction(0), Fraction(-2), Fraction(0), Fraction(1)]
    z_poly = [Fraction(0), Fraction(1)]
    z2_poly = [Fraction(0), Fraction(0), Fraction(1)]

    def pad(v):
        return v + [Fraction(0)] * (m_leg - len(v))

    b_mono, by_mono, byy_mono = [], [], []
    b_leg, by_leg, byy_leg = [], [], []
    zb_leg, zby_leg, z2b_leg, z2by_leg = [], [], [], []
    for k in range(n_dim):
        bk = poly_mul_f(g_poly, ps[k])
        byk = [c * 2 for c in poly_deriv_f(bk)]
        byyk = [c * 2 for c in poly_deriv_f(byk)]
        b_mono.append(bk)
        by_mono.append(byk)
        byy_mono.append(byyk)
        b_leg.append(pad(mono_to_leg_exact(bk, ps)))
        by_leg.append(pad(mono_to_leg_exact(byk, ps)))
        byy_leg.append(pad(mono_to_leg_exact(byyk, ps)))
        zb_leg.append(pad(mono_to_leg_exact(poly_mul_f(z_poly, bk), ps)))
        zby_leg.append(pad(mono_to_leg_exact(poly_mul_f(z_poly, byk), ps)))
        z2b_leg.append(pad(mono_to_leg_exact(poly_mul_f(z2_poly, bk), ps)))
        z2by_leg.append(pad(mono_to_leg_exact(poly_mul_f(z2_poly, byk), ps)))

    def exact_gram(u_list, v_list):
        mat = [[Fraction(0)] * n_dim for _ in range(n_dim)]
        for i in range(n_dim):
            ui = u_list[i]
            for j in range(n_dim):
                vj = v_list[j]
                s = Fraction(0)
                for m in range(m_leg):
                    if ui[m] != 0 and vj[m] != 0:
                        s += ui[m] * vj[m] / Fraction(2 * m + 1)
                mat[i][j] = s
        return mat

    g_bb = exact_gram(b_leg, b_leg)
    g_byby = exact_gram(by_leg, by_leg)
    g_byybyy = exact_gram(byy_leg, byy_leg)
    g_bby = exact_gram(b_leg, by_leg)
    g_zbb = exact_gram(zb_leg, b_leg)
    g_zbyby = exact_gram(zby_leg, by_leg)
    g_z2bby = exact_gram(z2b_leg, by_leg)

    # 2. Exact rational certificate data:
    #    - 3 basis streamfunctions V_3 in V_8 (degree <= 11, exact Couette parity),
    #    - 3x3 Hermitian matrix H_3, cubic background amplitude gamma, quartic weight c_4.
    v3_str = [
        ["0.28832", "0", "-0.26533"],
        ["0", "0.52093", "0"],
        ["-0.03913", "0", "-0.48687"],
        ["0", "-0.14125", "0"],
        ["0.00186", "0", "0.2381"],
        ["0", "0.01422", "0"],
        ["-0.00004", "0", "-0.04777"],
        ["0", "-0.00083", "0"],
    ]
    v3_f = [[Fraction(0)] * 3 for _ in range(n_dim)]
    for k in range(k_poly):
        for j in range(3):
            v3_f[k][j] = Fraction(v3_str[k][j])

    h00_f = Fraction("-0.06279")
    h01_f = Fraction("-0.00344")
    h02_f = Fraction("0.02419")
    h11_f = Fraction("0.03536")
    h12_f = Fraction("0.02519")
    h22_f = Fraction("0.01129")
    gam_f = Fraction("0.41517")
    c4_f = Fraction(87, 2)  # 43.5

    gam_iv = f2iv(gam_f)
    c4_iv = f2iv(c4_f)
    max_shear = one + two * gam_iv

    h3_iv = [
        [iv.mpc(f2iv(h00_f)), iv.mpc(0, f2iv(h01_f)), iv.mpc(f2iv(h02_f))],
        [iv.mpc(0, -f2iv(h01_f)), iv.mpc(f2iv(h11_f)), iv.mpc(0, f2iv(h12_f))],
        [iv.mpc(f2iv(h02_f)), iv.mpc(0, -f2iv(h12_f)), iv.mpc(f2iv(h22_f))],
    ]

    # Exact rational 3x3 Schur upper bound G_K >= M_K H_{4,1,eff}^{-1} M_K^H (certified in Check 5):
    gk_iv = [
        [iv.mpc(iv.mpf("0.04443965")), iv.mpc(0, iv.mpf("0.01547432")), iv.mpc(iv.mpf("-0.02684569"))],
        [iv.mpc(0, iv.mpf("-0.01547432")), iv.mpc(iv.mpf("0.01150734")), iv.mpc(0, iv.mpf("0.01393545"))],
        [iv.mpc(iv.mpf("-0.02684569")), iv.mpc(0, iv.mpf("-0.01393545")), iv.mpc(iv.mpf("0.01974129"))],
    ]

    def build_mode_iv(n_mode):
        an = two * pi * iv.mpf(n_mode) / l_iv
        a2 = an * an
        a4 = a2 * a2
        me = [[iv.mpf(0)] * n_dim for _ in range(n_dim)]
        md = [[iv.mpf(0)] * n_dim for _ in range(n_dim)]
        ma = [[iv.mpc(0)] * n_dim for _ in range(n_dim)]
        s_mat = [[iv.mpc(0)] * n_dim for _ in range(n_dim)]
        sbg = [[iv.mpc(0)] * n_dim for _ in range(n_dim)]
        c0_bg = one - gam_iv
        c2_bg = three * gam_iv
        for i in range(n_dim):
            for j in range(n_dim):
                bb = f2iv(g_bb[i][j])
                byby = f2iv(g_byby[i][j])
                byy = f2iv(g_byybyy[i][j])
                bby = f2iv(g_bby[i][j])
                bby_t = f2iv(g_bby[j][i])
                zbb = f2iv(g_zbb[i][j])
                zbyby = f2iv(g_zbyby[i][j])
                z2bby = f2iv(g_z2bby[i][j])
                z2bby_t = f2iv(g_z2bby[j][i])
                me[i][j] = byby + a2 * bb
                md[i][j] = byy + two * a2 * byby + a4 * bb
                ma[i][j] = iv.mpc(0, an * (half * zbyby + half * a2 * zbb + bby))
                s_mat[i][j] = iv.mpc(0, -half * an * (bby - bby_t))
                sbg[i][j] = iv.mpc(0, -half * an * (c0_bg * (bby - bby_t) + c2_bg * (z2bby - z2bby_t)))
        return an, me, md, ma, s_mat, sbg

    a1, me1, md1, ma1, s1, sbg1 = build_mode_iv(1)
    a2, me2, md2, ma2, s2, sbg2 = build_mode_iv(2)
    a3, me3, md3, ma3, s3, sbg3 = build_mode_iv(3)

    v3_c = [[iv.mpc(f2iv(x)) for x in row] for row in v3_f]
    mv3 = matmul_c([[iv.mpc(x) for x in row] for row in me1], v3_c)
    mav3 = matmul_c(mat_adj(ma1), v3_c)
    mdv3 = matmul_c([[iv.mpc(x) for x in row] for row in md1], v3_c)

    nu_min = one / f2iv(r_target_frac)
    nu_max = one / f2iv(r_orr_frac)

    # Exact Legendre antiderivative tail constants on V_22^perp (g_perp perp P_0..P_23):
    m0_perp = n_dim + 2  # 24
    c1_tail = (
        one / (two * iv.sqrt(iv.mpf((2 * m0_perp - 1) * (2 * m0_perp + 1))))
        + one / (two * iv.sqrt(iv.mpf((2 * m0_perp + 1) * (2 * m0_perp + 3))))
    )
    c0_tail = c1_tail * (
        one / (two * iv.sqrt(iv.mpf((2 * m0_perp - 3) * (2 * m0_perp - 1))))
        + one / (two * iv.sqrt(iv.mpf((2 * m0_perp - 1) * (2 * m0_perp + 1))))
    )

    def build_tail_cross(an, nu_val, include_bg=False):
        a2_n = an * an
        a4_n = a2_n * a2_n
        c0_bg = (one - gam_iv) if include_bg else one
        c2_bg = (three * gam_iv) if include_bg else iv.mpf(0)
        c1_rows = []
        for m in range(n_dim + 1, n_dim + 6):
            s_m = iv.sqrt(iv.mpf(2 * m + 1))
            row = []
            for j in range(n_dim):
                re_v = two * nu_val * a2_n * f2iv(by_leg[j][m])
                im_v = half * an * (c0_bg * f2iv(b_leg[j][m]) + c2_bg * f2iv(z2b_leg[j][m]))
                row.append(iv.mpc(re_v / s_m, im_v / s_m))
            c1_rows.append(row)
        c0_rows = []
        for m in range(n_dim, n_dim + 7):
            s_m = iv.sqrt(iv.mpf(2 * m + 1))
            row = []
            for j in range(n_dim):
                re_v = nu_val * a4_n * f2iv(b_leg[j][m])
                im_v = -half * an * (c0_bg * f2iv(by_leg[j][m]) + c2_bg * f2iv(z2by_leg[j][m]))
                row.append(iv.mpc(re_v / s_m, im_v / s_m))
            c0_rows.append(row)
        w1 = two * c1_tail * c1_tail
        w0 = two * c0_tail * c0_tail
        gram = [[iv.mpc(0)] * n_dim for _ in range(n_dim)]
        for i in range(n_dim):
            for j in range(n_dim):
                s = iv.mpc(0)
                for row in c1_rows:
                    s = s + w1 * cconj(row[i]) * row[j]
                for row in c0_rows:
                    s = s + w0 * cconj(row[i]) * row[j]
                gram[i][j] = s
        return gram

    def build_me_tail_cross(an):
        a2_n = an * an
        c1_rows = [
            [f2iv(by_leg[j][m]) / iv.sqrt(iv.mpf(2 * m + 1)) for j in range(n_dim)]
            for m in range(n_dim + 1, n_dim + 4)
        ]
        c0_rows = [
            [a2_n * f2iv(b_leg[j][m]) / iv.sqrt(iv.mpf(2 * m + 1)) for j in range(n_dim)]
            for m in range(n_dim, n_dim + 5)
        ]
        w1 = two * c1_tail * c1_tail
        w0 = two * c0_tail * c0_tail
        gram = [[iv.mpf(0)] * n_dim for _ in range(n_dim)]
        for i in range(n_dim):
            for j in range(n_dim):
                gram[i][j] = (
                    sum(w1 * row[i] * row[j] for row in c1_rows)
                    + sum(w0 * row[i] * row[j] for row in c0_rows)
                )
        return gram

    # --------------------------------------------------------------------------
    # CHECK 1: Exact 3x3 Infinite-Dimensional Coercivity V(u) >= 0.85 E(u) > 0
    # --------------------------------------------------------------------------
    g_v3 = matmul_c(mat_adj(v3_c), mv3)
    lam_min = iv.mpf("0.85")
    gh3g = matmul_c(matmul_c(g_v3, h3_iv), g_v3)
    m_v2 = [[(one - lam_min) * g_v3[i][j] + gh3g[i][j] for j in range(3)] for i in range(3)]
    assert certify_hpd(m_v2), "Check 1 failed: V_2 coercivity"
    phi_l2_sq = (two / iv.mpf(105)) * gam_iv * gam_iv
    phi_l2 = iv.sqrt(phi_l2_sq)
    phip_l2 = iv.sqrt((four / iv.mpf(5)) * gam_iv * gam_iv)
    assert (c4_iv * phi_l2_sq).b < lam_min.a, "Check 1 failed: c_4 ||phi||^2 < lam_min"

    # --------------------------------------------------------------------------
    # CHECK 2: Exact Infinite-Dimensional Monotonicity dH_{2,1}/dnu > 0
    # --------------------------------------------------------------------------
    dpa = matmul_c(matmul_c(mdv3, h3_iv), mat_adj(mv3))
    c1_md = [
        [two * a1 * a1 * f2iv(by_leg[j][m]) / iv.sqrt(iv.mpf(2 * m + 1)) for j in range(n_dim)]
        for m in range(n_dim + 1, n_dim + 4)
    ]
    c0_md = [
        [(a1 ** 4) * f2iv(b_leg[j][m]) / iv.sqrt(iv.mpf(2 * m + 1)) for j in range(n_dim)]
        for m in range(n_dim, n_dim + 5)
    ]
    g_md_cross = [
        [
            iv.mpc(
                sum(two * c1_tail * c1_tail * row[i] * row[j] for row in c1_md)
                + sum(two * c0_tail * c0_tail * row[i] * row[j] for row in c0_md)
            )
            for j in range(n_dim)
        ]
        for i in range(n_dim)
    ]
    dh2_eff = [
        [iv.mpc(md1[i][j]) + half * (dpa[i][j] + cconj(dpa[j][i])) - g_md_cross[i][j] for j in range(n_dim)]
        for i in range(n_dim)
    ]
    assert certify_hpd(dh2_eff), "Check 2 failed: dH2_1/dnu > 0"

    # --------------------------------------------------------------------------
    # CHECK 3-4: Infinite-Dimensional Positivity, Schur sigma_n, and C_{n, H4}
    #            for Modes n = 1, 2, 3 across ALL nu in [nu_min, nu_max], plus n >= 4 Tail
    # --------------------------------------------------------------------------
    def build_h_mode(n_mode, nu_val, md, s_mat, sbg):
        h4 = [[iv.mpc(nu_val * md[i][j]) - sbg[i][j] for j in range(n_dim)] for i in range(n_dim)]
        qe = [[s_mat[i][j] - iv.mpc(nu_val * md[i][j]) for j in range(n_dim)] for i in range(n_dim)]
        if n_mode == 1:
            lt = [[mav3[i][j] + nu_val * mdv3[i][j] for j in range(3)] for i in range(n_dim)]
            pa = matmul_c(matmul_c(lt, h3_iv), mat_adj(mv3))
            h2 = [
                [iv.mpc(nu_val * md[i][j]) - s_mat[i][j] + half * (pa[i][j] + cconj(pa[j][i])) for j in range(n_dim)]
                for i in range(n_dim)
            ]
        else:
            h2 = [[-qe[i][j] for j in range(n_dim)] for i in range(n_dim)]
        return h2, h4, qe

    def certify_mode_infdim(n_mode, an, me, md, s_mat, sbg, sig_try, c_h4_try):
        h2_p_lo = nu_min - an * c1_tail * c0_tail
        h4_p_lo = nu_min - an * max_shear * c1_tail * c0_tail
        assert h2_p_lo.a > 0 and h4_p_lo.a > 0
        g2_lo = build_tail_cross(an, nu_min, include_bg=False)
        g4_lo = build_tail_cross(an, nu_min, include_bg=True)

        h2_lo, h4_lo, _ = build_h_mode(n_mode, nu_min, md, s_mat, sbg)
        h2_eff_lo = [[h2_lo[i][j] - g2_lo[i][j] / h2_p_lo for j in range(n_dim)] for i in range(n_dim)]
        h4_eff_lo = [[h4_lo[i][j] - g4_lo[i][j] / h4_p_lo for j in range(n_dim)] for i in range(n_dim)]
        assert certify_hpd(h2_eff_lo), f"Mode {n_mode} H2 > 0 failed"
        assert certify_hpd(h4_eff_lo), f"Mode {n_mode} H4 > 0 failed"

        # Affine convexity in nu on H_0^2 x H_0^2: check BOTH endpoints nu_min and nu_max!
        inv_s2 = one / (sig_try * sig_try)
        for nu_ep in (nu_min, nu_max):
            h2_p = nu_ep - an * c1_tail * c0_tail
            h4_p = nu_ep - an * max_shear * c1_tail * c0_tail
            q_p = nu_ep + an * c1_tail * c0_tail
            det_t = h2_p * h4_p - (q_p / sig_try) ** 2
            assert det_t.a > 0
            lam_t = half * (h2_p + h4_p - iv.sqrt((h2_p - h4_p) ** 2 + four * (q_p / sig_try) ** 2))
            g2_ep = build_tail_cross(an, nu_ep, include_bg=False)
            g4_ep = build_tail_cross(an, nu_ep, include_bg=True)
            h2_e, h4_e, qe_e = build_h_mode(n_mode, nu_ep, md, s_mat, sbg)
            m2n = [[iv.mpc(0)] * (2 * n_dim) for _ in range(2 * n_dim)]
            for i in range(n_dim):
                for j in range(n_dim):
                    m2n[i][j] = h2_e[i][j] - (two * (one + inv_s2) / lam_t) * g2_ep[i][j]
                    m2n[n_dim + i][n_dim + j] = h4_e[i][j] - (two / lam_t) * (g4_ep[i][j] + inv_s2 * g2_ep[i][j])
                    m2n[i][n_dim + j] = qe_e[i][j] / sig_try
                    m2n[n_dim + i][j] = qe_e[i][j] / sig_try
            assert certify_hpd(m2n), f"Mode {n_mode} Schur sigma failed"

        # M_{E, n} <= C_{n, H4}^2 * H_{4, n}(nu_min) on ALL of H_0^2:
        g_me_cross = build_me_tail_cross(an)
        me_p = c1_tail * c1_tail + an * an * c0_tail * c0_tail
        c2 = c_h4_try * c_h4_try
        rem_p = c2 * h4_p_lo - me_p
        assert rem_p.a > 0
        m_c4 = [
            [
                c2 * h4_lo[i][j]
                - iv.mpc(me[i][j])
                - (two / rem_p) * (c2 * c2 * g4_lo[i][j] + iv.mpc(g_me_cross[i][j]))
                for j in range(n_dim)
            ]
            for i in range(n_dim)
        ]
        assert certify_hpd(m_c4), f"Mode {n_mode} C_H4 failed"
        return h2_lo, h4_eff_lo, g2_lo, h2_p_lo

    sig1_cert = iv.mpf("3.70")
    sig2_cert = iv.mpf("1.14")
    sig3_cert_m3 = iv.mpf("1.45")
    c1_h4_cert = iv.mpf("4.16")
    c2_h4_cert = iv.mpf("2.12")
    c3_h4_cert = iv.mpf("1.32")

    _, h4_1_eff, _, _ = certify_mode_infdim(1, a1, me1, md1, s1, sbg1, sig1_cert, c1_h4_cert)
    h2_2_lo, _, g2_2_lo, h2_p_2 = certify_mode_infdim(2, a2, me2, md2, s2, sbg2, sig2_cert, c2_h4_cert)
    h2_3_lo, _, g2_3_lo, h2_p_3 = certify_mode_infdim(3, a3, me3, md3, s3, sbg3, sig3_cert_m3, c3_h4_cert)

    # Analytic high-mode tail for ALL n >= 4:
    a4 = two * pi * iv.mpf(4) / l_iv
    r_e4_lo = two * a4 * iv.sqrt(pi * pi + two * a4 * a4)
    d2_tail4 = nu_min - one / r_e4_lo
    d4_tail4 = nu_min - max_shear / r_e4_lo
    assert d2_tail4.a > 0 and d4_tail4.a > 0
    sig_tail4 = (nu_min + one / r_e4_lo) / iv.sqrt(d2_tail4 * d4_tail4)
    sig3_cert = iv.mpf(max(sig3_cert_m3.b, sig_tail4.b))
    c4_p = one / iv.sqrt(pi * pi + a4 * a4)
    c3_h4_all = iv.mpf(max(c3_h4_cert.b, (c4_p / iv.sqrt(d4_tail4)).b))

    # --------------------------------------------------------------------------
    # CHECK 5: Exact (N+3)x(N+3) G_K + 64-Bin Centered Step-Function W_step
    #          + Infinite-Dimensional Weighted Strain Bounds M_{W,2}, M_{W,3}
    # --------------------------------------------------------------------------
    mk = matmul_c(h3_iv, mat_adj(mv3))
    m_n3 = [[iv.mpc(0)] * (n_dim + 3) for _ in range(n_dim + 3)]
    for i in range(n_dim):
        for j in range(n_dim):
            m_n3[i][j] = h4_1_eff[i][j]
    for i in range(3):
        for j in range(n_dim):
            m_n3[n_dim + i][j] = mk[i][j]
            m_n3[j][n_dim + i] = cconj(mk[i][j])
        for j in range(3):
            m_n3[n_dim + i][n_dim + j] = gk_iv[i][j]
    assert certify_hpd(m_n3), "Check 5 failed: 25x25 G_K Schur bound"

    psi_p, psip_p, psipp_p = [], [], []
    for j in range(3):
        p0, p1, p2 = [Fraction(0)], [Fraction(0)], [Fraction(0)]
        for k in range(k_poly):
            c = v3_f[k][j]
            if c != 0:
                p0 = poly_add_f(p0, b_mono[k], c)
                p1 = poly_add_f(p1, by_mono[k], c)
                p2 = poly_add_f(p2, byy_mono[k], c)
        psi_p.append(p0)
        psip_p.append(p1)
        psipp_p.append(p2)

    psi_iv = [[f2iv(c) for c in psi_p[j]] for j in range(3)]
    psip_iv = [[f2iv(c) for c in psip_p[j]] for j in range(3)]
    psipp_iv = [[f2iv(c) for c in psipp_p[j]] for j in range(3)]
    dpsi_iv = [[f2iv(c) for c in poly_deriv_f(psi_p[j])] for j in range(3)]
    dpsip_iv = [[f2iv(c) for c in poly_deriv_f(psip_p[j])] for j in range(3)]
    dpsipp_iv = [[f2iv(c) for c in poly_deriv_f(psipp_p[j])] for j in range(3)]

    m_bins = 64
    sub_per_bin = 3
    m_tot = m_bins * sub_per_bin
    w_bins = [iv.mpf(0)] * m_bins
    sup_psip_w_sq = iv.mpf(0)
    sup_lap_w_sq = iv.mpf(0)
    for sign_side in (1, -1):
        for b_idx in range(m_bins):
            for sub in range(sub_per_bin):
                q = b_idx * sub_per_bin + sub
                if sign_side == 1:
                    za = iv.mpf(q) / iv.mpf(m_tot)
                    zb = iv.mpf(q + 1) / iv.mpf(m_tot)
                else:
                    za = -iv.mpf(q + 1) / iv.mpf(m_tot)
                    zb = -iv.mpf(q) / iv.mpf(m_tot)
                r0_row, r1_row, p1_row, q_row = [], [], [], []
                for j in range(3):
                    pv = eval_poly_centered(psi_iv[j], dpsi_iv[j], za, zb)
                    p1v = eval_poly_centered(psip_iv[j], dpsip_iv[j], za, zb)
                    p2v = eval_poly_centered(psipp_iv[j], dpsipp_iv[j], za, zb)
                    r0_row.append(iv.mpc(a1 * p1v))
                    r1_row.append(iv.mpc(half * (p2v + a1 * a1 * pv)))
                    p1_row.append(iv.mpc(p1v))
                    q_row.append(iv.mpc(-p2v + a1 * a1 * pv))
                r_mat = [r0_row, r1_row]
                q2 = matmul_c(matmul_c(r_mat, gk_iv), mat_adj(r_mat))
                tr = q2[0][0].real + q2[1][1].real
                re_off = max(abs(q2[0][1].real.a), abs(q2[0][1].real.b))
                w_sub = tr.b + two * re_off
                w_bins[b_idx] = iv.mpf(max(w_bins[b_idx].b, w_sub.b))
                pq_mat = [p1_row, q_row]
                qpq = matmul_c(matmul_c(pq_mat, gk_iv), mat_adj(pq_mat))
                sup_psip_w_sq = iv.mpf(max(sup_psip_w_sq.b, (two * qpq[0][0].real).b))
                sup_lap_w_sq = iv.mpf(max(sup_lap_w_sq.b, (two * qpq[1][1].real).b))

    w_max = iv.mpf(max(wb.b for wb in w_bins))
    max_p_w = 2 * (n_dim + 3) + 2
    mom_w = [iv.mpf(0)] * (max_p_w + 1)
    for p_deg in range(0, max_p_w + 1, 2):
        s_m = iv.mpf(0)
        for b_idx in range(m_bins):
            za = iv.mpf(b_idx) / iv.mpf(m_bins)
            zb = iv.mpf(b_idx + 1) / iv.mpf(m_bins)
            s_m = s_m + w_bins[b_idx] * (zb ** (p_deg + 1) - za ** (p_deg + 1)) / iv.mpf(p_deg + 1)
        mom_w[p_deg] = s_m

    def build_weighted_gram(p_list):
        gram = [[iv.mpf(0)] * n_dim for _ in range(n_dim)]
        for i in range(n_dim):
            for j in range(i, n_dim):
                if (i + j) % 2 != 0:
                    continue
                prod = poly_mul_f(p_list[i], p_list[j])
                s = iv.mpf(0)
                for p_deg in range(0, len(prod), 2):
                    if prod[p_deg] != 0:
                        s = s + f2iv(prod[p_deg]) * mom_w[p_deg]
                gram[i][j] = gram[j][i] = s
        return gram

    gw_bb = build_weighted_gram(b_mono)
    gw_byby = build_weighted_gram(by_mono)
    mw2 = [[gw_byby[i][j] + a2 * a2 * gw_bb[i][j] for j in range(n_dim)] for i in range(n_dim)]
    mw3 = [[gw_byby[i][j] + a3 * a3 * gw_bb[i][j] for j in range(n_dim)] for i in range(n_dim)]

    def certify_weighted_k(an, mw, h2_lo, g2_lo, h2_p, eps_try, k_sq_try):
        me_p = c1_tail * c1_tail + an * an * c0_tail * c0_tail
        half_k = half * k_sq_try
        rem_p = half_k * h2_p - (one + one / eps_try) * w_max * me_p
        assert rem_p.a > 0
        m_chk = [
            [
                half_k * h2_lo[i][j]
                - iv.mpc((one + eps_try) * mw[i][j])
                - (half_k * half_k / rem_p) * g2_lo[i][j]
                for j in range(n_dim)
            ]
            for i in range(n_dim)
        ]
        assert certify_hpd(m_chk)

    k12_sq_cert = iv.mpf("22.660")
    k3_sq_m3_cert = iv.mpf("16.0")
    certify_weighted_k(a2, mw2, h2_2_lo, g2_2_lo, h2_p_2, iv.mpf("0.045"), k12_sq_cert)
    certify_weighted_k(a3, mw3, h2_3_lo, g2_3_lo, h2_p_3, iv.mpf("0.20"), k3_sq_m3_cert)
    k3_sq_tail4 = (two * w_max) / ((pi * pi + a4 * a4) * d2_tail4)
    k3_sq_all = iv.mpf(max(k3_sq_m3_cert.b, k3_sq_tail4.b))

    # --------------------------------------------------------------------------
    # CHECK 6: Exact Infinite-Dimensional K_{01} (M_dir = 40 Poly-Trig Gram + Tail)
    # --------------------------------------------------------------------------
    m_dir = 40
    iv.dps = 48
    pi_h = iv.pi
    one_h, two_h, half_h = iv.mpf(1), iv.mpf(2), iv.mpf("0.5")
    a1_h = two_h * pi_h / (iv.mpf(1659) / iv.mpf(1000))

    p_max_trig = 26
    k_max_trig = 2 * m_dir
    ic_tab = [[iv.mpf(0)] * (k_max_trig + 1) for _ in range(p_max_trig + 1)]
    is_tab = [[iv.mpf(0)] * (k_max_trig + 1) for _ in range(p_max_trig + 1)]
    for p_deg in range(p_max_trig + 1):
        ic_tab[p_deg][0] = one_h / iv.mpf(p_deg + 1) if (p_deg % 2 == 0) else iv.mpf(0)
    for k_idx in range(1, k_max_trig + 1):
        kpi = iv.mpf(k_idx) * pi_h
        sgn_k = one_h if (k_idx % 2 == 0) else -one_h
        ic_tab[0][k_idx] = iv.mpf(0)
        is_tab[0][k_idx] = (one_h - sgn_k) / kpi
        for p_deg in range(1, p_max_trig + 1):
            sgn_p = one_h if (p_deg % 2 == 0) else -one_h
            ic_tab[p_deg][k_idx] = -(two_h * iv.mpf(p_deg) / kpi) * is_tab[p_deg - 1][k_idx]
            is_tab[p_deg][k_idx] = (sgn_p - sgn_k) / kpi + (two_h * iv.mpf(p_deg) / kpi) * ic_tab[p_deg - 1][k_idx]

    def poly_deriv_iv(p):
        if len(p) <= 1:
            return [iv.mpf(0)]
        return [p[k] * iv.mpf(k) for k in range(1, len(p))]

    def poly_mul_iv(p, q):
        res = [iv.mpf(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] = res[i + j] + a * b
        return res

    def int_poly_cos(p, k_idx):
        return sum(p[d] * ic_tab[d][abs(k_idx)] for d in range(len(p)))

    def int_poly_sin(p, k_idx):
        if k_idx == 0:
            return iv.mpf(0)
        sgn = one_h if k_idx > 0 else -one_h
        return sgn * sum(p[d] * is_tab[d][abs(k_idx)] for d in range(len(p)))

    psi_p_h = [[f2iv(c) for c in psi_p[j]] for j in range(3)]
    psip_p_h = [[f2iv(c) for c in psip_p[j]] for j in range(3)]
    psipp_p_h = [[f2iv(c) for c in psipp_p[j]] for j in range(3)]
    q_derivs = []
    for j in range(3):
        l_q = max(len(psi_p_h[j]), len(psipp_p_h[j]))
        q0 = [
            (-psipp_p_h[j][d] if d < len(psipp_p_h[j]) else iv.mpf(0))
            + (a1_h * a1_h * psi_p_h[j][d] if d < len(psi_p_h[j]) else iv.mpf(0))
            for d in range(l_q)
        ]
        ds = [q0]
        while len(ds[-1]) > 1:
            ds.append(poly_deriv_iv(ds[-1]))
        q_derivs.append(ds)

    uv_data = {}
    for j in range(3):
        ds = q_derivs[j]
        deg_q = len(ds[0])
        for m in range(1, m_dir + 1):
            wm = iv.mpf(m) * pi_h * half_h
            cm = (half_h * a1_h) * iv.sqrt(two_h) / iv.sqrt((iv.mpf(m) * pi_h) ** 2 + a1_h * a1_h)
            a_poly = [iv.mpf(0)] * deg_q
            b_poly = [iv.mpf(0)] * deg_q
            for r in range(len(ds)):
                sgn = one_h if ((r // 2) % 2 == 0) else -one_h
                if r % 2 == 0:
                    fac = -half_h * sgn / (wm ** (r + 1))
                    for d, c in enumerate(ds[r]):
                        a_poly[d] = a_poly[d] + fac * c
                else:
                    fac = half_h * sgn / (wm ** (r + 1))
                    for d, c in enumerate(ds[r]):
                        b_poly[d] = b_poly[d] + fac * c
            u_poly = [cm * c for c in a_poly]
            v_poly = [
                cm * (b_poly[d] + (two_h * psip_p_h[j][d] if d < len(psip_p_h[j]) else iv.mpf(0)))
                for d in range(max(len(b_poly), len(psip_p_h[j])))
            ]
            mean_val = int_poly_cos(u_poly, m) + int_poly_sin(v_poly, m) if ((j + m) % 2 == 0) else iv.mpf(0)
            uv_data[(j, m)] = (u_poly, v_poly, mean_val)

    n3 = 3 * m_dir
    g_raw = [[iv.mpf(0)] * n3 for _ in range(n3)]
    for i in range(3):
        for m in range(1, m_dir + 1):
            idx1 = i * m_dir + (m - 1)
            u1, v1, mu1 = uv_data[(i, m)]
            for j in range(i, 3):
                n_start = m if j == i else 1
                for n in range(n_start, m_dir + 1):
                    if ((i + m) % 2) != ((j + n) % 2):
                        continue
                    idx2 = j * m_dir + (n - 1)
                    u2, v2, mu2 = uv_data[(j, n)]
                    p_uu = poly_mul_iv(u1, u2)
                    p_vv = poly_mul_iv(v1, v2)
                    p_uv = poly_mul_iv(u1, v2)
                    p_vu = poly_mul_iv(v1, u2)
                    l_p = max(len(p_uu), len(p_vv), len(p_uv), len(p_vu))

                    def g_el(arr, k_i):
                        return arr[k_i] if k_i < len(arr) else iv.mpf(0)

                    p_sum = [g_el(p_uu, d) + g_el(p_vv, d) for d in range(l_p)]
                    p_dif = [g_el(p_uu, d) - g_el(p_vv, d) for d in range(l_p)]
                    p_cs_p = [g_el(p_uv, d) + g_el(p_vu, d) for d in range(l_p)]
                    p_cs_m = [g_el(p_vu, d) - g_el(p_uv, d) for d in range(l_p)]
                    val = half_h * (
                        int_poly_cos(p_sum, m - n)
                        + int_poly_cos(p_dif, m + n)
                        + int_poly_sin(p_cs_p, m + n)
                        + int_poly_sin(p_cs_m, m - n)
                    ) - mu1 * mu2
                    g_raw[idx1][idx2] = g_raw[idx2][idx1] = val

    iv.dps = 24
    # Exact 3x3 lower Cholesky factor L_G of 2 * G_K:
    l_g = [[iv.mpc(0)] * 3 for _ in range(3)]
    for j in range(3):
        s = two * gk_iv[j][j].real
        for k in range(j):
            s = s - (l_g[j][k].real ** 2 + l_g[j][k].imag ** 2)
        assert s.a > 0
        l_g[j][j] = iv.mpc(iv.sqrt(s))
        for i in range(j + 1, 3):
            num = two * gk_iv[i][j]
            for k in range(j):
                num = num - l_g[i][k] * cconj(l_g[j][k])
            l_g[i][j] = num / l_g[j][j]

    lam_fin_cert = iv.mpf("0.044204")
    m_diff = [[iv.mpc(0)] * n3 for _ in range(n3)]
    for r in range(3):
        for s in range(r, 3):
            for m in range(m_dir):
                for n in range(m_dir):
                    val = iv.mpc(0)
                    for i in range(3):
                        for j in range(3):
                            g_ij = g_raw[i * m_dir + m][j * m_dir + n]
                            if g_ij != 0:
                                val = val + cconj(l_g[i][r]) * l_g[j][s] * g_ij
                    i1 = r * m_dir + m
                    i2 = s * m_dir + n
                    if i1 == i2:
                        m_diff[i1][i2] = iv.mpc(lam_fin_cert - val.real)
                    elif i1 < i2:
                        m_diff[i1][i2] = -val
                        m_diff[i2][i1] = -cconj(val)
    assert certify_hpd(m_diff), "Check 6 failed: 120x120 K_01 finite block"

    k01_fin = iv.sqrt(two * lam_fin_cert)
    tail_coef = half * a1 * (two * iv.sqrt(sup_psip_w_sq) + (one / pi) * iv.sqrt(sup_lap_w_sq))
    k01_tail = iv.sqrt(two) * tail_coef / iv.sqrt(((iv.mpf(m_dir + 1) * pi) ** 2) + a1 * a1)
    k01_cert = iv.sqrt(k01_fin * k01_fin + k01_tail * k01_tail)

    # --------------------------------------------------------------------------
    # CHECK 7: Exact Global Nonlinear Dissipation Budget for ALL nu in [nu_min, nu_max]
    # --------------------------------------------------------------------------
    b6 = c4_iv * ((sig1_cert * phi_l2) ** 2) * half
    a7_2 = c4_iv * ((sig2_cert * phi_l2) ** 2) * half
    a7_3 = c4_iv * ((sig3_cert * phi_l2) ** 2) * half
    a0_odd = c4_iv * (
        half * ((phi_l2 + phip_l2 / (four * pi)) ** 2)
        + half * ((phip_l2 / (two * pi)) ** 2)
        + (nu_max / iv.mpf(8)) * (phip_l2 ** 2) * (c2_h4_cert ** 2 + c3_h4_all ** 2)
    )
    a0_even = c4_iv * half * (phi_l2 ** 2)
    a0_used = iv.mpf(max(a0_odd.b, a0_even.b))
    a1_bud = one - a0_used
    assert b6.b < one and a7_2.b < one and a7_3.b < one and a1_bud.a > 0

    b1_lo = ((k01_cert + c4_iv * half * nu_min * phip_l2 * c1_h4_cert) ** 2) / (two * c4_iv * a1_bud * nu_min)
    b1_hi = ((k01_cert + c4_iv * half * nu_max * phip_l2 * c1_h4_cert) ** 2) / (two * c4_iv * a1_bud * nu_max)
    b1_min = iv.mpf(max(b1_lo.b, b1_hi.b))
    b2_min = k12_sq_cert / (two * c4_iv * (one - a7_2))
    pool_b = b1_min + b2_min
    pool_3 = k3_sq_all / (two * c4_iv) + a7_3
    assert pool_b.b < one and pool_3.b < one


def main():
    iv.dps = 24
    l_iv = iv.mpf(1659) / iv.mpf(1000)
    r_orr = Fraction(88607, 500)  # 177.214 < Re_E(1.659) ~= 177.21419
    r_target = Fraction(198, 1)  # 198 > R_* ~= 197.6390650

    certify_part_a_orr_evans(l_iv, r_orr)
    certify_part_b_quartic_lyapunov(l_iv, r_orr, r_target)

    kappa_hi = Fraction(1, 1) / r_target  # 1 / 198
    print(json.dumps({"interval": ["0", f"{kappa_hi.numerator}/{kappa_hi.denominator}"]}))


if __name__ == "__main__":
    main()

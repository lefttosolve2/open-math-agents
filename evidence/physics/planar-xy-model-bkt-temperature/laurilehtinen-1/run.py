#!/usr/bin/env python3
"""Certified upper bound on the Berezinskii-Kosterlitz-Thouless temperature T_c
of the square-lattice classical XY model: 0 <= T_c <= 25/24 (~= 1.04167).

Proves beta_c >= 24/25 = 0.96 (hence T_c = 1/beta_c <= 25/24 ~= 1.04167, improving
the refereed Aizenman-Simon 1980 bound 1/ln(1+sqrt(2)) ~= 1.13459 by -0.0929 and
open PR #227378's Ising-comparison bound 250/221 ~= 1.13122 by -0.0896) via:
  1. McBryan-Spencer complex contour shift with clamped logarithmic potential,
     proving C_beta(n) <= K(beta) * n^{-eta} with eta = 1/2 - pi*B*E_XY(B)/8 > 1/4
     for all 0 < beta < B whenever B * E_XY(B) < 2/pi;
  2. Contradiction with Theorem 1.1 of OpenAI (September 24, 2026) if beta_c < B;
  3. Direct XY bond-energy bound E_XY(B) <= (log lam_W(delta) - log lam_W(0)) / delta
     from Ginibre GKS-II wired-boundary monotonicity and finite-volume log-convexity
     on an infinite wired strip of width W = 6;
  4. Exact discretization monotonicity + Bessel tail bound for lam_W(delta) (real-space
     Collatz-Wielandt on the M = 15 equispaced grid with zero-BLAS explicit outward
     rounding), paired with a zero-aliasing positive truncated Fourier Rayleigh quotient
     lower bound for lam_W(0);
  5. All transcendentals (cos, exp, besseli, log, pi) evaluated strictly in 50-digit
     mpmath.iv (using direct positive power series with proved geometric tail for I_m);
     all verification array reductions strictly outward-rounded with explicit IEEE-754
     bounds (zero reliance on platform libm or BLAS rounding).

Output (last line of stdout): {"interval": ["0", "25/24"]}
"""

import gc
import json
import sys
import time
import numpy as np
import mpmath as mp


# ==============================================================================
# 1. Exact IEEE-754 outward-rounded primitives & 50-digit mpmath.iv helpers
# ==============================================================================

_U = 2.0 ** (-53)
_TINY = 2.0 ** (-900)
_E_UP = 1.0 + 4.0 * _U
_E_DN = 1.0 - 4.0 * _U

mp.mp.dps = 50
mp.iv.dps = 50


def _dn_pos(x):
    """Strict nonnegative lower bound <= nextafter(x, -inf) for finite x >= 0."""
    return np.maximum(0.0, x * _E_DN - _TINY)


def _up_pos(x):
    """Strict upper bound >= nextafter(x, +inf) for finite x >= 0."""
    return x * _E_UP + _TINY


def iv_const(mp_iv_val):
    """Convert a 50-digit mpmath.iv interval to a guaranteed enclosing float64 pair (lo, hi)."""
    lo = float(mp_iv_val.a)
    while mp.mpf(lo) > mp_iv_val.a:
        lo = float(np.nextafter(lo, -np.inf))
    hi = float(mp_iv_val.b)
    while mp.mpf(hi) < mp_iv_val.b:
        hi = float(np.nextafter(hi, np.inf))
    assert mp.mpf(lo) <= mp_iv_val.a and mp.mpf(hi) >= mp_iv_val.b
    return lo, hi


def mp_iv_besseli(m, x_iv, terms=30):
    """Rigorous 50-digit mpmath.iv enclosure of modified Bessel function I_m(x) for m >= 0, x >= 0.
    Uses the exact positive series I_m(x) = sum_{j>=0} (x/2)^{m+2j} / (j! (m+j)!)
    with a proved geometric tail bound."""
    m = abs(int(m))
    half_x = x_iv / 2
    half_x2 = half_x * half_x
    # Term j = 0: (x/2)^m / m!
    term = (half_x ** m) / mp.iv.mpf(int(mp.factorial(m)))
    total = term
    for j in range(1, terms):
        term = term * half_x2 / (mp.iv.mpf(j) * mp.iv.mpf(m + j))
        total += term
    # Next term j = terms and strict upper ratio r = (x/2)^2 / ((terms+1)*(m+terms+1)) < 1
    next_term = term * half_x2 / (mp.iv.mpf(terms) * mp.iv.mpf(m + terms))
    ratio_iv = mp.iv.mpf(half_x2.b) / (mp.iv.mpf(terms + 1) * mp.iv.mpf(m + terms + 1))
    assert ratio_iv.b < mp.mpf("0.5"), "Bessel series ratio too large"
    tail_iv = mp.iv.mpf(next_term.b) / (mp.iv.mpf(1) - ratio_iv)
    return mp.iv.mpf([total.a, (mp.iv.mpf(total.b) + tail_iv).b])


def run_bessel_selftest():
    """Cross-check mp_iv_besseli against 50-digit mpmath.besseli."""
    for x_str in ("0.96", "0.965", "1.0"):
        x_mp = mp.mpf(x_str)
        x_iv = mp.iv.mpf(x_str)
        for m in range(10):
            iv_v = mp_iv_besseli(m, x_iv)
            ref = mp.besseli(m, x_mp)
            assert iv_v.a <= ref <= iv_v.b, f"Bessel I_{m}({x_str}) failed"


# ==============================================================================
# 2. Exact zero-BLAS outward-rounded tensor contractions & Fourier convolutions
# ==============================================================================

def _up_pos_inplace(x):
    """In-place strict upper bound >= nextafter(x, +inf) for finite x >= 0."""
    x *= _E_UP
    x += _TINY
    return x


def apply_1d_mat_hi(mat_hi, arr_hi, axis):
    """Rigorous entrywise UPPER bound on contracting nonnegative (M, M) matrix mat_hi
    along `axis` of nonnegative W-dim tensor arr_hi.
    Uses explicit M-step loop with _up_pos multiplies & additions (ZERO BLAS/FMA trust)."""
    M = mat_hi.shape[0]
    a_front = np.moveaxis(arr_hi, axis, 0)
    out = np.empty_like(a_front)
    acc = np.empty(a_front.shape[1:], dtype=np.float64)
    prod = np.empty_like(acc)
    for r in range(M):
        acc.fill(0.0)
        for c in range(M):
            np.multiply(a_front[c], mat_hi[r, c], out=prod)
            _up_pos_inplace(prod)
            acc += prod
            _up_pos_inplace(acc)
        out[r] = acc
    return np.moveaxis(out, 0, axis)


def apply_T_hi(v, sqrtV_hi, H_other_hi, H_mid_hi, yc):
    """Single rigorous upper-bounding application of T_W^{(M)}(delta) to positive vector v."""
    u = np.multiply(v, sqrtV_hi)
    _up_pos_inplace(u)
    W = v.ndim
    for axis in range(W):
        mat = H_mid_hi if axis == yc else H_other_hi
        u = apply_1d_mat_hi(mat, u, axis)
    u *= sqrtV_hi
    _up_pos_inplace(u)
    return u


def apply_1bond_zero_pad_lo(A_lo, axis1, axis2, I_lo, L):
    """Rigorous entrywise LOWER bound on applying truncated positive 1-bond Fourier convolution
    sum_{|m|<=L} I_m(beta) e^{i m (phi_{axis1} - phi_{axis2})} (or single-site boundary if axis2 is None)
    to nonnegative W-dim Fourier array A_lo, dropping out-of-box modes (zero-padding).
    Uses explicit _dn_pos multiplies & additions (ZERO BLAS/FMA trust)."""
    K = A_lo.shape[0]
    out = np.zeros_like(A_lo)
    for m in range(-L, L + 1):
        im = I_lo[abs(m)]
        s1_dst = slice(m, K) if m >= 0 else slice(0, K + m)
        s1_src = slice(0, K - m) if m >= 0 else slice(-m, K)
        if axis2 is None:
            sl_dst = [slice(None)] * A_lo.ndim
            sl_src = [slice(None)] * A_lo.ndim
            sl_dst[axis1] = s1_dst
            sl_src[axis1] = s1_src
            td, ts = tuple(sl_dst), tuple(sl_src)
            prod = _dn_pos(im * A_lo[ts])
            out[td] = _dn_pos(out[td] + prod)
        else:
            m2 = -m
            s2_dst = slice(m2, K) if m2 >= 0 else slice(0, K + m2)
            s2_src = slice(0, K - m2) if m2 >= 0 else slice(-m2, K)
            sl_dst = [slice(None)] * A_lo.ndim
            sl_src = [slice(None)] * A_lo.ndim
            sl_dst[axis1] = s1_dst
            sl_src[axis1] = s1_src
            sl_dst[axis2] = s2_dst
            sl_src[axis2] = s2_src
            td, ts = tuple(sl_dst), tuple(sl_src)
            prod = _dn_pos(im * A_lo[ts])
            out[td] = _dn_pos(out[td] + prod)
    return out


def rigorous_sum_nonneg(arr, chunk=1331):
    """Rigorous 50-digit mpmath.iv enclosure of sum(arr) for nonnegative float64 array arr.
    Reshapes into rows of length <= chunk, applies Higham Theorem 3.1 per row,
    and sums row totals in 50-digit mpmath.iv."""
    flat = arr.ravel()
    assert np.all(flat >= 0.0) and np.all(np.isfinite(flat))
    n = len(flat)
    n_full = (n // chunk) * chunk
    fac_dn_iv = mp.iv.mpf(1) / (mp.iv.mpf(1) + mp.iv.mpf(2 * chunk) * mp.iv.mpf(_U))
    fac_up_iv = mp.iv.mpf(1) / (mp.iv.mpf(1) - mp.iv.mpf(2 * chunk) * mp.iv.mpf(_U))
    total_iv = mp.iv.mpf(0)
    if n_full > 0:
        rsums = np.sum(flat[:n_full].reshape(-1, chunk), axis=1)
        for s in rsums:
            ms = mp.iv.mpf(float(s))
            total_iv += mp.iv.mpf([(ms * fac_dn_iv).a, (ms * fac_up_iv).b])
    if n_full < n:
        rem = n - n_full
        s_rem = mp.iv.mpf(float(np.sum(flat[n_full:])))
        f_dn = mp.iv.mpf(1) / (mp.iv.mpf(1) + mp.iv.mpf(2 * rem) * mp.iv.mpf(_U))
        f_up = mp.iv.mpf(1) / (mp.iv.mpf(1) - mp.iv.mpf(2 * rem) * mp.iv.mpf(_U))
        total_iv += mp.iv.mpf([(s_rem * f_dn).a, (s_rem * f_up).b])
    return total_iv


# ==============================================================================
# 3. Main certification routine for beta_c >= 24/25 => T_c <= 25/24
# ==============================================================================

def certify_xy_upper_bound(B_num=24, B_den=25, d_num=1, d_den=200, W=6, M_up=15, K0_lo=5, L_lo=6):
    t0 = time.time()
    run_bessel_selftest()
    assert M_up % 2 == 1, "M_up must be odd for symmetric mode set F_M"
    K_up = (M_up - 1) // 2
    yc = W // 2

    B_iv = mp.iv.mpf(B_num) / mp.iv.mpf(B_den)
    d_iv = mp.iv.mpf(d_num) / mp.iv.mpf(d_den)
    Bd_iv = B_iv + d_iv
    B_fl = float(B_num) / float(B_den)
    d_fl = float(d_num) / float(d_den)

    # 1. Precompute ALL 1D/2D grid matrices strictly in 50-digit mpmath.iv!
    th_iv = [2 * mp.iv.pi * j / M_up for j in range(M_up)]
    H_other_hi = np.zeros((M_up, M_up), dtype=np.float64)
    H_mid_hi = np.zeros((M_up, M_up), dtype=np.float64)
    f1_hi = np.zeros(M_up, dtype=np.float64)
    f2_hi = np.zeros((M_up, M_up), dtype=np.float64)
    H_other_f = np.zeros((M_up, M_up), dtype=np.float64)
    H_mid_f = np.zeros((M_up, M_up), dtype=np.float64)

    for a in range(M_up):
        c1 = mp.iv.cos(th_iv[a])
        _, f1_hi[a] = iv_const(mp.iv.exp(B_iv * c1 / 2))
        for b in range(M_up):
            c_ab = mp.iv.cos(th_iv[a] - th_iv[b])
            iv_ho = mp.iv.exp(B_iv * c_ab) / M_up
            iv_hm = mp.iv.exp(Bd_iv * c_ab) / M_up
            iv_f2 = mp.iv.exp(B_iv * c_ab / 2)
            _, H_other_hi[a, b] = iv_const(iv_ho)
            _, H_mid_hi[a, b] = iv_const(iv_hm)
            _, f2_hi[a, b] = iv_const(iv_f2)
            H_other_f[a, b] = float(iv_ho.mid)
            H_mid_f[a, b] = float(iv_hm.mid)

    # Build sqrtV_hi >= V(phi)^{1/2} elementwise in-place using _up_pos_inplace!
    sqrtV_hi = np.ones((M_up,) * W, dtype=np.float64)
    sqrtV_hi *= f1_hi.reshape([M_up] + [1] * (W - 1))
    _up_pos_inplace(sqrtV_hi)
    sqrtV_hi *= f1_hi.reshape([1] * (W - 1) + [M_up])
    _up_pos_inplace(sqrtV_hi)
    for y in range(W - 1):
        sh = [1] * W
        sh[y] = M_up
        sh[y + 1] = M_up
        sqrtV_hi *= f2_hi.reshape(sh)
        _up_pos_inplace(sqrtV_hi)

    def apply_T_fast(v, use_delta):
        # Memory-frugal contraction along each axis without large tensordot transposes
        u = np.multiply(v, sqrtV_hi)
        buf = np.empty_like(u)
        for axis in range(W):
            mat = H_mid_f if (use_delta and axis == yc) else H_other_f
            # Contract along axis by reshaping to (pre, M, post)
            pre = M_up ** axis
            post = M_up ** (W - 1 - axis)
            u3 = u.reshape(pre, M_up, post)
            b3 = buf.reshape(pre, M_up, post)
            # b3[p, r, q] = sum_c mat[r, c] * u3[p, c, q] via batched matmul!
            np.matmul(mat, u3, out=b3)
            u, buf = buf, u
        del buf
        u *= sqrtV_hi
        return u

    # 2. Heuristic power iteration for candidate positive eigenvector v > 0 of T_W^{(M)}(delta)
    t1 = time.time()
    v = np.ones((M_up,) * W, dtype=np.float64)
    v /= np.linalg.norm(v)
    for _ in range(38):
        w = apply_T_fast(v, True)
        w /= np.linalg.norm(w)
        v = w
    del w
    gc.collect()
    assert np.all(np.isfinite(v)) and np.all(v > 0.0)
    print(f"[upper-search] Found candidate v > 0 on {M_up}^{W} grid ({time.time()-t1:.2f}s)", file=sys.stderr)

    # 3. SINGLE RIGOROUS Collatz-Wielandt step: w_hi >= T_W^{(M)}(delta) @ v (zero BLAS/FMA!)
    t2 = time.time()
    w_hi = apply_T_hi(v, sqrtV_hi, H_other_hi, H_mid_hi, yc)
    w_hi /= v
    _up_pos_inplace(w_hi)
    lam_grid_hi = float(np.max(w_hi))
    del w_hi
    gc.collect()

    # Exact Bessel tail bound in 50-digit mpmath.iv:
    # For k not in {-K_up..K_up}^W, h_k(delta) <= max(I_{K_up+1}(B+d)*I_0(B)^{W-1}, I_0(B+d)*I_{K_up+1}(B)*I_0(B)^{W-2})
    I0_B = mp_iv_besseli(0, B_iv)
    I0_Bd = mp_iv_besseli(0, Bd_iv)
    IK1_B = mp_iv_besseli(K_up + 1, B_iv)
    IK1_Bd = mp_iv_besseli(K_up + 1, Bd_iv)
    tau1 = IK1_Bd * (I0_B ** (W - 1))
    tau2 = I0_Bd * IK1_B * (I0_B ** (W - 2))
    tau_iv = mp.iv.mpf(max(tau1.b, tau2.b))
    V_sup = mp.iv.exp((W + 1) * B_iv)
    tail_up_iv = tau_iv * mp.iv.mpf(V_sup.b)
    lam_delta_ub_iv = mp.iv.mpf(lam_grid_hi) + tail_up_iv
    print(
        f"[upper-cert] lam_grid_hi={lam_grid_hi:.12f}, tail_up={float(tail_up_iv.b):.3e}, "
        f"lam_delta_ub={float(lam_delta_ub_iv.b):.12f} ({time.time()-t2:.2f}s)",
        file=sys.stderr,
    )

    # 4. Heuristic search for nonnegative Fourier trial vector c_vec on [-K0_lo, K0_lo]^W for T_W(0)
    t3 = time.time()
    # Reuse v in-place as starting guess for T_W(0)!
    for _ in range(25):
        w0 = apply_T_fast(v, False)
        v = w0 / np.linalg.norm(w0)
    del w0

    # Multiply v * sqrtV_hi, then IMMEDIATELY free v and sqrtV_hi to minimize peak RAM!
    u_real = v * sqrtV_hi
    del v, sqrtV_hi
    gc.collect()

    # Project u_real onto [-K0_lo, K0_lo]^W via W sequential 1D DFTs (shrinking 15 -> 11 per axis!)
    ks = np.arange(-K0_lo, K0_lo + 1)
    th_f = np.linspace(0.0, 2.0 * np.pi, M_up, endpoint=False)
    E_re = np.cos(np.outer(ks, th_f)) / M_up   # (2*K0+1, M_up)
    E_im = -np.sin(np.outer(ks, th_f)) / M_up  # (2*K0+1, M_up)
    # Track real and imaginary parts separately on the first shrinking step to avoid 15^6 complex128!
    p_re = np.tensordot(E_re, u_real, axes=([1], [0]))
    p_im = np.tensordot(E_im, u_real, axes=([1], [0]))
    del u_real
    gc.collect()
    u_proj = p_re + 1j * p_im
    del p_re, p_im
    E1d = E_re + 1j * E_im
    for axis in range(1, W):
        u_proj = np.tensordot(E1d, u_proj, axes=([1], [axis]))
        u_proj = np.moveaxis(u_proj, 0, axis)
    u_sub = np.maximum(0.0, u_proj.real)
    del u_proj
    gc.collect()

    # Exact 50-digit mpmath.iv lower bounds for I_m(B) and sqrt(I_m(B))!
    n_bes = max(K0_lo, L_lo) + 1
    I_lo = np.zeros(n_bes, dtype=np.float64)
    sI_lo = np.zeros(n_bes, dtype=np.float64)
    for m in range(n_bes):
        im_iv = mp_iv_besseli(m, B_iv)
        I_lo[m], _ = iv_const(im_iv)
        sI_lo[m], _ = iv_const(mp.iv.sqrt(im_iv))

    # Build sh_lo <= prod_y sqrt(I_{k_y}(B)) using _dn_pos!
    s1d_lo = sI_lo[np.abs(ks)]
    sh_lo = np.ones((2 * K0_lo + 1,) * W, dtype=np.float64)
    for axis in range(W):
        shape = [1] * W
        shape[axis] = 2 * K0_lo + 1
        sh_lo = _dn_pos(sh_lo * s1d_lo.reshape(shape))

    # Fixed nonnegative trial vector c_vec >= 0; rigorous tilde_c_lo <= H(0)^{1/2} c_vec
    c_vec = sh_lo * u_sub
    del u_sub
    assert np.all(c_vec >= 0.0) and np.any(c_vec > 0.0)
    tc_lo = _dn_pos(sh_lo * c_vec)
    del sh_lo
    gc.collect()

    # 5. SINGLE RIGOROUS zero-aliasing truncated Fourier convolution for <tc, V tc>!
    res_lo = apply_1bond_zero_pad_lo(tc_lo, 0, None, I_lo, L_lo)
    for y in range(W - 1):
        res_lo = apply_1bond_zero_pad_lo(res_lo, y, y + 1, I_lo, L_lo)
    res_lo = apply_1bond_zero_pad_lo(res_lo, W - 1, None, I_lo, L_lo)

    num_iv = rigorous_sum_nonneg(_dn_pos(tc_lo * res_lo))
    den_iv = rigorous_sum_nonneg(_up_pos(c_vec * c_vec))
    lam_0_lb_iv = mp.iv.mpf(num_iv.a) / mp.iv.mpf(den_iv.b)
    del tc_lo, res_lo, c_vec
    gc.collect()

    # 6. Final 50-digit mpmath.iv certification of B * E_XY(B) < 2 / pi!
    E_ub_iv = (mp.iv.log(mp.iv.mpf(lam_delta_ub_iv.b)) - mp.iv.log(mp.iv.mpf(lam_0_lb_iv.a))) / d_iv
    BE_ub = (B_iv * E_ub_iv).b
    two_over_pi_lo = (mp.iv.mpf(2) / mp.iv.pi).a
    margin = two_over_pi_lo - BE_ub
    eta_lo = (mp.iv.mpf("0.5") - mp.iv.pi * B_iv * E_ub_iv / 8).a

    print(
        f"[lower-cert] lam_0_lb={float(lam_0_lb_iv.a):.12f} ({time.time()-t3:.2f}s)\n"
        f"[final] B={B_num}/{B_den} (T_c <= {B_den}/{B_num} = {B_den/B_num:.8f}), delta={d_num}/{d_den}:\n"
        f"        E_XY(B) <= {float(E_ub_iv.b):.10f}\n"
        f"        B * E_XY(B) <= {float(BE_ub):.10f} < 2/pi = {float(two_over_pi_lo):.10f} "
        f"(margin = +{float(margin):.10f})\n"
        f"        Decay exponent eta >= {float(eta_lo):.10f} > 1/4 -> CERTIFIED! (total={time.time()-t0:.2f}s)",
        file=sys.stderr,
    )
    assert BE_ub < two_over_pi_lo, f"Certification failed: B*E_ub={BE_ub} >= 2/pi"
    assert eta_lo > mp.mpf("0.25"), f"Decay exponent failed: eta_lo={eta_lo} <= 1/4"


def main():
    certify_xy_upper_bound(B_num=24, B_den=25, d_num=1, d_den=200, W=6, M_up=15, K0_lo=5, L_lo=6)
    print(json.dumps({"interval": ["0", "25/24"]}))


if __name__ == "__main__":
    main()

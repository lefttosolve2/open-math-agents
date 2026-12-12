"""Check an improved BKT temperature enclosure for the square-lattice XY model.

The strip transfer arithmetic adapts hrishikeshio's PR #241607.
Grouping Fourier modes by grid residue bounds the full continuous operator.
The pressure strong-convexity calculation comes from rgoldman73-dev's
PR #259677. This version adds a weighted pair estimate and uses conditional
means in a finite neighborhood to improve the second parity's variance.
Earlier source: rough93 PR #243052, run.py blob 1925343d1500f0054bf7673bfa0b56c9d109fc5a.
See README.md for theorem dependencies, attribution and the new argument.
"""

import os
for _key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_key] = "1"

from fractions import Fraction
import gc
import json
import math
import time
import numpy as np
import mpmath as mp


# ==============================================================================
# 0. Safe validation and outward-rounded IEEE-754 / 50-digit mpmath.iv helpers
# ==============================================================================

_U = 2.0 ** (-53)
_TINY = 2.0 ** (-900)
_E_UP = 1.0 + 4.0 * _U
_E_DN = 1.0 - 4.0 * _U

mp.mp.dps = 50
mp.iv.dps = 50


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _dn_pos(x):
    return np.maximum(0.0, x * _E_DN - _TINY)


def _up_pos(x):
    return x * _E_UP + _TINY


def _up_inplace(arr) -> None:
    arr *= _E_UP
    arr += _TINY


def _up_mul_add_inplace(acc, scalar, b_arr, tmp) -> None:
    np.multiply(scalar, b_arr, out=tmp)
    tmp *= _E_UP
    tmp += _TINY
    acc += tmp
    acc *= _E_UP
    acc += _TINY


def iv_const(mp_iv_val) -> tuple[float, float]:
    lo = float(mp_iv_val.a)
    while mp.mpf(lo) > mp_iv_val.a:
        lo = float(np.nextafter(lo, -np.inf))
    hi = float(mp_iv_val.b)
    while mp.mpf(hi) < mp_iv_val.b:
        hi = float(np.nextafter(hi, np.inf))
    require(
        mp.mpf(lo) <= mp_iv_val.a and mp.mpf(hi) >= mp_iv_val.b,
        "iv_const enclosure check failed",
    )
    return lo, hi


def mp_iv_besseli(m: int, x_iv, terms: int = 40):
    """Certified 50-digit mpmath.iv enclosure of I_m(x) via positive series + tail."""
    m = abs(int(m))
    require(x_iv.a >= 0, "x_iv must be nonnegative")
    half = x_iv / 2
    half2 = half * half
    t = mp.iv.mpf(1)
    for k in range(1, m + 1):
        t = t * half / k
    s = t
    for j in range(1, terms):
        t = t * half2 / (j * (j + m))
        s = s + t
    t_next = t * half2 / (terms * (terms + m))
    r = half2 / ((terms + 1) * (terms + m + 1))
    require(r.b < mp.mpf("0.5"), "Bessel geometric tail ratio >= 0.5")
    tail = mp.iv.mpf([0, (t_next / (1 - r)).b])
    res = s + tail
    ref = mp.besseli(m, x_iv.mid)
    require(abs(res.mid - ref) <= mp.mpf("1e-25") * max(mp.mpf(1), ref), "Bessel series disagreed with mpmath.besseli")
    return res


# ==============================================================================
# 1. Exact Fraction lower bound on T_c (asymmetric van Engelenburg-Lis + Lammers)
# ==============================================================================

def fraction_bessel_i_enclosure(k: int, x: Fraction, n_terms: int = 35) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure lo < I_k(x) < hi for k in {0, 1}, x > 0."""
    require(k in (0, 1) and x > 0 and n_terms >= 1, "invalid arguments to fraction_bessel_i_enclosure")
    half = x / 2
    half2 = half * half
    t = Fraction(1, 1) if k == 0 else half
    partial = t
    for m in range(1, n_terms):
        t = t * half2 / (m * (m + k))
        partial += t
    t_next = t * half2 / (n_terms * (n_terms + k))
    r = half2 / ((n_terms + 1) * (n_terms + k + 1))
    require(r < 1, "Bessel tail ratio >= 1")
    hi = partial + t_next / (1 - r)
    return partial, hi


def certify_lower_bound_Tc() -> tuple[Fraction, Fraction]:
    """Certify the asymmetric split and round the reciprocal down."""
    j1 = Fraction(115931992075013837, 100000000000000000)
    j2 = Fraction(25727692448854429, 12500000000000000)
    n_terms = 35

    _, i0_j1_hi = fraction_bessel_i_enclosure(0, j1, n_terms)
    i1_j1_lo, _ = fraction_bessel_i_enclosure(1, j1, n_terms)
    require(2 * i1_j1_lo >= i0_j1_hi, "Failed to certify I_1(J1)/I_0(J1) >= 1/2")

    _, i0_j2_hi = fraction_bessel_i_enclosure(0, j2, n_terms)
    i1_j2_lo, _ = fraction_bessel_i_enclosure(1, j2, n_terms)
    require(2 * i1_j2_lo * i1_j2_lo >= i0_j2_hi * i0_j2_hi, "Failed to certify (I_1(J2)/I_0(J2))^2 >= 1/2")

    beta_upper = j1 + j2
    t_lo_exact = Fraction(1, 1) / beta_upper
    t_lo_claim = Fraction(776992248400967, 2500000000000000)
    require(t_lo_claim <= t_lo_exact, "Claimed lower endpoint exceeds certified 1/(J1+J2)")
    return beta_upper, t_lo_claim


# Truncated Fourier Rayleigh lower bound.

def fourier_lower_bound(W: int, B_iv, K0: int = 4, L_bond: int = 6):
    """Certified lower bound on lam_W(0) via nonnegative truncated Fourier Rayleigh quotient."""
    M0 = 2 * K0 + 1
    sq_ib_dn = np.array(
        [iv_const(mp.iv.sqrt(mp_iv_besseli(k, B_iv, 40)))[0] for k in range(-K0, K0 + 1)],
        dtype=np.float64,
    )
    im_dn = np.array(
        [iv_const(mp_iv_besseli(m, B_iv, 40))[0] for m in range(-L_bond, L_bond + 1)],
        dtype=np.float64,
    )
    sqH = np.ones((M0,) * W, dtype=np.float64)
    for ax in range(W):
        sh = [1] * W
        sh[ax] = M0
        sqH = _dn_pos(sqH * sq_ib_dn.reshape(sh))

    def apply_V_trunc(arr, rigorous: bool):
        mul = (lambda a, b: _dn_pos(a * b)) if rigorous else (lambda a, b: a * b)
        add = (lambda a, b: _dn_pos(a + b)) if rigorous else (lambda a, b: a + b)
        cur = arr
        for ax in (0, W - 1):
            nxt = np.zeros_like(cur)
            for m in range(-L_bond, L_bond + 1):
                w = im_dn[m + L_bond]
                if m == 0:
                    nxt = add(nxt, mul(w, cur))
                elif m > 0:
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(m, M0)
                    ss[ax] = slice(0, M0 - m)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
                else:
                    am = -m
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(0, M0 - am)
                    ss[ax] = slice(am, M0)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
            cur = nxt
        for ax in range(W - 1):
            nxt = np.zeros_like(cur)
            for m in range(-L_bond, L_bond + 1):
                w = im_dn[m + L_bond]
                if m == 0:
                    nxt = add(nxt, mul(w, cur))
                elif m > 0:
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(m, M0)
                    ss[ax] = slice(0, M0 - m)
                    sd[ax + 1] = slice(0, M0 - m)
                    ss[ax + 1] = slice(m, M0)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
                else:
                    am = -m
                    sd = [slice(None)] * W
                    ss = [slice(None)] * W
                    sd[ax] = slice(0, M0 - am)
                    ss[ax] = slice(am, M0)
                    sd[ax + 1] = slice(am, M0)
                    ss[ax + 1] = slice(0, M0 - am)
                    nxt[tuple(sd)] = add(nxt[tuple(sd)], mul(w, cur[tuple(ss)]))
            cur = nxt
        return cur

    c = sqH.copy()
    c /= np.linalg.norm(c)
    for _ in range(18):
        wvec = sqH * apply_V_trunc(sqH * c, rigorous=False)
        c = wvec / np.linalg.norm(wvec)
    c = np.maximum(c, 0.0)
    require(float(c.min()) >= 0.0 and float(c.max()) > 0.0, "invalid Fourier test vector")

    tc_dn = _dn_pos(sqH * c)
    vtc_dn = apply_V_trunc(tc_dn, rigorous=True)

    # Accumulate numerator lower bound and denominator upper bound via Higham Thm 3.1 in 50-digit mpmath.iv
    prods = _dn_pos(tc_dn * vtc_dn).ravel()
    csq_up = _up_pos(c * c).ravel()
    require(bool(np.all(np.isfinite(prods))) and bool(np.all(np.isfinite(csq_up))), "nonfinite Fourier sum")

    num_iv = mp.iv.mpf(0)
    den_iv = mp.iv.mpf(0)
    chunk = 65536
    u_iv = mp.iv.mpf(2) ** (-53)
    for i in range(0, len(prods), chunk):
        ch = prods[i : i + chunk]
        s = float(np.sum(ch))
        gam = mp.iv.mpf(2 * len(ch)) * u_iv
        num_iv = num_iv + mp.iv.mpf(s) / (1 + gam)

        ch2 = csq_up[i : i + chunk]
        s2 = float(np.sum(ch2))
        gam2 = mp.iv.mpf(2 * len(ch2)) * u_iv
        den_iv = den_iv + mp.iv.mpf(s2) / (1 - gam2)

    lam0_lo = (num_iv / den_iv).a
    del sqH, c, tc_dn, vtc_dn, prods, csq_up
    gc.collect()
    return lam0_lo


# ==============================================================================
# 4. Spin-flip slice-streamed M=11 zero-BLAS Collatz-Wielandt upper bound
# ==============================================================================

def rev_all_axes(arr, n_axes: int):
    """Exact index reversal j -> (M - j) mod M across all axes (spin-flip phi -> -phi)."""
    tmp = arr
    for ax in range(n_axes):
        tmp = np.roll(np.flip(tmp, axis=ax), 1, axis=ax)
    return tmp


def cw_upper_bound(W: int, B_iv, d_iv, K: int = 7, center_ax: int = 3) -> float:
    """Rigorous zero-BLAS outward-rounded Collatz-Wielandt upper bound on T_W^{(M)}(d)."""
    M = 2 * K + 1
    H_HALF = K + 1
    two_pi = 2 * mp.iv.pi

    B_edge_hi = np.array(
        [iv_const(mp.iv.exp(B_iv * mp.iv.cos(a * two_pi / M)))[1] for a in range(M)],
        dtype=np.float64,
    )
    P_edge_hi = np.zeros((M, M), dtype=np.float64)
    K0_hi = np.zeros((M, M), dtype=np.float64)
    Kd_hi = np.zeros((M, M), dtype=np.float64)
    for a in range(M):
        for b in range(M):
            cd_iv = mp.iv.cos((a - b) * two_pi / M)
            P_edge_hi[a, b] = iv_const(mp.iv.exp(B_iv * cd_iv))[1]
            K0_hi[a, b] = iv_const(mp.iv.exp(B_iv * cd_iv) / M)[1]
            Kd_hi[a, b] = iv_const(mp.iv.exp((B_iv + d_iv) * cd_iv) / M)[1]

    def proposal_potential(s: int):
        Vs = np.full((M,) * (W - 1), B_edge_hi[s], dtype=np.float64)
        Vs *= P_edge_hi[s, :].reshape([M] + [1] * (W - 2))
        for i in range(1, W - 1):
            sh = [1] * (W - 1)
            sh[i - 1] = M
            sh[i] = M
            Vs *= P_edge_hi.reshape(sh)
        Vs *= B_edge_hi.reshape([1] * (W - 2) + [M])
        return Vs.astype(np.float64)

    def fill_Vs_hi(s: int, out) -> None:
        out.fill(B_edge_hi[s])
        np.multiply(out, P_edge_hi[s, :].reshape([M] + [1] * (W - 2)), out=out)
        _up_inplace(out)
        for i in range(1, W - 1):
            sh = [1] * (W - 1)
            sh[i - 1] = M
            sh[i] = M
            np.multiply(out, P_edge_hi.reshape(sh), out=out)
            _up_inplace(out)
        np.multiply(out, B_edge_hi.reshape([1] * (W - 2) + [M]), out=out)
        _up_inplace(out)

    def proposal_mm(a, b):
        # BLAS only proposes the test vector; none of its rounding is trusted.
        # Some BLAS backends raise floating status flags despite finite output.
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            result = a @ b
        require(bool(np.all(np.isfinite(result))), "nonfinite proposal contraction")
        return result

    # Heuristic float64 power iteration on the spin-flip symmetric subspace (slices 0..K)
    # to construct the positive Collatz-Wielandt test vector v > 0.
    v = np.empty((H_HALF,) + (M,) * (W - 1), dtype=np.float64)
    for s in range(H_HALF):
        v[s] = (proposal_potential(s).astype(np.float64) ** 0.75).astype(np.float64)
    nrm_sq = 0.0
    for s in range(H_HALF):
        nrm_sq += float(np.sum(v[s].astype(np.float64) ** 2)) * (1.0 if s == 0 else 2.0)
    v /= np.float64(math.sqrt(nrm_sq))

    K0_T = K0_hi.T.astype(np.float64)
    Kd_T = Kd_hi.T.astype(np.float64)
    K0_pos = K0_hi[:H_HALF, :H_HALF].astype(np.float64)
    K0_neg = K0_hi[:H_HALF, M - 1 : H_HALF - 1 : -1].astype(np.float64)

    v_rev = np.empty((H_HALF - 1,) + v.shape[1:], dtype=np.float64)
    v_next = np.empty_like(v)
    n_flat = v[0].size
    blk = 1_500_000

    for it in range(35):
        for j in range(1, H_HALF):
            v_rev[j - 1] = rev_all_axes(v[j], W - 1)
        v_mat = v.reshape(H_HALF, n_flat)
        vr_mat = v_rev.reshape(H_HALF - 1, n_flat)
        vn_mat = v_next.reshape(H_HALF, n_flat)
        for st in range(0, n_flat, blk):
            en = min(n_flat, st + blk)
            vn_mat[:, st:en] = proposal_mm(K0_pos, v_mat[:, st:en]) + proposal_mm(K0_neg, vr_mat[:, st:en])
        min_r = 1e99
        max_r = 0.0
        for s in range(H_HALF):
            buf = v_next[s]
            for ax in range(1, W):
                KT = Kd_T if ax == center_ax else K0_T
                if ax == W - 1:
                    buf = (proposal_mm(buf.reshape(-1, M), KT)).reshape(buf.shape)
                elif ax == 1:
                    buf = (proposal_mm(KT.T, buf.reshape(M, -1))).reshape(buf.shape)
                else:
                    sw = np.swapaxes(buf, ax - 1, W - 2)
                    buf = np.swapaxes((proposal_mm(sw.reshape(-1, M), KT)).reshape(sw.shape), ax - 1, W - 2).copy()
            buf *= proposal_potential(s)
            v_next[s] = buf
            if it >= 16:
                ratios = buf.astype(np.float64) / v[s].astype(np.float64)
                min_r = min(min_r, float(ratios.min()))
                max_r = max(max_r, float(ratios.max()))
        nrm_sq = 0.0
        for s in range(H_HALF):
            nrm_sq += float(np.sum(v_next[s].astype(np.float64) ** 2)) * (1.0 if s == 0 else 2.0)
        inv_nrm = np.float64(1.0 / math.sqrt(nrm_sq))
        for s in range(H_HALF):
            np.multiply(v_next[s], inv_nrm, out=v[s])
        if it >= 16 and max_r - min_r < 1e-10:
            break

    del v_next
    for j in range(1, H_HALF):
        v_rev[j - 1] = rev_all_axes(v[j], W - 1)
    gc.collect()

    # Single zero-BLAS outward-rounded float64 Collatz-Wielandt verifying pass
    buf = np.empty((M,) * (W - 1), dtype=np.float64)
    out_m = np.empty((M,) + (M,) * (W - 2), dtype=np.float64)
    tmp1 = np.empty((M,) * (W - 1), dtype=np.float64)
    tmp2 = np.empty((M,) * (W - 1), dtype=np.float64)
    tmp_sub = np.empty((M,) * (W - 2), dtype=np.float64)
    cw_hi = 0.0

    for s in range(H_HALF):
        np.copyto(tmp2, v[0], casting="safe")
        np.multiply(K0_hi[s, 0], tmp2, out=buf)
        _up_inplace(buf)
        for j in range(1, H_HALF):
            np.copyto(tmp2, v[j], casting="safe")
            _up_mul_add_inplace(buf, K0_hi[s, j], tmp2, tmp1)
            np.copyto(tmp2, v_rev[j - 1], casting="safe")
            _up_mul_add_inplace(buf, K0_hi[s, M - j], tmp2, tmp1)
        for ax in range(1, W):
            K = Kd_hi if ax == center_ax else K0_hi
            buf_m = np.moveaxis(buf, ax - 1, 0)
            for a in range(M):
                # Keep an ndarray view also for the width-two audit case.
                acc = out_m[a:a+1].reshape(out_m.shape[1:])
                np.multiply(K[a, 0], buf_m[0], out=acc)
                _up_inplace(acc)
                for b in range(1, M):
                    np.multiply(K[a, b], buf_m[b], out=tmp_sub)
                    _up_inplace(tmp_sub)
                    acc += tmp_sub
                    _up_inplace(acc)
            np.copyto(buf, np.moveaxis(out_m, 0, ax - 1))
        fill_Vs_hi(s, tmp1)
        np.multiply(buf, tmp1, out=buf)
        _up_inplace(buf)
        np.copyto(tmp2, v[s], casting="safe")
        tmp2 *= _E_DN
        tmp2 -= _TINY
        require(float(tmp2.min()) > 0.0 and bool(np.all(np.isfinite(tmp2))), "invalid v_dn")
        np.divide(buf, tmp2, out=buf)
        _up_inplace(buf)
        require(bool(np.all(np.isfinite(buf))), "nonfinite Collatz-Wielandt ratio")
        cw_hi = max(cw_hi, float(buf.max()))

    del v, v_rev, buf, out_m, tmp1, tmp2, tmp_sub
    gc.collect()
    return cw_hi


def bessel_ratio_upper_polynomials() -> tuple[list[int], list[int]]:
    """Numerator and denominator of the ninth convergent for r(h)/h, z=h^2."""
    numerator, denominator = [1], [18]
    for k in range(16, 1, -2):
        shifted = [0, *numerator]
        length = max(len(denominator), len(shifted))
        denominator += [0] * (length - len(denominator))
        shifted += [0] * (length - len(shifted))
        numerator, denominator = denominator, [
            k * q + p for q, p in zip(denominator, shifted, strict=True)
        ]
    return numerator, denominator


def polynomial_product(left: list[int], right: list[int]) -> list[int]:
    result = [0] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            result[i + j] += first * second
    return result


def require_nonnegative_bernstein(coefficients: list[Fraction], z_max: Fraction, label: str) -> None:
    """Check nonnegative Bernstein coefficients on a cover of [0, z_max]."""
    degree = len(coefficients) - 1
    step = z_max / 64
    for segment in range(64):
        left = segment * step
        shifted = [
            step**k * sum(coefficients[i] * math.comb(i, k) * left**(i - k)
                          for i in range(k, degree + 1))
            for k in range(degree + 1)
        ]
        bernstein = [
            sum(shifted[k] * Fraction(math.comb(i, k), math.comb(degree, k))
                for k in range(i + 1))
            for i in range(degree + 1)
        ]
        require(min(bernstein) >= 0, f"{label} failed on subinterval {segment}")


def certify_directional_variance(beta: Fraction, bound: Fraction, slope=Fraction(0)) -> None:
    """Check variance >= bound + slope * ((4*beta)^2 - h^2) in every direction."""
    numerator, denominator = bessel_ratio_upper_polynomials()
    den_squared = polynomial_product(denominator, denominator)
    mixed = polynomial_product(numerator, denominator)
    z_num_squared = [0, *polynomial_product(numerator, numerator)]
    z_den_squared = [0, *den_squared]
    degree = max(len(z_den_squared), len(mixed), len(z_num_squared))
    den_squared += [0] * (degree - len(den_squared))
    z_den_squared += [0] * (degree - len(z_den_squared))
    mixed += [0] * (degree - len(mixed))
    z_num_squared += [0] * (degree - len(z_num_squared))
    z_max = (4 * beta)**2
    max_claim = bound + slope * z_max
    coefficients = [
        (1 - max_claim) * den_term + slope * linear_term - mixed_term - num_term
        for den_term, linear_term, mixed_term, num_term in zip(
            den_squared, z_den_squared, mixed, z_num_squared, strict=True
        )
    ]
    require_nonnegative_bernstein(coefficients, z_max, "Radial directional variance")
    require(1 / (2 + z_max / 4) >= max_claim, "Transverse directional variance bound failed")


VARIANCE_LAYERS = 4


def certify_averaged_complex_variance(beta: Fraction) -> tuple[Fraction, Fraction]:
    """Bound the conditional complex variance averaged on a four-layer block."""
    intercept, slope = Fraction(568, 1250), Fraction(1323, 100000)
    numerator, denominator = bessel_ratio_upper_polynomials()
    den_squared = polynomial_product(denominator, denominator)
    z_num_squared = [0, *polynomial_product(numerator, numerator)]
    constant_terms = [*den_squared, 0]
    linear_terms = [0, *den_squared]
    z_num_squared += [0] * (len(constant_terms) - len(z_num_squared))
    coefficients = [
        (1 - intercept) * constant + slope * linear - num_term
        for constant, linear, num_term in zip(constant_terms, linear_terms, z_num_squared, strict=True)
    ]
    z_max = (4 * beta)**2
    require_nonnegative_bernstein(coefficients, z_max, "Affine complex variance bound")
    ratio = (sum(coefficient * z_max**i for i, coefficient in enumerate(numerator)) /
             sum(coefficient * z_max**i for i, coefficient in enumerate(denominator)))
    rho_squared = z_max * ratio**2
    require(rho_squared < 1, "Invalid Bessel ratio upper bound")
    averaged_variance = 1 - rho_squared
    for _ in range(VARIANCE_LAYERS):
        averaged_field_square = beta**2 * (16 - 12 * averaged_variance)
        averaged_variance = intercept - slope * averaged_field_square
    require(averaged_variance > 0, "Nonpositive averaged complex variance")
    return averaged_variance, rho_squared


def bessel_power_series(z: Fraction, offset: int) -> tuple[Fraction, Fraction]:
    """Bound sum_k (z/4)^k/(k!(k+offset)!) for offset zero or one."""
    x = z / 4
    term = Fraction(1)
    partial = term
    for k in range(1, 17):
        term *= x / (k * (k + offset))
        partial += term
    next_term = term * x / (17 * (17 + offset))
    ratio = x / (18 * (18 + offset))
    require(0 <= ratio < 1, "Invalid geometric power-series tail")
    return partial, partial + next_term / (1 - ratio)


def certify_weighted_spin_variance(beta: Fraction, variance: Fraction) -> int:
    """Check inf_a E[(1-s·t)|s-a|^2] >= variance for each fixed unit t."""
    intervals = [(Fraction(0), 4 * beta, 0)]
    count = 0
    while intervals:
        lo, hi, depth = intervals.pop()
        num_lo, _ = bessel_power_series(lo**2, 1)
        _, num_hi = bessel_power_series(hi**2, 1)
        den_lo, _ = bessel_power_series(lo**2, 0)
        _, den_hi = bessel_power_series(hi**2, 0)
        u_lo = num_lo / (2 * den_hi)
        u_hi = num_hi / (2 * den_lo)
        r_lo, r_hi = lo * u_lo, hi * u_hi
        constant = 1 - r_hi**2 - u_hi**2 - variance
        linear = r_hi * (variance - 2 * u_hi)
        quadratic = r_lo**2 - 1 + 2 * u_lo
        minimum = min(constant, constant + linear + quadratic)
        if quadratic > 0 and 0 < -linear < 2 * quadratic:
            minimum = min(minimum, constant - linear**2 / (4 * quadratic))
        if minimum >= 0 and variance <= 2 * u_lo and r_hi < 1:
            count += 1
        else:
            require(depth < 21, "Could not certify the weighted spin variance")
            middle = (lo + hi) / 2
            intervals.append((lo, middle, depth + 1))
            intervals.append((middle, hi, depth + 1))
    return count


def certify_upper_bound_Tc(beta=Fraction(9759, 10000), delta=Fraction(1, 350)) -> tuple[Fraction, float, float]:
    """Certify a lower bound for beta_c using the averaged contour variance."""
    W = 7
    K = 5
    B_num, B_den = beta.numerator, beta.denominator
    d_num, d_den = delta.numerator, delta.denominator
    B_iv = mp.iv.mpf(B_num) / mp.iv.mpf(B_den)
    d_iv = mp.iv.mpf(d_num) / mp.iv.mpf(d_den)

    print("Starting Fourier lower bound", flush=True)
    lam0_lo = fourier_lower_bound(W, B_iv, K0=4, L_bond=6)
    print("Fourier lower", float(lam0_lo), flush=True)
    cw_hi = cw_upper_bound(W, B_iv, d_iv, K=K, center_ax=3)
    lam_d_hi = mp.iv.mpf(cw_hi)
    print("transfer endpoints", float(lam0_lo), float(lam_d_hi), flush=True)
    E_hi = ((mp.iv.log(lam_d_hi) - mp.iv.log(lam0_lo)) / d_iv).b
    # Strong convexity: condition on alternating spins of the perturbed row.
    # The conditional field is at most 4*beta+2*delta, and the two-edge
    # neighbor correlation is at least (I1(beta)/I0(beta))**2 by Ginibre.
    certify_directional_variance(beta + delta/2, Fraction(1,25))
    i1lo, _ = fraction_bessel_i_enclosure(1, beta)
    _, i0hi = fraction_bessel_i_enclosure(0, beta)
    kappa = Fraction(1,25) * (1 + (i1lo/i0hi)**2)
    correction = kappa * delta / 2
    raw_E_hi = E_hi
    E_hi = (mp.iv.mpf(E_hi) - mp.iv.mpf(correction.numerator)/correction.denominator).b
    print("pressure curvature", float(kappa), "energy raw/corrected", float(raw_E_hi), float(E_hi), flush=True)
    directional_variance = Fraction(813, 20000)
    directional_slope = Fraction(3, 1000)
    certify_directional_variance(beta, directional_variance, directional_slope)
    averaged_complex_variance, rho_squared = certify_averaged_complex_variance(beta)
    weighted_variance = Fraction(7, 100)
    weighted_cells = certify_weighted_spin_variance(beta, weighted_variance)
    quadratic_gain = directional_variance * averaged_complex_variance
    quartic_gain = directional_slope * (
        6 * (1 - rho_squared) * averaged_complex_variance + 3 * weighted_variance
    )
    print("complex variance", float(averaged_complex_variance), "weighted variance cells", weighted_cells, flush=True)
    print("contour quadratic/quartic gain", float(quadratic_gain), float(quartic_gain), flush=True)
    q_iv = mp.iv.mpf(quadratic_gain.numerator) / quadratic_gain.denominator
    u_iv = mp.iv.mpf(quartic_gain.numerator) / quartic_gain.denominator
    require(B_num <= B_den and E_hi >= (2*q_iv*B_iv + 4*u_iv*B_iv**3).b, 'invalid contour budget')
    cost_hi = (B_iv * mp.iv.mpf(E_hi) - q_iv*B_iv**2 - u_iv*B_iv**4).b
    two_over_pi_lo = (2 / mp.iv.pi).a
    print("raw/corrected contour costs", float((B_iv*raw_E_hi-q_iv*B_iv**2-u_iv*B_iv**4).b), float(cost_hi), flush=True)
    require(cost_hi < two_over_pi_lo, f"Failed contour cost < 2/pi: {float(cost_hi)} >= {float(two_over_pi_lo)}")

    eta_lo = (mp.iv.mpf("0.5") - mp.iv.pi * mp.iv.mpf(cost_hi) / 8).a
    require(eta_lo > mp.mpf("0.25"), f"Failed eta > 1/4: {float(eta_lo)}")

    t_hi_claim = Fraction(B_den, B_num)
    return t_hi_claim, float(cost_hi), float(eta_lo)


def main() -> None:
    t0 = time.time()
    beta_upper, t_lo = certify_lower_bound_Tc()
    t_hi, bE_hi, eta_lo = certify_upper_bound_Tc()
    require(t_lo < t_hi, "empty or inverted certified interval")

    elapsed = time.time() - t0
    print(f"Lower bound: beta_c <= {beta_upper} => T_c >= {t_lo} ({float(t_lo):.9f})")
    print(f"Upper bound: B = {1/t_hi} = {float(1/t_hi):.6f}, contour cost <= {bE_hi:.10f} < 2/pi, eta >= {eta_lo:.10f} > 0.25 => T_c <= {t_hi} ({float(t_hi):.9f})")
    print(f"Elapsed: {elapsed:.2f}s")
    print(json.dumps({"interval": [f"{t_lo.numerator}/{t_lo.denominator}", f"{t_hi.numerator}/{t_hi.denominator}"]}))


if __name__ == "__main__":
    main()


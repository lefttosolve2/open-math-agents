"""Certified two-sided enclosure for the SK ground-state energy (Parisi constant) P_*.

Method (see README.md for complete proofs):
1. Lower bound: Weak duality for the zero-temperature Parisi functional P(gamma)
   via the Auffinger-Chen stochastic optimal control representation, evaluated on
   the explicit martingale M_t = E[sgn(Y_1) | F_t] where
     Y_1 = int_0^1 sqrt((pi/2) cos((pi/2) u)) dW_u ~ N(0, 1).
   By Sheppard's identity E[M_t^2] = (2/pi) arcsin(sin(pi*t/2)) = t for all t in [0, 1],
   so the gamma-dependent penalty vanishes identically for every nondecreasing gamma >= 0,
   and Stein's lemma gives the closed-form analytic lower bound
     P_* >= int_0^1 sqrt(cos((pi/2) t)) dt = 0.7627597635...
   Because f(t) = sqrt(cos((pi/2) t)) is strictly concave on [0, 1], the trapezoidal
   rule on any partition of [0, 1] is a rigorous lower bound on the integral.

2. Upper bound: Guerra's interpolation / Auffinger-Chen Parisi formula gives
     P_* <= P(gamma) = Phi_gamma(0, 0) - (1/2) int_0^1 t gamma(t) dt
   for any nonnegative nondecreasing step function gamma. We evaluate a 4-piece step
   function gamma with exact rational knots and levels. On the final interval [t_3, 1],
   Phi(t_3, x) has a closed-form expression. Backward propagation across each earlier
   interval uses the monotonicity, evenness, convexity, and 1-Lipschitzness of Phi(t, x):
   replacing Phi(t_{r+1}, x) by the piecewise-linear upper envelope through its certified
   upper bounds on a grid 0 = x_0 < ... < x_M = X_max (extended with slope +-1 beyond
   +-X_max) yields a rigorous upper bound whose Gaussian log-MGF convolution is a finite
   sum of closed-form Gaussian integrals with zero quadrature error.

All arithmetic is performed in pure-Python 128-bit fixed-point outward-rounded
interval arithmetic (zero external dependencies).
"""

from fractions import Fraction
import json
import math

# Fixed-point scale S = 2^128 (~3.4e38). An interval (lo, hi) represents [lo/S, hi/S].
BITS = 128
S = 1 << BITS


def iv_from_int(n: int) -> tuple[int, int]:
    v = n << BITS
    return (v, v)


def iv_from_frac(p: int, q: int) -> tuple[int, int]:
    assert q > 0
    num = p << BITS
    return (num // q, -((-num) // q))


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[1], -a[0])


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    mn = min(p1, p2, p3, p4)
    mx = max(p1, p2, p3, p4)
    return (mn >> BITS, -((-mx) >> BITS))


def iv_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    assert b[0] > 0 or b[1] < 0, f"division by interval containing zero: {b}"
    inv_lo = (S * S) // b[1]
    inv_hi = -((-(S * S)) // b[0])
    return iv_mul(a, (inv_lo, inv_hi))


def iv_sqrt(a: tuple[int, int]) -> tuple[int, int]:
    assert a[0] >= 0, f"sqrt of negative interval: {a}"
    lo = math.isqrt(a[0] << BITS)
    hi = 0 if a[1] == 0 else math.isqrt((a[1] << BITS) - 1) + 1
    return (lo, hi)


def _iv_atan_inv_int(m: int) -> tuple[int, int]:
    """Rigorous enclosure of arctan(1/m) for integer m >= 2 via alternating series."""
    assert m >= 2
    lo_sum = 0
    hi_sum = 0
    m2 = m * m
    pow_m = m
    k = 0
    while True:
        denom = (2 * k + 1) * pow_m
        t_lo = S // denom
        t_hi = -((-S) // denom)
        if k % 2 == 0:
            lo_sum += t_lo
            hi_sum += t_hi
            if t_hi <= 1:
                next_denom = (2 * k + 3) * pow_m * m2
                rem_hi = -((-S) // next_denom)
                return (lo_sum - rem_hi, hi_sum)
        else:
            lo_sum -= t_hi
            hi_sum -= t_lo
            if t_hi <= 1:
                next_denom = (2 * k + 3) * pow_m * m2
                rem_hi = -((-S) // next_denom)
                return (lo_sum, hi_sum + rem_hi)
        pow_m *= m2
        k += 1


def _compute_pi() -> tuple[int, int]:
    # Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)
    a5 = _iv_atan_inv_int(5)
    a239 = _iv_atan_inv_int(239)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])


def _compute_ln2() -> tuple[int, int]:
    # ln(2) = 2 * sum_{n>=0} (1/3)^(2n+1) / (2n+1)
    u = iv_from_frac(1, 3)
    u2 = iv_from_frac(1, 9)
    total = (0, 0)
    upow = u
    for n in range(50):
        d = 2 * n + 1
        term = (upow[0] // d, -((-upow[1]) // d))
        total = iv_add(total, term)
        upow = iv_mul(upow, u2)
    # Remainder <= 2 * u^101 / (101 * (1 - 1/9)) < 2 * u^101
    rem = max(abs(upow[0]), abs(upow[1])) + 2
    return (2 * (total[0] - rem), 2 * (total[1] + rem))


PI = _compute_pi()
TWO_PI = (2 * PI[0], 2 * PI[1])
SQRT_2 = iv_sqrt(iv_from_int(2))
SQRT_PI = iv_sqrt(PI)
SQRT_2PI = iv_sqrt(TWO_PI)
LN2 = _compute_ln2()


def iv_exp_point(x_int: int) -> tuple[int, int]:
    """Rigorous enclosure of exp(x_int / S)."""
    # For x <= -90: 0 < exp(x) <= exp(-90) < 2^(-129.8) < 2^(-128) = 1/S.
    if x_int <= -90 * S:
        return (0, 1)
    ax = -x_int if x_int < 0 else x_int
    m = 0
    limit = S >> 4  # 1/16
    while ax > (limit << m):
        m += 1
    if m == 0:
        r = (x_int, x_int)
    else:
        r = (x_int >> m, -((-x_int) >> m))
    # |r| <= 1/16. Sum_{n=0}^{32} r^n / n!, tail <= |r^32/32!| * (|r|/33) / (1 - |r|/34)
    # < (1/16) * |r^32/32!|.
    total = iv_from_int(1)
    term = iv_from_int(1)
    for n in range(1, 33):
        term = iv_mul(term, r)
        term = (term[0] // n, -((-term[1]) // n))
        total = iv_add(total, term)
    t_abs = max(abs(term[0]), abs(term[1]))
    tail = (t_abs >> 4) + 2
    total = (max(0, total[0] - tail), total[1] + tail)
    for _ in range(m):
        total = iv_mul(total, total)
    return total


def iv_exp(a: tuple[int, int]) -> tuple[int, int]:
    return (iv_exp_point(a[0])[0], iv_exp_point(a[1])[1])


def iv_log_point(x_int: int) -> tuple[int, int]:
    """Rigorous enclosure of ln(x_int / S) for x_int > 0."""
    assert x_int > 0
    k = x_int.bit_length() - (BITS + 1)
    if k >= 0:
        y = (x_int >> k, -((-x_int) >> k))
    else:
        y = (x_int << (-k), x_int << (-k))
    if y[0] >= (3 * S) // 2:
        k += 1
        y = (x_int >> k, -((-x_int) >> k)) if k >= 0 else (x_int << (-k), x_int << (-k))
    elif y[1] < (3 * S) // 4:
        k -= 1
        y = (x_int >> k, -((-x_int) >> k)) if k >= 0 else (x_int << (-k), x_int << (-k))
    u = iv_div(iv_sub(y, iv_from_int(1)), iv_add(y, iv_from_int(1)))
    assert abs(u[0]) <= S // 3 and abs(u[1]) <= S // 3
    u2 = iv_mul(u, u)
    # ln(y) = 2 * sum_{n=0}^{47} u^(2n+1) / (2n+1) + R, |R| <= 2*|u|^97 / (97*(8/9)) < 2*|u|^97.
    total = (0, 0)
    upow = u
    for n in range(48):
        d = 2 * n + 1
        term = (upow[0] // d, -((-upow[1]) // d))
        total = iv_add(total, term)
        upow = iv_mul(upow, u2)
    rem = max(abs(upow[0]), abs(upow[1])) + 2
    ln_y = (2 * (total[0] - rem), 2 * (total[1] + rem))
    if k == 0:
        return ln_y
    return iv_add(ln_y, iv_mul(iv_from_int(k), LN2))


def iv_log(a: tuple[int, int]) -> tuple[int, int]:
    assert a[0] > 0
    return (iv_log_point(a[0])[0], iv_log_point(a[1])[1])


def iv_cos_point_pos(x_int: int) -> tuple[int, int]:
    """Rigorous enclosure of cos(x_int / S) for 0 <= x_int / S <= pi/2."""
    assert 0 <= x_int <= (PI[1] >> 1) + 10
    x = (x_int, x_int)
    x2 = iv_mul(x, x)
    total = iv_from_int(1)
    term = iv_from_int(1)
    # Alternating series with strictly decreasing magnitudes for n >= 1 on [0, pi/2].
    for n in range(1, 28):
        term = iv_mul(term, x2)
        d = (2 * n - 1) * (2 * n)
        term = (term[0] // d, -((-term[1]) // d))
        if n % 2 == 1:
            total = iv_sub(total, term)
        else:
            total = iv_add(total, term)
    # Last term (n=27) was negative, so remainder is in [0, x^56 / 56!].
    next_term = iv_mul(term, x2)
    d28 = 55 * 56
    rem_hi = -((-next_term[1]) // d28) + 2
    return (max(0, total[0]), total[1] + rem_hi)


def iv_phi_point(u_int: int) -> tuple[int, int]:
    """Rigorous enclosure of standard normal CDF Phi(u_int / S)."""
    neg = u_int < 0
    w_int = -u_int if neg else u_int
    if w_int <= 7 * S:
        # All-positive series: erf(z) = (2/sqrt(pi)) * exp(-z^2) * sum_{n>=0} 2^n z^(2n+1)/(2n+1)!!
        # With z = w/sqrt(2), 2*z^2 = w^2 <= 49; N = 120 gives ratio <= 49/245 = 1/5.
        w = (w_int, w_int)
        z = iv_div(w, SQRT_2)
        z2 = iv_mul(z, z)
        two_z2 = (2 * z2[0], 2 * z2[1])
        total = z
        term = z
        for n in range(1, 121):
            term = iv_mul(term, two_z2)
            d = 2 * n + 1
            term = (term[0] // d, -((-term[1]) // d))
            total = iv_add(total, term)
        next_term = iv_mul(term, two_z2)
        next_hi = -((-next_term[1]) // 243)
        # Geometric tail <= next_term / (1 - 1/5) = (5/4)*next_term < 2*next_term.
        rem_hi = 2 * next_hi + 2
        total = (total[0], total[1] + rem_hi)
        emz2 = iv_exp(iv_neg(z2))
        erf_z = iv_div(iv_mul((2 * emz2[0], 2 * emz2[1]), total), SQRT_PI)
        erf_z = (max(0, erf_z[0]), min(S, erf_z[1]))
        if neg:
            return (max(0, (S - erf_z[1]) >> 1), -((-(S - erf_z[0])) >> 1))
        return ((S + erf_z[0]) >> 1, min(S, -((-(S + erf_z[1])) >> 1)))
    else:
        # Mills' ratio asymptotic expansion (exact alternating remainder sign by IBP):
        # m = 20 (even) => lower bound; m = 21 (odd) => upper bound.
        w = (w_int, w_int)
        inv_w = iv_div(iv_from_int(1), w)
        inv_w2 = iv_mul(inv_w, inv_w)
        total = (0, 0)
        term = inv_w
        lo_series = 0
        hi_series = 0
        for k in range(21):
            if k % 2 == 0:
                total = iv_add(total, term)
                if k == 20:
                    hi_series = total[1]
            else:
                total = iv_sub(total, term)
                if k == 19:
                    lo_series = total[0]
            term = iv_mul(term, inv_w2)
            term = ((2 * k + 1) * term[0], (2 * k + 1) * term[1])
        lo_series = max(0, lo_series)
        w2_half = iv_mul(w, w)
        w2_half = (w2_half[0] >> 1, -((-w2_half[1]) >> 1))
        pref = iv_div(iv_exp(iv_neg(w2_half)), SQRT_2PI)
        tail = iv_mul(pref, (lo_series, hi_series))
        tail = (max(0, tail[0]), min(S, tail[1]))
        if neg:
            return tail
        return (max(0, S - tail[1]), min(S, S - tail[0]))


def iv_phi(a: tuple[int, int]) -> tuple[int, int]:
    return (iv_phi_point(a[0])[0], iv_phi_point(a[1])[1])


def compute_lower_bound() -> int:
    """Certified fixed-point lower bound on int_0^1 sqrt(cos((pi/2)*t)) dt <= P_*."""
    # Concave trapezoidal rule on graded partition u_j = 1 - (1 - j/K)^3.
    K = 2000
    us = [Fraction(1) - Fraction(K - j, K) ** 3 for j in range(K + 1)]
    f_lo = []
    half_pi_lo = PI[0] >> 1
    for u in us:
        if u == 1:
            f_lo.append(0)
        else:
            # Upper bound on theta = (pi/2) * u; cos is decreasing on [0, pi/2].
            theta_hi = -((-(PI[1] * u.numerator)) // (2 * u.denominator))
            assert theta_hi <= half_pi_lo
            c_lo = iv_cos_point_pos(theta_hi)[0]
            f_lo.append(iv_sqrt((c_lo, c_lo))[0])
    lb = 0
    for j in range(K):
        du = us[j + 1] - us[j]
        lb += ((f_lo[j] + f_lo[j + 1]) * du.numerator) // (2 * du.denominator)
    return lb


def _phi_last_hi(x_iv: tuple[int, int], c_iv: tuple[int, int], dt_iv: tuple[int, int]) -> int:
    """Rigorous fixed-point upper bound on Phi(t_{k-1}, x) for x >= 0."""
    s = iv_sqrt(dt_iv)
    cs = iv_mul(c_iv, s)
    x_over_s = iv_div(x_iv, s)
    p1 = iv_phi(iv_add(x_over_s, cs))
    p2 = iv_phi(iv_add(iv_neg(x_over_s), cs))
    cx = iv_mul(c_iv, x_iv)
    two_cx = (2 * cx[0], 2 * cx[1])
    inner = iv_add(p1, iv_mul(iv_exp(iv_neg(two_cx)), p2))
    log_sum = iv_add(cx, iv_log(inner))
    half_cdt = iv_mul(c_iv, dt_iv)
    half_cdt = (half_cdt[0] >> 1, -((-half_cdt[1]) >> 1))
    return iv_add(half_cdt, iv_div(log_sum, c_iv))[1]


def _seg_integral_hi(
    y_lo_iv: tuple[int, int] | None,
    y_hi_iv: tuple[int, int] | None,
    beta_iv: tuple[int, int],
    alpha_iv: tuple[int, int],
    x_iv: tuple[int, int],
    c_iv: tuple[int, int],
    s_iv: tuple[int, int],
    shift_max_int: int,
) -> int:
    """Rigorous upper bound on exp(-shift_max) * int_{x+s*z in [y_lo, y_hi]} exp(c*(alpha+beta*(x+s*z))) phi(z) dz."""
    shift = iv_mul(iv_mul(c_iv, beta_iv), s_iv)
    shift2_half = iv_mul(shift, shift)
    shift2_half = (shift2_half[0] >> 1, -((-shift2_half[1]) >> 1))
    lin = iv_mul(c_iv, iv_add(alpha_iv, iv_mul(beta_iv, x_iv)))
    log_pref = iv_add(lin, shift2_half)
    log_pref_shifted = (log_pref[0] - shift_max_int, log_pref[1] - shift_max_int)

    if y_lo_iv is None:
        assert y_hi_iv is not None
        b_s = iv_sub(iv_div(iv_sub(y_hi_iv, x_iv), s_iv), shift)
        if b_s[1] < -8 * S:
            w = iv_neg(b_s)
            w2_half = iv_mul(w, w)
            w2_half = (w2_half[0] >> 1, -((-w2_half[1]) >> 1))
            exp_arg = iv_sub(log_pref_shifted, w2_half)
            return iv_div(iv_exp(exp_arg), iv_mul(SQRT_2PI, w))[1]
        p_hi = iv_phi_point(b_s[1])[1]
        return iv_mul(iv_exp(log_pref_shifted), (0, p_hi))[1]

    if y_hi_iv is None:
        a_s = iv_sub(iv_div(iv_sub(y_lo_iv, x_iv), s_iv), shift)
        if a_s[0] > 8 * S:
            w = a_s
            w2_half = iv_mul(w, w)
            w2_half = (w2_half[0] >> 1, -((-w2_half[1]) >> 1))
            exp_arg = iv_sub(log_pref_shifted, w2_half)
            return iv_div(iv_exp(exp_arg), iv_mul(SQRT_2PI, w))[1]
        p_hi = iv_phi_point(-a_s[0])[1]
        return iv_mul(iv_exp(log_pref_shifted), (0, p_hi))[1]

    a_s = iv_sub(iv_div(iv_sub(y_lo_iv, x_iv), s_iv), shift)
    b_s = iv_sub(iv_div(iv_sub(y_hi_iv, x_iv), s_iv), shift)
    if a_s[0] > 8 * S:
        w = a_s
        w2_half = iv_mul(w, w)
        w2_half = (w2_half[0] >> 1, -((-w2_half[1]) >> 1))
        exp_arg = iv_sub(log_pref_shifted, w2_half)
        return iv_div(iv_exp(exp_arg), iv_mul(SQRT_2PI, w))[1]
    if b_s[1] < -8 * S:
        w = iv_neg(b_s)
        w2_half = iv_mul(w, w)
        w2_half = (w2_half[0] >> 1, -((-w2_half[1]) >> 1))
        exp_arg = iv_sub(log_pref_shifted, w2_half)
        return iv_div(iv_exp(exp_arg), iv_mul(SQRT_2PI, w))[1]

    if a_s[0] >= 0:
        p_hi = max(0, iv_phi_point(-a_s[0])[1] - iv_phi_point(-b_s[1])[0])
    elif b_s[1] <= 0:
        p_hi = max(0, iv_phi_point(b_s[1])[1] - iv_phi_point(a_s[0])[0])
    else:
        p_hi = max(0, S - iv_phi_point(-b_s[1])[0] - iv_phi_point(a_s[0])[0])
    if p_hi == 0:
        return 0
    return iv_mul(iv_exp(log_pref_shifted), (0, p_hi))[1]


def compute_upper_bound() -> int:
    """Certified fixed-point upper bound on P(gamma) >= P_* for a 4-piece step function gamma."""
    ts = [Fraction(39, 100), Fraction(73, 100), Fraction(94, 100)]
    cs = [Fraction(26, 100), Fraction(73, 100), Fraction(158, 100), Fraction(432, 100)]
    knots = [Fraction(0)] + ts + [Fraction(1)]
    for i in range(len(knots) - 1):
        assert knots[i] < knots[i + 1]
    for i in range(len(cs) - 1):
        assert 0 < cs[i] <= cs[i + 1]

    # Exact rational non-uniform grid on [0, 8]:
    # step 1/50 on [0, 2], step 1/20 on [2, 4], step 1/5 on [4, 8].
    xs_frac = (
        [Fraction(i, 50) for i in range(100)]
        + [Fraction(2) + Fraction(i, 20) for i in range(40)]
        + [Fraction(4) + Fraction(i, 5) for i in range(21)]
    )
    xs_iv = [iv_from_frac(x.numerator, x.denominator) for x in xs_frac]
    M = len(xs_frac) - 1
    Xmax_iv = xs_iv[M]

    # Exact upper bounds on Phi(t_3, x_i)
    c_last_iv = iv_from_frac(cs[-1].numerator, cs[-1].denominator)
    dt_last = Fraction(1) - knots[-2]
    dt_last_iv = iv_from_frac(dt_last.numerator, dt_last.denominator)
    U = [_phi_last_hi(x_iv, c_last_iv, dt_last_iv) for x_iv in xs_iv]

    one_iv = iv_from_int(1)
    neg_one_iv = iv_from_int(-1)
    neg_Xmax = iv_neg(Xmax_iv)

    for r in range(len(cs) - 2, -1, -1):
        c_iv = iv_from_frac(cs[r].numerator, cs[r].denominator)
        dt = knots[r + 1] - knots[r]
        dt_iv = iv_from_frac(dt.numerator, dt.denominator)
        s_iv = iv_sqrt(dt_iv)

        ms_iv = []
        bs_iv = []
        for i in range(M):
            dx = xs_frac[i + 1] - xs_frac[i]
            dx_iv = iv_from_frac(dx.numerator, dx.denominator)
            du_iv = (U[i + 1] - U[i], U[i + 1] - U[i])
            m_iv = iv_div(du_iv, dx_iv)
            b_iv = iv_sub((U[i], U[i]), iv_mul(m_iv, xs_iv[i]))
            ms_iv.append(m_iv)
            bs_iv.append(b_iv)
        tail_alpha = iv_sub((U[M], U[M]), Xmax_iv)

        j_list = [0] if r == 0 else range(M + 1)
        U_new = [0] * (1 if r == 0 else M + 1)
        for j in j_list:
            x_iv = xs_iv[j]
            shift_max_int = iv_mul(c_iv, (U[j], U[j]))[0]
            total_hi = 0
            total_hi += _seg_integral_hi(
                None, neg_Xmax, neg_one_iv, tail_alpha, x_iv, c_iv, s_iv, shift_max_int
            )
            total_hi += _seg_integral_hi(
                Xmax_iv, None, one_iv, tail_alpha, x_iv, c_iv, s_iv, shift_max_int
            )
            for i in range(M):
                total_hi += _seg_integral_hi(
                    xs_iv[i], xs_iv[i + 1], ms_iv[i], bs_iv[i], x_iv, c_iv, s_iv, shift_max_int
                )
                total_hi += _seg_integral_hi(
                    iv_neg(xs_iv[i + 1]),
                    iv_neg(xs_iv[i]),
                    iv_neg(ms_iv[i]),
                    bs_iv[i],
                    x_iv,
                    c_iv,
                    s_iv,
                    shift_max_int,
                )
            log_tot = iv_log((total_hi, total_hi))
            num = (shift_max_int + log_tot[0], shift_max_int + log_tot[1])
            U_new[j] = iv_div(num, c_iv)[1]
        U = U_new

    # Subtract exact rational penalty (1/2) int_0^1 t gamma(t) dt = (1/4) sum c_i (t_{i+1}^2 - t_i^2)
    pen = Fraction(1, 4) * sum(cs[i] * (knots[i + 1] ** 2 - knots[i] ** 2) for i in range(len(cs)))
    pen_iv = iv_from_frac(pen.numerator, pen.denominator)
    return U[0] - pen_iv[0]


def format_decimal_outward(lo_int: int, hi_int: int, digits: int = 9) -> tuple[str, str]:
    scale = 10**digits
    lo_dec = (lo_int * scale) // S
    hi_dec = -((-(hi_int * scale)) // S)
    assert lo_dec < hi_dec
    fmt = f"{{}}.{{:0{digits}d}}"
    return (
        fmt.format(lo_dec // scale, lo_dec % scale),
        fmt.format(hi_dec // scale, hi_dec % scale),
    )


def main() -> None:
    lb_int = compute_lower_bound()
    ub_int = compute_upper_bound()
    assert lb_int < ub_int
    lo_str, hi_str = format_decimal_outward(lb_int, ub_int, digits=9)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

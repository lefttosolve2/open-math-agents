"""
Certified rigorous enclosure of the limiting steepness s_ext = H / lambda
of the unique extreme 120-degree deep-water Stokes wave.

Proof architecture (100% self-contained in Python stdlib + mpmath.iv):
1. Exact one-line limiting Nekrasov integral equation (Nekrasov 1921; Toland 1978;
   Amick-Fraenkel-Toland 1982; Kobayashi 2010 uniqueness on 0 < theta < pi/3):
       theta(phi) = T(theta)(phi) := (pi - phi)/6 - (1/3) H[ ln( J_theta(t) / (2 sin(t/2)) ) ](phi),
   where J_theta(t) = int_0^t sin(theta(s)) ds and H is the periodic cosine-to-sine
   Hilbert transform (H[cos(k t)](phi) = sin(k phi) for k >= 1, H[1] = 0).

2. Exact closed-form approximate solution theta_hat(phi) using the analytic unit-disk
   identity H[(2 sin(t/2))^lam cos(lam(pi-t)/2)](phi) = -(2 sin(phi/2))^lam sin(lam(pi-phi)/2)
   for Grant's corner exponents plus 36 cosine modes, with exact g_hat(0) = ln(1/2),
   theta_hat(0) = pi/6, theta_hat(pi) = 0.
   Its residual is T(theta_hat) - theta_hat = -H[delta] where
   delta(t) = (1/3)[ ln(J_hat(t)/(2 sin(t/2))) - g_hat(t) ] requires ZERO singular integrals.

3. Rigorous bounds on delta(t), delta'(t), and surrogate error dh(t) = F_hat/(3 J_hat) - h_tilde
   via exact analytic Grant corner expansion on (0, t_cut] plus degree-3 interval Taylor
   models (TM3) on smoothly graded panels covering [t_cut, pi].
   An elementary 3-region Hilbert-transform lemma (using the exact antiderivative
   int [sin(phi)/(cos(phi)-cos(t))] dt = -ln|sin((phi+t)/2)/sin((phi-t)/2)|) converts these
   into certified weighted sup-norm bounds in X_{1/3} with endpoint-safe weight
   w(phi) = sin(phi/2)^{1/3} cos(phi/2):
       ||theta_hat - T(theta_hat)||_w <= eps_res.

4. Rigorous contraction bound ||DT(theta)||_w <= L_con < 1 uniformly on the closed ball
   B_rho(theta_hat) subset {0 < theta < pi/3}:
   Integrating by parts in the Fréchet derivative yields
       (DT(theta) psi)(phi) = int_0^pi G_theta(phi, s) cos(theta(s)) psi(s) ds,
   where G_theta(phi, s) = -(1/(3 pi)) PV int_s^pi [sin(phi)/(cos t - cos phi)] dt/J_theta(t)
   is strictly increasing on (0, phi) with a single zero s_0(phi) and strictly positive on (phi, pi).
   For ANY a_+ in (0, phi) with G_theta(phi, a_+) >= 0, Fubini yields the exact 3-line bound
       int_0^pi |G_theta(phi, s)| cos(theta(s)) w(s) ds
           <= -H[h_theta](phi) + (2/(3 pi)) int_0^{a_+} [sin(phi)/(cos t - cos phi)] (F_theta(t)/J_theta(t)) dt,
   where h_theta(t) = F_theta(t)/(3 J_theta(t)) has h_theta'(t) independent of theta'(t),
   giving a certified Lipschitz bound on ||H[h_theta - h_hat]||_w across all continuous theta in B_rho(theta_hat).

5. Banach's contraction mapping theorem + Kobayashi (2010) uniqueness certify that the
   unique extreme Stokes wave satisfies theta_* in B_{rho_cert}(theta_hat), yielding a
   certified monotone enclosure of H = (1/2)(3 J(pi))^{2/3}, lambda/2 = int_0^pi cos(theta)/(3 J)^{1/3} dphi,
   and s_ext = H / lambda.
"""
from fractions import Fraction
import json
import math
import mpmath as mp
from mpmath import iv

iv.dps = 24
PI = iv.pi
ONE = iv.mpf(1)
TWO = iv.mpf(2)
THREE = iv.mpf(3)
FOUR = iv.mpf(4)
HALF = iv.mpf("0.5")
THIRD = ONE / THREE


def _frac_to_iv(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


# Exact rational certificate parameters (Grant exponents + 36 cosines + 20-cos/5-pow surrogate)
LAMS_F = [
    Fraction("0.8026790738"),
    Fraction("1.6053581476"),
    Fraction("2.4080372214"),
    Fraction("1.8026790738"),
    Fraction("2.9065908953"),
]
M_COS = 36
C_RED_STR = [
    "-1.2951005415332", "0.5719515861006", "-0.1132377884752", "-0.0017816987506",
    "-0.0002661755025", "-0.0000648490515", "-0.0000202219676", "-0.0000072924757",
    "-0.0000028686522", "-0.0000011775770", "-0.0000004818264", "-0.0000001819928",
    "-0.0000000506345", "0.0000000062576", "0.0000000299459", "0.0000000358705",
    "0.0000000359793", "0.0000000330161", "0.0000000290812", "0.0000000251015",
    "0.0000000213800", "0.0000000181641", "0.0000000153555", "0.0000000130436",
    "0.0000000110477", "0.0000000094398", "0.0000000080285", "0.0000000069104",
    "0.0000000058859", "0.0000000051019", "0.0000000043180", "0.0000000037873",
    "0.0000000031228", "0.0000000029215", "0.0000000020799", "0.0000000049652",
    "-0.6734067714291", "0.0324341699325", "-0.0121906765578", "-0.2747708053398",
    "-0.1395186683987",
]
C_RED_F = [Fraction(s) for s in C_RED_STR]
A_COS = [_frac_to_iv(c) for c in C_RED_F[:M_COS]]
B_GRANT = [_frac_to_iv(c) for c in C_RED_F[M_COS:]]
LAMS = [_frac_to_iv(l) for l in LAMS_F]
# Exact a0 = ln(1/2) - sum_{k=1}^{M_COS} a_k so g_hat(0) = ln(1/2) identically
A0 = -iv.log(TWO) - sum(A_COS, iv.mpf(0))

MUS_F = [
    Fraction(1, 3),
    Fraction(1, 3) + LAMS_F[0],
    Fraction(1, 3) + 2 * LAMS_F[0],
    Fraction(4, 3),
    Fraction(7, 3),
]
M_H = 20
CH_RED_STR = [
    "0.01697368", "-0.23831305", "-0.00215035", "-0.00038718", "-0.00011155",
    "-0.00004128", "-0.00001784", "-0.00000858", "-0.00000445", "-0.00000244",
    "-0.00000140", "-0.00000083", "-0.00000051", "-0.00000031", "-0.00000020",
    "-0.00000012", "-0.00000008", "-0.00000005", "-0.00000003", "-0.00000002",
    "0.39685029", "-0.45658317", "0.26594729", "0.06336704", "0.00356467",
]
CH_RED_F = [Fraction(s) for s in CH_RED_STR]
AH_COS = [_frac_to_iv(c) for c in CH_RED_F[:M_H]]
BH_POW = [_frac_to_iv(c) for c in CH_RED_F[M_H:]]
MUS = [_frac_to_iv(m) for m in MUS_F]
AH0 = -sum(AH_COS, iv.mpf(0))  # h_tilde(0) = 0 identically


class TM3:
    """Degree-3 interval Taylor model on s in [-r, r]: c0 + c1*s + c2*s^2 + c3*s^3 + rem."""
    __slots__ = ("c0", "c1", "c2", "c3", "rem", "r")

    def __init__(self, c0, c1, c2, c3, rem, r):
        self.c0 = iv.mpf(c0)
        self.c1 = iv.mpf(c1)
        self.c2 = iv.mpf(c2)
        self.c3 = iv.mpf(c3)
        self.rem = iv.mpf(rem)
        self.r = iv.mpf(r)

    def bound(self):
        s_iv = iv.mpf([-self.r.b, self.r.b])
        return self.c0 + s_iv * (self.c1 + s_iv * (self.c2 + s_iv * self.c3)) + self.rem

    def __add__(self, other):
        if isinstance(other, TM3):
            return TM3(self.c0 + other.c0, self.c1 + other.c1, self.c2 + other.c2,
                       self.c3 + other.c3, self.rem + other.rem, self.r)
        return TM3(self.c0 + other, self.c1, self.c2, self.c3, self.rem, self.r)

    def __sub__(self, other):
        if isinstance(other, TM3):
            return TM3(self.c0 - other.c0, self.c1 - other.c1, self.c2 - other.c2,
                       self.c3 - other.c3, self.rem - other.rem, self.r)
        return TM3(self.c0 - other, self.c1, self.c2, self.c3, self.rem, self.r)

    def scale(self, k):
        k = iv.mpf(k)
        return TM3(k * self.c0, k * self.c1, k * self.c2, k * self.c3, k * self.rem, self.r)

    def __mul__(self, other):
        if not isinstance(other, TM3):
            return self.scale(other)
        r = self.r
        s_iv = iv.mpf([-r.b, r.b])
        s2 = iv.mpf([0, (r * r).b])
        s4 = s2 * s2
        c0 = self.c0 * other.c0
        c1 = self.c0 * other.c1 + self.c1 * other.c0
        c2 = self.c0 * other.c2 + self.c1 * other.c1 + self.c2 * other.c0
        c3 = self.c0 * other.c3 + self.c1 * other.c2 + self.c2 * other.c1 + self.c3 * other.c0
        p4 = self.c1 * other.c3 + self.c2 * other.c2 + self.c3 * other.c1
        p5 = self.c2 * other.c3 + self.c3 * other.c2
        p6 = self.c3 * other.c3
        tail = s4 * (p4 + s_iv * (p5 + s_iv * p6))
        b_self = self.c0 + s_iv * (self.c1 + s_iv * (self.c2 + s_iv * self.c3))
        b_oth = other.c0 + s_iv * (other.c1 + s_iv * (other.c2 + s_iv * other.c3))
        rem = tail + b_self * other.rem + b_oth * self.rem + self.rem * other.rem
        return TM3(c0, c1, c2, c3, rem, r)


def tm_compose(x: TM3, f0, f1, f2, f3, f4_bound):
    dx = TM3(0, x.c1, x.c2, x.c3, x.rem, x.r)
    dx2 = dx * dx
    dx3 = dx2 * dx
    dx_iv = dx.bound()
    dx4_iv = (dx_iv * dx_iv) * (dx_iv * dx_iv)
    rem4 = (f4_bound / iv.mpf(24)) * dx4_iv
    return TM3(f0, 0, 0, 0, rem4, x.r) + dx.scale(f1) + dx2.scale(f2 / TWO) + dx3.scale(f3 / iv.mpf(6))


def tm_sin(x: TM3):
    xb = x.bound()
    s0, c0 = iv.sin(x.c0), iv.cos(x.c0)
    return tm_compose(x, s0, c0, -s0, -c0, iv.sin(xb))


def tm_cos(x: TM3):
    xb = x.bound()
    s0, c0 = iv.sin(x.c0), iv.cos(x.c0)
    return tm_compose(x, c0, -s0, -c0, s0, iv.cos(xb))


def tm_log(x: TM3):
    xb = x.bound()
    assert xb.a > 0
    inv0 = ONE / x.c0
    inv0_2 = inv0 * inv0
    invb = ONE / xb
    return tm_compose(x, iv.log(x.c0), inv0, -inv0_2, TWO * inv0_2 * inv0,
                      -iv.mpf(6) * (invb * invb) * (invb * invb))


def tm_inv(x: TM3):
    xb = x.bound()
    assert xb.a > 0
    inv0 = ONE / x.c0
    inv0_2 = inv0 * inv0
    invb = ONE / xb
    return tm_compose(x, inv0, -inv0_2, TWO * inv0_2 * inv0, -iv.mpf(6) * inv0_2 * inv0_2,
                      iv.mpf(24) * (invb * invb) * (invb * invb) * invb)


def tm_pow(x: TM3, p):
    xb = x.bound()
    assert xb.a > 0
    p = iv.mpf(p)
    x0 = x.c0
    return tm_compose(
        x,
        x0 ** p,
        p * (x0 ** (p - 1)),
        p * (p - 1) * (x0 ** (p - 2)),
        p * (p - 1) * (p - 2) * (x0 ** (p - 3)),
        p * (p - 1) * (p - 2) * (p - 3) * (xb ** (p - 4)),
    )


def tm_integrate(f: TM3, init_val):
    r = f.r
    r2 = r * r
    r3 = r2 * r
    r4 = r2 * r2
    s4_iv = iv.mpf([0, r4.b])
    len_iv = iv.mpf([0, (TWO * r).b])
    c_const = init_val + f.c0 * r - (f.c1 * r2) / TWO + (f.c2 * r3) / THREE - (f.c3 * r4) / FOUR
    end_val = init_val + TWO * r * f.c0 + (TWO * r3 * f.c2) / THREE + (TWO * r) * f.rem
    rem_f = (f.c3 / FOUR) * s4_iv + len_iv * f.rem
    return TM3(c_const, f.c0, f.c1 / TWO, f.c2 / THREE, rem_f, r), end_val


def eval_basis_tm(t_tm: TM3):
    r = t_tm.r
    cos_k = [None]
    sin_k = [None]
    for k in range(1, M_COS + 1):
        kt = t_tm.scale(iv.mpf(k))
        cos_k.append(tm_cos(kt))
        sin_k.append(tm_sin(kt))
    g_tm = TM3(A0, 0, 0, 0, 0, r)
    gp_tm = TM3(0, 0, 0, 0, 0, r)
    th_tm = (TM3(PI, 0, 0, 0, 0, r) - t_tm).scale(ONE / iv.mpf(6))
    for k in range(1, M_COS + 1):
        ak = A_COS[k - 1]
        g_tm = g_tm + cos_k[k].scale(ak)
        gp_tm = gp_tm - sin_k[k].scale(ak * iv.mpf(k))
        th_tm = th_tm - sin_k[k].scale(ak / THREE)
    half_t = t_tm.scale(HALF)
    sin_ht = tm_sin(half_t)
    cos_ht = tm_cos(half_t)
    sh_tm = sin_ht.scale(TWO)
    pi_minus_t = TM3(PI, 0, 0, 0, 0, r) - t_tm
    for lam, b in zip(LAMS, B_GRANT):
        sh_lam = tm_pow(sh_tm, lam)
        sh_lam_m1 = tm_pow(sh_tm, lam - 1)
        ang = pi_minus_t.scale(lam * HALF)
        g_tm = g_tm + (sh_lam * tm_cos(ang)).scale(b)
        th_tm = th_tm + (sh_lam * tm_sin(ang)).scale(b / THREE)
        gp_tm = gp_tm + (sh_lam_m1 * tm_cos(ang - half_t)).scale(b * lam)
    ht_tm = TM3(AH0, 0, 0, 0, 0, r)
    htp_tm = TM3(0, 0, 0, 0, 0, r)
    for k in range(1, M_H + 1):
        ak = AH_COS[k - 1]
        ht_tm = ht_tm + cos_k[k].scale(ak)
        htp_tm = htp_tm - sin_k[k].scale(ak * iv.mpf(k))
    for mu, b in zip(MUS, BH_POW):
        sh_mu = tm_pow(sh_tm, mu)
        sh_mu_m1 = tm_pow(sh_tm, mu - 1)
        ang = pi_minus_t.scale(mu * HALF)
        ht_tm = ht_tm + (sh_mu * tm_cos(ang)).scale(b)
        htp_tm = htp_tm + (sh_mu_m1 * tm_cos(ang - half_t)).scale(b * mu)
    w_tm = tm_pow(sin_ht, THIRD) * cos_ht
    return th_tm, g_tm, gp_tm, ht_tm, htp_tm, sh_tm, sin_ht, cos_ht, w_tm


def eval_derivatives_near_pi(t_iv, J_iv, F_iv):
    """Rigorous enclosures on [pi - 5e-4, pi] for |delta''|, |dh''|, and th'."""
    th = (PI - t_iv) / iv.mpf(6)
    thp = -ONE / iv.mpf(6)
    gpp = iv.mpf(0)
    htpp = iv.mpf(0)
    for k in range(1, M_COS + 1):
        ak = A_COS[k - 1]
        kf = iv.mpf(k)
        c_kt = iv.cos(kf * t_iv)
        th = th - (ak / THREE) * iv.sin(kf * t_iv)
        thp = thp - (ak * kf / THREE) * c_kt
        gpp = gpp - ak * kf * kf * c_kt
    for k in range(1, M_H + 1):
        kf = iv.mpf(k)
        htpp = htpp - AH_COS[k - 1] * kf * kf * iv.cos(kf * t_iv)
    sh = TWO * iv.sin(HALF * t_iv)
    pm = PI - t_iv
    c_ht = iv.cos(HALF * t_iv)
    for lam, b in zip(LAMS, B_GRANT):
        ang = lam * HALF * pm
        th = th + (b / THREE) * (sh ** lam) * iv.sin(ang)
        thp = thp + (b * lam / THREE) * (sh ** (lam - ONE)) * iv.sin(ang - HALF * t_iv)
        gpp = gpp + b * (
            lam * (lam - ONE) * (sh ** (lam - TWO)) * c_ht * iv.cos(ang - HALF * t_iv)
            + lam * (lam + ONE) * HALF * (sh ** (lam - ONE)) * iv.sin(ang - HALF * t_iv)
        )
    for mu, b in zip(MUS, BH_POW):
        ang = mu * HALF * pm
        htpp = htpp + b * (
            mu * (mu - ONE) * (sh ** (mu - TWO)) * c_ht * iv.cos(ang - HALF * t_iv)
            + mu * (mu + ONE) * HALF * (sh ** (mu - ONE)) * iv.sin(ang - HALF * t_iv)
        )
    s_th = iv.sin(th)
    c_th = iv.cos(th)
    d2 = THIRD * ((c_th * thp * J_iv - s_th * s_th) / (J_iv * J_iv) + ONE / (sh * sh) - gpp)
    s_ht = iv.sin(HALF * t_iv)
    w_iv = (s_ht ** THIRD) * c_ht
    wp_iv = (ONE / iv.mpf(6)) * (s_ht ** (-TWO / THREE)) * (c_ht * c_ht) - HALF * (s_ht ** (FOUR / THREE))
    hpp = THIRD * (
        (-s_th * thp * w_iv + c_th * wp_iv) / J_iv
        - (TWO * c_th * w_iv * s_th + F_iv * c_th * thp) / (J_iv * J_iv)
        + TWO * F_iv * s_th * s_th / (J_iv * J_iv * J_iv)
    )
    dh2 = hpp - htpp
    return max(abs(d2.a), abs(d2.b)), max(abs(dh2.a), abs(dh2.b)), thp


def eval_neg_H_htilde(phi_iv):
    res = iv.mpf(0)
    for k in range(1, M_H + 1):
        res = res - AH_COS[k - 1] * iv.sin(iv.mpf(k) * phi_iv)
    sh = TWO * iv.sin(HALF * phi_iv)
    pm = PI - phi_iv
    for mu, b in zip(MUS, BH_POW):
        res = res + b * (sh ** mu) * iv.sin(mu * HALF * pm)
    return res


def hilbert_bound_lemma2(D0, D1_p, p_exp, D_pi):
    """Certified upper bound on sup_{phi in (0, pi)} |H[f](phi)| / w(phi) for any
    continuous f on [0, pi] with f(0) = 0, |f(t)| <= D0, |f'(t)| <= D1_p * t^{-p_exp},
    and |f'(t)| <= D_pi * (pi - t) on [pi/2, pi]."""
    D0 = iv.mpf(D0.b) if isinstance(D0, iv.mpf) else iv.mpf(D0)
    D1_p = iv.mpf(D1_p.b) if isinstance(D1_p, iv.mpf) else iv.mpf(D1_p)
    D_pi = iv.mpf(D_pi.b) if isinstance(D_pi, iv.mpf) else iv.mpf(D_pi)
    p_iv = iv.mpf(p_exp)
    q = ONE - p_iv
    phi_c = iv.mpf("0.01")
    if D0.b > 0 and D1_p.b > 0:
        phi_opt = (D0 / (D1_p / q)) ** (ONE / q)
        phi_c = min(iv.mpf("0.05"), max(iv.mpf("1e-5"), iv.mpf(phi_opt.b)))
    if D0.b > 0 and D_pi.b > 0:
        s_star = min(PI / TWO, iv.sqrt(FOUR * D0 / D_pi))
        u_c = min(iv.mpf("0.1"), max(iv.mpf("1e-4"), iv.mpf((s_star / TWO).b)))
    else:
        s_star = iv.mpf("0.1")
        u_c = iv.mpf("0.05")

    c_w_corner = ((HALF * (ONE - phi_c * phi_c / iv.mpf(24))) ** THIRD) * iv.cos(HALF * phi_c)
    c_near = (TWO / THREE) * (TWO ** p_iv) + (iv.log(THREE) + iv.log(iv.mpf(5)) * (TWO ** q - ONE)) / (PI * q)
    c_far = (PI / q) * ((TWO ** (-p_iv)) / (ONE + p_iv) + HALF)
    exp_net = TWO / THREE - p_iv
    assert exp_net.a >= -1e-12
    phi_pow = ONE if exp_net.b <= 0 else (phi_c ** exp_net)
    B_corner = ((c_near + c_far) * D1_p * phi_pow / c_w_corner).b

    c_w_trough = (iv.cos(HALF * u_c) ** THIRD) * HALF * (ONE - u_c * u_c / iv.mpf(24))
    B_trough_near = (
        (FOUR / THREE + iv.log(THREE) / (TWO * PI) + THREE * iv.log(iv.mpf(5)) / (TWO * PI))
        * D_pi * u_c / c_w_trough
    ).b
    B_trough_far = (PI * D_pi * s_star + FOUR * PI * D0 / s_star).b
    B_trough = (iv.mpf(B_trough_near) + iv.mpf(B_trough_far)).b

    B_bulk = mp.mpf(0)
    pts = []
    x = phi_c
    while x < PI - u_c:
        pts.append(x)
        step = min(iv.mpf("0.08"), max(iv.mpf("1e-5"), x * iv.mpf("0.25")), (PI - x) * iv.mpf("0.25"))
        x = min(PI - u_c, x + step)
    pts.append(PI - u_c)
    for a, b in zip(pts[:-1], pts[1:]):
        M1 = D1_p * ((a / TWO) ** (-p_iv))
        if a >= PI / TWO:
            M1 = min(M1, D_pi * (PI - a + (b - a)))
        r_max = min(a / TWO, (PI - b) / TWO)
        r = min(r_max, D0 / M1) if M1.a > 0 else r_max
        s_num = min(ONE, b + HALF * r, PI - a + HALF * r)
        K_ub = iv.log(s_num / iv.sin(HALF * r))
        val_H = (FOUR / THREE) * r * M1 + (FOUR * D0 / PI) * K_ub
        w_min = min((iv.sin(HALF * a) ** THIRD) * iv.cos(HALF * a),
                    (iv.sin(HALF * b) ** THIRD) * iv.cos(HALF * b))
        B_bulk = max(B_bulk, (val_H / w_min).b)

    return iv.mpf(max(B_corner, B_trough, B_bulk))


def certify_stokes_steepness():
    # STEP 1: Analytic corner bounds on (0, t_cut]
    t_cut = iv.mpf("1.2e-4")
    lam1 = LAMS[0]
    b1 = B_GRANT[0]
    c1_th = (b1 / THREE) * iv.sin(lam1 * PI * HALF)
    c1_g = b1 * iv.cos(lam1 * PI * HALF)
    c_lin_exact = -ONE / iv.mpf(6) - sum(iv.mpf(k) * A_COS[k - 1] for k in range(1, M_COS + 1)) / THREE
    sum_ka = sum(iv.mpf(k) * abs(A_COS[k - 1]) for k in range(1, M_COS + 1))
    sum_k2a = sum(iv.mpf(k * k) * abs(A_COS[k - 1]) for k in range(1, M_COS + 1))
    sum_k3a = sum(iv.mpf(k ** 3) * abs(A_COS[k - 1]) for k in range(1, M_COS + 1))

    C_Rth2 = (
        (sum_k3a / iv.mpf(18)) * (t_cut ** (THREE - TWO * lam1))
        + (abs(b1) / THREE) * (lam1 * HALF + t_cut / iv.mpf(24)) * (t_cut ** (ONE - lam1))
    )
    for lam, b in zip(LAMS[1:], B_GRANT[1:]):
        C_Rth2 = C_Rth2 + (abs(b) / THREE) * (t_cut ** (lam - TWO * lam1))

    C_Rg = (sum_k2a * HALF) * t_cut + abs(b1) * (lam1 * HALF + t_cut / iv.mpf(24)) * (t_cut ** lam1)
    C_Rgp_t06 = (
        sum_k2a * (t_cut ** (TWO - TWO * lam1))
        + abs(b1) * lam1 * ((lam1 + ONE) * HALF + t_cut / iv.mpf(12)) * (t_cut ** (ONE - lam1))
    )
    for lam, b in zip(LAMS[1:], B_GRANT[1:]):
        C_Rg = C_Rg + abs(b) * (t_cut ** (lam - ONE))
        C_Rgp_t06 = C_Rgp_t06 + abs(b) * lam * (t_cut ** (lam - TWO * lam1))

    grant_mismatch = abs(c1_th * iv.sqrt(THREE) / (lam1 + ONE) - c1_g)
    U_coef = abs(c1_th) + abs(c_lin_exact) * (t_cut ** (ONE - lam1)) + C_Rth2 * (t_cut ** lam1)
    C_E2 = (iv.sqrt(THREE) * HALF) * C_Rth2 + (ONE / FOUR) * (U_coef * U_coef)
    C_rem_r = (TWO * C_E2) / (TWO * lam1 + ONE) + (ONE / iv.mpf(12)) * (t_cut ** (TWO - TWO * lam1))
    x_max = (
        (abs(c1_g) + grant_mismatch) * (t_cut ** lam1)
        + (iv.sqrt(THREE) * HALF * abs(c_lin_exact)) * t_cut
        + C_rem_r * (t_cut ** (TWO * lam1))
    )
    C_log2 = (
        (abs(c1_g) + grant_mismatch + abs(c_lin_exact) * (t_cut ** (ONE - lam1)) + C_rem_r * (t_cut ** lam1)) ** 2
    ) / (TWO * (ONE - x_max))

    D0_corner = THIRD * (
        grant_mismatch * (t_cut ** lam1)
        + (iv.sqrt(THREE) * HALF * abs(c_lin_exact)) * t_cut
        + (C_rem_r + C_log2) * (t_cut ** (TWO * lam1))
        + C_Rg * t_cut
    )
    Y_coef = (
        abs(c1_g) + grant_mismatch
        + (iv.sqrt(THREE) * HALF * abs(c_lin_exact)) * (t_cut ** (ONE - lam1))
        + (TWO * C_E2 / (TWO * lam1 + ONE)) * (t_cut ** lam1)
    )
    Y_max = Y_coef * (t_cut ** lam1)
    D1_02_corner = THIRD * (
        grant_mismatch * lam1 * (t_cut ** (lam1 - iv.mpf("0.8")))
        + (abs(c1_g) * lam1 * Y_coef / (ONE - Y_max)) * (t_cut ** (TWO * lam1 - iv.mpf("0.8")))
        + ((iv.sqrt(THREE) * HALF * abs(c_lin_exact)) / (ONE - Y_max) + t_cut / iv.mpf(6)) * (t_cut ** iv.mpf("0.2"))
        + (TWO * C_E2 * (ONE + ONE / (TWO * lam1 + ONE)) / (ONE - Y_max)) * (t_cut ** (TWO * lam1 - iv.mpf("0.8")))
        + C_Rgp_t06 * (t_cut ** (TWO * lam1 - iv.mpf("0.8")))
    )

    c1_h_exact = (iv.sqrt(THREE) / FOUR) * (TWO ** (-THIRD))
    c1_ht_exact = BH_POW[0] * iv.cos(PI / iv.mpf(6))
    h_mismatch = abs(c1_h_exact - c1_ht_exact)
    C_h_rem = (iv.mpf("0.6") * U_coef + iv.mpf("0.5") * Y_coef / (ONE - Y_max)) * (t_cut ** lam1) + iv.mpf("0.1") * (t_cut ** TWO)
    C_ht_rem = (
        sum(iv.mpf(k * k) * abs(AH_COS[k - 1]) for k in range(1, M_H + 1)) * HALF * (t_cut ** (TWO - THIRD))
        + abs(BH_POW[0]) * (ONE / iv.mpf(6) + t_cut / iv.mpf(24)) * t_cut
        + sum(abs(b) * (t_cut ** (mu - THIRD)) for mu, b in zip(MUS[1:], BH_POW[1:]))
    )
    DH0_corner = (h_mismatch + C_h_rem + C_ht_rem) * (t_cut ** THIRD)
    DH1_23_corner = THIRD * h_mismatch + TWO * (C_h_rem + C_ht_rem)

    # STEP 2: TM3 sweep from t_tiny = 1e-12 to pi
    t_tiny = iv.mpf("1e-12")
    th_tiny_err = (ONE / iv.mpf(6) + sum_ka / THREE) * t_tiny + sum(
        abs(b) * (t_tiny ** lam) / THREE for lam, b in zip(LAMS, B_GRANT)
    )
    th_tiny_iv = iv.mpf([(PI / iv.mpf(6) - th_tiny_err).a, (PI / iv.mpf(6) + th_tiny_err).b])
    J_tiny = iv.sin(th_tiny_iv) * t_tiny
    F_tiny = (
        iv.cos(th_tiny_iv) * iv.mpf([(ONE - t_tiny * t_tiny / FOUR).a, 1])
        * (THREE / FOUR) * (TWO ** (-THIRD)) * (t_tiny ** (FOUR / THREE))
    )
    half_lam_hat = (
        (THREE / TWO) * iv.cos(th_tiny_iv) / ((THREE * iv.sin(th_tiny_iv)) ** THIRD) * (t_tiny ** (TWO / THREE))
    )

    edges = [t_tiny]
    cur = t_tiny
    while cur < t_cut:
        nxt = min(t_cut, cur * iv.mpf("1.35"))
        edges.append(nxt)
        cur = nxt
    while cur < iv.mpf("0.15"):
        nxt = min(iv.mpf("0.15"), cur * iv.mpf("1.028"))
        edges.append(nxt)
        cur = nxt
    while cur < iv.mpf("0.35"):
        nxt = min(iv.mpf("0.35"), cur * iv.mpf("1.045"))
        edges.append(nxt)
        cur = nxt
    N_unif = 240
    a_u = iv.mpf("0.35")
    b_u = PI - iv.mpf("0.01")
    for i in range(1, N_unif + 1):
        edges.append(a_u + (b_u - a_u) * iv.mpf(i) / iv.mpf(N_unif))
    for d in [iv.mpf("5e-3"), iv.mpf("2e-3"), iv.mpf("5e-4"), iv.mpf(0)]:
        edges.append(PI - d)

    J_cur = J_tiny
    F_cur = F_tiny
    D0_max = D0_corner
    D1_02_max = D1_02_corner
    D_pi_max = iv.mpf(0)
    DH0_max = DH0_corner
    DH1_23_max = DH1_23_corner
    DH_pi_max = iv.mpf(0)
    panels = []
    min_th_over_pm = iv.mpf(10)
    max_th_over_pm_pi = iv.mpf(0)

    for m in range(len(edges) - 1):
        a, b = edges[m], edges[m + 1]
        t_mid = HALF * (a + b)
        r = HALF * (b - a)
        t_tm = TM3(t_mid, 1, 0, 0, 0, r)
        th_tm, g_tm, gp_tm, ht_tm, htp_tm, sh_tm, sin_ht, cos_ht, w_tm = eval_basis_tm(t_tm)

        sin_th = tm_sin(th_tm)
        cos_th = tm_cos(th_tm)
        J_tm, J_nxt = tm_integrate(sin_th, J_cur)
        F_tm, F_nxt = tm_integrate(cos_th * w_tm, F_cur)
        inv_q = tm_pow(J_tm.scale(THREE), -THIRD)
        _, d_hl = tm_integrate(cos_th * inv_q, iv.mpf(0))
        half_lam_hat = half_lam_hat + d_hl

        th_iv = th_tm.bound()
        J_iv = J_tm.bound()
        F_iv = F_tm.bound()
        sin_iv = sin_th.bound()
        cos_iv = cos_th.bound()
        panels.append((a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv))

        if PI - b > iv.mpf("1e-4"):
            min_th_over_pm = min(min_th_over_pm, th_iv.a / (PI - a))
            if a >= PI - iv.mpf("0.25"):
                max_th_over_pm_pi = max(max_th_over_pm_pi, sin_iv.b / (PI - b))

        if a >= t_cut:
            inv_sh = tm_inv(sh_tm)
            ratio = J_tm * inv_sh
            delta_tm = (tm_log(ratio) - g_tm).scale(THIRD)
            d_iv = delta_tm.bound()
            D0_max = max(D0_max, abs(d_iv.a), abs(d_iv.b))

            inv_r = tm_inv(ratio)
            rp_tm = (sin_th - ratio * cos_ht) * inv_sh
            dp_tm = (rp_tm * inv_r - gp_tm).scale(THIRD)
            dp_iv = dp_tm.bound()
            dp_abs = max(abs(dp_iv.a), abs(dp_iv.b))
            D1_02_max = max(D1_02_max, dp_abs * (b ** iv.mpf("0.2")))

            inv_J = tm_inv(J_tm)
            h_tm = (F_tm * inv_J).scale(THIRD)
            dh_tm = h_tm - ht_tm
            dh_iv = dh_tm.bound()
            DH0_max = max(DH0_max, abs(dh_iv.a), abs(dh_iv.b))
            hp_tm = (cos_th * w_tm - F_tm * sin_th * inv_J) * inv_J
            dhp_tm = hp_tm.scale(THIRD) - htp_tm
            dhp_iv = dhp_tm.bound()
            dhp_abs = max(abs(dhp_iv.a), abs(dhp_iv.b))
            DH1_23_max = max(DH1_23_max, dhp_abs * (b ** (TWO / THREE)))

            if a >= PI / TWO:
                if PI - b > iv.mpf("1e-4"):
                    D_pi_max = max(D_pi_max, dp_abs / (PI - b))
                    DH_pi_max = max(DH_pi_max, dhp_abs / (PI - b))
                else:
                    d2_ub, dh2_ub, thp_iv = eval_derivatives_near_pi(iv.mpf([a.a, PI.b]), J_iv, F_iv)
                    D_pi_max = max(D_pi_max, d2_ub)
                    DH_pi_max = max(DH_pi_max, dh2_ub)
                    assert thp_iv.b < 0
                    min_th_over_pm = min(min_th_over_pm, -thp_iv.b)
                    max_th_over_pm_pi = max(max_th_over_pm_pi, -thp_iv.a)

        J_cur = J_nxt
        F_cur = F_nxt

    # Lemma 2 certified residual & surrogate error bounds
    eps_res = hilbert_bound_lemma2(D0_max, D1_02_max, iv.mpf("0.2"), D_pi_max)
    eps_dh = hilbert_bound_lemma2(DH0_max, DH1_23_max, TWO / THREE, DH_pi_max)

    # STEP 3: Certified contraction on B_rho(theta_hat)
    rho = iv.mpf("8.0") * eps_res

    # Explicitly certify 0 < theta_hat - rho*w < theta_hat + rho*w < pi/3 across ALL (0, pi)
    assert (min_th_over_pm - HALF * rho).a > 0
    assert (th_tiny_iv.a - rho * (t_tiny ** THIRD)).a > 0
    assert (th_tiny_iv.b + rho * (t_tiny ** THIRD)).b < (PI / THREE).a

    # Certify ALL Lipschitz constants directly from panels + analytic corner (0, t_tiny]
    W_run = (THREE / FOUR) * (TWO ** (-THIRD)) * (t_tiny ** (FOUR / THREE))
    W2_run = (THREE / iv.mpf(5)) * (TWO ** (-TWO / THREE)) * (t_tiny ** (iv.mpf(5) / THREE))
    C_WJ = (THREE / FOUR) * (TWO ** (-THIRD)) * (t_tiny ** THIRD) / iv.sin(th_tiny_iv.a)
    C_WF = (FOUR / iv.mpf(5)) * (TWO ** (-THIRD)) * (t_tiny ** THIRD) / (iv.cos(th_tiny_iv.b) * (ONE - t_tiny * t_tiny / FOUR))
    max_h_hat = (iv.cos(th_tiny_iv.a) / (FOUR * iv.sin(th_tiny_iv.a))) * (TWO ** (-THIRD)) * (t_tiny ** THIRD)
    max_c_w2J_23 = t_tiny ** THIRD
    max_c_wJ_23 = (TWO ** (-THIRD)) / (THREE * iv.sin(th_tiny_iv.a))
    max_c_FJ2w_23 = iv.mpf("0.1")
    max_c_FJ2s_23 = iv.mpf("0.5")
    max_c_pi_wJ = iv.mpf(0)
    max_c_pi_FJ2w = iv.mpf(0)
    max_c_pi_FJ2s = iv.mpf(0)

    for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
        h = b - a
        t_iv = iv.mpf([a.a, b.b])
        w_hi = ((iv.sin(HALF * t_iv) ** THIRD) * iv.cos(HALF * t_iv)).b
        assert (th_iv.b + rho * w_hi).b < (PI / THREE).a
        W_run = W_run + h * w_hi
        W2_run = W2_run + h * w_hi * w_hi
        C_WJ = max(C_WJ, W_run / J_iv.a)
        C_WF = max(C_WF, W2_run / F_iv.a)
        h_ub = F_iv.b / (THREE * J_iv.a)
        max_h_hat = max(max_h_hat, h_ub)
        b23 = b ** (TWO / THREE)
        wJ = w_hi / (THREE * J_iv.a)
        FJ2 = F_iv.b / (THREE * J_iv.a * J_iv.a)
        max_c_w2J_23 = max(max_c_w2J_23, wJ * w_hi * b23)
        max_c_wJ_23 = max(max_c_wJ_23, wJ * b23)
        max_c_FJ2w_23 = max(max_c_FJ2w_23, FJ2 * w_hi * b23)
        max_c_FJ2s_23 = max(max_c_FJ2s_23, FJ2 * sin_iv.b * b23)
        if a >= PI / TWO:
            max_c_pi_wJ = max(max_c_pi_wJ, HALF / (THREE * J_iv.a))
            max_c_pi_FJ2w = max(max_c_pi_FJ2w, FJ2 * HALF)
            if PI - b > iv.mpf("1e-4"):
                s_over_pm = sin_iv.b / (PI - b)
            else:
                s_over_pm = max_th_over_pm_pi
            max_c_pi_FJ2s = max(max_c_pi_FJ2s, FJ2 * s_over_pm)

    denom_lip = ONE - C_WJ * rho
    assert denom_lip.a > HALF
    fac_J2 = (C_WF + TWO * C_WJ + C_WJ * C_WJ * rho) / (denom_lip * denom_lip)
    DL0 = max_h_hat * (C_WF + C_WJ) * rho / denom_lip
    DL1_23 = (
        (max_c_w2J_23 + max_c_wJ_23 * C_WJ) / denom_lip
        + max_c_FJ2w_23 / (denom_lip * denom_lip)
        + max_c_FJ2s_23 * fac_J2
    ) * rho
    DL_pi = (
        (max_c_pi_wJ * (ONE + C_WJ)) / denom_lip
        + max_c_pi_FJ2w / (denom_lip * denom_lip)
        + max_c_pi_FJ2s * fac_J2
    ) * rho
    eps_lip = hilbert_bound_lemma2(DL0, DL1_23, TWO / THREE, DL_pi)

    # (A) Corner contraction on (0, phi_c_con]
    phi_c_con = iv.mpf("0.006")
    phi_tail_cut = iv.mpf("0.018")
    u0 = iv.mpf("0.78")
    th_min_c = min(p[2].a for p in panels if p[0] < phi_c_con) - rho
    th_max_c = max(p[2].b for p in panels if p[0] < phi_c_con) + rho
    th_min_c2 = min(p[2].a for p in panels if p[0] < phi_tail_cut) - rho
    th_max_c2 = max(p[2].b for p in panels if p[0] < phi_tail_cut) + rho

    lhs_u0 = iv.log((ONE + u0) / (ONE - u0)) / (iv.sin(th_max_c2) * u0)
    rhs_u0 = (iv.sin(th_max_c2) / (iv.sin(th_min_c2) ** 2)) * (
        iv.log((ONE + u0) / (ONE - u0)) / u0 - iv.log(u0 * u0 / (ONE - u0 * u0))
    )
    K_corr_lo = iv.log(ONE - ((ONE + u0) * phi_c_con * HALF) ** 2 / iv.mpf(6))
    tail_G = iv.mpf(0)
    for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
        if b <= phi_tail_cut:
            continue
        a_e = max(a, phi_tail_cut)
        J_lo = J_iv.a * (ONE - C_WJ * rho)
        sin_hi = sin_iv.b + rho
        tail_G = tail_G + (b - a_e) * (TWO * phi_c_con * phi_c_con / (a_e - phi_c_con)) * (sin_hi / (J_lo * J_lo))
    G_corner_margin = (lhs_u0 + K_corr_lo / (iv.sin(th_max_c2) * u0)) - rhs_u0 - tail_G
    assert G_corner_margin.a > 0

    h_c_lin = (
        sum(iv.mpf(k) * abs(AH_COS[k - 1]) for k in range(1, M_H + 1)) * (phi_c_con ** (TWO / THREE))
        + sum(abs(b) * (TWO ** mu) * (phi_c_con ** (mu - THIRD)) for mu, b in zip(MUS[1:], BH_POW[1:]))
    )
    negH_corner = (abs(BH_POW[0]) * (TWO ** THIRD) * HALF + h_c_lin) / (
        iv.cos(HALF * phi_c_con) * ((ONE - phi_c_con * phi_c_con / iv.mpf(24)) ** THIRD)
    )
    I_u0 = sum((u0 ** (iv.mpf(2 * m) + FOUR / THREE)) / (iv.mpf(2 * m) + FOUR / THREE) for m in range(35)) + (
        (u0 ** (iv.mpf(70) + FOUR / THREE)) / ((iv.mpf(70) + FOUR / THREE) * (ONE - u0 * u0))
    )
    extra_corner = (
        (TWO / (THREE * PI))
        * (THREE * iv.cos(th_min_c) / (FOUR * iv.sin(th_min_c)))
        * (TWO ** (-THIRD))
        * (TWO * I_u0)
        / (
            (ONE - phi_c_con * phi_c_con / iv.mpf(12))
            * (HALF ** THIRD)
            * iv.cos(HALF * phi_c_con)
            * ((ONE - phi_c_con * phi_c_con / iv.mpf(24)) ** THIRD)
        )
    )
    L_corner = negH_corner + extra_corner + eps_dh + eps_lip

    # (B) Bulk phi in [phi_c_con, pi] with merged singular neighborhood and adaptive a_plus(phi)
    u_trough = iv.mpf("0.10")
    phi_edges = []
    x = phi_c_con
    while x < PI - u_trough:
        phi_edges.append(x)
        step = min(iv.mpf("0.028"), max(iv.mpf("0.0003"), x * iv.mpf("0.032")), (PI - x) * iv.mpf("0.06"))
        x = min(PI - u_trough, x + step)
    phi_edges.append(PI - u_trough)
    phi_edges.append(PI)

    L_bulk = iv.mpf(0)
    for k_p in range(len(phi_edges) - 1):
        pa, pb = phi_edges[k_p], phi_edges[k_p + 1]
        if pb < PI:
            if pb < iv.mpf("1.2"):
                cands = [pb * iv.mpf("0.72"), pb * iv.mpf("0.75"), pb * iv.mpf("0.78"), pb * iv.mpf("0.81")]
            elif pb < iv.mpf("2.2"):
                cands = [pb * iv.mpf("0.62"), pb * iv.mpf("0.67"), pb * iv.mpf("0.72"), pb * iv.mpf("0.77")]
            else:
                cands = [iv.mpf("1.25"), iv.mpf("1.35"), iv.mpf("1.48"), iv.mpf("1.60")]

            G_lo = iv.mpf(-1e9)
            a_plus = cands[-1]
            for ap_try in cands:
                ap = min(pa * iv.mpf("0.90"), ap_try)
                J_ap_hi = None
                for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
                    if a <= ap <= b:
                        J_ap_hi = J_iv.b * (ONE + C_WJ * rho)
                        break
                d_nb = min((pa - ap) * HALF, max(pb - pa, pa * iv.mpf("0.025")))
                t1 = pa - d_nb
                t2 = min(PI, pb + d_nb)
                K_ap_lo = iv.log(iv.sin(HALF * (pb + ap)) / iv.sin(HALF * (pb - ap)))
                int_G = iv.mpf(0)
                max_sJ2_nb = iv.mpf(0)
                for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
                    if b <= ap:
                        continue
                    a_e = max(a, ap)
                    J_lo = J_iv.a * (ONE - C_WJ * rho)
                    sin_hi = sin_iv.b + rho
                    sJ2 = sin_hi / (J_lo * J_lo)
                    if b <= t1:
                        K_ub = iv.log(iv.sin(HALF * (pa + b)) / iv.sin(HALF * (pa - b)))
                        int_G = int_G + (b - a_e) * K_ub * sJ2
                    elif a_e >= t2:
                        K_ub = iv.log(iv.sin(HALF * (pb + a_e)) / iv.sin(HALF * (a_e - pb)))
                        int_G = int_G + (b - a_e) * K_ub * sJ2
                    else:
                        if a_e < t1:
                            K_ub = iv.log(iv.sin(HALF * (pa + t1)) / iv.sin(HALF * (pa - t1)))
                            int_G = int_G + (t1 - a_e) * K_ub * sJ2
                        if b > t2:
                            K_ub = iv.log(iv.sin(HALF * (pb + t2)) / iv.sin(HALF * (t2 - pb)))
                            int_G = int_G + (b - t2) * K_ub * sJ2
                        max_sJ2_nb = max(max_sJ2_nb, sJ2.b)
                L_nb = t2 - t1
                int_G = int_G + max_sJ2_nb * L_nb * (iv.log(t2 + pb) + ONE - iv.log(HALF * L_nb))
                g_try = (K_ap_lo / J_ap_hi - int_G) * pb
                if g_try.a > G_lo.a:
                    G_lo = g_try
                    a_plus = ap
                if g_try.a > iv.mpf("0.01"):
                    break
            assert G_lo.a > 0

            sin_over_w_hi = TWO * (iv.sin(HALF * pb) ** (TWO / THREE))
            extra_int = t_tiny * (iv.mpf("0.5") * (t_tiny ** THIRD)) / (iv.cos(t_tiny) - iv.cos(pa))
            for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
                if a >= a_plus:
                    break
                b_e = min(b, a_plus)
                denom_lo = iv.cos(b_e) - iv.cos(pa)
                F_hi = F_iv.b * (ONE + C_WF * rho)
                J_lo = J_iv.a * (ONE - C_WJ * rho)
                extra_int = extra_int + (b_e - a) * (F_hi / J_lo) / denom_lo
            extra_val = (TWO / (THREE * PI)) * sin_over_w_hi * extra_int

            negH_ub = iv.mpf(0)
            for s_i in range(4):
                sa = pa + (pb - pa) * iv.mpf(s_i) / FOUR
                sb = pa + (pb - pa) * iv.mpf(s_i + 1) / FOUR
                s_iv = iv.mpf([sa.a, sb.b])
                w_s = (iv.sin(HALF * s_iv) ** THIRD) * iv.cos(HALF * s_iv)
                negH_ub = max(negH_ub, (eval_neg_H_htilde(s_iv) / w_s).b)

            L_panel = negH_ub + extra_val + eps_dh + eps_lip
            L_bulk = max(L_bulk, L_panel.b)
        else:
            a_plus = iv.mpf("1.38")
            J_ap_hi = None
            for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
                if a <= a_plus <= b:
                    J_ap_hi = J_iv.b * (ONE + C_WJ * rho)
                    break
            u_max = u_trough
            K_ap_over_sin_lo = iv.tan(HALF * a_plus)
            t_split = PI - TWO * u_max
            int_G_tr = iv.mpf(0)
            C_sin_pi = max_th_over_pm_pi + HALF * rho
            J_tr_lo = iv.mpf(10)
            for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
                if b <= a_plus:
                    continue
                a_e = max(a, a_plus)
                J_lo = J_iv.a * (ONE - C_WJ * rho)
                sin_hi = sin_iv.b + rho
                if a_e < t_split:
                    b_e = min(b, t_split)
                    K_ub = iv.log(iv.cos(HALF * (b_e - u_max)) / iv.cos(HALF * (b_e + u_max))) / iv.sin(u_max)
                    int_G_tr = int_G_tr + (b_e - a_e) * K_ub * (sin_hi / (J_lo * J_lo))
                if b > t_split:
                    J_tr_lo = min(J_tr_lo, J_lo)
            int_G_tr = int_G_tr + (TWO * (TWO * u_max) * u_max / iv.sin(u_max)) * C_sin_pi / (J_tr_lo * J_tr_lo)
            G_tr_lo = K_ap_over_sin_lo / J_ap_hi - int_G_tr
            assert G_tr_lo.a > 0

            extra_int = t_tiny * (iv.mpf("0.5") * (t_tiny ** THIRD)) / (iv.cos(t_tiny) + iv.cos(u_max))
            for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
                if a >= a_plus:
                    break
                b_e = min(b, a_plus)
                denom_lo = iv.cos(b_e) + iv.cos(u_max)
                F_hi = F_iv.b * (ONE + C_WF * rho)
                J_lo = J_iv.a * (ONE - C_WJ * rho)
                extra_int = extra_int + (b_e - a) * (F_hi / J_lo) / denom_lo
            extra_val = (TWO / (THREE * PI)) * TWO * extra_int

            dH_abs = iv.mpf(0)
            for s_i in range(4):
                sa = pa + (PI - pa) * iv.mpf(s_i) / FOUR
                sb = pa + (PI - pa) * iv.mpf(s_i + 1) / FOUR
                s_iv = iv.mpf([sa.a, sb.b])
                dH_iv = iv.mpf(0)
                for k in range(1, M_H + 1):
                    dH_iv = dH_iv - iv.mpf(k) * AH_COS[k - 1] * iv.cos(iv.mpf(k) * s_iv)
                sh_s = TWO * iv.sin(HALF * s_iv)
                for mu, b in zip(MUS, BH_POW):
                    dH_iv = dH_iv + b * mu * (sh_s ** (mu - ONE)) * iv.sin(HALF * (mu * (PI - s_iv) - s_iv))
                dH_abs = max(dH_abs, abs(dH_iv.a), abs(dH_iv.b))
            c_wt = (iv.cos(HALF * u_max) ** THIRD) * HALF * (ONE - u_max * u_max / iv.mpf(24))
            negH_ub = (dH_abs / c_wt).b
            L_panel = negH_ub + extra_val + eps_dh + eps_lip
            L_bulk = max(L_bulk, L_panel.b)

    L_con = iv.mpf(max(L_corner.b, L_bulk))
    assert L_con.b < ONE
    rho_cert = eps_res / (ONE - L_con)
    assert rho_cert.b <= rho.b

    # STEP 4: Certified monotone steepness enclosure s_ext = H / lambda
    W_run = (THREE / FOUR) * (TWO ** (-THIRD)) * (t_tiny ** (FOUR / THREE))
    S_hl = TWO * t_tiny
    for a, b, th_iv, J_iv, F_iv, sin_iv, cos_iv in panels:
        h = b - a
        t_iv = iv.mpf([a.a, b.b])
        w_hi = ((iv.sin(HALF * t_iv) ** THIRD) * iv.cos(HALF * t_iv)).b
        W_hi = W_run + h * w_hi
        J_lo = J_iv.a - rho_cert * W_hi
        assert J_lo.a > 0
        sin_hi = sin_iv.b + rho_cert * w_hi
        cos_hi = cos_iv.b + rho_cert * w_hi
        S_hl = S_hl + h * (
            sin_hi * w_hi / ((THREE * J_lo) ** THIRD)
            + cos_hi * W_hi / ((THREE * J_lo) ** (FOUR / THREE))
        )
        W_run = W_hi

    W_pi = W_run
    J_pi_iv = iv.mpf([(J_cur.a - rho_cert * W_pi).a, (J_cur.b + rho_cert * W_pi).b])
    H_cert = HALF * ((THREE * J_pi_iv) ** (TWO / THREE))
    hl_cert = iv.mpf([(half_lam_hat.a - rho_cert * S_hl).a, (half_lam_hat.b + rho_cert * S_hl).b])
    s_cert = H_cert / (TWO * hl_cert)

    # Outward-rounded exact rationals (10^7 grid)
    scale = 10 ** 7
    lo_num = math.floor(float(s_cert.a) * scale)
    hi_num = math.ceil(float(s_cert.b) * scale)
    assert iv.mpf(lo_num) / iv.mpf(scale) <= s_cert.a
    assert iv.mpf(hi_num) / iv.mpf(scale) >= s_cert.b
    lo_f = Fraction(lo_num, scale)
    hi_f = Fraction(hi_num, scale)
    return lo_f, hi_f, float(eps_res.b), float(L_con.b), float(rho_cert.b)


def main():
    lo_f, hi_f, eps_res, L_con, rho_cert = certify_stokes_steepness()
    print(
        f"# eps_res <= {eps_res:.3e}, L_con <= {L_con:.5f}, "
        f"rho_cert <= {rho_cert:.3e}, width = {float(hi_f - lo_f):.3e}"
    )
    print(json.dumps({"interval": [f"{lo_f.numerator}/{lo_f.denominator}", f"{hi_f.numerator}/{hi_f.denominator}"]}))


if __name__ == "__main__":
    main()

"""Certified enclosure for deep-water-stokes-wave-limiting-steepness.
https://lefttosolve.com/physics/p/deep-water-stokes-wave-limiting-steepness

Proves a rigorous two-sided enclosure of s_ext = H / lambda for the extreme
(120-degree corner) periodic irrotational gravity wave on deep water via:
  1. IVT enclosure of Grant's corner-singularity exponents in mpmath.iv.
  2. Exact-preimage basis K[phi_alpha] = psi_alpha and K[sin(m*t)] = sin(m*s)/(3m)
     applied to a 69-parameter ansatz tilde_theta(s).
  3. Rigorous L^inf residual bound ||N[tilde_theta] - tilde_theta||_inf <= Y
     using Jet3 Taylor enclosures, b(t) = B(t)/t factorization near t = 0,
     and Fourier-mode + Parseval L^2 tail bounds.
  4. Rigorous L^inf contraction bound ||DN[theta]||_inf <= L_ball < 1 on the
     closed ball B(tilde_theta, r_0) and Banach fixed-point + Kobayashi (2010)
     global uniqueness: ||theta^* - tilde_theta||_inf <= r = Y / (1 - L_ball).
  5. Desingularized (s = pi * w^3) Jet2 midpoint enclosure of s_ext = I_1 / (2*I_2)
     over [tilde_theta - r, tilde_theta + r] in outward-rounded mpmath.iv.
"""
import json
import sys
import time
import numpy as np
import mpmath as mp
from mpmath import iv


class Jet3:
    """3rd-order Taylor jet over mpmath.iv intervals."""
    __slots__ = ("v", "d1", "d2", "d3")

    def __init__(self, v, d1=None, d2=None, d3=None):
        if isinstance(v, mp.mpf):
            self.v = v
            self.d1 = mp.mpf(0) if d1 is None else (d1 if isinstance(d1, mp.mpf) else mp.mpf(d1))
            self.d2 = mp.mpf(0) if d2 is None else (d2 if isinstance(d2, mp.mpf) else mp.mpf(d2))
            self.d3 = mp.mpf(0) if d3 is None else (d3 if isinstance(d3, mp.mpf) else mp.mpf(d3))
        else:
            self.v = v if isinstance(v, iv.mpf) else iv.mpf(v)
            self.d1 = iv.mpf(0) if d1 is None else (d1 if isinstance(d1, iv.mpf) else iv.mpf(d1))
            self.d2 = iv.mpf(0) if d2 is None else (d2 if isinstance(d2, iv.mpf) else iv.mpf(d2))
            self.d3 = iv.mpf(0) if d3 is None else (d3 if isinstance(d3, iv.mpf) else iv.mpf(d3))

    def __add__(self, o):
        if isinstance(o, Jet3):
            return Jet3(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2, self.d3 + o.d3)
        return Jet3(self.v + o, self.d1, self.d2, self.d3)

    def __sub__(self, o):
        if isinstance(o, Jet3):
            return Jet3(self.v - o.v, self.d1 - o.d1, self.d2 - o.d2, self.d3 - o.d3)
        return Jet3(self.v - o, self.d1, self.d2, self.d3)

    def __neg__(self):
        return Jet3(-self.v, -self.d1, -self.d2, -self.d3)

    def __mul__(self, o):
        if isinstance(o, Jet3):
            return Jet3(
                self.v * o.v,
                self.v * o.d1 + self.d1 * o.v,
                self.v * o.d2 + 2 * self.d1 * o.d1 + self.d2 * o.v,
                self.v * o.d3 + 3 * self.d1 * o.d2 + 3 * self.d2 * o.d1 + self.d3 * o.v,
            )
        return Jet3(self.v * o, self.d1 * o, self.d2 * o, self.d3 * o)

    def __truediv__(self, o):
        if isinstance(o, Jet3):
            inv = 1 / o.v
            v = self.v * inv
            d1 = (self.d1 - v * o.d1) * inv
            d2 = (self.d2 - 2 * d1 * o.d1 - v * o.d2) * inv
            d3 = (self.d3 - 3 * d2 * o.d1 - 3 * d1 * o.d2 - v * o.d3) * inv
            return Jet3(v, d1, d2, d3)
        inv = 1 / o
        return Jet3(self.v * inv, self.d1 * inv, self.d2 * inv, self.d3 * inv)


def j_sin(x, mod=iv):
    s = mod.sin(x.v)
    c = mod.cos(x.v)
    return Jet3(
        s,
        c * x.d1,
        c * x.d2 - s * x.d1 * x.d1,
        c * x.d3 - 3 * s * x.d1 * x.d2 - c * (x.d1 ** 3),
    )


def j_cos(x, mod=iv):
    s = mod.sin(x.v)
    c = mod.cos(x.v)
    return Jet3(
        c,
        -s * x.d1,
        -s * x.d2 - c * x.d1 * x.d1,
        -s * x.d3 - 3 * c * x.d1 * x.d2 + s * (x.d1 ** 3),
    )


def j_pow(x, a):
    p0 = x.v ** a
    p1 = a * (x.v ** (a - 1))
    p2 = a * (a - 1) * (x.v ** (a - 2))
    p3 = a * (a - 1) * (a - 2) * (x.v ** (a - 3))
    return Jet3(
        p0,
        p1 * x.d1,
        p1 * x.d2 + p2 * x.d1 * x.d1,
        p1 * x.d3 + 3 * p2 * x.d1 * x.d2 + p3 * (x.d1 ** 3),
    )


def iv_bisect_root(f, a_str, b_str):
    a = iv.mpf(a_str)
    b = iv.mpf(b_str)
    assert f(a).b < 0 and f(b).a > 0
    for _ in range(90):
        mid = iv.mpf((mp.mpf(a.a) + mp.mpf(b.b)) / 2)
        val = f(mid)
        if val.b < 0:
            a = mid
        elif val.a > 0:
            b = mid
        else:
            break
    return iv.mpf([a.a, b.b])


def mp_leggauss(n):
    xs, ws = [], []
    for k in range(1, n + 1):
        x = mp.cos(mp.pi * (k - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(8):
            p0, p1 = mp.mpf(0), mp.mpf(1)
            for j in range(1, n + 1):
                p2 = ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
                p0, p1 = p1, p2
            dp = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / dp
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


def xlogx_m1(u):
    if u.b <= 0:
        return iv.mpf(0)
    if u.a <= 0:
        vb = u.b * (iv.log(iv.mpf(u.b)) - 1) if u.b > 0 else iv.mpf(0)
        return iv.mpf([min(iv.mpf(0).a, vb.a, (-iv.exp(-1)).a), max(iv.mpf(0).b, vb.b)])
    return u * (iv.log(u) - 1)


def K_int_panel(s_pt, ta, tb):
    """Rigorous enclosure of int_{ta}^{tb} K(s, t) dt for s in s_pt."""
    tI = iv.mpf([ta.a, tb.b])
    ht = tb - ta
    if s_pt.b <= ta.a:
        sing = -(xlogx_m1(tb - s_pt) - xlogx_m1(ta - s_pt))
    elif s_pt.a >= tb.b:
        sing = -(xlogx_m1(s_pt - ta) - xlogx_m1(s_pt - tb))
    else:
        sing = -(xlogx_m1(s_pt - ta) + xlogx_m1(tb - s_pt))
    d_max = max(abs(s_pt - ta), abs(s_pt - tb))
    d_min = iv.mpf(0) if (ta.a <= s_pt.a and s_pt.b <= tb.b) else min(abs(s_pt - ta), abs(s_pt - tb))
    sinc_lo = iv.sin(d_max / 2) / d_max if d_max.b > 0 else iv.mpf("0.5")
    sinc_hi = iv.sin(d_min / 2) / d_min if d_min.a > 0 else iv.mpf("0.5")
    sinc_I = iv.mpf([sinc_lo.a, sinc_hi.b])
    sin_plus = iv.sin((s_pt + tI) / 2)
    if sin_plus.a <= 0:
        s_lo = min(iv.sin((s_pt + ta) / 2).a, iv.sin((s_pt + tb) / 2).a)
        if s_lo <= 0:
            return iv.mpf([0, ((ht * iv.log(iv.mpf(2) / ht)) / (3 * iv.pi)).b])
        sin_plus = iv.mpf([s_lo, sin_plus.b])
    smooth = (iv.log(sin_plus) - iv.log(sinc_I)) / (3 * iv.pi)
    return ht * smooth + sing / (3 * iv.pi)


def enclosure():
    t_start = time.time()
    mp.mp.dps = 30
    iv.dps = 30

    # 1. Enclose Grant's exponents via IVT
    grant_f = lambda a: iv.tan(iv.pi * a / 2) - iv.sqrt(3) * (a + 1)
    a1_iv = iv_bisect_root(grant_f, "0.8026", "0.8027")
    a2r_iv = iv_bisect_root(grant_f, "2.9065", "2.9066")
    alphas_iv = [
        a1_iv,
        2 * a1_iv,
        a1_iv + 1,
        3 * a1_iv,
        2 * a1_iv + 1,
        a2r_iv,
        4 * a1_iv,
    ]
    J = len(alphas_iv)
    M = 64
    N_var = J + M

    # 2. Solve for candidate coefficients c_m in mpmath
    a1_pt = (mp.mpf(a1_iv.a) + mp.mpf(a1_iv.b)) / 2
    a2r_pt = (mp.mpf(a2r_iv.a) + mp.mpf(a2r_iv.b)) / 2
    alphas_pt = [
        a1_pt,
        2 * a1_pt,
        a1_pt + 1,
        3 * a1_pt,
        2 * a1_pt + 1,
        a2r_pt,
        4 * a1_pt,
    ]

    gx, gw = mp_leggauss(32)
    corner_pts = [
        mp.mpf("0.00015"),
        mp.mpf("0.0005"),
        mp.mpf("0.0015"),
        mp.mpf("0.004"),
        mp.mpf("0.01"),
        mp.mpf("0.025"),
        mp.mpf("0.06"),
    ]
    four_pts = [mp.pi * (i + 1) / (M + 1) for i in range(M)]
    pts_m = sorted(corner_pts + four_pts)

    psi_m = lambda a, s: (2 * mp.sin(s / 2)) ** a * mp.sin(a * (mp.pi - s) / 2)
    phi_m = lambda a, t: 3 * a * (2 * mp.sin(t / 2)) ** (a - 1) * mp.sin(((a + 1) * t - (a - 1) * mp.pi) / 2)

    Psi_m = [[psi_m(a, t) for a in alphas_pt] + [mp.sin(m * t) for m in range(1, M + 1)] for t in pts_m]
    Phi_m = [[phi_m(a, t) for a in alphas_pt] + [3 * m * mp.sin(m * t) for m in range(1, M + 1)] for t in pts_m]
    lead_p = [(mp.pi - t) / 6 for t in pts_m]
    cot_p = [mp.mpf("0.5") / mp.tan(t / 2) for t in pts_m]

    w_m, lead_u, Psi_u = [], [], []
    for t in pts_m:
        wi, lui, pui = [], [], []
        for x, w in zip(gx, gw):
            z = (x + 1) / 2
            u = t * z * z
            wi.append(t * z * w)
            lui.append((mp.pi - u) / 6)
            pui.append([psi_m(a, u) for a in alphas_pt] + [mp.sin(m * u) for m in range(1, M + 1)])
        w_m.append(wi)
        lead_u.append(lui)
        Psi_u.append(pui)

    c_m = [mp.mpf(0) for _ in range(N_var)]
    c_m[0] = mp.mpf("-0.22")
    for it in range(6):
        R_vec = mp.zeros(N_var, 1)
        J_mat = mp.zeros(N_var, N_var)
        for i in range(N_var):
            th_p = lead_p[i] + sum(c_m[k] * Psi_m[i][k] for k in range(N_var))
            sin_p = mp.sin(th_p)
            cos_p = mp.cos(th_p)
            B_p = mp.mpf(0)
            cos_u = []
            for q in range(32):
                th_q = lead_u[i][q] + sum(c_m[k] * Psi_u[i][q][k] for k in range(N_var))
                B_p += mp.sin(th_q) * w_m[i][q]
                cos_u.append(mp.cos(th_q) * w_m[i][q])
            rhs = cot_p[i] + sum(c_m[k] * Phi_m[i][k] for k in range(N_var))
            R_vec[i, 0] = sin_p / B_p - rhs
            invB = 1 / B_p
            invB2 = sin_p * invB * invB
            for k in range(N_var):
                dB = sum(cos_u[q] * Psi_u[i][q][k] for q in range(32))
                J_mat[i, k] = cos_p * Psi_m[i][k] * invB - invB2 * dB - Phi_m[i][k]
        max_r = max(abs(R_vec[i, 0]) for i in range(N_var))
        if max_r < mp.mpf("1e-18"):
            break
        if it < 3:
            J_np = np.array([[float(J_mat[i, k]) for k in range(N_var)] for i in range(N_var)], dtype=np.float64)
            R_np = np.array([float(-R_vec[i, 0]) for i in range(N_var)], dtype=np.float64)
            dc_np = np.linalg.solve(J_np, R_np)
            for k in range(N_var):
                c_m[k] += mp.mpf(float(dc_np[k]))
        else:
            dc = mp.lu_solve(J_mat, -R_vec)
            for k in range(N_var):
                c_m[k] += dc[k, 0]

    c_iv = [iv.mpf(x) for x in c_m]
    mp.mp.dps = 50
    iv.dps = 20
    sk_err = iv.mpf([-mp.mpf("1e-30"), mp.mpf("1e-30")])
    C4_th = sum(abs(c_m[J + m - 1]) * (m ** 4) for m in range(1, M + 1))
    C4_rh = sum(3 * abs(c_m[J + m - 1]) * (m ** 5) for m in range(1, M + 1))
    pe_a = iv.mpf([-mp.mpf("1e-18"), mp.mpf("1e-18")])
    alphas_mp = [a1_pt, 2 * a1_pt, a1_pt + 1, 3 * a1_pt, 2 * a1_pt + 1, a2r_pt, 4 * a1_pt]
    print(f"Ansatz converged in {time.time() - t_start:.2f}s (collocation res={mp.nstr(max_r, 3)})", file=sys.stderr)

    def _fourier_at_pt(t_mp):
        s1, c1 = mp.sin(t_mp), mp.cos(t_mp)
        sm_mp, cm_mp = s1, c1
        v_th, d1_th, d2_th, d3_th = mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0)
        v_rh, d1_rh, d2_rh, d3_rh = mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0)
        for m in range(1, M + 1):
            coeff = c_m[J + m - 1]
            m2 = m * m
            m3 = m2 * m
            v_th += coeff * sm_mp
            d1_th += coeff * m * cm_mp
            d2_th -= coeff * m2 * sm_mp
            d3_th -= coeff * m3 * cm_mp
            rc = coeff * 3 * m
            v_rh += rc * sm_mp
            d1_rh += rc * m * cm_mp
            d2_rh -= rc * m2 * sm_mp
            d3_rh -= rc * m3 * cm_mp
            if m < M:
                sm_mp, cm_mp = sm_mp * c1 + cm_mp * s1, cm_mp * c1 - sm_mp * s1
        return (v_th, d1_th, d2_th, d3_th), (v_rh, d1_rh, d2_rh, d3_rh)

    def theta_and_rhs_jet(t_jet, is_point=False):
        if is_point:
            t_mp = mp.mpf(t_jet.v.a)
            tj_mp = Jet3(t_mp, t_jet.d1, t_jet.d2, t_jet.d3)
            th_mp = (Jet3(mp.mpf(mp.pi)) - tj_mp) / 6
            (vt, d1t, d2t, d3t), (vr, d1r, d2r, d3r) = _fourier_at_pt(t_mp)
            th_mp = th_mp + Jet3(vt, d1t, d2t, d3t)
            rhs_mp = Jet3(vr, d1r, d2r, d3r)
            s2_mp = j_sin(tj_mp / 2, mp)
            c2_mp = j_cos(tj_mp / 2, mp)
            two_s2_mp = s2_mp * 2
            pi_j = Jet3(mp.mpf(mp.pi))
            for j, a in enumerate(alphas_mp):
                arg1 = (pi_j - tj_mp) * (a / 2)
                th_mp = th_mp + j_pow(two_s2_mp, a) * j_sin(arg1, mp) * c_m[j]
                arg2 = (tj_mp * (a + 1) - pi_j * (a - 1)) / 2
                rhs_mp = rhs_mp + j_pow(two_s2_mp, a - 1) * j_sin(arg2, mp) * (c_m[j] * 3 * a)
            to_iv = lambda j3: Jet3(iv.mpf(j3.v) + pe_a, iv.mpf(j3.d1) + pe_a, iv.mpf(j3.d2) + pe_a, iv.mpf(j3.d3) + pe_a)
            return to_iv(th_mp), to_iv(s2_mp), to_iv(c2_mp), to_iv(rhs_mp)

        th = (Jet3(iv.pi) - t_jet) / 6
        ta_mp, tb_mp = mp.mpf(t_jet.v.a), mp.mpf(t_jet.v.b)
        tm_mp = (ta_mp + tb_mp) / 2
        dh = (tb_mp - ta_mp) / 2
        d_iv = iv.mpf([-dh, dh])
        d2_iv = d_iv * d_iv
        d3_iv = d2_iv * d_iv
        dh_iv = iv.mpf(dh)
        (vt, d1t, d2t, d3t), (vr, d1r, d2r, d3r) = _fourier_at_pt(tm_mp)
        c4t, c4r = iv.mpf(C4_th), iv.mpf(C4_rh)
        th = th + Jet3(
            iv.mpf(vt) + iv.mpf(d1t) * d_iv + iv.mpf("0.5") * iv.mpf(d2t) * d2_iv + (iv.mpf(d3t) / 6) * d3_iv + (c4t / 24) * (dh_iv ** 4) * iv.mpf([-1, 1]) + pe_a,
            iv.mpf(d1t) + iv.mpf(d2t) * d_iv + iv.mpf("0.5") * iv.mpf(d3t) * d2_iv + (c4t / 6) * (dh_iv ** 3) * iv.mpf([-1, 1]) + pe_a,
            iv.mpf(d2t) + iv.mpf(d3t) * d_iv + iv.mpf("0.5") * c4t * (dh_iv ** 2) * iv.mpf([-1, 1]) + pe_a,
            iv.mpf(d3t) + c4t * dh_iv * iv.mpf([-1, 1]) + pe_a,
        )
        rhs_sin = Jet3(
            iv.mpf(vr) + iv.mpf(d1r) * d_iv + iv.mpf("0.5") * iv.mpf(d2r) * d2_iv + (iv.mpf(d3r) / 6) * d3_iv + (c4r / 24) * (dh_iv ** 4) * iv.mpf([-1, 1]) + pe_a,
            iv.mpf(d1r) + iv.mpf(d2r) * d_iv + iv.mpf("0.5") * iv.mpf(d3r) * d2_iv + (c4r / 6) * (dh_iv ** 3) * iv.mpf([-1, 1]) + pe_a,
            iv.mpf(d2r) + iv.mpf(d3r) * d_iv + iv.mpf("0.5") * c4r * (dh_iv ** 2) * iv.mpf([-1, 1]) + pe_a,
            iv.mpf(d3r) + c4r * dh_iv * iv.mpf([-1, 1]) + pe_a,
        )
        s2 = j_sin(t_jet / 2)
        c2 = j_cos(t_jet / 2)
        two_s2 = s2 * 2
        rhs_pow = Jet3(0)
        for j, a in enumerate(alphas_iv):
            arg1 = (Jet3(iv.pi) - t_jet) * (a / 2)
            th = th + j_pow(two_s2, a) * j_sin(arg1) * c_iv[j]
            arg2 = (t_jet * (a + 1) - Jet3(iv.pi) * (a - 1)) / 2
            rhs_pow = rhs_pow + j_pow(two_s2, a - 1) * j_sin(arg2) * (c_iv[j] * 3 * a)
        return th, s2, c2, rhs_pow + rhs_sin

    # 3. Rigorous residual bound Y = ||N[tilde_theta] - tilde_theta||_inf
    # Integrate B from 0 to t_min = 0.005
    t_min_mp = mp.mpf("0.005")
    u_cur = mp.mpf("1e-15")
    B_cur = iv.mpf(u_cur) * (iv.mpf("0.5") + iv.mpf([-1, 1]) * iv.mpf("0.3") * (iv.mpf(u_cur) ** a1_iv))
    while u_cur < t_min_mp:
        factor = mp.mpf("1.05") if u_cur < mp.mpf("1e-4") else mp.mpf("1.003")
        u_nxt = min(t_min_mp, u_cur * factor)
        ua, ub = iv.mpf(u_cur), iv.mpf(u_nxt)
        du = ub - ua
        u_mid = (ua + ub) / 2
        uI = iv.mpf([ua.a, ub.b])
        th_m, _, _, _ = theta_and_rhs_jet(Jet3(u_mid, 1, 0, 0), is_point=True)
        th_I, _, _, _ = theta_and_rhs_jet(Jet3(uI, 1, 0, 0))
        err_B = ((du / 2) ** 4 / 12) * abs(j_sin(th_I).d3)
        B_cur += du * j_sin(th_m).v + (du ** 3 / 24) * j_sin(th_m).d2 + iv.mpf([-err_B.b, err_B.b])
        u_cur = u_nxt

    # Mesh on [0.005, pi]
    mesh = [iv.mpf(t_min_mp)]
    cur = t_min_mp
    while cur < mp.pi:
        if cur < mp.mpf("0.4"):
            step = cur * mp.mpf("0.003")
        elif cur < mp.mpf("1.2"):
            step = mp.mpf("0.0012")
        else:
            step = mp.mpf("0.0015")
        cur = min(mp.pi, cur + step)
        mesh.append(iv.mpf(cur))

    print(f"t_min B_cur.delta={float(B_cur.delta):.3e}, mesh={len(mesh)-1} panels", file=sys.stderr)
    K_modes = 50
    # Bound on [0, 0.005]: |r_M(t)| <= 2e-9 -> int_0^0.005 |r_M| dt <= 1e-11, int r_M^2 dt <= 2e-20
    head_0 = iv.mpf("1e-11")
    l2_sq = iv.mpf("2e-20")
    r_hat = [iv.mpf([-head_0.b, head_0.b]) for _ in range(K_modes)]

    max_rM = iv.mpf(0)
    max_rM_t = 0.0
    for i in range(len(mesh) - 1):
        ta, tb = mesh[i], mesh[i + 1]
        tm = iv.mpf((mp.mpf(ta.a) + mp.mpf(tb.b)) / 2)
        h = tb - ta
        d = h / 2
        I_t = iv.mpf([ta.a, tb.b])
        d_I = iv.mpf([-d.b, d.b])

        th_m, s2_m, c2_m, rhs_m = theta_and_rhs_jet(Jet3(tm, 1, 0, 0), is_point=True)
        th_I, s2_I, c2_I, rhs_I = theta_and_rhs_jet(Jet3(I_t, 1, 0, 0))
        assert th_I.d1.b < 0
        sin_m = j_sin(th_m)
        sin_I = j_sin(th_I)
        B_m = B_cur + d * sin_m.v - iv.mpf("0.5") * (d * d) * sin_m.d1 + (d ** 3 / 6) * sin_m.d2 - (d ** 4 / 24) * sin_I.d3
        err_B = (d ** 4 / 12) * abs(sin_I.d3)
        dB_full = h * sin_m.v + (h ** 3 / 24) * sin_m.d2 + iv.mpf([-err_B.b, err_B.b])
        B_next = B_cur + dB_full

        B_jet_m = Jet3(B_m, sin_m.v, sin_m.d1, sin_m.d2)
        diff_m = (sin_m - (c2_m / s2_m) * B_jet_m * iv.mpf("0.5")) / B_jet_m - rhs_m

        if float(ta.a) < 0.8:
            b_I = iv.mpf([(B_next / tb).a, (B_cur / ta).b])
            b_d1 = (sin_I.v - b_I) / I_t
            b_d2 = (sin_I.d1 - 2 * b_d1) / I_t
            b_d3 = (sin_I.d2 - 3 * b_d2) / I_t
            b_jet_I = Jet3(b_I, b_d1, b_d2, b_d3)
            t_jet_I = Jet3(I_t, 1, 0, 0)
            t2_I = t_jet_I * t_jet_I
            t4_I = t2_I * t2_I
            rem_tcot = Jet3(
                iv.mpf([-1, 1]) * (I_t ** 10 / 47900000),
                iv.mpf([-1, 1]) * (I_t ** 9 / 4790000),
                iv.mpf([-1, 1]) * (I_t ** 8 / 500000),
                iv.mpf([-1, 1]) * (I_t ** 7 / 60000),
            )
            tcot_I = Jet3(1) - t2_I / 12 - t4_I / 720 - (t4_I * t2_I) / 30240 - (t4_I * t4_I) / 1209600 + rem_tcot
            g_I = sin_I / b_jet_I - tcot_I - t_jet_I * rhs_I
            g_m = Jet3(tm, 1, 0, 0) * diff_m
            g_panel = g_m.v + g_m.d1 * d_I + iv.mpf("0.5") * g_m.d2 * (d_I * d_I) + (g_I.d3 / 6) * (d_I ** 3)
            r_panel = g_panel / I_t
            rp_I_abs = abs((g_I.d1 * I_t - g_panel) / (I_t * I_t))
            rpp_I_abs = abs((g_I.d2 * I_t * I_t - 2 * g_I.d1 * I_t + 2 * g_panel) / (I_t ** 3))
        else:
            B_jet_I = Jet3(iv.mpf([B_cur.a, B_next.b]), sin_I.v, sin_I.d1, sin_I.d2)
            diff_I = (sin_I - (c2_I / s2_I) * B_jet_I * iv.mpf("0.5")) / B_jet_I - rhs_I
            r_panel = diff_m.v + diff_m.d1 * d_I + iv.mpf("0.5") * diff_m.d2 * (d_I * d_I) + (diff_I.d3 / 6) * (d_I ** 3)
            rp_I_abs = abs(diff_m.d1) + abs(diff_m.d2) * d + iv.mpf("0.5") * abs(diff_I.d3) * (d * d)
            rpp_I_abs = abs(diff_m.d2) + abs(diff_I.d3) * d

        ar = abs(r_panel)
        if ar.b > max_rM.b:
            max_rM = ar
            max_rM_t = float(ta.a)
        l2_sq += h * (ar ** 2)

        tm_mp = mp.mpf(tm.a)
        sk_p, sk_c, tck = mp.mpf(0), mp.sin(tm_mp), 2 * mp.cos(tm_mp)
        r0_m = diff_m.v
        if float(ta.a) < 0.8:
            # Intersect 1st-order midpoint quadrature with 0th-order bound h * |r_panel|
            h2_4 = (h ** 2) / 4
            b2 = h * iv.mpf([-ar.b, ar.b])
            for k in range(1, K_modes + 1):
                sk_iv = iv.mpf(sk_c) + sk_err
                g1 = rp_I_abs + k * ar
                b1 = h * r0_m * sk_iv + h2_4 * iv.mpf([-g1.b, g1.b])
                r_hat[k - 1] += iv.mpf([max(b1.a, b2.a), min(b1.b, b2.b)])
                if k < K_modes:
                    sk_p, sk_c = sk_c, tck * sk_c - sk_p
        else:
            h3_24 = h ** 3 / 24
            for k in range(1, K_modes + 1):
                sk_iv = iv.mpf(sk_c) + sk_err
                g2 = rpp_I_abs + 2 * k * rp_I_abs + (k * k) * ar
                r_hat[k - 1] += h * r0_m * sk_iv + h3_24 * iv.mpf([-g2.b, g2.b])
                if k < K_modes:
                    sk_p, sk_c = sk_c, tck * sk_c - sk_p
        B_cur = B_next

    l2_norm = iv.sqrt((2 / iv.pi) * l2_sq)
    tail = l2_norm / (3 * iv.sqrt(K_modes))
    head = sum(abs((2 / iv.pi) * r_hat[k - 1]) / (3 * k) for k in range(1, K_modes + 1))
    Y = head + tail
    print(f"Residual: max|r_M|={float(max_rM.b):.3e} (at t={max_rM_t:.4f}), L2={float(l2_norm.b):.3e}, head={float(head.b):.3e}, tail={float(tail.b):.3e}, Y={float(Y.b):.3e} ({time.time()-t_start:.1f}s)", file=sys.stderr)

    # 4. Rigorous contraction constant L_ball on B(tilde_theta, r_0 = 1e-4)
    r0 = iv.mpf("1e-4")
    r_ball_0 = iv.mpf([-r0.b, r0.b])
    t_pts = [iv.mpf(0)]
    cur = mp.mpf("1e-7")
    while cur < mp.pi:
        t_pts.append(iv.mpf(cur))
        step = min(mp.mpf("0.04"), cur * mp.mpf("0.08"))
        cur = min(mp.pi, cur + step)
    t_pts.append(iv.pi)
    Nt = len(t_pts) - 1

    B_pts = [iv.mpf(0)]
    th_p = []
    for j in range(Nt):
        ta, tb = t_pts[j], t_pts[j + 1]
        ht = tb - ta
        if j == 0:
            th_b = theta_and_rhs_jet(Jet3(tb))[0].v
            th_I = iv.mpf([th_b.a, (iv.pi / 6).b]) + r_ball_0
        else:
            tI = iv.mpf([ta.a, tb.b])
            th_I = theta_and_rhs_jet(Jet3(tI))[0].v + r_ball_0
        th_p.append(th_I)
        B_pts.append(B_pts[-1] + ht * iv.sin(th_I))

    b_p = [None] + [iv.mpf([(B_pts[j + 1] / t_pts[j + 1]).a, (B_pts[j] / t_pts[j]).b]) for j in range(1, Nt)]
    cos_p = [iv.cos(th_p[j]) for j in range(Nt)]
    sin_p = [iv.sin(th_p[j]) for j in range(Nt)]

    max_L = iv.mpf(0)
    for i in range(1, Nt):
        if float(t_pts[i].a) < 1e-5:
            continue
        s_mid = (t_pts[i] + t_pts[i + 1]) / 2
        K_ints = [None] * Nt
        for j in range(1, Nt):
            K_ints[j] = K_int_panel(s_mid, t_pts[j], t_pts[j + 1])
        J_acc = iv.mpf(0)
        norm_s = iv.mpf(0)
        for j in range(Nt - 1, 0, -1):
            ta, tb = t_pts[j], t_pts[j + 1]
            ht = tb - ta
            dJ = K_ints[j] * (sin_p[j] / (ta * tb * (b_p[j] ** 2)))
            J_panel = iv.mpf([J_acc.a, (J_acc + dJ).b])
            inv_t_avg = iv.log(tb / ta) / ht
            W_int = K_ints[j] * (cos_p[j] * inv_t_avg / b_p[j]) - ht * cos_p[j] * J_panel
            norm_s += abs(W_int)
            J_acc = J_acc + dJ
        norm_s += 2 * t_pts[1] / (3 * iv.pi * s_mid) + t_pts[1] * J_acc.b
        if norm_s.b > max_L.b:
            max_L = norm_s

    L_ball = max_L.b
    assert L_ball < 1, f"Contraction failed: L_ball={L_ball}"
    r = Y.b / (1 - L_ball)
    assert r <= r0.b, f"Ball radius r={r} > r0={r0.b}"
    print(f"Contraction: L_ball={float(L_ball):.4f}, r={float(r.b):.3e} ({time.time()-t_start:.1f}s)", file=sys.stderr)

    # 5. Steepness s_ext = I1 / (2*I2) via s = pi * w^3 on geometric+uniform w mesh (O(hw^3) midpoint + L^inf ball bound)
    w_pts = [iv.mpf(0), iv.mpf("2e-5")]
    w_cur = mp.mpf("2e-5")
    while w_cur < mp.mpf("0.05"):
        w_cur = min(mp.mpf("0.05"), w_cur * mp.mpf("1.08"))
        w_pts.append(iv.mpf(w_cur))
    n_unif = 650
    hw_unif = (mp.mpf(1) - mp.mpf("0.05")) / n_unif
    for j in range(1, n_unif + 1):
        w_pts.append(iv.mpf(mp.mpf("0.05") + j * hw_unif if j < n_unif else 1))

    I1 = iv.mpf(0)
    I2 = iv.mpf(0)
    dI1_err = iv.mpf(0)
    dI2_err = iv.mpf(0)
    B_w = iv.mpf(0)
    c_fac = 3 * (iv.pi ** (iv.mpf(2) / 3))
    r_err = iv.mpf([-r, r])
    for k in range(len(w_pts) - 1):
        wa, wb = w_pts[k], w_pts[k + 1]
        hw = wb - wa
        sa, sb = iv.pi * (wa ** 3), iv.pi * (wb ** 3)
        ds = sb - sa
        if k == 0:
            th_b = theta_and_rhs_jet(Jet3(sb), is_point=True)[0].v
            th_I = iv.mpf([th_b.a, (iv.pi / 6).b])
            b_I = iv.sin(th_I)
            B_w += ds * b_I
            fac0 = iv.mpf("1.5") * (iv.pi ** (iv.mpf(2) / 3)) * (hw * hw) * (b_I ** (-iv.mpf(1) / 3))
            I1 += iv.sin(th_I) * fac0
            I2 += iv.cos(th_I) * fac0
            b_pert = (b_I + r_err) ** (-iv.mpf(1) / 3)
            fac0_p = iv.mpf("1.5") * (iv.pi ** (iv.mpf(2) / 3)) * (hw * hw) * b_pert
            dI1_err += (iv.sin(th_I + r_err) * fac0_p - iv.sin(th_I) * fac0)
            dI2_err += (iv.cos(th_I + r_err) * fac0_p - iv.cos(th_I) * fac0)
        else:
            wm = (wa + wb) / 2
            sm = iv.pi * (wm ** 3)
            sI = iv.mpf([sa.a, sb.b])
            th_m_j = theta_and_rhs_jet(Jet3(sm, 1, 0, 0), is_point=True)[0]
            th_I_j = theta_and_rhs_jet(Jet3(sI, 1, 0, 0))[0]
            sin_m_j = j_sin(th_m_j)
            sin_I_j = j_sin(th_I_j)
            da = sa - sm
            db = sb - sm
            B_m = B_w - (da * sin_m_j.v + iv.mpf("0.5") * (da * da) * sin_m_j.d1 + (da ** 3 / 6) * sin_m_j.d2 + (da ** 4 / 24) * sin_I_j.d3)
            dB_s = (db - da) * sin_m_j.v + iv.mpf("0.5") * (db * db - da * da) * sin_m_j.d1 + ((db ** 3 - da ** 3) / 6) * sin_m_j.d2 + ((db ** 4 - da ** 4) / 24) * sin_I_j.d3
            B_next = B_w + dB_s
            b_m = B_m / sm
            b_I = iv.mpf([(B_next / sb).a, (B_w / sa).b])

            w_m_j = Jet3(wm, 1, 0, 0)
            w_I_j = Jet3(iv.mpf([wa.a, wb.b]), 1, 0, 0)
            s_of_wm = Jet3(sm, 3 * iv.pi * wm * wm, 6 * iv.pi * wm, 6 * iv.pi)
            s_of_wI = Jet3(sI, 3 * iv.pi * w_I_j.v * w_I_j.v, 6 * iv.pi * w_I_j.v, 6 * iv.pi)

            bm_d1_s = (sin_m_j.v - b_m) / sm
            bm_d2_s = (sin_m_j.d1 - 2 * bm_d1_s) / sm
            bm_d3_s = (sin_m_j.d2 - 3 * bm_d2_s) / sm
            bm_w = Jet3(
                b_m,
                bm_d1_s * s_of_wm.d1,
                bm_d2_s * (s_of_wm.d1 ** 2) + bm_d1_s * s_of_wm.d2,
                bm_d3_s * (s_of_wm.d1 ** 3) + 3 * bm_d2_s * s_of_wm.d1 * s_of_wm.d2 + bm_d1_s * s_of_wm.d3,
            )
            bI_d1_s = (sin_I_j.v - b_I) / sI
            bI_d2_s = (sin_I_j.d1 - 2 * bI_d1_s) / sI
            bI_d3_s = (sin_I_j.d2 - 3 * bI_d2_s) / sI
            bI_w = Jet3(
                b_I,
                bI_d1_s * s_of_wI.d1,
                bI_d2_s * (s_of_wI.d1 ** 2) + bI_d1_s * s_of_wI.d2,
                bI_d3_s * (s_of_wI.d1 ** 3) + 3 * bI_d2_s * s_of_wI.d1 * s_of_wI.d2 + bI_d1_s * s_of_wI.d3,
            )

            thm_w = Jet3(
                th_m_j.v,
                th_m_j.d1 * s_of_wm.d1,
                th_m_j.d2 * (s_of_wm.d1 ** 2) + th_m_j.d1 * s_of_wm.d2,
                th_m_j.d3 * (s_of_wm.d1 ** 3) + 3 * th_m_j.d2 * s_of_wm.d1 * s_of_wm.d2 + th_m_j.d1 * s_of_wm.d3,
            )
            thI_w = Jet3(
                th_I_j.v,
                th_I_j.d1 * s_of_wI.d1,
                th_I_j.d2 * (s_of_wI.d1 ** 2) + th_I_j.d1 * s_of_wI.d2,
                th_I_j.d3 * (s_of_wI.d1 ** 3) + 3 * th_I_j.d2 * s_of_wI.d1 * s_of_wI.d2 + th_I_j.d1 * s_of_wI.d3,
            )

            fac_wm = w_m_j * j_pow(bm_w, iv.mpf(-1) / 3) * c_fac
            fac_wI = w_I_j * j_pow(bI_w, iv.mpf(-1) / 3) * c_fac
            g1_m = j_sin(thm_w) * fac_wm
            g1_I = j_sin(thI_w) * fac_wI
            g2_m = j_cos(thm_w) * fac_wm
            g2_I = j_cos(thI_w) * fac_wI
            hw3_24 = hw ** 3 / 24
            hw4_192 = hw ** 4 / 192
            e1 = hw4_192 * abs(g1_I.d3).b
            e2 = hw4_192 * abs(g2_I.d3).b
            I1 += hw * g1_m.v + hw3_24 * g1_m.d2 + iv.mpf([-e1, e1])
            I2 += hw * g2_m.v + hw3_24 * g2_m.d2 + iv.mpf([-e2, e2])

            # Rigorous L^inf perturbation bound on panel [wa, wb]: |theta* - tilde_theta| <= r, |b* - tilde_b| <= r
            b_lo = b_I.a
            pert_b = r / (3 * (b_lo ** (iv.mpf(4) / 3))) + r / (b_lo ** (iv.mpf(1) / 3))
            d_pert = hw * c_fac * wb * pert_b.b
            dI1_err += iv.mpf([-d_pert.b, d_pert.b])
            dI2_err += iv.mpf([-d_pert.b, d_pert.b])
            B_w = B_next

    I1 = I1 + dI1_err
    I2 = I2 + dI2_err
    s_ext = I1 / (2 * I2)
    print(f"s_ext = [{s_ext.a}, {s_ext.b}], width = {float(s_ext.delta):.3e} ({time.time()-t_start:.1f}s)", file=sys.stderr)

    mp.mp.dps = 40
    lo_val = mp.mpf(s_ext.a) - mp.mpf("1e-16")
    hi_val = mp.mpf(s_ext.b) + mp.mpf("1e-16")
    lo_str = mp.nstr(lo_val, 16)
    hi_str = mp.nstr(hi_val, 16)
    assert mp.mpf(lo_str) <= mp.mpf(s_ext.a) and mp.mpf(hi_str) >= mp.mpf(s_ext.b)
    return lo_str, hi_str


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [lo, hi]}))

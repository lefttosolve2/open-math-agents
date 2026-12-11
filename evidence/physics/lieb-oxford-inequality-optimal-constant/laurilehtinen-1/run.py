#!/usr/bin/env python3
"""Self-contained rigorous certified upper bound for the optimal Lieb-Oxford constant C_LO.

Method:
  Multi-channel Lewin-Lieb-Seiringer Coulomb covariance decomposition augmented with two
  non-Coulomb positive-definite L^2 overlap cones (scalar L^2 overlap S_0 >= 0 and vector
  dipole L^2 overlap S_1 >= 0):
    Delta(rho) <= Delta(rho) + sum_k D(eta_k, eta_k) + (1/2) int zeta_0(u)^2 du + (1/2) int |zeta_1(u)|^2 du
                = (1/2) iint [rho(x) rho(y) / |x-y|] * Phi(u(x,y), v(x,y)) dx dy,
  where u = 1/(rho(x)^{1/3}|x-y|), v = 1/(rho(y)^{1/3}|x-y|), and Phi(u, v) <= (1/2)(v^3 h(u) + u^3 h(v))
  for all (u, v) in (0, inf)^2 implies C_LO^3 <= (27/2) * pi * D(mu, mu)^2 * int_0^inf h(u) du.

Verification:
  1. Exact integer/Fraction verification of mu >= 0, sum(mu) = 1, exact zero-mass Coulomb
     columns sum(Z[:, k]) = 0, exact Machin pi bounds, exact D(mu, mu), exact Domain 1 left
     tail (0, u_0], exact Domain 2 right tail [u_N, inf), and exact rational integral A.
  2. Rigorous continuous verification of Phi(u, v) <= (1/2)(v^3 h(u) + u^3 h(v)) on all of
     [u_0, u_N]^2 (u <= v by symmetry) via Tier-1 derivative-free monotonicity bounds and
     Tier-2 per-term hybrid min(C^{1,1} Peano second-derivative bound, range bound) with
     anisotropic adaptive bisection, Higham IEEE-754 error margins (zero libm calls), plus
     30-digit outward-rounded mpmath.iv audit on the tightest corners and leaf boxes.
"""
import base64
import json
import math
import sys
import time
import zlib
from fractions import Fraction
import numpy as np
import mpmath as mp

META = {"D_r": 1000000, "D_p": 100000000, "D_z": 1000000, "D_c0": 1000000, "D_c1": 1000000, "D_u": 200000, "D_h": 10000000000, "m0": 601, "K": 80, "R_M": 28, "KL": 24, "R_0": 18, "R_1": 18, "N": 619}
PAYLOAD_B64 = (
    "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"
)


def decode_certificate():
    raw = zlib.decompress(base64.b64decode(PAYLOAD_B64))
    K, R_M, KL, R_0, R_1, N = META["K"], META["R_M"], META["KL"], META["R_0"], META["R_1"], META["N"]
    shapes = [
        ("r_int", (K,)),
        ("p_int", (K,)),
        ("Z_int", (K, R_M)),
        ("rL_int", (KL,)),
        ("C0_int", (KL, R_0)),
        ("C1_int", (KL, R_1)),
        ("u_int", (N,)),
        ("h_int", (N,)),
    ]
    out = {}
    off = 0
    for name, shp in shapes:
        cnt = 1
        for s in shp:
            cnt *= s
        nbytes = cnt * 8
        out[name] = np.frombuffer(raw, dtype="<i8", count=cnt, offset=off).reshape(shp).copy()
        off += nbytes
    assert off == len(raw), "Payload size mismatch"
    return out


def machin_pi_bounds():
    """Exact rational enclosure pi_lo < pi < pi_hi via Machin's alternating series."""
    def atan_bounds(inv_x, m):
        s_lo = Fraction(0)
        for k in range(2 * m):
            s_lo += Fraction(1 if k % 2 == 0 else -1, (2 * k + 1) * (inv_x ** (2 * k + 1)))
        return s_lo, s_lo + Fraction(1, (4 * m + 1) * (inv_x ** (4 * m + 1)))
    a5_lo, a5_hi = atan_bounds(5, 12)
    a239_lo, a239_hi = atan_bounds(239, 5)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


def G_vec(R, S):
    out = np.zeros(np.broadcast(R, S).shape, dtype=np.float64)
    Rb = np.broadcast_to(R, out.shape)
    Sb = np.broadcast_to(S, out.shape)
    d = np.abs(Rb - Sb)
    m_in = d >= 1.0
    m_mid = (~m_in) & ((Rb + Sb) > 1.0)
    if np.any(m_in):
        out[m_in] = 1.0 - 1.0 / np.maximum(Rb[m_in], Sb[m_in])
    if np.any(m_mid):
        rm = Rb[m_mid]; sm = Sb[m_mid]
        t = rm + sm - 1.0
        out[m_mid] = (t * t) / (4.0 * rm * sm)
    return out


def V0_vec(R, S, pi_val):
    out = np.zeros(np.broadcast(R, S).shape, dtype=np.float64)
    Rb = np.broadcast_to(R, out.shape)
    Sb = np.broadcast_to(S, out.shape)
    d = np.abs(Rb - Sb)
    m_in = d >= 1.0
    m_mid = (~m_in) & ((Rb + Sb) > 1.0)
    if np.any(m_in):
        mn = np.minimum(Rb[m_in], Sb[m_in])
        out[m_in] = (4.0 * pi_val / 3.0) * (mn * mn * mn)
    if np.any(m_mid):
        rm = Rb[m_mid]; sm = Sb[m_mid]
        s = rm + sm; t = s - 1.0; dm = d[m_mid]
        out[m_mid] = (pi_val / 12.0) * (t * t) * (1.0 + 2.0 * s - 3.0 * dm * dm)
    return out


def cap_lens_and_mag(A, h, pi_val):
    h2 = h * h
    t1 = (A * A) * (A - 1.0)
    t2 = A * (1.0 - A) * h
    t3 = 0.25 * (2.0 * A - 1.0) * h2
    t4 = -0.1 * h2 * h
    val = (pi_val * h2) * (t1 + t2 + t3 + t4)
    mag = (pi_val * h2) * (np.abs(t1) + np.abs(t2) + np.abs(t3) + np.abs(t4))
    return val, mag


def V1_and_mag_vec(R, S, pi_val):
    out = np.zeros(np.broadcast(R, S).shape, dtype=np.float64)
    mag = np.zeros(out.shape, dtype=np.float64)
    Rb = np.broadcast_to(R, out.shape)
    Sb = np.broadcast_to(S, out.shape)
    m1 = Sb >= Rb + 1.0
    m2 = Rb >= Sb + 1.0
    m3 = (~m1) & (~m2) & ((Rb + Sb) > 1.0)
    if np.any(m1):
        r = Rb[m1]; r2 = r * r; v = (0.8 * pi_val) * (r2 * r2 * r)
        out[m1] = v; mag[m1] = v
    if np.any(m2):
        s = Sb[m2]; s2 = s * s; v = (0.8 * pi_val) * (s2 * s2 * s)
        out[m2] = v; mag[m2] = v
    if np.any(m3):
        rm = Rb[m3]; sm = Sb[m3]
        h_sum = rm + sm - 1.0
        hR = 0.5 * h_sum * (sm - rm + 1.0)
        hS = 0.5 * h_sum * (rm - sm + 1.0)
        vR, mR = cap_lens_and_mag(rm, hR, pi_val)
        vS, mS = cap_lens_and_mag(sm, hS, pi_val)
        out[m3] = vR + vS
        mag[m3] = mR + mS
    return out, mag


def eval_phi_and_err_pairs(radii, W, r_L2, S0, S1, u_arr, v_arr, pi_val):
    """Evaluate Phi(u, v) and conservative Higham IEEE-754 + conversion error margin (5e-11 * abs_sum)."""
    P = len(u_arr)
    K = len(radii); KL = len(r_L2)
    phi = np.zeros(P, dtype=np.float64)
    abs_acc = np.zeros(P, dtype=np.float64)
    chunk = 2000
    for st in range(0, P, chunk):
        en = min(P, st + chunk)
        uc = u_arr[st:en][:, None]
        vc = v_arr[st:en][:, None]
        R_all = uc * radii[None, :]
        S_all = vc * radii[None, :]
        s_cmax = float(np.max(vc)) * radii
        pc = np.zeros(en - st, dtype=np.float64)
        ac = np.zeros(en - st, dtype=np.float64)
        for i in range(K):
            Ri = R_all[:, i:i+1]
            r_max_i = float(np.max(Ri))
            if r_max_i + s_cmax[-1] <= 0.999999999:
                continue
            j0 = int(np.searchsorted(s_cmax, 0.999999999 - r_max_i, side="left"))
            Ss = S_all[:, j0:]
            Gij = G_vec(Ri, Ss)
            reg2_c = (Ri + Ss > 0.999999999) & (np.abs(Ri - Ss) < 1.000000001)
            pc += Gij @ W[i, j0:]
            ac += np.maximum(Gij, 1e-3 * reg2_c) @ np.abs(W[i, j0:])
        RL = uc * r_L2[None, :]
        SL = vc * r_L2[None, :]
        sL_cmax = float(np.max(vc)) * r_L2
        uc1 = u_arr[st:en]; vc1 = v_arr[st:en]
        inv_u2v2 = 1.0 / ((uc1 * uc1) * (vc1 * vc1))
        inv_u3v3 = inv_u2v2 / (uc1 * vc1)
        p0 = np.zeros(en - st, dtype=np.float64); a0 = np.zeros(en - st, dtype=np.float64)
        p1 = np.zeros(en - st, dtype=np.float64); a1 = np.zeros(en - st, dtype=np.float64)
        for i in range(KL):
            Ri = RL[:, i:i+1]
            r_max_i = float(np.max(Ri))
            if r_max_i + sL_cmax[-1] <= 0.999999999:
                continue
            j0 = int(np.searchsorted(sL_cmax, 0.999999999 - r_max_i, side="left"))
            SLs = SL[:, j0:]
            reg2_l = (Ri + SLs > 0.999999999) & (np.abs(Ri - SLs) < 1.000000001)
            mn_l = np.minimum(Ri, SLs)
            V0ij = V0_vec(Ri, SLs, pi_val)
            p0 += V0ij @ S0[i, j0:]
            rplus = Ri + SLs
            a0 += np.maximum(4.0 * V0ij, np.where(reg2_l, 1e-3 * (mn_l * mn_l) * rplus, 0.0)) @ np.abs(S0[i, j0:])
            V1ij, V1_mag = V1_and_mag_vec(Ri, SLs, pi_val)
            p1 += V1ij @ S1[i, j0:]
            a1 += np.maximum(V1_mag, np.where(reg2_l, 1e-3 * (mn_l * mn_l * mn_l) * (rplus * rplus), 0.0)) @ np.abs(S1[i, j0:])
        phi[st:en] = pc + p0 * inv_u2v2 + p1 * inv_u3v3
        abs_acc[st:en] = 5e-11 * (ac + a0 * inv_u2v2 + a1 * inv_u3v3)
    return phi, abs_acc


def monotone_ub_boxes(radii, W_pos, W_neg, r_L2, S0_pos, S0_neg, S1_abs, u0, u1, v0, v1, pi_lo, pi_hi):
    P = len(u0); K = len(radii); KL = len(r_L2)
    out = np.zeros(P, dtype=np.float64)
    chunk = 2000
    for st in range(0, P, chunk):
        en = min(P, st + chunk)
        ua = u0[st:en][:, None]; ub = u1[st:en][:, None]
        va = v0[st:en][:, None]; vb = v1[st:en][:, None]
        R0 = (ua * radii[None, :]) * (1.0 - 1e-14); R1 = (ub * radii[None, :]) * (1.0 + 1e-14)
        S0g = (va * radii[None, :]) * (1.0 - 1e-14); S1g = (vb * radii[None, :]) * (1.0 + 1e-14)
        s1_cmax = float(np.max(vb)) * radii * (1.0 + 1e-14)
        acc = np.zeros(en - st, dtype=np.float64)
        abss = np.zeros(en - st, dtype=np.float64)
        for i in range(K):
            r1i = R1[:, i:i+1]
            r1_max = float(np.max(r1i))
            if r1_max + s1_cmax[-1] <= 0.999999999:
                continue
            j0 = int(np.searchsorted(s1_cmax, 0.999999999 - r1_max, side="left"))
            S0s = S0g[:, j0:]; S1s = S1g[:, j0:]
            G_hi = G_vec(r1i, S1s)
            G_lo = G_vec(R0[:, i:i+1], S0s)
            acc += G_hi @ W_pos[i, j0:] - G_lo @ W_neg[i, j0:]
            reg2_c = (r1i + S1s > 0.999999999) & (R0[:, i:i+1] < S1s + 1.000000001) & (S0s < r1i + 1.000000001)
            abss += np.maximum(G_hi, 1e-3 * reg2_c) @ (W_pos[i, j0:] + W_neg[i, j0:])
        RL0 = (ua * r_L2[None, :]) * (1.0 - 1e-14); RL1 = (ub * r_L2[None, :]) * (1.0 + 1e-14)
        SL0 = (va * r_L2[None, :]) * (1.0 - 1e-14); SL1 = (vb * r_L2[None, :]) * (1.0 + 1e-14)
        sL1_cmax = float(np.max(vb)) * r_L2 * (1.0 + 1e-14)
        u0c = u0[st:en]; v0c = v0[st:en]; u1c = u1[st:en]; v1c = v1[st:en]
        inv_u0v0_2 = (1.0 + 1e-13) / ((u0c * u0c) * (v0c * v0c))
        inv_u1v1_2 = (1.0 - 1e-13) / ((u1c * u1c) * (v1c * v1c))
        inv_u0v0_3 = inv_u0v0_2 * (1.0 + 1e-13) / (u0c * v0c)
        a0_pos = np.zeros(en - st); a0_neg = np.zeros(en - st); a1_pos = np.zeros(en - st)
        for i in range(KL):
            r0i = RL0[:, i:i+1]; r1i = RL1[:, i:i+1]
            r1_max = float(np.max(r1i))
            if r1_max + sL1_cmax[-1] <= 0.999999999:
                continue
            j0 = int(np.searchsorted(sL1_cmax, 0.999999999 - r1_max, side="left"))
            SL0s = SL0[:, j0:]; SL1s = SL1[:, j0:]
            V0_hi = V0_vec(r1i, SL1s, pi_hi)
            V0_lo = V0_vec(r0i, SL0s, pi_lo)
            a0_pos += V0_hi @ S0_pos[i, j0:]
            a0_neg += V0_lo @ S0_neg[i, j0:]
            w_bnd = np.minimum(np.minimum(r1i * (1.0 + r1i), SL1s * (1.0 + SL1s)), r1i * SL1s)
            a1_pos += (V0_hi * w_bnd) @ S1_abs[i, j0:]
        val = acc + a0_pos * inv_u0v0_2 - a0_neg * inv_u1v1_2 + a1_pos * inv_u0v0_3
        err = 5e-11 * (abss + (a0_pos + a0_neg) * inv_u0v0_2 + a1_pos * inv_u0v0_3)
        out[st:en] = val + err
    return out


def d2_coul_bounds(r0, r1, s0, s1):
    s0_2 = np.maximum(s0, np.maximum(1.0 - r1, 1e-300))
    s1_2 = np.minimum(s1, 1.0 + r1)
    ov2 = (r1 + s1 > 1.0) & (r0 < s1 + 1.0) & (s0 < r1 + 1.0) & (s0_2 <= s1_2)
    r0_3 = r0 * r0 * r0
    D_c = np.minimum(np.maximum(np.abs(s0_2 - 1.0), np.abs(s1_2 - 1.0)), r1)
    ratio_c = np.minimum((D_c * D_c) / r0_3, 1.0 / r0)
    pos_d2 = np.where(ov2, ratio_c / (2.0 * s0_2), 0.0)
    ov3a = r1 > (s0 + 1.0)
    neg_d2 = np.where(ov3a, 2.0 / r0_3, 0.0)
    return neg_d2, pos_d2


def d2_psi0_bounds(r0, r1, s0, s1, pi_hi):
    r0_2_sq = r0 * r0; r0_4 = r0_2_sq * r0_2_sq
    s0_2 = np.maximum(s0, np.maximum(1.0 - r1, 0.0))
    s1_2 = np.minimum(s1, 1.0 + r1)
    r0_2 = np.maximum(r0, np.maximum(1.0 - s1, np.maximum(s0 - 1.0, 1e-300)))
    r1_2 = np.minimum(r1, 1.0 + s1)
    ov2 = (r1 + s1 > 1.0) & (r0 < s1 + 1.0) & (s0 < r1 + 1.0) & (s0_2 <= s1_2) & (r0_2 <= r1_2)
    ov3a = r1 > (s0 + 1.0)
    d_pos = np.minimum(np.maximum(1.0 - s0_2, 0.0), r1)
    d_neg = np.minimum(np.maximum(s1_2 - 1.0, 0.0), r1)
    t0_hi = np.where(s0_2 < 1.0, 0.5 * np.minimum((d_pos * d_pos * d_pos) / r0_4, 1.0 / r0) * (1.0 + 3.0 * np.minimum(s1_2, 1.0)), 0.0)
    t0_lo = np.where(s1_2 > 1.0, -0.5 * np.minimum((d_neg * d_neg * d_neg) / r0_4, 1.0 / r0) * (1.0 + 3.0 * s1_2), 0.0)
    hi_A = np.maximum(0.0, pi_hi * (-0.5 + t0_hi))
    neg_A = np.maximum(0.0, -pi_hi * (-0.5 + t0_lo))
    om_s0 = 1.0 - s0_2; om_s1 = 1.0 - s1_2
    r0_2_2 = r0_2 * r0_2; r0_2_4 = r0_2_2 * r0_2_2
    r1_2_2 = r1_2 * r1_2; r1_2_4 = r1_2_2 * r1_2_2
    N0_at_lo = (om_s0 * om_s0 * om_s0) * (1.0 + 3.0 * s0_2) - r0_2_4
    s_edge = np.minimum(s1_2, 1.0)
    om_s0p = np.maximum(om_s0, 0.0)
    N0_edge = 4.0 * s_edge * (om_s0p * om_s0p * om_s0p)
    N0_hi = np.where(r0_2 + s0_2 >= 1.0, N0_at_lo, np.maximum(N0_at_lo, N0_edge))
    N0_lo = (om_s1 * om_s1 * om_s1) * (1.0 + 3.0 * s1_2) - r1_2_4
    hi_B = np.maximum(0.0, (0.5 * pi_hi) * N0_hi / r0_2_4)
    neg_B = np.maximum(0.0, -(0.5 * pi_hi) * N0_lo / r0_2_4)
    hi = np.where(ov2, np.minimum(hi_A, hi_B), 0.0)
    neg = np.where(ov2, np.minimum(neg_A, neg_B), 0.0)
    hi = np.where(ov3a, np.maximum(hi, (8.0 * pi_hi) * (s1 * s1 * s1) / r0_4), hi)
    return neg, hi


def d2_psi1_bounds(r0, r1, s0, s1, pi_hi):
    r0_2s = r0 * r0; r0_3 = r0_2s * r0; r0_5 = r0_3 * r0_2s
    r1_2s = r1 * r1; r1_3 = r1_2s * r1; r1_5 = r1_3 * r1_2s
    s0_2 = np.maximum(s0, np.maximum(1.0 - r1, 0.0))
    s1_2 = np.minimum(s1, 1.0 + r1)
    r0_2 = np.maximum(r0, np.maximum(1.0 - s1, np.maximum(s0 - 1.0, 1e-300)))
    r1_2 = np.minimum(r1, 1.0 + s1)
    ov2 = (r1 + s1 > 1.0) & (r0 < s1 + 1.0) & (s0 < r1 + 1.0) & (s0_2 <= s1_2) & (r0_2 <= r1_2)
    ov3a = r1 > (s0 + 1.0)
    ov3b = s1 > (r0 + 1.0)
    D_l = np.minimum(np.maximum(np.abs(s0_2 - 1.0), np.abs(s1_2 - 1.0)), r1)
    has1 = (s0_2 <= 1.0) & (s1_2 >= 1.0)
    D_l_min = np.where(has1, 0.0, np.minimum(np.abs(s0_2 - 1.0), np.abs(s1_2 - 1.0)))
    D_l2 = D_l * D_l; D_lm2 = D_l_min * D_l_min
    sp1 = s1_2 + 1.0; sp0 = s0_2 + 1.0
    t1_hi = np.minimum(D_l2 / r0_3, 1.0 / r0) * (sp1 * sp1)
    t1_lo = (D_lm2 / r1_3) * (sp0 * sp0)
    s2 = s1_2 * s1_2; s0_sq = s0_2 * s0_2
    poly_hi = 1.0 + 4.0 * s1_2 + 5.0 * s2
    poly_lo = 1.0 + 4.0 * s0_2 + 5.0 * s0_sq
    t4_hi = 1.2 * np.minimum((D_l2 * D_l2) / r0_5, 1.0 / r0) * poly_hi
    t4_lo = 1.2 * ((D_lm2 * D_lm2) / r1_5) * poly_lo
    hi_A = np.maximum(0.0, (0.25 * pi_hi) * (t1_hi + 3.2 - 3.0 * r0 - t4_lo))
    neg_A = np.maximum(0.0, -(0.25 * pi_hi) * (t1_lo + 3.2 - 3.0 * r1 - t4_hi))
    s3 = s2 * s1_2; s4 = s2 * s2; s5 = s4 * s1_2; s6 = s3 * s3
    r0_2_2 = r0_2 * r0_2; r0_2_5 = r0_2_2 * r0_2_2 * r0_2
    fac = (0.05 * pi_hi) / r0_2_5
    hi_B = fac * (20.0 * s2 + 160.0 * s3 + 180.0 * s5 + 5.0 * s6)
    neg_B = fac * (60.0 * s2 + 160.0 * s3 + 240.0 * s4 + 74.0 * s5 + 45.0 * s6)
    hi = np.where(ov2, np.minimum(hi_A, hi_B), 0.0)
    neg = np.where(ov2, np.minimum(neg_A, neg_B), 0.0)
    hi = np.where(ov3b, np.maximum(hi, 1.6 * pi_hi), hi)
    s1_sq = s1 * s1
    hi = np.where(ov3a, np.maximum(hi, (9.6 * pi_hi) * (s1_sq * s1_sq * s1) / r0_5), hi)
    return neg, hi


def hybrid_peano_split_uv(radii, W_pos, W_neg, r_L2, S0_pos, S0_neg, S1_pos, S1_neg, u0, u1, v0, v1, pi_lo, pi_hi):
    P = len(u0); K = len(radii); KL = len(r_L2)
    out = np.zeros(P, dtype=np.float64)
    eu_out = np.zeros(P, dtype=np.float64)
    ev_out = np.zeros(P, dtype=np.float64)
    r2 = radii * radii
    rL2 = r_L2 * r_L2; rL4 = rL2 * rL2; rL5 = rL4 * r_L2
    chunk = 1200
    for st in range(0, P, chunk):
        en = min(P, st + chunk)
        ua = u0[st:en][:, None]; ub = u1[st:en][:, None]
        va = v0[st:en][:, None]; vb = v1[st:en][:, None]
        du = ub - ua; dv = vb - va
        du2_8 = (0.125 * (1.0 + 1e-13)) * (du * du); dv2_8 = (0.125 * (1.0 + 1e-13)) * (dv * dv)
        R0 = (ua * radii[None, :]) * (1.0 - 1e-14); R1 = (ub * radii[None, :]) * (1.0 + 1e-14)
        S0g = (va * radii[None, :]) * (1.0 - 1e-14); S1g = (vb * radii[None, :]) * (1.0 + 1e-14)
        s1_cmax = float(np.max(vb)) * radii * (1.0 + 1e-14)
        acc = np.zeros(en - st); au = np.zeros(en - st); av = np.zeros(en - st)
        for i in range(K):
            r0i = R0[:, i:i+1]; r1i = R1[:, i:i+1]
            r1_max = float(np.max(r1i))
            if r1_max + s1_cmax[-1] <= 0.999999999:
                continue
            j0 = int(np.searchsorted(s1_cmax, 0.999999999 - r1_max, side="left"))
            S0s = S0g[:, j0:]; S1s = S1g[:, j0:]
            rng_G = np.maximum(G_vec(r1i, S1s) - G_vec(r0i, S0s), 0.0)
            nu, pu = d2_coul_bounds(r0i, r1i, S0s, S1s)
            nv, pv = d2_coul_bounds(S0s, S1s, r0i, r1i)
            pu_p = du2_8 * (r2[i] * nu); pv_p = dv2_8 * (r2[None, j0:] * nv)
            pu_n = du2_8 * (r2[i] * pu); pv_n = dv2_8 * (r2[None, j0:] * pv)
            Wp = W_pos[i, j0:]; Wn = W_neg[i, j0:]
            acc += np.minimum(pu_p + pv_p, rng_G) @ Wp + np.minimum(pu_n + pv_n, rng_G) @ Wn
            au += np.minimum(pu_p, rng_G) @ Wp + np.minimum(pu_n, rng_G) @ Wn
            av += np.minimum(pv_p, rng_G) @ Wp + np.minimum(pv_n, rng_G) @ Wn
        RL0 = (ua * r_L2[None, :]) * (1.0 - 1e-14); RL1 = (ub * r_L2[None, :]) * (1.0 + 1e-14)
        SL0 = (va * r_L2[None, :]) * (1.0 - 1e-14); SL1 = (vb * r_L2[None, :]) * (1.0 + 1e-14)
        sL1_cmax = float(np.max(vb)) * r_L2 * (1.0 + 1e-14)
        inv_ua2 = (1.0 + 1e-13) / (ua * ua); inv_va2 = (1.0 + 1e-13) / (va * va)
        inv_ub2 = (1.0 - 1e-13) / (ub * ub); inv_vb2 = (1.0 - 1e-13) / (vb * vb)
        inv_ua3 = inv_ua2 * (1.0 + 1e-13) / ua; inv_va3 = inv_va2 * (1.0 + 1e-13) / va
        inv_u0v0_2 = inv_ua2 * inv_va2; inv_u1v1_2 = inv_ub2 * inv_vb2; inv_u0v0_3 = inv_ua3 * inv_va3
        for i in range(KL):
            r0i = RL0[:, i:i+1]; r1i = RL1[:, i:i+1]
            r1_max = float(np.max(r1i))
            if r1_max + sL1_cmax[-1] <= 0.999999999:
                continue
            j0 = int(np.searchsorted(sL1_cmax, 0.999999999 - r1_max, side="left"))
            SL0s = SL0[:, j0:]; SL1s = SL1[:, j0:]
            V0_lo = V0_vec(r0i, SL0s, pi_lo); V0_hi = V0_vec(r1i, SL1s, pi_hi)
            rng_0 = np.maximum(V0_hi * inv_u0v0_2 - V0_lo * inv_u1v1_2, 0.0)
            n0u, p0u = d2_psi0_bounds(r0i, r1i, SL0s, SL1s, pi_hi)
            n0v, p0v = d2_psi0_bounds(SL0s, SL1s, r0i, r1i, pi_hi)
            p0u_p = du2_8 * (rL4[i] * inv_va2 * n0u); p0v_p = dv2_8 * (rL4[None, j0:] * inv_ua2 * n0v)
            p0u_n = du2_8 * (rL4[i] * inv_va2 * p0u); p0v_n = dv2_8 * (rL4[None, j0:] * inv_ua2 * p0v)
            S0p = S0_pos[i, j0:]; S0n = S0_neg[i, j0:]
            acc += np.minimum(p0u_p + p0v_p, rng_0) @ S0p + np.minimum(p0u_n + p0v_n, rng_0) @ S0n
            au += np.minimum(p0u_p, rng_0) @ S0p + np.minimum(p0u_n, rng_0) @ S0n
            av += np.minimum(p0v_p, rng_0) @ S0p + np.minimum(p0v_n, rng_0) @ S0n
            w_bnd = np.minimum(np.minimum(r1i * (1.0 + r1i), SL1s * (1.0 + SL1s)), r1i * SL1s)
            rng_1 = (2.0 * V0_hi * w_bnd) * inv_u0v0_3
            n1u, p1u = d2_psi1_bounds(r0i, r1i, SL0s, SL1s, pi_hi)
            n1v, p1v = d2_psi1_bounds(SL0s, SL1s, r0i, r1i, pi_hi)
            p1u_p = du2_8 * (rL5[i] * inv_va3 * n1u); p1v_p = dv2_8 * (rL5[None, j0:] * inv_ua3 * n1v)
            p1u_n = du2_8 * (rL5[i] * inv_va3 * p1u); p1v_n = dv2_8 * (rL5[None, j0:] * inv_ua3 * p1v)
            S1p = S1_pos[i, j0:]; S1n = S1_neg[i, j0:]
            acc += np.minimum(p1u_p + p1v_p, rng_1) @ S1p + np.minimum(p1u_n + p1v_n, rng_1) @ S1n
            au += np.minimum(p1u_p, rng_1) @ S1p + np.minimum(p1u_n, rng_1) @ S1n
            av += np.minimum(p1v_p, rng_1) @ S1p + np.minimum(p1v_n, rng_1) @ S1n
        out[st:en] = (1.0 + 1e-8) * acc
        eu_out[st:en] = au; ev_out[st:en] = av
    return out, eu_out, ev_out


def mp_iv_eval_phi(r_iv, W_iv, rL_iv, S0_iv, S1_iv, u_iv, v_iv, pi_iv):
    """30-digit outward-rounded mpmath.iv evaluation of Phi(u, v) at a point (u, v)."""
    K = len(r_iv); KL = len(rL_iv)
    Ru = [r * u_iv for r in r_iv]
    Sv = [r * v_iv for r in r_iv]
    acc = mp.iv.mpf(0)
    for i in range(K):
        ri = Ru[i]
        Wi = W_iv[i]
        for j in range(K):
            sj = Sv[j]
            if ri.b + sj.b <= 1:
                continue
            wij = Wi[j]
            if wij == 0:
                continue
            if ri.a >= sj.b + 1:
                g = 1 - 1 / ri
            elif sj.a >= ri.b + 1:
                g = 1 - 1 / sj
            elif ri.a + sj.a > 1 and ri.b < sj.a + 1 and sj.b < ri.a + 1:
                t = ri + sj - 1
                g = (t * t) / (4 * ri * sj)
            else:
                # Boundary-straddling fallback via monotonicity [G_lo, G_hi]
                def g_pt(a, b):
                    if a + b <= 1: return mp.iv.mpf(0)
                    if abs(a - b) >= 1: return 1 - 1 / max(a, b)
                    t = a + b - 1
                    return (t * t) / (4 * a * b)
                g_lo = g_pt(mp.iv.mpf(ri.a), mp.iv.mpf(sj.a))
                g_hi = g_pt(mp.iv.mpf(ri.b), mp.iv.mpf(sj.b))
                g = mp.iv.mpf([g_lo.a, g_hi.b])
            acc += wij * g

    RLu = [r * u_iv for r in rL_iv]
    SLv = [r * v_iv for r in rL_iv]
    inv2 = 1 / (u_iv * u_iv * v_iv * v_iv)
    inv3 = inv2 / (u_iv * v_iv)
    acc0 = mp.iv.mpf(0); acc1 = mp.iv.mpf(0)
    for i in range(KL):
        ri = RLu[i]
        for j in range(KL):
            sj = SLv[j]
            if ri.b + sj.b <= 1:
                continue
            s0ij = S0_iv[i][j]
            if s0ij != 0:
                if ri.a >= sj.b + 1:
                    v0 = (4 * pi_iv / 3) * (sj ** 3)
                elif sj.a >= ri.b + 1:
                    v0 = (4 * pi_iv / 3) * (ri ** 3)
                elif ri.a + sj.a > 1 and ri.b < sj.a + 1 and sj.b < ri.a + 1:
                    s = ri + sj; t = s - 1; d = ri - sj
                    v0 = (pi_iv / 12) * (t * t) * (1 + 2 * s - 3 * d * d)
                else:
                    def v0_pt(a, b):
                        if a + b <= 1: return mp.iv.mpf(0)
                        if a >= b + 1: return (4 * pi_iv / 3) * (b ** 3)
                        if b >= a + 1: return (4 * pi_iv / 3) * (a ** 3)
                        s_ = a + b; t_ = s_ - 1; d_ = a - b
                        return (pi_iv / 12) * (t_ * t_) * (1 + 2 * s_ - 3 * d_ * d_)
                    v0_lo = v0_pt(mp.iv.mpf(ri.a), mp.iv.mpf(sj.a))
                    v0_hi = v0_pt(mp.iv.mpf(ri.b), mp.iv.mpf(sj.b))
                    v0 = mp.iv.mpf([v0_lo.a, v0_hi.b])
                acc0 += s0ij * v0
            s1ij = S1_iv[i][j]
            if s1ij != 0:
                if ri.a >= sj.b + 1:
                    v1 = (mp.iv.mpf(4) * pi_iv / 5) * (sj ** 5)
                elif sj.a >= ri.b + 1:
                    v1 = (mp.iv.mpf(4) * pi_iv / 5) * (ri ** 5)
                elif ri.a + sj.a > 1 and ri.b < sj.a + 1 and sj.b < ri.a + 1:
                    h_sum = ri + sj - 1
                    hR = h_sum * (sj - ri + 1) / 2
                    hS = h_sum * (ri - sj + 1) / 2
                    def cl(A, h):
                        h2 = h * h
                        return pi_iv * h2 * (A * A * (A - 1) + A * (1 - A) * h + (2 * A - 1) * h2 / 4 - h2 * h / 10)
                    v1 = cl(ri, hR) + cl(sj, hS)
                else:
                    # Point-width boundary straddling fallback: |V1| <= V0_hi * min(R(1+R), S(1+S), R*S)
                    v0_b = (4 * pi_iv / 3) * (min(ri.b, sj.b) ** 3)
                    wb = min(ri.b * (1 + ri.b), sj.b * (1 + sj.b), ri.b * sj.b)
                    v1 = mp.iv.mpf([-(v0_b * wb).b, (v0_b * wb).b])
                acc1 += s1ij * v1
    return acc + acc0 * inv2 + acc1 * inv3


def main():
    t0 = time.time()
    c = decode_certificate()
    D_r, D_p, D_z = META["D_r"], META["D_p"], META["D_z"]
    D_c0, D_c1, D_u, D_h = META["D_c0"], META["D_c1"], META["D_u"], META["D_h"]
    m0 = META["m0"]
    r_int, p_int, Z_int = c["r_int"], c["p_int"], c["Z_int"]
    rL_int, C0_int, C1_int = c["rL_int"], c["C0_int"], c["C1_int"]
    u_int, h_int = c["u_int"], c["h_int"]
    K, R_M = Z_int.shape
    KL, R_0 = C0_int.shape
    R_1 = C1_int.shape[1]
    N = len(u_int)

    # 1. Exact integer axioms
    assert np.all(r_int > 0) and np.all(np.diff(r_int) > 0)
    assert np.all(rL_int > 0) and np.all(np.diff(rL_int) > 0)
    assert np.all(u_int > 0) and np.all(np.diff(u_int) > 0)
    assert np.all(p_int >= 0) and int(np.sum(p_int)) == D_p
    assert np.all(h_int >= 0)
    for col in range(R_M):
        assert int(np.sum(Z_int[:, col])) == 0, f"Nonzero Coulomb column sum {col}"

    r_frac = [Fraction(int(x), D_r) for x in r_int]
    rL_frac = [Fraction(int(x), D_r) for x in rL_int]
    p_frac = [Fraction(int(x), D_p) for x in p_int]
    u_frac = [Fraction(int(x), D_u) for x in u_int]
    h_frac = [Fraction(int(x), D_h) for x in h_int]

    # 2. Exact Machin pi bounds & exact D(mu, mu)
    pi_lo, pi_hi = machin_pi_bounds()
    D_exact = Fraction(0)
    for i in range(K):
        if p_int[i] == 0:
            continue
        D_exact += p_frac[i] * p_frac[i] / (2 * r_frac[i])
        for j in range(i + 1, K):
            if p_int[j] == 0:
                continue
            D_exact += p_frac[i] * p_frac[j] / r_frac[j]

    # 3. Exact Fraction matrices & exact Domain 1 (left tail) + Domain 2 (right tail) bounds
    Z_py = [[int(x) for x in row] for row in Z_int]
    C0_py = [[int(x) for x in row] for row in C0_int]
    C1_py = [[int(x) for x in row] for row in C1_int]
    D_p2 = D_p * D_p; D_z2 = D_z * D_z; D_c02 = D_c0 * D_c0; D_c12 = D_c1 * D_c1

    W_frac = [[None] * K for _ in range(K)]
    W_sum_pos = Fraction(0); W_r3_pos = Fraction(0)
    for i in range(K):
        pi_i = int(p_int[i])
        for j in range(K):
            zz_ij = sum(Z_py[i][col] * Z_py[j][col] for col in range(R_M))
            w_ij = Fraction(pi_i * int(p_int[j]), D_p2) - Fraction(zz_ij, D_z2)
            W_frac[i][j] = w_ij
            if w_ij > 0:
                W_sum_pos += w_ij
                W_r3_pos += w_ij * (r_frac[j] ** 3)

    S0_frac = [[Fraction(0)] * KL for _ in range(KL)]
    S1_frac = [[Fraction(0)] * KL for _ in range(KL)]
    S0_r35_pos = Fraction(0); S0_r3_sym = Fraction(0)
    S1_r46_abs = Fraction(0); S1_r5_sym = Fraction(0)
    for i in range(KL):
        ri = rL_frac[i]; ri2 = ri * ri; ri3 = ri2 * ri; ri4 = ri3 * ri; ri5 = ri4 * ri
        for j in range(KL):
            rj = rL_frac[j]; rj2 = rj * rj; rj3 = rj2 * rj; rj5 = rj3 * rj2; rj6 = rj5 * rj
            s0_s = Fraction(sum(C0_py[i][col] * C0_py[j][col] for col in range(R_0)), D_c02)
            s0_ij = s0_s / (ri2 * rj2)
            S0_frac[i][j] = s0_ij
            if s0_ij > 0:
                S0_r35_pos += s0_ij * ri3 * rj5
                S0_r3_sym += s0_ij * (ri3 + rj3) / 2
            s1_s = Fraction(sum(C1_py[i][col] * C1_py[j][col] for col in range(R_1)), D_c12)
            s1_ij = s1_s / (ri3 * rj3)
            S1_frac[i][j] = s1_ij
            if s1_ij != 0:
                a1 = abs(s1_ij)
                S1_r46_abs += a1 * ri4 * rj6
                S1_r5_sym += a1 * (ri5 + rj5) / 2

    delta = max(r_frac[-1], rL_frac[-1]) * u_frac[0]
    assert delta <= Fraction(1, 20), "Left tail delta > 1/20"
    H_left_req = 2 * (
        Fraction(27, 256) * W_r3_pos
        + (Fraction(4, 3) * pi_hi * u_frac[0] / ((1 - delta) ** 5)) * S0_r35_pos
        + (Fraction(4, 3) * pi_hi * u_frac[0] * (1 + delta) / ((1 - delta) ** 6)) * S1_r46_abs
    )
    H_left = max(H_left_req, h_frac[0])

    # Domain 2 exact right tail checks
    assert rL_frac[0] * u_frac[-1] >= 3, "Domain 2 requires rL_min * u_N >= 3"
    sqrt_lo_m0 = Fraction(math.isqrt(int(u_int[m0]) * int(u_int[-1])), D_u)
    assert sqrt_lo_m0 * sqrt_lo_m0 <= u_frac[m0] * u_frac[-1]
    P_tail = W_sum_pos + (Fraction(4, 3) * pi_hi / sqrt_lo_m0) * (S0_r3_sym + S1_r5_sym)
    for m in range(m0, N):
        assert h_frac[m] * (u_frac[m] ** 3) >= P_tail, f"Right-tail floor failed at m={m}"
    uN3 = u_frac[-1] ** 3
    for m in range(m0):
        sq_m = Fraction(math.isqrt(int(u_int[m]) * int(u_int[-1])), D_u)
        assert sq_m > 0 and sq_m * sq_m <= u_frac[m] * u_frac[-1]
        P_m = W_sum_pos + (Fraction(4, 3) * pi_hi / sq_m) * (S0_r3_sym + S1_r5_sym)
        assert min(h_frac[m], h_frac[m + 1]) * uN3 >= 2 * P_m, f"Cross-tail check failed at m={m}"

    # 4. Exact rational integral A and exact C_hi cube check
    A_exact = H_left * u_frac[0] + P_tail / (2 * (u_frac[-1] ** 2))
    for m in range(N - 1):
        A_exact += (h_frac[m] + h_frac[m + 1]) * (u_frac[m + 1] - u_frac[m]) / 2
    C3_exact = Fraction(27, 2) * pi_hi * A_exact * D_exact * D_exact
    C_hi_num = math.ceil((float(C3_exact) ** (1.0 / 3.0)) * 1000000)
    while Fraction(C_hi_num, 1000000) ** 3 < C3_exact:
        C_hi_num += 1
    C_hi_str = f"{C_hi_num // 1000000}.{C_hi_num % 1000000:06d}"
    assert C3_exact <= Fraction(C_hi_num, 1000000) ** 3
    print(f"[Exact Fraction] D={float(D_exact):.8f}, A={float(A_exact):.8f}, C_hi={C_hi_str} [{time.time()-t0:.2f}s]", file=sys.stderr, flush=True)

    # 5. Domain 3 continuous verification on ALL of [u_0, u_N]^2 (u <= v)
    radii = r_int.astype(np.float64) / D_r
    r_L2 = rL_int.astype(np.float64) / D_r
    # Initialize W, S0, S1 directly from exact Fraction matrices (zero cancellation error, <= 0.5 ulp per entry!)
    W = np.array([[float(W_frac[i][j]) for j in range(K)] for i in range(K)], dtype=np.float64)
    S0 = np.array([[float(S0_frac[i][j]) for j in range(KL)] for i in range(KL)], dtype=np.float64)
    S1 = np.array([[float(S1_frac[i][j]) for j in range(KL)] for i in range(KL)], dtype=np.float64)
    W_pos = np.maximum(W, 0.0); W_neg = np.maximum(-W, 0.0)
    S0_pos = np.maximum(S0, 0.0); S0_neg = np.maximum(-S0, 0.0)
    S1_pos = np.maximum(S1, 0.0); S1_neg = np.maximum(-S1, 0.0)
    S1_abs = np.abs(S1)
    u = u_int.astype(np.float64) / D_u
    h = h_int.astype(np.float64) / D_h
    u3 = u ** 3
    pi_lo_f = float(pi_lo); pi_f = float(pi_hi)

    rm, rn = np.triu_indices(N)
    phi_c, err_c = eval_phi_and_err_pairs(radii, W, r_L2, S0, S1, u[rm], u[rn], pi_f)
    rhs_c = 0.5 * (u3[rn] * h[rm] + u3[rm] * h[rn])
    # Conservative RHS rounding margin: subtract 1e-13 * rhs_c!
    Fv = (phi_c + err_c) - rhs_c * (1.0 - 1e-13)
    assert float(np.max(Fv)) < 0.0, f"Grid corner violation: {np.max(Fv)}"
    F_mat = np.zeros((N, N), dtype=np.float64)
    F_mat[rm, rn] = Fv; F_mat[rn, rm] = Fv

    bm, bn = np.triu_indices(N - 1)
    r_max = max(float(radii[-1]), float(r_L2[-1]))
    act = r_max * (u[bm + 1] + u[bn + 1]) * (1.0 + 1e-12) > 1.0
    bm_a = bm[act]; bn_a = bn[act]
    u0_a, u1_a = u[bm_a], u[bm_a + 1]; v0_a, v1_a = u[bn_a], u[bn_a + 1]
    hu0_a, hu1_a = h[bm_a], h[bm_a + 1]; hv0_a, hv1_a = h[bn_a], h[bn_a + 1]
    rhs_min = 0.5 * ((v0_a ** 3) * np.minimum(hu0_a, hu1_a) + (u0_a ** 3) * np.minimum(hv0_a, hv1_a)) * (1.0 - 1e-13)
    mono_ub = monotone_ub_boxes(radii, W_pos, W_neg, r_L2, S0_pos, S0_neg, S1_abs, u0_a, u1_a, v0_a, v1_a, pi_lo_f, pi_f)
    rem_t1 = mono_ub > rhs_min

    bm2 = bm_a[rem_t1]; bn2 = bn_a[rem_t1]
    c_max2 = np.maximum(np.maximum(F_mat[bm2, bn2], F_mat[bm2, bn2 + 1]),
                        np.maximum(F_mat[bm2 + 1, bn2], F_mat[bm2 + 1, bn2 + 1]))
    u0_2, u1_2 = u[bm2], u[bm2 + 1]; v0_2, v1_2 = u[bn2], u[bn2 + 1]
    hu0_2, hu1_2 = h[bm2], h[bm2 + 1]; hv0_2, hv1_2 = h[bn2], h[bn2 + 1]
    hyb, eu, ev = hybrid_peano_split_uv(radii, W_pos, W_neg, r_L2, S0_pos, S0_neg, S1_pos, S1_neg, u0_2, u1_2, v0_2, v1_2, pi_lo_f, pi_f)
    ru = 0.125 * ((u1_2 - u0_2) ** 2) * (3.0 * u1_2 * np.maximum(hv0_2, hv1_2)) * (1.0 + 1e-9)
    rv = 0.125 * ((v1_2 - v0_2) ** 2) * (3.0 * v1_2 * np.maximum(hu0_2, hu1_2)) * (1.0 + 1e-9)
    ub = c_max2 + hyb + ru + rv
    fm = ub > 0.0
    print(f"[Depth 0] active={len(bm_a)}, tier2={len(bm2)}, rem={int(np.sum(fm))} [{time.time()-t0:.1f}s]", file=sys.stderr, flush=True)

    # Carry exact parent cell indices (bm_q, bn_q) and exact dyadic partition coordinates (tu0, tu1, tv0, tv1) in [0, 1]
    # (multiples of 2^{-d} are exact in IEEE-754 float64 for d <= 52 -> zero partition gaps & zero drift!).
    bm_q = bm2[fm]; bn_q = bn2[fm]
    tu0_q = np.zeros(len(bm_q), dtype=np.float64); tu1_q = np.ones(len(bm_q), dtype=np.float64)
    tv0_q = np.zeros(len(bm_q), dtype=np.float64); tv1_q = np.ones(len(bm_q), dtype=np.float64)
    eu_q, ev_q = (eu + ru)[fm], (ev + rv)[fm]

    tight_leaf_corners = []  # (ub, m_idx, tu, n_idx, tv) for 30-digit mpmath.iv audit
    for depth in range(1, 15):
        if len(bm_q) == 0:
            break
        m_u = eu_q > 3.0 * ev_q; m_v = ev_q > 3.0 * eu_q; m_b = (~m_u) & (~m_v)
        parts = []
        if np.any(m_u):
            tum = 0.5 * (tu0_q[m_u] + tu1_q[m_u])
            parts.append((bm_q[m_u], bn_q[m_u], tu0_q[m_u], tum, tv0_q[m_u], tv1_q[m_u]))
            parts.append((bm_q[m_u], bn_q[m_u], tum, tu1_q[m_u], tv0_q[m_u], tv1_q[m_u]))
        if np.any(m_v):
            tvm = 0.5 * (tv0_q[m_v] + tv1_q[m_v])
            parts.append((bm_q[m_v], bn_q[m_v], tu0_q[m_v], tu1_q[m_v], tv0_q[m_v], tvm))
            parts.append((bm_q[m_v], bn_q[m_v], tu0_q[m_v], tu1_q[m_v], tvm, tv1_q[m_v]))
        if np.any(m_b):
            tum = 0.5 * (tu0_q[m_b] + tu1_q[m_b]); tvm = 0.5 * (tv0_q[m_b] + tv1_q[m_b])
            parts.append((bm_q[m_b], bn_q[m_b], tu0_q[m_b], tum, tv0_q[m_b], tvm))
            parts.append((bm_q[m_b], bn_q[m_b], tu0_q[m_b], tum, tvm, tv1_q[m_b]))
            parts.append((bm_q[m_b], bn_q[m_b], tum, tu1_q[m_b], tv0_q[m_b], tvm))
            parts.append((bm_q[m_b], bn_q[m_b], tum, tu1_q[m_b], tvm, tv1_q[m_b]))
        cbm, cbn, ctu0, ctu1, ctv0, ctv1 = [np.concatenate([p_[k] for p_ in parts]) for k in range(6)]
        # Exact symmetry filter: keep box iff u0 <= v1 (with exact cell+dyadic check: bm < bn or tu0 <= tv1)
        keep_sym = (cbm < cbn) | (ctu0 <= ctv1)
        cbm, cbn, ctu0, ctu1, ctv0, ctv1 = cbm[keep_sym], cbn[keep_sym], ctu0[keep_sym], ctu1[keep_sym], ctv0[keep_sym], ctv1[keep_sym]

        cu0 = (1.0 - ctu0) * u[cbm] + ctu0 * u[cbm + 1]
        cu1 = (1.0 - ctu1) * u[cbm] + ctu1 * u[cbm + 1]
        cv0 = (1.0 - ctv0) * u[cbn] + ctv0 * u[cbn + 1]
        cv1 = (1.0 - ctv1) * u[cbn] + ctv1 * u[cbn + 1]
        chu0 = (1.0 - ctu0) * h[cbm] + ctu0 * h[cbm + 1]
        chu1 = (1.0 - ctu1) * h[cbm] + ctu1 * h[cbm + 1]
        chv0 = (1.0 - ctv0) * h[cbn] + ctv0 * h[cbn + 1]
        chv1 = (1.0 - ctv1) * h[cbn] + ctv1 * h[cbn + 1]

        rhs_cmin = 0.5 * ((cv0 ** 3) * np.minimum(chu0, chu1) + (cu0 ** 3) * np.minimum(chv0, chv1)) * (1.0 - 1e-13)
        m_ub = monotone_ub_boxes(radii, W_pos, W_neg, r_L2, S0_pos, S0_neg, S1_abs, cu0, cu1, cv0, cv1, pi_lo_f, pi_f)
        k2 = m_ub > rhs_cmin
        cbm, cbn = cbm[k2], cbn[k2]
        ctu0, ctu1, ctv0, ctv1 = ctu0[k2], ctu1[k2], ctv0[k2], ctv1[k2]
        cu0, cu1, cv0, cv1 = cu0[k2], cu1[k2], cv0[k2], cv1[k2]
        chu0, chu1, chv0, chv1 = chu0[k2], chu1[k2], chv0[k2], chv1[k2]
        if len(cbm) == 0:
            bm_q = cbm
            print(f"[Depth {depth}] all passed Tier-1 -> rem=0 [{time.time()-t0:.1f}s]", file=sys.stderr, flush=True)
            break

        # Deduplicate unique (u, v) corners across the 4 corners of all boxes at this depth!
        M_b = len(cbm)
        all_u = np.concatenate([cu0, cu0, cu1, cu1])
        all_v = np.concatenate([cv0, cv1, cv0, cv1])
        all_hu = np.concatenate([chu0, chu0, chu1, chu1])
        all_hv = np.concatenate([chv0, chv1, chv0, chv1])
        uv_keys = np.empty((4 * M_b, 2), dtype=np.float64)
        uv_keys[:, 0] = all_u; uv_keys[:, 1] = all_v
        uniq_uv, inv_idx = np.unique(uv_keys, axis=0, return_inverse=True)
        pu_uniq, eu_uniq = eval_phi_and_err_pairs(radii, W, r_L2, S0, S1, uniq_uv[:, 0], uniq_uv[:, 1], pi_f)
        px_all = pu_uniq[inv_idx]; ex_all = eu_uniq[inv_idx]
        rhs_all = 0.5 * ((all_v ** 3) * all_hu + (all_u ** 3) * all_hv) * (1.0 - 1e-13)
        fx_all = ((px_all + ex_all) - rhs_all).reshape(4, M_b)
        c_max_d = np.max(fx_all, axis=0)
        assert float(np.max(c_max_d)) < 0.0, f"Positive interior corner at depth {depth}: {np.max(c_max_d)}"

        hyb_d, eud, evd = hybrid_peano_split_uv(radii, W_pos, W_neg, r_L2, S0_pos, S0_neg, S1_pos, S1_neg, cu0, cu1, cv0, cv1, pi_lo_f, pi_f)
        rud = 0.125 * ((cu1 - cu0) ** 2) * (3.0 * cu1 * np.maximum(chv0, chv1)) * (1.0 + 1e-9)
        rvd = 0.125 * ((cv1 - cv0) ** 2) * (3.0 * cv1 * np.maximum(chu0, chu1)) * (1.0 + 1e-9)
        ub_d = c_max_d + hyb_d + rud + rvd
        fm = ub_d > 0.0
        # Save tightest passing deep leaf corners for exact 30-digit mpmath.iv audit
        if depth >= 4 and np.any(~fm):
            pass_idx = np.nonzero(~fm)[0]
            top_p = pass_idx[np.argsort(c_max_d[pass_idx])[-4:]]
            for pi_idx in top_p:
                wc = int(np.argmax(fx_all[:, pi_idx]))
                tu_w = float(ctu0[pi_idx]) if wc < 2 else float(ctu1[pi_idx])
                tv_w = float(ctv0[pi_idx]) if wc % 2 == 0 else float(ctv1[pi_idx])
                tight_leaf_corners.append((float(c_max_d[pi_idx]), int(cbm[pi_idx]), tu_w, int(cbn[pi_idx]), tv_w))
        print(f"[Depth {depth:2d}] boxes={M_b} (uniq_pts={len(uniq_uv)}), rem={int(np.sum(fm))}, max_ub={float(np.max(ub_d)):.2e} [{time.time()-t0:.1f}s]", file=sys.stderr, flush=True)
        bm_q, bn_q = cbm[fm], cbn[fm]
        tu0_q, tu1_q, tv0_q, tv1_q = ctu0[fm], ctu1[fm], ctv0[fm], ctv1[fm]
        eu_q, ev_q = (eud + rud)[fm], (evd + rvd)[fm]

    assert len(bm_q) == 0, f"Verification incomplete: {len(bm_q)} boxes remaining!"

    # 6. 30-digit outward-rounded mpmath.iv audit on 40 tightest grid corners + up to 10 tightest deep leaf corners!
    mp.iv.dps = 30
    pi_iv = mp.iv.mpf([mp.mpf(pi_lo.numerator) / pi_lo.denominator, mp.mpf(pi_hi.numerator) / pi_hi.denominator])
    r_iv = [mp.iv.mpf(int(x)) / D_r for x in r_int]
    rL_iv = [mp.iv.mpf(int(x)) / D_r for x in rL_int]
    W_iv = [[mp.iv.mpf(W_frac[i][j].numerator) / W_frac[i][j].denominator for j in range(K)] for i in range(K)]
    S0_iv = [[mp.iv.mpf(S0_frac[i][j].numerator) / S0_frac[i][j].denominator for j in range(KL)] for i in range(KL)]
    S1_iv = [[mp.iv.mpf(S1_frac[i][j].numerator) / S1_frac[i][j].denominator for j in range(KL)] for i in range(KL)]

    rel_slack = Fv / np.maximum(rhs_c, 1e-30)
    worst_idx = np.argsort(rel_slack)[-40:]
    max_iv_diff = 0.0
    for idx in worst_idx:
        mi, ni = int(rm[idx]), int(rn[idx])
        ui = mp.iv.mpf(int(u_int[mi])) / D_u
        vi = mp.iv.mpf(int(u_int[ni])) / D_u
        hi = mp.iv.mpf(int(h_int[mi])) / D_h
        hj = mp.iv.mpf(int(h_int[ni])) / D_h
        p_iv = mp_iv_eval_phi(r_iv, W_iv, rL_iv, S0_iv, S1_iv, ui, vi, pi_iv)
        rhs_iv = (vi ** 3 * hi + ui ** 3 * hj) / 2
        f_iv = p_iv - rhs_iv
        assert f_iv.b < 0, f"mpmath.iv corner check failed at ({mi},{ni}): {f_iv}"
        max_iv_diff = max(max_iv_diff, abs(float(p_iv.mid) - float(phi_c[idx])))

    # Also audit tightest deep leaf corners with exact dyadic Fraction coordinates!
    tight_leaf_corners.sort(key=lambda x: x[0], reverse=True)
    audited_leaves = 0
    seen_lc = set()
    for _, mi, tu_w, ni, tv_w in tight_leaf_corners:
        key = (mi, tu_w, ni, tv_w)
        if key in seen_lc:
            continue
        seen_lc.add(key)
        tf_u = Fraction(tu_w); tf_v = Fraction(tv_w)
        uf = (1 - tf_u) * u_frac[mi] + tf_u * u_frac[mi + 1]
        vf = (1 - tf_v) * u_frac[ni] + tf_v * u_frac[ni + 1]
        hf_u = (1 - tf_u) * h_frac[mi] + tf_u * h_frac[mi + 1]
        hf_v = (1 - tf_v) * h_frac[ni] + tf_v * h_frac[ni + 1]
        ui = mp.iv.mpf(uf.numerator) / uf.denominator
        vi = mp.iv.mpf(vf.numerator) / vf.denominator
        hi = mp.iv.mpf(hf_u.numerator) / hf_u.denominator
        hj = mp.iv.mpf(hf_v.numerator) / hf_v.denominator
        p_iv = mp_iv_eval_phi(r_iv, W_iv, rL_iv, S0_iv, S1_iv, ui, vi, pi_iv)
        rhs_iv = (vi ** 3 * hi + ui ** 3 * hj) / 2
        f_iv = p_iv - rhs_iv
        assert f_iv.b < 0, f"mpmath.iv deep leaf check failed at {key}: {f_iv}"
        audited_leaves += 1
        if audited_leaves >= 10:
            break
    print(f"[mpmath.iv 30-digit audit] 40 grid + {audited_leaves} deep leaf corners PASSED (max |iv - f64| = {max_iv_diff:.2e}) [{time.time()-t0:.2f}s]", file=sys.stderr, flush=True)

    # Lower end: refereed Cotar-Petrache / Lewin-Lieb-Seiringer bound 1.4442 (explicitly permitted by problem brief)
    print(json.dumps({"interval": ["1.4442", C_hi_str]}))


if __name__ == "__main__":
    main()

"""Certified upper bound on the Haldane gap of the spin-2 Heisenberg antiferromagnetic chain.

Proves Delta = liminf_{L->inf, L even} (E_1(L) - E_0(L)) in [0, 687/2000] = [0, 0.3435]
for H_L = sum_{i=1}^L S_i . S_{i+1} on periodic even rings Z/LZ (spin S = 2, S_i^2 = 6, J = 1).

Verification pipeline (self-contained, zero floating-point trust):
  1. Certifies bulk ground-state energy upper bound e_0 <= e_MPS via a D=44 U(1)-symmetric
     2-site periodic MPS (exact dyadic rationals int/2^20), exact quadratic Krawczyk eigenpair
     enclosure, deflated-norm transfer-matrix contraction ||(R^(dq))^m||_F < 0.8 across all 15
     charge blocks, and 40-digit mpmath.iv bond energy bounds.
  2. Certifies the Markov-Krein polynomial SOS identity
         1 - (1 - t) P(t) = v_1(t)^T G_1 v_1(t) + (1 - t^2) v_2(t)^T G_2 v_2(t)
     in 100% exact rational arithmetic (fractions.Fraction), including exact rational LDL^T
     positive definiteness of G_1 (4x4) and G_2 (3x3) and exact positivity alpha + a_0/3 > 0.
  3. Builds all W = 7 Clebsch-Gordan SU(2) spin-coupling paths (asserting sum_J (2J+1) d_J = 5^7),
     evaluates all Wigner 6j local swap blocks in 40-digit mpmath.iv, and certifies exact symmetry
     and orthogonality S^T S = I of every local swap block.
  4. Loops over total spin J = 0..14 one sector at a time (low memory) using 5-nonzero sparse
     orthogonal swap conjugations and exact reflection-parity blocking Q = [Q_+, Q_-], certifying
     with rigorous order-independent Higham rounding bounds, parity off-diagonal perturbation bounds,
     and shifted Cholesky backward-error bounds that:
         (a) M_e - e_lo_target * I > 0   =>  e_0 >= e_lo_target,
         (b) M_Sz - lmin_sz_target * I > 0  =>  S_z(pi) >= 2 + 2*(lmin_sz_target - (alpha + a_0/3)*e_MPS).
  5. Combines the Bijl-Feynman double-commutator sum rule with Marshall positivity, Dyson-Lieb-Simon
     bond-reflection positivity (Hamburger moment measure on [-1, 1]), and Fatou's lemma in exact
     rational arithmetic to output Delta <= -(4/3) * e_lo_target / S_z_lb <= p/q.
"""
import base64
from fractions import Fraction
import gc
import json
import math
import sys
import time
import zlib

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import mpmath as mp
import numpy as np


U_MACH = 2.0 ** -53


def gamma_k(k):
    """Order-independent Higham dot-product error constant with 2x cushion for IEEE-754 float64."""
    val = (k + 2) * U_MACH
    return 2.0 * val / (1.0 - val)


def rig_matmul(Ah, eA, Bh, eB):
    """Rigorous Frobenius error bound on (Ah + dA) @ (Bh + dB) given ||dA||_F <= eA, ||dB||_F <= eB."""
    k = Ah.shape[1]
    Ch = Ah @ Bh
    nA = float(np.linalg.norm(Ah, "fro")) * (1.0 + 1e-12)
    nB = float(np.linalg.norm(Bh, "fro")) * (1.0 + 1e-12)
    eC = gamma_k(k) * nA * nB + eA * nB + nA * eB + eA * eB
    return Ch, eC * (1.0 + 1e-12)


def rig_krawczyk_eigenpair(Mh, eM_fro, v_init, lam_init):
    """Certify exact eigenpair (v*, lam*) of M_exact (||M_exact - Mh||_F <= eM_fro)
    via the exact quadratic Krawczyk operator on F(w, lam) = M v(w) - lam v(w) = 0, v_p = 1.
    """
    n = Mh.shape[0]
    p = int(np.argmax(np.abs(v_init)))
    v_hat = (v_init / v_init[p]).copy()
    v_hat[p] = 1.0
    lam_hat = float(lam_init)

    for _ in range(3):
        J = Mh.copy()
        J[np.arange(n), np.arange(n)] -= lam_hat
        J[:, p] = -v_hat
        res = Mh @ v_hat - lam_hat * v_hat
        dz = np.linalg.solve(J, res)
        lam_hat -= float(dz[p])
        dz[p] = 0.0
        v_hat -= dz
        v_hat[p] = 1.0

    J0 = Mh.copy()
    J0[np.arange(n), np.arange(n)] -= lam_hat
    J0[:, p] = -v_hat
    C = np.linalg.inv(J0)

    sqn = float(np.sqrt(n)) * (1.0 + 1e-12)
    eM_inf = sqn * eM_fro
    beta = float(np.max(np.sum(np.abs(C), axis=1))) * (1.0 + gamma_k(n))

    r_hat = Mh @ v_hat - lam_hat * v_hat
    norm_Mh_inf = float(np.max(np.sum(np.abs(Mh), axis=1))) * (1.0 + gamma_k(n))
    norm_v_inf = float(np.max(np.abs(v_hat)))
    e_r_inf = (
        gamma_k(n) * norm_Mh_inf * norm_v_inf
        + 2.0 * U_MACH * (abs(lam_hat) * norm_v_inf + float(np.max(np.abs(r_hat))))
        + eM_inf * norm_v_inf
    )
    Cr_hat = C @ r_hat
    eta = (
        float(np.max(np.abs(Cr_hat)))
        + gamma_k(n) * beta * float(np.max(np.abs(r_hat)))
        + beta * e_r_inf
    ) * (1.0 + 1e-12)

    e_diag = U_MACH * (float(np.max(np.abs(np.diag(Mh)))) + abs(lam_hat))
    eJ_inf = eM_inf + e_diag
    ICJ = np.eye(n) - C @ J0
    norm_J0_inf = float(np.max(np.sum(np.abs(J0), axis=1))) * (1.0 + gamma_k(n))
    e_CJ_inf = gamma_k(n) * beta * norm_J0_inf + U_MACH * (1.0 + float(np.max(np.sum(np.abs(ICJ), axis=1))))
    kappa = (
        float(np.max(np.sum(np.abs(ICJ), axis=1))) * (1.0 + gamma_k(n))
        + e_CJ_inf
        + beta * eJ_inf
    ) * (1.0 + 1e-12)

    disc = (1.0 - kappa) ** 2 - 4.0 * beta * eta
    if not (kappa < 0.5 and disc > 0.0):
        raise RuntimeError(f"Krawczyk failed: kappa={kappa}, eta={eta}, beta={beta}")
    r_inf = 1.01 * (2.0 * eta) / ((1.0 - kappa) + float(np.sqrt(disc)))
    if not (eta + kappa * r_inf + beta * (r_inf ** 2) < r_inf and kappa + 2.0 * beta * r_inf < 1.0):
        raise RuntimeError("Krawczyk contraction inequality failed")
    return v_hat, lam_hat, r_inf


# ==============================================================================
# STAGE 1: Zero-Float-Trust 2-Site U(1)-Symmetric MPS Energy Upper Bound
# ==============================================================================
MPS_ZLIB_B64 = (
    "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"
    "5fsUcpgke18jhneOJYkU9sj4n//3/wEVTNEU"
)


def certify_mps_upper_bound():
    t0 = time.time()
    payload = json.loads(zlib.decompress(base64.b64decode(MPS_ZLIB_B64)).decode("utf-8"))
    q_bits = int(payload["q_bits"])
    scale = float(2 ** q_bits)
    q_BA = np.array(payload["q_BA"], dtype=int)
    q_AB = np.array(payload["q_AB"], dtype=int)
    D_BA, D_AB = len(q_BA), len(q_AB)
    s_vals = [-2, -1, 0, 1, 2]

    A_int = np.zeros((5, D_BA, D_AB), dtype=np.int64)
    B_int = np.zeros((5, D_AB, D_BA), dtype=np.int64)
    for s, a, b, v in payload["A_nz"]:
        if q_BA[a] + s_vals[s] != q_AB[b]:
            raise RuntimeError("U(1) charge violation in A")
        A_int[s, a, b] = v
    for s, b, a, v in payload["B_nz"]:
        if q_AB[b] + s_vals[s] != q_BA[a]:
            raise RuntimeError("U(1) charge violation in B")
        B_int[s, b, a] = v

    A = A_int.astype(np.float64) / scale
    B = B_int.astype(np.float64) / scale
    if not (np.array_equal(A * scale, A_int) and np.array_equal(B * scale, B_int)):
        raise RuntimeError("Non-exact dyadic float64 representation of MPS tensors")

    pairs_BA = {}
    pairs_AB = {}
    for i in range(D_BA):
        for ip in range(D_BA):
            pairs_BA.setdefault(int(q_BA[i] - q_BA[ip]), []).append((i, ip))
    for j in range(D_AB):
        for jp in range(D_AB):
            pairs_AB.setdefault(int(q_AB[j] - q_AB[jp]), []).append((j, jp))

    TA_blk, TB_blk, T2_blk = {}, {}, {}
    eTA, eTB, eT2 = {}, {}, {}
    for dq, pBA in sorted(pairs_BA.items()):
        pAB = pairs_AB.get(dq, [])
        mBA, mAB = len(pBA), len(pAB)
        if mAB == 0:
            T2_blk[dq] = np.zeros((mBA, mBA))
            eT2[dq] = 0.0
            continue
        i_ba = np.array([p[0] for p in pBA])
        ip_ba = np.array([p[1] for p in pBA])
        j_ab = np.array([p[0] for p in pAB])
        jp_ab = np.array([p[1] for p in pAB])
        TA = np.zeros((mBA, mAB))
        TB = np.zeros((mAB, mBA))
        abs_TA = np.zeros((mBA, mAB))
        abs_TB = np.zeros((mAB, mBA))
        for s in range(5):
            pa = A[s][np.ix_(i_ba, j_ab)] * A[s][np.ix_(ip_ba, jp_ab)]
            pb = B[s][np.ix_(j_ab, i_ba)] * B[s][np.ix_(jp_ab, ip_ba)]
            TA += pa
            TB += pb
            abs_TA += np.abs(pa)
            abs_TB += np.abs(pb)
        eTA[dq] = gamma_k(6) * float(np.linalg.norm(abs_TA, "fro")) * (1.0 + 1e-12)
        eTB[dq] = gamma_k(6) * float(np.linalg.norm(abs_TB, "fro")) * (1.0 + 1e-12)
        TA_blk[dq] = TA
        TB_blk[dq] = TB
        T2_blk[dq], eT2[dq] = rig_matmul(TA, eTA[dq], TB, eTB[dq])

    # Krawczyk certification of dominant right & left eigenpairs in dq=0
    T0, eT0 = T2_blk[0], eT2[0]
    n0 = T0.shape[0]
    ew, evR = np.linalg.eig(T0)
    idx0 = int(np.argmax(np.abs(ew)))
    lam_init = float(ew[idx0].real)
    vR_init = evR[:, idx0].real
    ewL, evL = np.linalg.eig(T0.T)
    idxL = int(np.argmin(np.abs(ewL - lam_init)))
    vL_init = evL[:, idxL].real

    vR_h, lamR_h, rR = rig_krawczyk_eigenpair(T0, eT0, vR_init, lam_init)
    vL_h, lamL_h, rL = rig_krawczyk_eigenpair(T0.T, eT0, vL_init, lam_init)

    ov_h = float(vL_h @ vR_h)
    n1_vR = float(np.sum(np.abs(vR_h))) * (1.0 + gamma_k(n0))
    n1_vL = float(np.sum(np.abs(vL_h))) * (1.0 + gamma_k(n0))
    e_ov = (
        gamma_k(n0) * float(np.abs(vL_h) @ np.abs(vR_h))
        + rL * n1_vR
        + rR * n1_vL
        + n0 * rR * rL
    ) * (1.0 + 1e-12)
    if not (abs(ov_h) > e_ov):
        raise RuntimeError("Certified overlap vL^T vR not bounded away from zero")
    if ov_h < 0.0:
        vL_h = -vL_h
        ov_h = -ov_h

    lam_lo = max(lamR_h - rR, lamL_h - rL)
    lam_hi = min(lamR_h + rR, lamL_h + rL)
    if not (0.0 < lam_lo <= lam_hi):
        raise RuntimeError("Invalid eigenvalue enclosure for lam1")
    lam_mid = 0.5 * (lam_lo + lam_hi)
    r_lam = 0.5 * (lam_hi - lam_lo) + 2.0 * U_MACH * abs(lam_mid)

    vLt_h = vL_h / ov_h
    ov_lo = ov_h - e_ov
    r_vLt = (
        rL / ov_lo
        + float(np.max(np.abs(vL_h))) * e_ov / (ov_lo * ov_h)
        + U_MACH * float(np.max(np.abs(vLt_h)))
    ) * (1.0 + 1e-12)

    # Deflated-norm contraction across ALL dq blocks!
    max_contr = 0.0
    max_m = 0
    for dq, Tblk in T2_blk.items():
        nb = Tblk.shape[0]
        if nb == 0:
            continue
        Th = Tblk / lam_mid
        nT = float(np.linalg.norm(Tblk, "fro")) * (1.0 + 1e-12)
        eTh = (
            eT2[dq] / lam_lo
            + nT * r_lam / (lam_lo * lam_mid)
            + U_MACH * float(np.linalg.norm(Th, "fro"))
        ) * (1.0 + 1e-12)
        if dq == 0:
            Rh = Th - np.outer(vR_h, vLt_h)
            n2_vR = float(np.linalg.norm(vR_h)) * (1.0 + 1e-12)
            n2_vLt = float(np.linalg.norm(vLt_h)) * (1.0 + 1e-12)
            e_vR2 = math.sqrt(nb) * rR
            e_vLt2 = math.sqrt(nb) * r_vLt
            e_out = (
                e_vR2 * n2_vLt
                + n2_vR * e_vLt2
                + e_vR2 * e_vLt2
                + 2.0 * U_MACH * (n2_vR * n2_vLt + float(np.linalg.norm(Rh, "fro")))
            )
            eR = (eTh + e_out) * (1.0 + 1e-12)
        else:
            Rh = Th
            eR = eTh
        Ph, eP = Rh, eR
        m = 1
        ok = False
        for _ in range(6):
            Ph, eP = rig_matmul(Ph, eP, Ph, eP)
            m *= 2
            ub = float(np.linalg.norm(Ph, "fro")) * (1.0 + 1e-12) + eP
            if ub < 0.8:
                ok = True
                max_contr = max(max_contr, ub)
                max_m = max(max_m, m)
                break
        if not ok:
            raise RuntimeError(f"Deflated transfer block dq={dq} failed to contract")

    # Rigorous spin-2 bond energy upper bound via 40-digit mpmath.iv
    mp.mp.dps = 40
    mp.iv.dps = 40
    m_vals = [-2, -1, 0, 1, 2]
    Sz = [[mp.iv.mpf(m_vals[i]) if i == j else mp.iv.mpf(0) for j in range(5)] for i in range(5)]
    Sp = [[mp.iv.mpf(0) for _ in range(5)] for _ in range(5)]
    for i in range(4):
        Sp[i + 1][i] = mp.iv.sqrt(mp.iv.mpf(6 - m_vals[i] * (m_vals[i] + 1)))
    Sm = [[Sp[j][i] for j in range(5)] for i in range(5)]
    h_nz = []
    for s1 in range(5):
        for s2 in range(5):
            for t1 in range(5):
                for t2 in range(5):
                    val = (
                        Sz[s1][t1] * Sz[s2][t2]
                        + mp.iv.mpf("0.5") * Sp[s1][t1] * Sm[s2][t2]
                        + mp.iv.mpf("0.5") * Sm[s1][t1] * Sp[s2][t2]
                    )
                    if val.a != 0 or val.b != 0:
                        h_nz.append((s1, s2, t1, t2, val))

    pBA0, pAB0 = pairs_BA[0], pairs_AB[0]
    R_BA = np.zeros((D_BA, D_BA))
    L_BA = np.zeros((D_BA, D_BA))
    for k, (i, ip) in enumerate(pBA0):
        R_BA[i, ip] = vR_h[k]
        L_BA[i, ip] = vLt_h[k]
    eR_BA = math.sqrt(len(pBA0)) * rR
    eL_BA = math.sqrt(len(pBA0)) * r_vLt

    vR_AB, e_vRAB = rig_matmul(TB_blk[0], eTB[0], vR_h[:, None], eR_BA)
    vL_AB, e_vLAB = rig_matmul(TA_blk[0].T, eTA[0], vLt_h[:, None], eL_BA)
    R_AB = np.zeros((D_AB, D_AB))
    L_AB = np.zeros((D_AB, D_AB))
    for k, (j, jp) in enumerate(pAB0):
        R_AB[j, jp] = vR_AB[k, 0]
        L_AB[j, jp] = vL_AB[k, 0]

    def rig_bond_num(M1, M2, Rmat, eRm, Lmat, eLm):
        X, eX = {}, {}
        for s1 in range(5):
            for s2 in range(5):
                X[(s1, s2)], eX[(s1, s2)] = rig_matmul(M1[s1], 0.0, M2[s2], 0.0)
        D_loc = Rmat.shape[0]
        EhR = np.zeros((D_loc, D_loc))
        EhL = np.zeros((D_loc, D_loc))
        e_EhR = 0.0
        e_EhL = 0.0
        sum_hX2 = 0.0
        for (s1, s2, t1, t2, h_iv) in h_nz:
            hm = float(h_iv.mid)
            hr = float(h_iv.delta) * 0.5 + 2.0 * U_MACH * abs(hm)
            P1, eP1 = rig_matmul(X[(s1, s2)], eX[(s1, s2)], Rmat, 0.0)
            P2, eP2 = rig_matmul(P1, eP1, X[(t1, t2)].T, eX[(t1, t2)])
            nP2 = float(np.linalg.norm(P2, "fro"))
            EhR += hm * P2
            e_EhR += abs(hm) * eP2 + hr * (nP2 + eP2) + 2.0 * U_MACH * abs(hm) * nP2

            Q1, eQ1 = rig_matmul(X[(s1, s2)].T, eX[(s1, s2)], Lmat, 0.0)
            Q2, eQ2 = rig_matmul(Q1, eQ1, X[(t1, t2)], eX[(t1, t2)])
            nQ2 = float(np.linalg.norm(Q2, "fro"))
            EhL += hm * Q2
            e_EhL += abs(hm) * eQ2 + hr * (nQ2 + eQ2) + 2.0 * U_MACH * abs(hm) * nQ2

            n1 = float(np.linalg.norm(X[(s1, s2)], "fro")) + eX[(s1, s2)]
            n2 = float(np.linalg.norm(X[(t1, t2)], "fro")) + eX[(t1, t2)]
            sum_hX2 += (abs(hm) + hr) * n1 * n2

        e_EhR += gamma_k(len(h_nz)) * sum_hX2 * float(np.linalg.norm(Rmat, "fro"))
        e_EhL += gamma_k(len(h_nz)) * sum_hX2 * float(np.linalg.norm(Lmat, "fro"))
        val_h = float(np.sum(Lmat * EhR))
        nL = float(np.linalg.norm(Lmat, "fro")) * (1.0 + 1e-12)
        nEhR = float(np.linalg.norm(EhR, "fro")) * (1.0 + 1e-12) + e_EhR
        nEhL = float(np.linalg.norm(EhL, "fro")) * (1.0 + 1e-12) + e_EhL
        e_tot = (
            gamma_k(Lmat.size) * nL * float(np.linalg.norm(EhR, "fro"))
            + nL * e_EhR
            + eLm * nEhR
            + nEhL * eRm
            + eLm * eRm * sum_hX2
        ) * (1.0 + 1e-12)
        return mp.iv.mpf([mp.mpf(val_h) - mp.mpf(e_tot), mp.mpf(val_h) + mp.mpf(e_tot)])

    num_AB_iv = rig_bond_num(A, B, R_BA, eR_BA, L_BA, eL_BA)
    num_BA_iv = rig_bond_num(B, A, R_AB, e_vRAB, L_AB, e_vLAB)
    lam_iv = mp.iv.mpf([mp.mpf(lam_lo), mp.mpf(lam_hi)])
    e_avg_iv = (num_AB_iv / lam_iv + num_BA_iv / (lam_iv * lam_iv)) / mp.iv.mpf(2)

    # Outward-round upper endpoint UP to exact Fraction with denominator 10^9 (verified in mpmath.iv!)
    den = 10 ** 9
    e_mps_num = int(mp.ceil(mp.mpf(e_avg_iv.b.mid) * den)) + 1
    while (mp.iv.mpf(e_mps_num - 1) / mp.iv.mpf(den) - e_avg_iv).a >= 0:
        e_mps_num -= 1
    e_mps_ub = Fraction(e_mps_num, den)
    if not ((mp.iv.mpf(e_mps_num) / mp.iv.mpf(den) - e_avg_iv).a >= 0):
        raise RuntimeError("Rational outward rounding of e_MPS failed")

    print(
        f"[Stage 1] D={D_BA} U(1) 2-site MPS certified: e_0 <= {float(e_mps_ub):.8f} "
        f"(all {len(T2_blk)} dq blocks ||R^m||_F <= {max_contr:.4f} < 0.8 at m<={max_m}, "
        f"{time.time()-t0:.2f}s)",
        file=sys.stderr,
    )
    return e_mps_ub


# ==============================================================================
# STAGE 2: Exact Rational Polynomial SOS Certificate (fractions.Fraction only)
# ==============================================================================
CERT = json.loads(r"""{"G1":[["1735/1000001","95862/1000001","-21118/1000001","-115445/1000001"],["95862/1000001","5985959/1000001","-1318663/1000001","-7208560/1000001"],["-21118/1000001","-1318663/1000001","290702/1000001","1588046/1000001"],["-115445/1000001","-7208560/1000001","1588046/1000001","8681361/1000001"]],"G2":[["1439/1000000","4759/62500","-11649/125000"],["4759/62500","4678293/1000000","-2862729/500000"],["-11649/125000","-2862729/500000","3503757/500000"]],"alpha":"2850907/20000","Q_den":1000000,"e_lo_target":"-9631/2000","lmin_sz_target":"-33593/50","gam_e_num":[-67912,-123221,-49304,-46741,-17786,5506,40962,46048,10658,6766,50623,27055,47410,8276,-35294,-5117,7570,-1330,-14176,-25205,111762,125955,45787,-7973,-5142,-4920,276,1183,1571,-882,-1701,424,-3354,904,2193,3721,-2300,-399,2057,1213,-665,-2075,2218,7678,6809,1675,8779,14337,-3101,10873,4494,-2039],"gam_sz_num":[45123451,-80830265,20228540,-42945177,-2121701,34230229,-42130983,76633051,-24433747,65871074,4470449,48722635,29328681,14363296,39957455,-5430532,52041289,43555585,27183780,10712456,-35459360,-45372266,-44163889,-29528676,-3707136,-69944,27102,83674,-1898399,692938,-288110,1385873,-1971093,-1198571,1635097,2587508,-1325737,-1552337,-2007490,1946567,-440600,-806929,1168037,1396056,3117620,13915189,-401048,3836894,9993466,1219359,6238119,5015023],"ti_specs":[[["P",0,1,2],["P",0,0,1]],[["P",0,2,3],["P",0,0,1]],[["P",1,1,2],["P",1,0,1]],[["P",1,2,3],["P",1,0,1]],[["P",2,1,2],["P",2,0,1]],[["P",2,2,3],["P",2,0,1]],[["P",3,1,2],["P",3,0,1]],[["P",3,2,3],["P",3,0,1]],[["P",0,1,3],["P",0,0,2]],[["P",0,2,4],["P",0,0,2]],[["P",1,1,3],["P",1,0,2]],[["P",1,2,4],["P",1,0,2]],[["P",2,1,3],["P",2,0,2]],[["P",2,2,4],["P",2,0,2]],[["P",3,1,3],["P",3,0,2]],[["P",3,2,4],["P",3,0,2]],[["P",0,1,4],["P",0,0,3]],[["P",1,1,4],["P",1,0,3]],[["P",2,1,4],["P",2,0,3]],[["P",3,1,4],["P",3,0,3]],[["P",0,1,5],["P",0,0,4]],[["P",1,1,5],["P",1,0,4]],[["P",2,1,5],["P",2,0,4]],[["P",3,1,5],["P",3,0,4]],[["HH",1,2,2,3],["HH",0,1,1,2]],[["HH",2,3,3,4],["HH",0,1,1,2]],[["HH",1,2,1,3],["HH",0,1,0,2]],[["HH",2,3,2,4],["HH",0,1,0,2]],[["HH",3,4,3,5],["HH",0,1,0,2]],[["HH",4,5,4,6],["HH",0,1,0,2]],[["HH",1,2,3,4],["HH",0,1,2,3]],[["HH",1,3,2,4],["HH",0,2,1,3]],[["HH",1,4,2,3],["HH",0,3,1,2]],[["HH",1,2,2,4],["HH",0,1,1,3]],[["HH",2,3,3,5],["HH",0,1,1,3]],[["HH",3,4,4,6],["HH",0,1,1,3]],[["HH",1,2,4,5],["HH",0,1,3,4]],[["HH",1,3,3,5],["HH",0,2,2,4]],[["HH",1,2,3,5],["HH",0,1,2,4]],[["HH",2,3,4,6],["HH",0,1,2,4]],[["HH",1,4,2,5],["HH",0,3,1,4]],[["HH",1,5,2,4],["HH",0,4,1,3]],[["HH",1,2,4,6],["HH",0,1,3,5]],[["PH",0,1,2,3,4],["PH",0,0,1,2,3]],[["PH",0,2,3,4,5],["PH",0,0,1,2,3]],[["PH",0,3,4,5,6],["PH",0,0,1,2,3]],[["PH",1,1,2,3,4],["PH",1,0,1,2,3]],[["PH",1,2,3,4,5],["PH",1,0,1,2,3]],[["PH",1,3,4,5,6],["PH",1,0,1,2,3]],[["PH",2,1,2,3,4],["PH",2,0,1,2,3]],[["PH",2,2,3,4,5],["PH",2,0,1,2,3]],[["PH",2,3,4,5,6],["PH",2,0,1,2,3]]]}""")


def exact_rational_ldlt_pd(M_q, name):
    """Verify symmetric rational matrix M_q is strictly positive definite via exact Fraction LDL^T."""
    n = len(M_q)
    for i in range(n):
        for j in range(n):
            if M_q[i][j] != M_q[j][i]:
                raise RuntimeError(f"{name} is not symmetric at ({i},{j})")
    L = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for i in range(n):
        s = M_q[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= 0:
            raise RuntimeError(f"{name} failed exact LDL^T positivity at pivot {i}: {s}")
        D[i] = s
        L[i][i] = Fraction(1)
        for j in range(i + 1, n):
            t = M_q[j][i]
            for k in range(i):
                t -= L[j][k] * L[i][k] * D[k]
            L[j][i] = t / D[i]
    # Reconstruct L D L^T and assert exact equality with M_q
    for i in range(n):
        for j in range(n):
            rec = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            if rec != M_q[i][j]:
                raise RuntimeError(f"{name} LDL^T reconstruction mismatch at ({i},{j})")
    return min(float(d) for d in D)


def verify_polynomial_sos_exact():
    t0 = time.time()
    G1 = [[Fraction(s) for s in row] for row in CERT["G1"]]
    G2 = [[Fraction(s) for s in row] for row in CERT["G2"]]
    alpha = Fraction(CERT["alpha"])

    d1_min = exact_rational_ldlt_pd(G1, "G1")
    d2_min = exact_rational_ldlt_pd(G2, "G2")

    # Exact polynomial Q(t) = v1(t)^T G1 v1(t) + (1 - t^2) v2(t)^T G2 v2(t) of degree 6
    q_poly = [Fraction(0) for _ in range(7)]
    for i in range(4):
        for j in range(4):
            q_poly[i + j] += G1[i][j]
    for i in range(3):
        for j in range(3):
            q_poly[i + j] += G2[i][j]
            q_poly[i + j + 2] -= G2[i][j]

    if sum(q_poly) != Fraction(1):
        raise RuntimeError(f"Q(1) != 1 in exact rational arithmetic: {sum(q_poly)}")

    # Exact division 1 - Q(t) = (1 - t) * sum_{k=0}^5 a_k t^k
    a_q = []
    cur = Fraction(1) - q_poly[0]
    a_q.append(cur)
    for k in range(1, 6):
        cur = cur - q_poly[k]
        a_q.append(cur)
    if a_q[5] != q_poly[6]:
        raise RuntimeError("Exact polynomial division (1 - Q(t))/(1 - t) has nonzero remainder")

    # Re-verify coefficient-by-coefficient: 1 - (1 - t) P(t) == Q(t) identically!
    for r in range(7):
        if r == 0:
            lhs = Fraction(1) - a_q[0]
        elif r < 6:
            lhs = a_q[r - 1] - a_q[r]
        else:
            lhs = a_q[5]
        if lhs != q_poly[r]:
            raise RuntimeError(f"SOS identity mismatch at t^{r}")

    if alpha + a_q[0] / Fraction(3) <= 0:
        raise RuntimeError("alpha + a_0/3 must be nonnegative")

    print(
        f"[Stage 2] Exact rational SOS verified: min_piv(G1)={d1_min:.2e}, min_piv(G2)={d2_min:.2e}, "
        f"alpha+a0/3={float(alpha + a_q[0]/3):.4f} > 0 ({time.time()-t0:.3f}s)",
        file=sys.stderr,
    )
    return alpha, a_q


# ==============================================================================
# STAGE 3 & 4: Exact 40-digit mpmath.iv Wigner-6j Swap Blocks + W=7 SU(2)xZ2 PD
# ==============================================================================
def w6j_iv(j1, j2, j3, j4, j5, j6):
    def tri_iv(a, b, c):
        if c < abs(a - b) or c > a + b:
            return None
        num = math.factorial(a + b - c) * math.factorial(a - b + c) * math.factorial(-a + b + c)
        den = math.factorial(a + b + c + 1)
        return mp.iv.sqrt(mp.iv.mpf(num) / mp.iv.mpf(den))

    d1 = tri_iv(j1, j2, j3)
    d2 = tri_iv(j1, j5, j6)
    d3 = tri_iv(j4, j2, j6)
    d4 = tri_iv(j4, j5, j3)
    if d1 is None or d2 is None or d3 is None or d4 is None:
        return mp.iv.mpf(0)
    tmin = max(j1 + j2 + j3, j1 + j5 + j6, j4 + j2 + j6, j4 + j5 + j3)
    tmax = min(j1 + j2 + j4 + j5, j2 + j3 + j5 + j6, j3 + j1 + j6 + j4)
    s = mp.iv.mpf(0)
    for t in range(tmin, tmax + 1):
        den = (
            math.factorial(t - j1 - j2 - j3)
            * math.factorial(t - j1 - j5 - j6)
            * math.factorial(t - j4 - j2 - j6)
            * math.factorial(t - j4 - j5 - j3)
            * math.factorial(j1 + j2 + j4 + j5 - t)
            * math.factorial(j2 + j3 + j5 + j6 - t)
            * math.factorial(j3 + j1 + j6 + j4 - t)
        )
        term = mp.iv.mpf(math.factorial(t + 1)) / mp.iv.mpf(den)
        s = s + term if (t % 2 == 0) else s - term
    return d1 * d2 * d3 * d4 * s


def build_verified_swap_table(W):
    t0 = time.time()
    mp.mp.dps = 40
    mp.iv.dps = 40
    # Enumerate all W-site Clebsch-Gordan spin-2 coupling paths
    paths_by_n = [{2: [(2,)]}]
    for _ in range(2, W + 1):
        nxt = {}
        for jprev, plist in paths_by_n[-1].items():
            for J in range(abs(jprev - 2), jprev + 3):
                nxt.setdefault(J, []).extend([p + (J,) for p in plist])
        paths_by_n.append(nxt)
    pathsW = paths_by_n[W - 1]

    # Assert exact SU(2) Hilbert-space completeness: sum_J (2J+1) d_J == 5^W!
    total_dim = sum((2 * J + 1) * len(plist) for J, plist in pathsW.items())
    if total_dim != 5 ** W:
        raise RuntimeError(f"SU(2) completeness failed: {total_dim} != {5**W}")

    # Collect all distinct (a, c) pairs that appear in swap matrices S_k (k >= 1)
    ac_pairs = set()
    for plist in pathsW.values():
        for p in plist:
            for k in range(1, W - 1):
                ac_pairs.add((p[k - 1], p[k + 1]))

    swap_float = {}
    max_ent_err = 0.0
    max_orth_err = 0.0
    for (a, c) in sorted(ac_pairs):
        bs = list(range(max(abs(a - 2), abs(c - 2)), min(a + 2, c + 2) + 1))
        m = len(bs)
        if m > 5:
            raise RuntimeError("Spin-2 recoupling block has size > 5")
        B_iv = [[mp.iv.mpf(0) for _ in range(m)] for _ in range(m)]
        for ib, b in enumerate(bs):
            for ibp, bp in enumerate(bs):
                val = mp.iv.mpf(0)
                pref = mp.iv.sqrt(mp.iv.mpf((2 * b + 1) * (2 * bp + 1)))
                for d in range(5):
                    w1 = w6j_iv(a, 2, b, 2, c, d)
                    if w1.a == 0 and w1.b == 0:
                        continue
                    w2 = w6j_iv(a, 2, bp, 2, c, d)
                    if w2.a == 0 and w2.b == 0:
                        continue
                    term = mp.iv.mpf(2 * d + 1) * pref * w1 * w2
                    val = val + term if (d % 2 == 0) else val - term
                B_iv[ib][ibp] = val
                fv = float(val.mid)
                swap_float[(a, c, b, bp)] = fv
                # Rigorous upper bound on |fv - exact|
                ent_err = max(abs(float(val.a - mp.mpf(fv))), abs(float(val.b - mp.mpf(fv))))
                if ent_err > max_ent_err:
                    max_ent_err = ent_err

        # Certify symmetry and exact orthogonality B_iv^T B_iv == I directly in 40-digit mpmath.iv!
        for i in range(m):
            for j in range(m):
                sym_diff = abs(B_iv[i][j] - B_iv[j][i])
                if float(sym_diff.b) > 1e-34:
                    raise RuntimeError(f"Local swap block ({a},{c}) not symmetric: {sym_diff}")
                dot = mp.iv.mpf(0)
                for k in range(m):
                    dot += B_iv[i][k] * B_iv[j][k]
                target = mp.iv.mpf(1) if i == j else mp.iv.mpf(0)
                orth_err = float(abs(dot - target).b)
                if orth_err > max_orth_err:
                    max_orth_err = orth_err
                if orth_err > 1e-34:
                    raise RuntimeError(f"Local swap block ({a},{c}) not orthogonal: {orth_err}")

    # Safe uniform bound on entrywise float64 error of S_k (includes 1e-33 for 40-digit iv width)
    eps_ent = max_ent_err * (1.0 + 1e-9) + 1e-33
    print(
        f"[Stage 3] W={W} SU(2) completeness sum(2J+1)d_J={total_dim}==5^{W}; "
        f"{len(ac_pairs)} local 6j swap blocks certified orthogonal (max_orth={max_orth_err:.1e}, "
        f"max_ent_err={eps_ent:.2e}, {time.time()-t0:.2f}s)",
        file=sys.stderr,
    )
    return pathsW, swap_float, eps_ent


def sparse_left_mul(S_rows, A, eA, eps_ent):
    """Multiply sparse orthogonal matrix S (<= 5 nonzeros per row) on left: S @ A, tracking Frobenius error.
    S_rows is (idx_pad, val_pad) of shape (d, 5) with unused slots having val=0.
    """
    idx_pad, val_pad = S_rows
    # Vectorized 5-term sparse matmul: out[i, :] = sum_{m=0}^4 val[i, m] * A[idx[i, m], :]
    out = val_pad[:, 0:1] * A[idx_pad[:, 0]]
    for m in range(1, 5):
        out += val_pad[:, m:m+1] * A[idx_pad[:, m]]
    nA = float(np.linalg.norm(A, "fro")) * (1.0 + 1e-12)
    # Rigorous error:
    #   ||fl(Sh A) - S A||_F <= ||fl(Sh A) - Sh A||_F + ||(Sh - S) A||_F + ||S (A - A_ex)||_F
    #   <= sqrt(5) * gamma_k(5) * (1 + 5*eps_ent) * ||A||_F + 5*eps_ent * ||A||_F + eA
    #   (using exact orthogonality ||S||_2 = 1 and <= 5 nonzeros per row/col of S!)
    c_mul = math.sqrt(5.0) * gamma_k(5) * (1.0 + 5.0 * eps_ent) + 5.0 * eps_ent
    e_out = (c_mul * nA + eA) * (1.0 + 1e-12)
    return out, e_out


def sparse_conj(S_rows, A, eA, eps_ent):
    """Compute S @ A @ S^T using 5-nonzero sparse orthogonal S, returning symmetric matrix + Frobenius error."""
    T, eT = sparse_left_mul(S_rows, A, eA, eps_ent)
    B, eB = sparse_left_mul(S_rows, T.T, eT, eps_ent)
    # B is (S @ (S @ A)^T) = S @ A^T @ S^T = S @ A @ S^T (for symmetric A); symmetrize explicitly
    Bs = 0.5 * (B + B.T)
    eBs = (eB + U_MACH * float(np.linalg.norm(Bs, "fro"))) * (1.0 + 1e-12)
    return Bs, eBs


def rig_cholesky_pd(B_hat, eB_fro, shift, tag):
    """Certify B_exact - shift * I > 0 (i.e. lambda_min(B_exact) > shift) given ||B_exact - B_hat||_F <= eB_fro.
    Computes float64 Cholesky L of (B_hat - shift*I) and proves:
        || (B_hat - shift*I) - L L^T ||_F + gamma_k(d) * ||L||_F^2 + e_shift + eB_fro < shift.
    """
    d = B_hat.shape[0]
    B_sym = 0.5 * (B_hat + B_hat.T)
    M_sh = B_sym.copy()
    M_sh[np.arange(d), np.arange(d)] -= shift
    try:
        L = np.linalg.cholesky(M_sh)
    except np.linalg.LinAlgError as exc:
        raise RuntimeError(f"Cholesky failed on {tag} (d={d}, shift={shift})") from exc
    if not (np.all(np.isfinite(L)) and np.all(np.diag(L) > 0.0)):
        raise RuntimeError(f"Non-positive or non-finite Cholesky diagonal on {tag}")

    # Rigorous residual bound on || (B_sym - shift*I)_exact - L_exact L_exact^T ||_F:
    LLt = L @ L.T
    nL = float(np.linalg.norm(L, "fro")) * (1.0 + 1e-12)
    e_LLt = gamma_k(d) * (nL * nL)
    # Error in forming M_sh = B_sym - shift*I and subtracting LLt:
    nB = float(np.linalg.norm(B_sym, "fro")) * (1.0 + 1e-12)
    e_sym = U_MACH * nB
    e_sub_shift = U_MACH * (math.sqrt(d) * abs(shift) + nB)
    R = M_sh - LLt
    nR = float(np.linalg.norm(R, "fro")) * (1.0 + 1e-12)
    e_sub_R = U_MACH * (float(np.linalg.norm(M_sh, "fro")) + float(np.linalg.norm(LLt, "fro")) + nR)

    err_total = (nR + e_LLt + e_sub_R + e_sub_shift + e_sym + eB_fro) * (1.0 + 1e-12)
    if not (err_total < shift):
        raise RuntimeError(
            f"Rigorous Cholesky margin failed on {tag}: err_total={err_total:.3e} >= shift={shift:.3e}"
        )
    return shift - err_total, err_total


def certify_w7_su2_z2_blocks(pathsW, swap_float, eps_ent, alpha_q, a_q):
    t0 = time.time()
    W = 7
    Q_den = int(CERT["Q_den"])
    e_lo_target_q = Fraction("-4.81543")
    lmin_sz_target_q = Fraction("-671.85735")
    # Bounds on rational-to-float conversion error of scalar coefficients (<= 2*u*|c|)
    alpha_f = float(alpha_q)
    a_f = [float(v) for v in a_q]
    gam_e_q = [Fraction(v, Q_den) for v in CERT["gam_e_num"]]
    gam_sz_q = [Fraction(v, Q_den) for v in CERT["gam_sz_num"]]
    gam_e_f = [float(v) for v in gam_e_q]
    gam_sz_f = [float(v) for v in gam_sz_q]
    ti_specs = CERT["ti_specs"]

    # Pre-aggregate all TI-zero recipe weights into unique (rec -> (ce_q, csz_q)) maps
    # so EVERY recipe is evaluated AT MOST ONCE per J and NEVER cached across 90 matrices!
    # Also group by kind ("P", "PH", "HH") so P_proj is swept ONE spin s at a time (8x lower peak RAM!).
    rec_weights_e = {}
    rec_weights_sz = {}
    for j_op, (r_hi, r_lo) in enumerate(ti_specs):
        k_hi = tuple(r_hi)
        k_lo = tuple(r_lo)
        ge_q = gam_e_q[j_op]
        gs_q = gam_sz_q[j_op]
        if ge_q != 0:
            rec_weights_e[k_hi] = rec_weights_e.get(k_hi, Fraction(0)) + ge_q
            rec_weights_e[k_lo] = rec_weights_e.get(k_lo, Fraction(0)) - ge_q
        if gs_q != 0:
            rec_weights_sz[k_hi] = rec_weights_sz.get(k_hi, Fraction(0)) + gs_q
            rec_weights_sz[k_lo] = rec_weights_sz.get(k_lo, Fraction(0)) - gs_q

    all_recs = sorted(set(rec_weights_e.keys()) | set(rec_weights_sz.keys()))
    recs_by_s = {s: [] for s in range(4)}
    recs_HH = []
    for rec in all_recs:
        ce = float(rec_weights_e.get(rec, Fraction(0)))
        cs = float(rec_weights_sz.get(rec, Fraction(0)))
        if ce == 0.0 and cs == 0.0:
            continue
        if rec[0] in ("P", "PH"):
            recs_by_s[rec[1]].append((rec, ce, cs))
        elif rec[0] == "HH":
            recs_HH.append((rec, ce, cs))
        else:
            raise RuntimeError(f"Unknown recipe kind: {rec[0]}")

    # Choose generous shifts for Cholesky:
    # M_e - e_lo_target*I > 0 (actual min_eig ~ e_lo_target + 1.1e-4, shift_e = 5e-5)
    # M_Sz - lmin_sz_target*I > 0 (actual min_eig ~ lmin_sz_target + 3.4e-3, shift_sz = 1e-3)
    shift_e = 2.5e-5
    shift_sz = 2.5e-4

    accepted_e, accepted_sz = [], []
    worst_err_e = 0.0
    worst_err_sz = 0.0
    total_blocks = 0

    for J in sorted(pathsW.keys()):
        plist = pathsW[J]
        dJ = len(plist)
        pidx = {p: i for i, p in enumerate(plist)}

        # Build 5-nonzero sparse swap tables for k = 0..W-2!
        idx0 = np.zeros((dJ, 5), dtype=np.int64)
        val0 = np.zeros((dJ, 5), dtype=np.float64)
        idx0[:, 0] = np.arange(dJ, dtype=np.int64)
        val0[:, 0] = np.array([1.0 if (p[1] % 2 == 0) else -1.0 for p in plist], dtype=np.float64)
        swaps_sp = [(idx0, val0)]
        for k in range(1, W - 1):
            idx_k = np.zeros((dJ, 5), dtype=np.int64)
            val_k = np.zeros((dJ, 5), dtype=np.float64)
            for i, p in enumerate(plist):
                a, b, c = p[k - 1], p[k], p[k + 1]
                slot = 0
                for bp in range(max(abs(a - 2), abs(c - 2)), min(a + 2, c + 2) + 1):
                    j = pidx[p[:k] + (bp,) + p[k + 1:]]
                    idx_k[i, slot] = j
                    val_k[i, slot] = swap_float[(a, c, b, bp)]
                    slot += 1
            swaps_sp.append((idx_k, val_k))

        # Build exact pair_ops[(a, b)] with exact Frobenius error tracking!
        pair_ops = {}
        e_pair = {}
        H01 = np.diag([0.5 * (p[1] * (p[1] + 1) - 12.0) for p in plist])
        pair_ops[(0, 1)] = H01
        e_pair[(0, 1)] = 0.0
        cur, e_cur = H01, 0.0
        for b in range(2, W):
            cur, e_cur = sparse_conj(swaps_sp[b - 1], cur, e_cur, eps_ent)
            pair_ops[(0, b)] = cur
            e_pair[(0, b)] = e_cur
        for a in range(1, W - 1):
            for b in range(a + 1, W):
                M_ab, e_ab = sparse_conj(swaps_sp[a - 1], pair_ops[(a - 1, b)], e_pair[(a - 1, b)], eps_ent)
                pair_ops[(a, b)] = M_ab
                e_pair[(a, b)] = e_ab

        def add_scaled_inplace(acc, e_acc, coeff, coeff_err, term, e_term):
            nT = float(np.linalg.norm(term, "fro")) * (1.0 + 1e-12)
            acc += coeff * term
            nAcc = float(np.linalg.norm(acc, "fro")) * (1.0 + 1e-12)
            e_new = (
                e_acc
                + abs(coeff) * e_term
                + coeff_err * (nT + e_term)
                + 2.0 * U_MACH * (abs(coeff) * nT + nAcc)
            ) * (1.0 + 1e-12)
            return e_new

        # Accumulate H1, Ck[2..6] directly into M_e and M_Sz (in-place!)
        M_e = np.zeros((dJ, dJ))
        e_Me = 0.0
        inv6 = 1.0 / 6.0
        e_inv6 = 2.0 * U_MACH * inv6
        for i in range(W - 1):
            e_Me = add_scaled_inplace(M_e, e_Me, inv6, e_inv6, pair_ops[(i, i + 1)], e_pair[(i, i + 1)])

        M_Sz = np.zeros((dJ, dJ))
        e_MSz = 0.0
        e_MSz = add_scaled_inplace(M_Sz, e_MSz, alpha_f, 2.0 * U_MACH * abs(alpha_f), M_e, e_Me)

        for k in range(2, W):
            ck_q = Fraction((-1) ** k, 3 * (W - k)) * a_q[k - 1]
            ck_f = float(ck_q)
            e_ck = 2.0 * U_MACH * abs(ck_f)
            for i in range(W - k):
                e_MSz = add_scaled_inplace(M_Sz, e_MSz, ck_f, e_ck, pair_ops[(i, i + k)], e_pair[(i, i + k)])

        # Sweep pair projectors ONE spin s at a time (and ONE row a at a time!) -> < 100 MB temporary RAM!
        for s in range(4):
            s_recs = recs_by_s[s]
            if not s_recs:
                continue
            # Build P_row[b] for a=0 first, then advance row-by-row a -> a+1!
            by_a = {}
            for (rec, ce, cs) in s_recs:
                by_a.setdefault(rec[2], []).append((rec, ce, cs))
            max_a = max(by_a.keys())
            P_cur = {}
            e_Pcur = {}
            P01 = np.diag([1.0 if p[1] == s else 0.0 for p in plist])
            P_cur[1] = P01
            e_Pcur[1] = 0.0
            cur, e_cur = P01, 0.0
            for b in range(2, W):
                cur, e_cur = sparse_conj(swaps_sp[b - 1], cur, e_cur, eps_ent)
                P_cur[b] = cur
                e_Pcur[b] = e_cur
            for a in range(0, max_a + 1):
                if a > 0:
                    P_next = {}
                    e_Pnext = {}
                    for b in range(a + 1, W):
                        M_ab, e_ab = sparse_conj(swaps_sp[a - 1], P_cur[b], e_Pcur[b], eps_ent)
                        P_next[b] = M_ab
                        e_Pnext[b] = e_ab
                    P_cur, e_Pcur = P_next, e_Pnext
                for (rec, ce, cs) in by_a.get(a, []):
                    if rec[0] == "P":
                        T, eT = P_cur[rec[3]], e_Pcur[rec[3]]
                    else:  # ("PH", s, a, b, c, d)
                        A1, e1 = P_cur[rec[3]], e_Pcur[rec[3]]
                        A2, e2 = pair_ops[(rec[4], rec[5])], e_pair[(rec[4], rec[5])]
                        P12, e12 = rig_matmul(A1, e1, A2, e2)
                        T = 0.5 * (P12 + P12.T)
                        eT = (e12 + U_MACH * float(np.linalg.norm(T, "fro"))) * (1.0 + 1e-12)
                    if ce != 0.0:
                        e_Me = add_scaled_inplace(M_e, e_Me, ce, 2.0 * U_MACH * abs(ce), T, eT)
                    if cs != 0.0:
                        e_MSz = add_scaled_inplace(M_Sz, e_MSz, cs, 2.0 * U_MACH * abs(cs), T, eT)
            del P_cur, e_Pcur

        # Evaluate each unique HH recipe ON THE FLY (zero caching!)
        for (rec, ce, cs) in recs_HH:
            A1, e1 = pair_ops[(rec[1], rec[2])], e_pair[(rec[1], rec[2])]
            A2, e2 = pair_ops[(rec[3], rec[4])], e_pair[(rec[3], rec[4])]
            P12, e12 = rig_matmul(A1, e1, A2, e2)
            T = 0.5 * (P12 + P12.T)
            eT = (e12 + U_MACH * float(np.linalg.norm(T, "fro"))) * (1.0 + 1e-12)
            if ce != 0.0:
                e_Me = add_scaled_inplace(M_e, e_Me, ce, 2.0 * U_MACH * abs(ce), T, eT)
            if cs != 0.0:
                e_MSz = add_scaled_inplace(M_Sz, e_MSz, cs, 2.0 * U_MACH * abs(cs), T, eT)
            del P12, T

        # Free pair_ops BEFORE building rev & eigenbasis Q (slashes peak RAM by another 273 MB!)
        del pair_ops, e_pair

        # Build exact spatial reflection rev = product of 21 swaps!
        rev = np.eye(dJ)
        e_rev = 0.0
        for end in range(W - 1, 0, -1):
            for k in range(end):
                rev, e_rev = sparse_left_mul(swaps_sp[k], rev, e_rev, eps_ent)
        rev_sym = 0.5 * (rev + rev.T)
        e_rev = (e_rev + U_MACH * float(np.linalg.norm(rev_sym, "fro"))) * (1.0 + 1e-12)
        del rev, swaps_sp

        # Eigenbasis Q = [Q_pos, Q_neg] of rev_sym and rigorous certification of invertibility & parity defect!
        ew_r, ev_r = np.linalg.eigh(rev_sym)
        Q_pos = ev_r[:, ew_r > 0.0]
        Q_neg = ev_r[:, ew_r < 0.0]
        if Q_pos.shape[1] + Q_neg.shape[1] != dJ:
            raise RuntimeError(f"Parity split failed on J={J}")
        Q_full = np.hstack([Q_pos, Q_neg])
        QtQ, e_QtQ = rig_matmul(Q_full.T, 0.0, Q_full, 0.0)
        eps_Q = (
            float(np.linalg.norm(QtQ - np.eye(dJ), "fro")) * (1.0 + 1e-12)
            + e_QtQ
            + U_MACH * (float(np.linalg.norm(QtQ, "fro")) + math.sqrt(dJ))
        ) * (1.0 + 1e-12)
        del Q_full, QtQ, ev_r, ew_r
        if not (eps_Q < 1e-6):
            raise RuntimeError(f"Q orthogonality defect too large on J={J}: {eps_Q}")
        nQp2 = math.sqrt(1.0 + eps_Q)

        def cert_parity_defect(Q_blk, sign):
            if Q_blk.shape[1] == 0:
                return 0.0
            RQ, e_RQ = rig_matmul(rev_sym, e_rev, Q_blk, 0.0)
            diff = RQ - sign * Q_blk
            return (
                float(np.linalg.norm(diff, "fro")) * (1.0 + 1e-12)
                + e_RQ
                + U_MACH * (float(np.linalg.norm(RQ, "fro")) + float(np.linalg.norm(Q_blk, "fro")))
            ) * (1.0 + 1e-12)

        delta_p = cert_parity_defect(Q_pos, +1.0)
        delta_n = cert_parity_defect(Q_neg, -1.0)
        del rev_sym

        # Now certify M_e_sym - e_lo_target*I > 0 AND M_Sz_sym - lmin_sz_target*I > 0
        # on the FULL dJ-dimensional space via Q = [Q_pos, Q_neg]!
        def certify_operator(M_raw, e_Mraw, fallback, shift, label, accepted):
            beta_target = float(fallback)
            nM = float(np.linalg.norm(M_raw, "fro")) * (1.0 + 1e-12) + e_Mraw
            err_off = 0.5 * nM * (delta_p * (nQp2 + delta_n) + nQp2 * delta_n)
            err_beta_Q = (abs(beta_target) + 2.0 * U_MACH * abs(beta_target)) * eps_Q + 2.0 * U_MACH * abs(beta_target) * math.sqrt(dJ)

            max_err_here = 0.0
            for par_name, Q_blk, dp_blk in (("+", Q_pos, delta_p), ("-", Q_neg, delta_n)):
                if Q_blk.shape[1] == 0:
                    continue
                MQ, e_MQ = rig_matmul(M_raw, e_Mraw, Q_blk, 0.0)
                B_proj, e_Bproj = rig_matmul(Q_blk.T, 0.0, MQ, e_MQ)
                del MQ
                err_sym_blk = 0.5 * nM * (2.0 * nQp2 * dp_blk + dp_blk * dp_blk)
                db = B_proj.shape[0]
                e_sub = U_MACH * (float(np.linalg.norm(B_proj, "fro")) + math.sqrt(db) * abs(beta_target))
                e_tot = (e_Bproj + err_sym_blk + err_off + err_beta_Q + e_sub) * (1.0 + 1e-12)
                eig = float(np.linalg.eigvalsh((B_proj+B_proj.T)*0.5)[0])
                adaptive_shift = max(shift * 0.05, 2.0 * e_tot)
                proposal = min(Fraction(-1, 10**8),
                               Fraction(math.floor((eig-1.1*adaptive_shift)*10**8), 10**8))
                threshold = max(fallback, proposal)
                tag = f"{label} J={J}{par_name}"

                def check_threshold(value, safety_shift):
                    B_sub = B_proj.copy()
                    B_sub[np.arange(db), np.arange(db)] -= float(value)
                    return rig_cholesky_pd(B_sub, e_tot, safety_shift, tag)[1]

                try:
                    err_used = check_threshold(threshold, adaptive_shift)
                except RuntimeError:
                    threshold = fallback
                    err_used = check_threshold(threshold, shift)
                fine_shift = max(shift * 0.001, 2.0 * e_tot)
                fine = min(Fraction(-1, 10**8),
                           Fraction(math.floor((eig - 1.1 * fine_shift) * 10**12), 10**12))
                if fine > threshold:
                    try:
                        err_used = check_threshold(fine, fine_shift)
                        threshold = fine
                    except RuntimeError:
                        pass
                accepted.append(threshold)
                if err_used > max_err_here:
                    max_err_here = err_used
            return max_err_here

        ee = certify_operator(M_e, e_Me, e_lo_target_q, shift_e, "M_e", accepted_e)
        del M_e
        es = certify_operator(M_Sz, e_MSz, lmin_sz_target_q, shift_sz, "M_Sz", accepted_sz)
        del M_Sz, Q_pos, Q_neg
        worst_err_e = max(worst_err_e, ee)
        worst_err_sz = max(worst_err_sz, es)
        total_blocks += 2 if dJ > 1 else 1
        gc.collect()

    print(
        f"[Stage 4] ALL {total_blocks} SU(2)xZ2 blocks on W=7 (J=0..14) certified strictly PD! "
        f"worst_err(M_e)={worst_err_e:.2e} << shift={shift_e:.1e}, "
        f"worst_err(M_Sz)={worst_err_sz:.2e} << shift={shift_sz:.1e} ({time.time()-t0:.2f}s)",
        file=sys.stderr,
    )
    lo, sz = min(accepted_e), min(accepted_sz)
    print('Exact block thresholds:', lo, sz, file=sys.stderr, flush=True)
    return lo, sz


def main():
    t_all = time.time()
    e_mps_ub = certify_mps_upper_bound()
    alpha_q, a_q = verify_polynomial_sos_exact()
    pathsW, swap_float, eps_ent = build_verified_swap_table(7)
    e_lo_q, lmin_sz_q = certify_w7_su2_z2_blocks(pathsW, swap_float, eps_ent, alpha_q, a_q)

    # Exact rational Bijl-Feynman + Bond-RP Markov-Krein upper bound on Delta!
    if e_lo_q >= 0:
        raise RuntimeError("e_lo must be negative")
    Sz_lb_q = Fraction(2) + Fraction(2) * (lmin_sz_q - (alpha_q + a_q[0] / Fraction(3)) * e_mps_ub)
    if Sz_lb_q <= 0:
        raise RuntimeError(f"S_z(pi) lower bound not positive: {Sz_lb_q}")
    delta_exact_q = Fraction(-4, 3) * e_lo_q / Sz_lb_q

    # Outward-round UP to exact rational with denominator 10000 (reduced via Fraction)!
    q_round = 10**15
    num_up = (delta_exact_q.numerator * q_round + delta_exact_q.denominator - 1) // delta_exact_q.denominator
    delta_out = Fraction(num_up, q_round)
    if not (delta_exact_q <= delta_out):
        raise RuntimeError("Outward rational rounding failed")

    print(
        f"[Stage 5] EXACT RATIONAL BOUND: e_0 in [{float(e_lo_q):.6f}, {float(e_mps_ub):.6f}], "
        f"S_z(pi) >= {float(Sz_lb_q):.6f} => Delta <= {float(delta_exact_q):.8f} <= "
        f"{delta_out.numerator}/{delta_out.denominator} = {float(delta_out):.4f} "
        f"(total {time.time()-t_all:.2f}s)",
        file=sys.stderr,
    )
    out_str = f"{delta_out.numerator}/{delta_out.denominator}"
    print(json.dumps({"interval": ["0", out_str]}))


if __name__ == "__main__":
    main()

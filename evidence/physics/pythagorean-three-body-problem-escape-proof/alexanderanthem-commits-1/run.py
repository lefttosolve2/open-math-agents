"""Certified enclosure for pythagorean-three-body-problem-escape-proof
(https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof).

Quantity: chi in {0,1}; chi = 1 iff Burrau's Pythagorean orbit is collision-free for all t >= 0,
|q1 - (4 q2 + 5 q3)/9| -> infinity and |q2 - q3| stays bounded.

Method (details and proofs in README.md):
  Part A  validated integration from the exact initial data to T = 311/5 (= 62.2):
          - Taylor series of order N in ball arithmetic on Python integers (fixed point, 2**-P), from exact points;
          - rigorous a priori bounds from a complex Picard argument on a polydisk, giving the truncation remainder
            by Cauchy estimates; the same polydisk certifies that no two bodies collide during the step;
          - error propagation by Lohner's method: e_k in A_k [-rho_k, rho_k], with rigorous enclosures of the step
            Jacobian (variational equations in floating-point ball arithmetic with explicit rounding bounds) and of
            the second-order term (Cauchy estimates on a second polydisk).
  Part B  at time T, an exact rational check of a sufficient condition for permanent escape (README, Theorem 2).
The last line printed is {"interval": ["1", "1"]} if every check passes, and {"interval": ["0", "1"]} otherwise.
Python 3.12 standard library + NumPy; no network.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import json
import math
import sys
import time
from fractions import Fraction
from math import isqrt
from operator import mul

import numpy as np

# ----------------------------------------------------------------------------------------------------------------------
# Parameters (none of them affects rigour, only speed and success)
P = 256                 # fixed-point precision: integers represent value * 2**P
N = 50                  # Taylor order of the trajectory
KAPPA = 8.0             # step h <= rho / KAPPA, rho = rigorous radius of analyticity in t
NV = 14                 # Taylor order of the variational (Jacobian) series
DFRAC = 0.25            # Cauchy polydisk for the Jacobian: delta = DFRAC * b
T_END = Fraction(311, 5)
MASSES = (3, 4, 5)
PAIRS = ((0, 1), (0, 2), (1, 2))

INF = math.inf
ONE = 1 << P
FUDGE = 1.0 + 2.0 ** -40      # covers the relative rounding of <= 2**12 float operations on nonnegative radii
EPS2 = 2.0 ** (2 - P)         # covers one floor rounding of a fixed-point midpoint, and any float underflow below it
U52 = 2.0 ** -52              # |fl(x) - x| <= U52 * |fl(x)| for a rounded float result
INFL = 1.0 + 1e-12            # covers the rounding of every float radius expression (each has < 300 operations)
TINY = 1e-300                 # covers underflow in float radius expressions
DOTREL = 2e-14                # >= gamma_L = L u / (1 - L u) for every float dot product here: all have length L <= 64


def up(x):
    return math.nextafter(x, INF)


def dn(x):
    return math.nextafter(x, -INF)


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ----------------------------------------------------------------------------------------------------------------------
# Part A.1: Taylor coefficients from an exact point, in fixed-point ball arithmetic.
# A ball is (m, r): m an int (value * 2**P), r a float radius in natural units (an upper bound).
# Products of balls: |ab - am bm| <= |am| rb + |bm| ra + ra rb; sums over k use running sums of |m| and running maxima
# of r (sum_k |a_k| r_{n-k} <= (sum_k |a_k|) max_k r_k), which is loose but rigorous (radii are ~2**-P anyway).
# The time variable is scaled, z(t0 + h tau), so the coefficients of tau**n are a_n h**n.

def taylor_point(cm, hn, hs):
    """cm: 12 ints (exact initial point, value * 2**P), order (x1,y1,x2,y2,x3,y3,u1,v1,u2,v2,u3,v3).
    Step h = hn / 2**hs exactly. Returns (Zm, Zr, pairs): ball coefficients of order 0..N of each component,
    and the pair series DX, DY, S = DX^2+DY^2, W = S^(-3/2), 1/S_0 (balls) used by the variational recursion."""
    Zm = [[cm[k]] for k in range(12)]
    Zr = [[0.0] for k in range(12)]
    hfl = hn / (1 << hs)                      # exact (hn < 2**53)
    pairs = []
    for (i, j) in PAIRS:
        pairs.append({'i': i, 'j': j, 'DXm': [], 'DYm': [], 'Sm': [], 'Wm': [], 'DXr': [], 'DYr': [], 'Sr': [],
                      'Wr': [], 'FX': 0.0, 'FY': 0.0, 'FS': 0.0, 'FW': 0.0, 'RX': 0.0, 'RY': 0.0, 'RS': 0.0, 'RW': 0.0})
    for n in range(N):
        Am = [0] * 6
        Ar = [0.0] * 6
        for pd in pairs:
            i, j = pd['i'], pd['j']
            DXm = pd['DXm']; DYm = pd['DYm']; Sm = pd['Sm']; Wm = pd['Wm']
            # DX_n, DY_n: exact integer differences, radii add
            dxm = Zm[2 * j][n] - Zm[2 * i][n]
            dym = Zm[2 * j + 1][n] - Zm[2 * i + 1][n]
            dxr = (Zr[2 * j][n] + Zr[2 * i][n]) * FUDGE
            dyr = (Zr[2 * j + 1][n] + Zr[2 * i + 1][n]) * FUDGE
            DXm.append(dxm); DYm.append(dym); pd['DXr'].append(dxr); pd['DYr'].append(dyr)
            FX = pd['FX'] = (pd['FX'] + abs(dxm) / ONE) * FUDGE        # >= sum_k |DX_k|
            FY = pd['FY'] = (pd['FY'] + abs(dym) / ONE) * FUDGE
            RX = pd['RX'] = max(pd['RX'], dxr)                        # >= max_k rad(DX_k)
            RY = pd['RY'] = max(pd['RY'], dyr)
            # S_n = sum_k DX_k DX_{n-k} + DY_k DY_{n-k}: one floor rounding of the exact integer sum
            sm = (sum(map(mul, DXm, DXm[::-1])) + sum(map(mul, DYm, DYm[::-1]))) >> P
            sr = (2.0 * (FX * RX + FY * RY) + (n + 1) * (RX * RX + RY * RY)) * FUDGE + EPS2
            Sm.append(sm); pd['Sr'].append(sr)
            if n == 0:
                # W_0 = S_0^(-3/2) and 1/S_0 from exact integer bounds of S_0 (isqrt is exact floor sqrt)
                Ru = int(math.ceil(sr * ONE)) + 1
                slo, shi = sm - Ru, sm + Ru
                if slo <= 0:
                    raise ValueError('pair distance ball contains 0')
                qlo = isqrt(slo << P)                 # <= sqrt(slo * 2**P)
                qhi = isqrt(shi << P) + 1             # >  sqrt(shi * 2**P)
                num = 1 << (3 * P)                    # W * 2**P = 2**(3P) / (s * sqrt(s * 2**P)), s = S_0 * 2**P
                whi = -((-num) // (slo * qlo))
                wlo = num // (shi * qhi)
                wm = (whi + wlo) >> 1
                wr = ((whi - wlo + 2) / ONE) * FUDGE + EPS2
                num2 = 1 << (2 * P)
                ihi = -((-num2) // slo)
                ilo = num2 // shi
                pd['invm'] = (ihi + ilo) >> 1
                pd['invr'] = ((ihi - ilo + 2) / ONE) * FUDGE + EPS2
                pd['invf'] = abs(pd['invm']) / ONE
            else:
                # S W' = -3/2 S' W  gives  W_n = -(sum_{k=1}^n (2n+k) S_k W_{n-k}) / (2n S_0)
                tm = sum(map(mul, map(mul, range(2 * n + 1, 3 * n + 1), Sm[1:n + 1]), Wm[n - 1::-1])) >> P
                FSn = (pd['FS'] + abs(sm) / ONE) * FUDGE
                RSn = max(pd['RS'], sr)
                tr = (3.0 * n * (FSn * pd['RW'] + pd['FW'] * RSn + n * RSn * pd['RW'])) * FUDGE + EPS2
                invm, invr, invf = pd['invm'], pd['invr'], pd['invf']
                wm = -((tm * invm) // (ONE * 2 * n))
                tf = abs(tm) / ONE
                wr = (tf * invr + invf * tr + tr * invr) / (2 * n) * FUDGE + EPS2
            pd['FS'] = (pd['FS'] + abs(sm) / ONE) * FUDGE
            pd['RS'] = max(pd['RS'], sr)
            Wm.append(wm); pd['Wr'].append(wr)
            FW = pd['FW'] = (pd['FW'] + abs(wm) / ONE) * FUDGE
            RW = pd['RW'] = max(pd['RW'], wr)
            # G = DX W, DY W  (the pair's (q_j - q_i)/|q_j - q_i|^3)
            rW = Wm[::-1]
            gxm = sum(map(mul, DXm, rW)) >> P
            gym = sum(map(mul, DYm, rW)) >> P
            gxr = (FX * RW + FW * RX + (n + 1) * RX * RW) * FUDGE + EPS2
            gyr = (FY * RW + FW * RY + (n + 1) * RY * RW) * FUDGE + EPS2
            mi, mj = MASSES[i], MASSES[j]
            Am[2 * i] += mj * gxm; Am[2 * i + 1] += mj * gym           # exact integer accumulation
            Am[2 * j] -= mi * gxm; Am[2 * j + 1] -= mi * gym
            Ar[2 * i] += mj * gxr; Ar[2 * i + 1] += mj * gyr
            Ar[2 * j] += mi * gxr; Ar[2 * j + 1] += mi * gyr
        den = (n + 1) << hs
        for k in range(6):
            # positions: z_{n+1} = h v_n / (n+1);  velocities: v_{n+1} = h a_n / (n+1)  (one floor rounding each)
            Zm[k].append((Zm[6 + k][n] * hn) // den)
            Zr[k].append(Zr[6 + k][n] * hfl / (n + 1) * FUDGE + EPS2)
            Zm[6 + k].append((Am[k] * hn) // den)
            Zr[6 + k].append(Ar[k] * FUDGE * hfl / (n + 1) * FUDGE + EPS2)
    return Zm, Zr, pairs


# ----------------------------------------------------------------------------------------------------------------------
# Part A.2: rigorous a priori bound (complex Picard on a polydisk).
# For every (complex) initial point within cr of the centre, if rho * K_k <= b_k where K_k bounds |f_k| on the polydisk
# D(c, cr + b), the solution is analytic for |t - t0| < rho and stays within b of its initial point (README, Lemma 1).
# On D(c, cr + b) the squared distance of each pair lies in a disk around its centre value that excludes (-inf, 0],
# so f is analytic there and no collision happens.

def fl_abs_up(m):
    return up(abs(m) / ONE)


def fl_abs_dn(m):
    x = dn(abs(m) / ONE)
    return x if x > 0 else 0.0


def apriori(cm, cr, bq, bv):
    """Returns (rho, ok, (Kpos, Kacc, lows)): rho a rigorous lower bound as described above; lows[p] <= |r_p^2| on the
    polydisk for each pair p (so the distance of pair p is >= sqrt(lows[p]) at every real point of the polydisk)."""
    lows = []
    Kpos = 0.0
    for k in range(6):
        Kpos = max(Kpos, up(up(fl_abs_up(cm[6 + k]) + cr[6 + k]) + bv))
    Kacc = [0.0] * 6
    for (i, j) in PAIRS:
        dxc_up = fl_abs_up(cm[2 * j] - cm[2 * i]); dxc_dn = fl_abs_dn(cm[2 * j] - cm[2 * i])
        dyc_up = fl_abs_up(cm[2 * j + 1] - cm[2 * i + 1]); dyc_dn = fl_abs_dn(cm[2 * j + 1] - cm[2 * i + 1])
        dlx = up(up(cr[2 * i] + cr[2 * j]) + up(2.0 * bq))       # |dx - dx_c| <= dlx on the polydisk
        dly = up(up(cr[2 * i + 1] + cr[2 * j + 1]) + up(2.0 * bq))
        Delta = up(up(up(2.0 * up(dxc_up * dlx)) + up(dlx * dlx)) + up(up(2.0 * up(dyc_up * dly)) + up(dly * dly)))
        rc2 = dn(dn(dxc_dn * dxc_dn) + dn(dyc_dn * dyc_dn))       # <= dx_c^2 + dy_c^2
        low = dn(rc2 - Delta)
        if not (low > 0.0 and Delta <= 0.75 * rc2):
            return 0.0, False, None
        lows.append(low)
        g = up(1.0 / dn(low * dn(math.sqrt(low))))               # >= |dx^2 + dy^2|^(-3/2) on the polydisk
        ax = up(up(dxc_up + dlx) * g)
        ay = up(up(dyc_up + dly) * g)
        Kacc[2 * i] = up(Kacc[2 * i] + up(MASSES[j] * ax)); Kacc[2 * i + 1] = up(Kacc[2 * i + 1] + up(MASSES[j] * ay))
        Kacc[2 * j] = up(Kacc[2 * j] + up(MASSES[i] * ax)); Kacc[2 * j + 1] = up(Kacc[2 * j + 1] + up(MASSES[i] * ay))
    Kv = max(Kacc)
    rho = min(dn(bq / Kpos), dn(bv / Kv))
    return rho, True, (Kpos, Kv, lows)


def geometry(cm):
    rmin = min(math.hypot((cm[2 * j] - cm[2 * i]) / ONE, (cm[2 * j + 1] - cm[2 * i + 1]) / ONE) for (i, j) in PAIRS)
    acc = max((MASSES[i] + MASSES[j]) / (math.hypot((cm[2 * j] - cm[2 * i]) / ONE, (cm[2 * j + 1] - cm[2 * i + 1]) / ONE)) ** 2
              for (i, j) in PAIRS)
    vmax = max(abs(cm[6 + k]) / ONE for k in range(6))
    return rmin, vmax, acc


def choose_b(cm):
    """heuristic polydisk radii (any choice is rigorous; this one makes rho large)."""
    rmin, vmax, acc = geometry(cm)
    bq = rmin / 12.0
    A = 3.0 * acc
    bv = (-vmax + math.sqrt(vmax * vmax + 4.0 * A * bq)) / 2.0
    return bq, bv


# ----------------------------------------------------------------------------------------------------------------------
# Part A.3: the step Jacobian, by the variational equations, in floating-point ball arithmetic (midpoint, radius).
# Rounding: an elementwise result m gets |m| U52 added to its radius; a dot product of length L gets
# DOTREL * sum |x||y|; every radius expression is inflated by INFL and TINY (see the constants above).

PI_ = np.array([0, 0, 1]); PJ_ = np.array([1, 2, 2])
MM = np.zeros((3, 3))                     # acceleration of body b = sum_p MM[b, p] * G_p
for _p in range(3):
    MM[PI_[_p], _p] += MASSES[PJ_[_p]]
    MM[PJ_[_p], _p] -= MASSES[PI_[_p]]
AMM = np.abs(MM)


def bmm(xm, xr, ym, yr):
    ax = np.abs(xm)
    ay = np.abs(ym)
    m = np.matmul(xm, ym)
    r = np.matmul(ax, yr) + np.matmul(xr, ay + yr) + DOTREL * np.matmul(ax, ay)
    return m, r * INFL + TINY


def bfix(m, r):
    return m, (r + np.abs(m) * U52) * INFL + TINY


def ball_from_int(m, r):
    xm = m / ONE                                      # correctly rounded int / int
    return xm, (r + abs(xm) * U52) * INFL + TINY


def jacobian(pairs, h, Nv):
    """Enclosure (Jm, Jr) of sum_{n<=Nv} of the scaled Taylor coefficients of Y(t0 + h tau), Y' = Df(z) Y, Y(t0) = I,
    along the point trajectory whose pair series were computed by taylor_point. Rows: components; columns: directions."""
    L = Nv + 1
    Dm = np.empty((3, 2, L)); Dr = np.empty((3, 2, L))
    Sm = np.empty((3, L)); Sr = np.empty((3, L)); Wm = np.empty((3, L)); Wr = np.empty((3, L))
    invm = np.empty(3); invr = np.empty(3)
    for p, pd in enumerate(pairs):
        for n in range(L):
            Dm[p, 0, n], Dr[p, 0, n] = ball_from_int(pd['DXm'][n], pd['DXr'][n])
            Dm[p, 1, n], Dr[p, 1, n] = ball_from_int(pd['DYm'][n], pd['DYr'][n])
            Sm[p, n], Sr[p, n] = ball_from_int(pd['Sm'][n], pd['Sr'][n])
            Wm[p, n], Wr[p, n] = ball_from_int(pd['Wm'][n], pd['Wr'][n])
        invm[p], invr[p] = ball_from_int(pd['invm'], pd['invr'])
    C = 12
    Pm = np.zeros((3, 2, L, C)); Pr = np.zeros((3, 2, L, C))      # position variations (body, comp, order, column)
    Vm = np.zeros((3, 2, L, C)); Vr = np.zeros((3, 2, L, C))      # velocity variations
    eye = np.eye(12)
    Pm[:, :, 0, :] = eye[0:6].reshape(3, 2, C)
    Vm[:, :, 0, :] = eye[6:12].reshape(3, 2, C)
    dDm = np.zeros((3, 2, L, C)); dDr = np.zeros((3, 2, L, C))
    dSm = np.zeros((3, L, C)); dSr = np.zeros((3, L, C))
    dWm = np.zeros((3, L, C)); dWr = np.zeros((3, L, C))
    for n in range(Nv):
        dDm[:, :, n], dDr[:, :, n] = bfix(Pm[PJ_, :, n] - Pm[PI_, :, n], Pr[PJ_, :, n] + Pr[PI_, :, n])
        # dS_n = 2 sum_c sum_k D_{c,k} dD_{c,n-k}
        xm = Dm[:, :, :n + 1].reshape(3, 1, 2 * (n + 1)); xr = Dr[:, :, :n + 1].reshape(3, 1, 2 * (n + 1))
        ym = dDm[:, :, n::-1].reshape(3, 2 * (n + 1), C); yr = dDr[:, :, n::-1].reshape(3, 2 * (n + 1), C)
        m, r = bmm(xm, xr, ym, yr)
        dSm[:, n], dSr[:, n] = 2.0 * m[:, 0], 2.0 * r[:, 0]
        if n == 0:
            # dW_0 = -3/2 W_0 dS_0 / S_0
            cm_, cr_ = bfix(Wm[:, 0] * invm, np.abs(Wm[:, 0]) * invr + Wr[:, 0] * (np.abs(invm) + invr))
            cm_, cr_ = bfix(-1.5 * cm_, 1.5 * cr_)                  # one more rounding of the midpoint
            dWm[:, 0], dWr[:, 0] = bfix(cm_[:, None] * dSm[:, 0],
                                        np.abs(cm_)[:, None] * dSr[:, 0] + cr_[:, None] * (np.abs(dSm[:, 0]) + dSr[:, 0]))
        else:
            # differentiate 2n S_0 W_n = -sum_{k=1}^n (2n+k) S_k W_{n-k}:
            # dW_n = -[sum_k (2n+k)(dS_k W_{n-k} + S_k dW_{n-k}) + 2n W_n dS_0] / (2n S_0)
            w = np.arange(2 * n + 1, 3 * n + 1, dtype=float)
            xm, xr = bfix(w * Wm[:, n - 1::-1][:, :n], w * Wr[:, n - 1::-1][:, :n])
            t1m, t1r = bmm(xm[:, None, :], xr[:, None, :], dSm[:, 1:n + 1], dSr[:, 1:n + 1])
            ym, yr = bfix(w * Sm[:, 1:n + 1], w * Sr[:, 1:n + 1])
            t2m, t2r = bmm(ym[:, None, :], yr[:, None, :], dWm[:, n - 1::-1][:, :n], dWr[:, n - 1::-1][:, :n])
            c2m, c2r = bfix(2.0 * n * Wm[:, n], 2.0 * n * Wr[:, n])
            t3m, t3r = bfix(c2m[:, None] * dSm[:, 0], np.abs(c2m)[:, None] * dSr[:, 0] + c2r[:, None] * (np.abs(dSm[:, 0]) + dSr[:, 0]))
            # two float additions: their rounding is bounded by DOTREL * (|t1| + |t2| + |t3|) (gamma_2 <= DOTREL)
            um = t1m[:, 0] + t2m[:, 0] + t3m
            ur = (t1r[:, 0] + t2r[:, 0] + t3r + DOTREL * (np.abs(t1m[:, 0]) + np.abs(t2m[:, 0]) + np.abs(t3m))) * INFL + TINY
            cm_, cr_ = bfix(invm / (2.0 * n), invr / (2.0 * n))
            m, r = bfix(cm_[:, None] * um, np.abs(cm_)[:, None] * ur + cr_[:, None] * (np.abs(um) + ur))
            dWm[:, n], dWr[:, n] = -m, r
        # dG_c = sum_k W_{n-k} dD_{c,k} + D_{c,k} dW_{n-k}
        g1m, g1r = bmm(Wm[:, None, None, n::-1], Wr[:, None, None, n::-1], dDm[:, :, :n + 1], dDr[:, :, :n + 1])
        g2m, g2r = bmm(Dm[:, :, None, :n + 1], Dr[:, :, None, :n + 1], dWm[:, None, n::-1], dWr[:, None, n::-1])
        gm, gr = bfix(g1m[:, :, 0] + g2m[:, :, 0], g1r[:, :, 0] + g2r[:, :, 0])
        am = np.tensordot(MM, gm, axes=(1, 0))
        ar = (np.tensordot(AMM, gr, axes=(1, 0)) + DOTREL * np.tensordot(AMM, np.abs(gm), axes=(1, 0))) * INFL + TINY
        c = h / (n + 1)
        ce = abs(c) * U52
        Pm[:, :, n + 1], Pr[:, :, n + 1] = bfix(c * Vm[:, :, n], abs(c) * Vr[:, :, n] + ce * (np.abs(Vm[:, :, n]) + Vr[:, :, n]))
        Vm[:, :, n + 1], Vr[:, :, n + 1] = bfix(c * am, abs(c) * ar + ce * (np.abs(am) + ar))
    Jm = np.concatenate([Pm.sum(axis=2).reshape(6, C), Vm.sum(axis=2).reshape(6, C)])
    Jr = np.concatenate([(Pr.sum(axis=2) + DOTREL * np.abs(Pm).sum(axis=2)).reshape(6, C),
                         (Vr.sum(axis=2) + DOTREL * np.abs(Vm).sum(axis=2)).reshape(6, C)]) * INFL + TINY
    return Jm, Jr


def imatmul(Am, Ar, Bm, Br):
    m = Am @ Bm
    aA = np.abs(Am); aB = np.abs(Bm)
    r = aA @ Br + Ar @ (aB + Br) + DOTREL * (aA @ aB)
    return m, r * INFL + TINY


def absmatvec_up(Mabs, v):
    return (Mabs @ v) * (1.0 + DOTREL) * INFL + TINY


# ----------------------------------------------------------------------------------------------------------------------
# Part A.4: Lohner integrator. Invariant: the true state z_k satisfies z_k - c_k in A_k [-rho_k, rho_k],
# with c_k exact rationals (ints / 2**P), A_k an exactly known float matrix, rho_k >= 0 floats.

class Integrator:
    def __init__(self):
        q = [1, 3, -2, -1, 1, -1]
        self.cm = [x * ONE for x in q] + [0] * 6     # exact initial data (zero velocities)
        self.A = np.eye(12)
        self.rho = np.zeros(12)
        self.t = Fraction(0)
        self.nsteps = 0
        self.min_dist2 = [INF, INF, INF]               # certified lower bounds of squared pair distances on [0, t]
        self.max_loc = 0.0                             # largest local error bound (statistics only)
        self.max_Q = 0.0                               # largest second-order bound (statistics only)
        self.min_h = INF

    def hull(self):
        return absmatvec_up(np.abs(self.A), self.rho)  # |z_k - c_k| <= hull componentwise

    def step(self):
        cm = self.cm
        eps = self.hull()
        rmin, vmax, _ = geometry(cm)
        # (1) a priori polydisk D(c, eps + delta + b): step size, truncation remainder, Jacobian truncation, no collision
        bq, bv = choose_b(cm)
        for _ in range(60):
            delta = np.array([DFRAC * bq] * 6 + [DFRAC * bv] * 6)
            cr = [up(float(eps[k]) + float(delta[k])) for k in range(12)]
            rho_a, ok, K = apriori(cm, cr, bq, bv)
            if ok:
                break
            bq *= 0.5; bv *= 0.5
        else:
            raise RuntimeError('no a priori enclosure')
        theta = up(float(np.max(eps / delta)) * INFL)
        if not theta < 0.5:
            raise RuntimeError('error box too large for the Jacobian polydisk')
        target = rho_a / KAPPA
        hs = 52 - math.frexp(target)[1]
        hn = int(target * (1 << hs))                   # h = hn / 2**hs <= rho_a / KAPPA, exactly representable
        h = hn / (1 << hs)
        q = up(h / rho_a)
        # (2) the point step from c: Taylor polynomial (balls) + remainder b q^(N+1)/(1-q)
        Zm, Zr, pairs = taylor_point(cm, hn, hs)
        tail = 1.0
        for _ in range(N + 1):
            tail = up(tail * q)
        tail = up(tail / dn(1.0 - q))
        bvec = np.array([bq] * 6 + [bv] * 6)
        newm = [sum(Zm[k]) for k in range(12)]
        loc = np.empty(12)
        for k in range(12):
            s = 0.0
            for x in Zr[k]:
                s += x
            loc[k] = up(s * FUDGE + up(bvec[k] * tail))  # |Phi_h(c) - newm| <= loc
        # (3) Jacobian DPhi_h(c): variational series + truncation (b_k / delta_j) q^(NV+1) / (1-q)
        Jm, Jr = jacobian(pairs, h, NV)
        tv = 1.0
        for _ in range(NV + 1):
            tv = up(tv * q)
        tv = up(tv / dn(1.0 - q))
        Jr = (Jr + np.outer(bvec, 1.0 / delta) * tv) * INFL + TINY
        # (4) second-order term on a second polydisk D(c, eps + d2) where |Phi_h - id| <= b2 (Picard with rho2 > h)
        d2 = np.array([rmin / 14.0] * 6 + [vmax + 1.0] * 6)
        for p_ in range(3):
            self.min_dist2[p_] = min(self.min_dist2[p_], K[2][p_])
        Kp, Kv = K[0], K[1]
        b2 = None
        for _ in range(40):
            b2q = up(2.0 * h * Kp); b2v = up(2.0 * h * Kv)
            cr2 = [up(float(eps[k]) + float(d2[k])) for k in range(12)]
            rho2, ok2, K2 = apriori(cm, cr2, b2q, b2v)
            if ok2 and rho2 > h:                                  # Lemma 1 gives the open disk |t - t0| < rho2
                b2 = np.array([b2q] * 6 + [b2v] * 6)
                break
            if ok2:
                Kp, Kv = max(Kp, K2[0]), max(Kv, K2[1])
            else:
                d2 = d2 * 0.5
        if b2 is None:
            raise RuntimeError('no second-order polydisk')
        theta2 = up(float(np.max(eps / d2)) * INFL)
        if not theta2 < 0.5:
            raise RuntimeError('error box too large for the second-order polydisk')
        Qb = 2.0 * b2 * theta2 * theta2 / (1.0 - theta2) * INFL + TINY
        D = (loc + Qb) * INFL
        self.max_loc = max(self.max_loc, float(np.max(loc))); self.max_Q = max(self.max_Q, float(np.max(Qb)))
        self.min_h = min(self.min_h, h)
        # (5) Lohner update in power-of-two scaled coordinates: e_new in C [-rho, rho] + [-D, D], C = [J] A
        Cm, Cr = imatmul(Jm, Jr, self.A, np.zeros((12, 12)))
        sq = 2.0 ** round(math.log2(rmin))
        sv = 2.0 ** round(math.log2(max(vmax, math.sqrt(9.0 / rmin))))
        Sd = np.array([1.0 / sq] * 6 + [1.0 / sv] * 6)             # exact powers of two
        SCm = Sd[:, None] * Cm; SCr = Sd[:, None] * Cr + TINY
        SD = Sd * D + TINY
        Bmat = SCm * self.rho[None, :] if np.any(self.rho > 0) else SCm
        order = np.argsort(-np.linalg.norm(Bmat, axis=0), kind='stable')
        Qm, _ = np.linalg.qr(SCm[:, order])
        Qm[np.abs(Qm) < 1e-200] = 0.0                               # keeps S^-1 Q below exact
        # rigorous inverse: Q^-1 = Q^T + F with |F| <= e/(1-e) ||Q^T||_inf entrywise, e >= ||I - Q^T Q||_inf
        Em, Er = imatmul(Qm.T, np.zeros((12, 12)), Qm, np.zeros((12, 12)))
        Em = np.eye(12) - Em
        Er = (Er + np.abs(Em) * U52) * INFL + TINY
        e = float(np.max((np.abs(Em) + Er).sum(axis=1))) * INFL
        if not e < 0.5:
            raise RuntimeError('QR factor not well conditioned')
        qinf = float(np.max(np.abs(Qm.T).sum(axis=1))) * INFL
        Pinv_r = np.full((12, 12), e / (1.0 - e) * qinf * INFL)
        Mm, Mr = imatmul(Qm.T, Pinv_r, SCm, SCr)
        newrho = absmatvec_up(np.abs(Mm) + Mr, self.rho) + absmatvec_up(np.abs(Qm.T) + Pinv_r, SD)
        self.A = Qm / Sd[:, None]                                  # A_new = S^-1 Q (exact)
        self.rho = newrho * INFL
        self.cm = newm
        self.t += Fraction(hn, 1 << hs)
        self.nsteps += 1
        return h


# ----------------------------------------------------------------------------------------------------------------------
# Part B: exact rational check of the escape criterion at time T (README, Theorem 2).

class I:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        self.lo = Fraction(lo)
        self.hi = Fraction(lo) if hi is None else Fraction(hi)
        assert self.lo <= self.hi

    def __add__(self, o):
        o = o if isinstance(o, I) else I(o)
        return I(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        o = o if isinstance(o, I) else I(o)
        return I(self.lo - o.hi, self.hi - o.lo)

    def __mul__(self, o):
        o = o if isinstance(o, I) else I(o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return I(min(p), max(p))

    __rmul__ = __mul__

    def sq(self):
        if self.lo >= 0:
            return I(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return I(self.hi * self.hi, self.lo * self.lo)
        return I(0, max(self.lo * self.lo, self.hi * self.hi))


SQRT_BITS = 200


def sqrt_lo(x):
    """rational s with 0 <= s <= sqrt(x)"""
    if x <= 0:
        return Fraction(0)
    return Fraction(isqrt((x.numerator << (2 * SQRT_BITS)) // x.denominator), 1 << SQRT_BITS)


def sqrt_hi(x):
    """rational s >= sqrt(x)"""
    n = -((-(x.numerator << (2 * SQRT_BITS))) // x.denominator)
    return Fraction(isqrt(n) + 1, 1 << SQRT_BITS)


E_TOTAL = Fraction(-769, 60)
A_ = Fraction(5, 9)          # m3 / (m2 + m3)
MU = Fraction(20, 9)         # m2 m3 / (m2 + m3)
NU = Fraction(9, 4)          # m1 (m2 + m3) / (m1 + m2 + m3)


def escape_check(box, rho_star):
    """box: 12 intervals enclosing the state at T. Returns (ok, details) for the given rational rho_star."""
    q1, q2, q3 = box[0:2], box[2:4], box[4:6]
    v1, v2, v3 = box[6:8], box[8:10], box[10:12]
    R = [q1[k] - (Fraction(4, 9) * q2[k] + Fraction(5, 9) * q3[k]) for k in (0, 1)]
    Rd = [v1[k] - (Fraction(4, 9) * v2[k] + Fraction(5, 9) * v3[k]) for k in (0, 1)]
    r = [q3[k] - q2[k] for k in (0, 1)]
    s2 = R[0].sq() + R[1].sq()
    r2 = r[0].sq() + r[1].sq()
    s0 = sqrt_lo(s2.lo)
    s_hi = sqrt_hi(s2.hi)
    RRd = R[0] * Rd[0] + R[1] * Rd[1]
    Lout = NU * (R[0] * Rd[1] - R[1] * Rd[0])
    d = {'rho*': rho_star, 's0': s0, '|r|^2 hi': r2.hi}
    if not r2.hi < rho_star * rho_star:
        return False, d
    u_star = s0 - A_ * rho_star
    if not u_star > 0:
        return False, d
    X = -E_TOTAL - Fraction(27) / u_star
    if not X > 0:
        return False, d
    rho1 = Fraction(20) / X
    d['rho1'] = rho1
    if not rho1 < rho_star:
        return False, d
    if not RRd.lo > 0:
        return False, d
    v0 = RRd.lo / s_hi
    u1 = s0 - A_ * rho1
    hh = v0 * v0 / 2 - Fraction(12) / u1
    d['v0'] = v0; d['h'] = hh
    if not hh > 0:
        return False, d
    w = sqrt_lo(2 * hh)
    if not w > 0:
        return False, d
    dL = Fraction(20) * rho1 * rho1 / w * (Fraction(1) / (2 * u1 * u1) + A_ * rho1 / (3 * u1 ** 3))
    Lam = Lout.lo if Lout.lo > 0 else (-Lout.hi if Lout.hi < 0 else Fraction(0))
    d['w'] = w; d['|L_out| lo'] = Lam; d['Delta L'] = dL
    if not Lam > dL:
        return False, d
    ell = (Lam - dL) / MU
    d['binary distance lower bound'] = ell * ell / 18
    d['speed of escape lower bound'] = w
    return True, d


def conserved_quantities_ok(box):
    m = MASSES
    q = [(box[2 * i], box[2 * i + 1]) for i in range(3)]
    v = [(box[6 + 2 * i], box[6 + 2 * i + 1]) for i in range(3)]
    kin = I(0)
    ang = I(0)
    for i in range(3):
        kin = kin + Fraction(m[i], 2) * (v[i][0].sq() + v[i][1].sq())
        ang = ang + m[i] * (q[i][0] * v[i][1] - q[i][1] * v[i][0])
    pot = I(0)
    for (i, j) in PAIRS:
        r2 = (q[j][0] - q[i][0]).sq() + (q[j][1] - q[i][1]).sq()
        inv = I(1 / sqrt_hi(r2.hi), 1 / sqrt_lo(r2.lo))
        pot = pot + m[i] * m[j] * inv
    energy = kin - pot
    log(f'consistency: energy in [{float(energy.lo):.17g}, {float(energy.hi):.17g}] (exact -769/60 = {-769 / 60:.17g}), '
        f'angular momentum in [{float(ang.lo):.3g}, {float(ang.hi):.3g}] (exact 0)')
    return energy.lo <= E_TOTAL <= energy.hi and ang.lo <= 0 <= ang.hi


# ----------------------------------------------------------------------------------------------------------------------

def main():
    t0 = time.time()
    log(f'P={P} N={N} kappa={KAPPA} NV={NV} T={T_END}')
    it = Integrator()
    next_report = 1.0
    proved = False
    try:
        while it.t < T_END:
            it.step()
            if float(it.t) >= next_report:
                next_report += 1.0
                cm = it.cm
                d = [math.hypot((cm[2 * j] - cm[2 * i]) / ONE, (cm[2 * j + 1] - cm[2 * i + 1]) / ONE) for (i, j) in PAIRS]
                log(f't={float(it.t):7.3f} steps={it.nsteps:6d} hull={float(np.max(it.hull())):.2e} '
                    f'd12={d[0]:.4f} d13={d[1]:.4f} d23={d[2]:.5f} cpu={time.time() - t0:.0f}s')
        eps = it.hull()
        log(f'validated enclosure reached t = {float(it.t):.6f} (exactly {it.t.numerator}/{it.t.denominator}) '
            f'after {it.nsteps} steps; max error radius {float(np.max(eps)):.3e}')
        log(f'largest local error bound {it.max_loc:.2e}, largest second-order bound {it.max_Q:.2e}, smallest step {it.min_h:.2e}')
        box = [I(Fraction(it.cm[k], ONE) - Fraction(float(eps[k])), Fraction(it.cm[k], ONE) + Fraction(float(eps[k])))
               for k in range(12)]
        for p_, (i, j) in enumerate(PAIRS):
            log(f'certified: |q{i + 1} - q{j + 1}| >= {math.sqrt(dn(it.min_dist2[p_])) * (1 - 1e-15):.6e} on [0, T]')
        # consistency check (not needed by the proof): the exact energy and angular momentum must lie in the
        # values computed from the enclosure; if not, the implementation is wrong and nothing is claimed
        if not conserved_quantities_ok(box):
            raise RuntimeError('energy / angular momentum not contained in the enclosure')
        for k10 in range(18, 31):                                   # rho* = 1.8, 1.9, ..., 3.0
            ok, d = escape_check(box, Fraction(k10, 10))
            if ok:
                proved = True
                log('escape criterion holds at T:')
                for key, val in d.items():
                    log(f'  {key} = {float(val):.6g}')
                break
        if not proved:
            log('escape criterion not verified')
    except Exception as exc:                                         # any failure: no claim beyond the trivial one
        log(f'validation failed: {exc!r}')
    log(f'total time {time.time() - t0:.0f}s')
    print(json.dumps({"interval": ["1", "1"] if proved else ["0", "1"]}))


if __name__ == '__main__':
    main()

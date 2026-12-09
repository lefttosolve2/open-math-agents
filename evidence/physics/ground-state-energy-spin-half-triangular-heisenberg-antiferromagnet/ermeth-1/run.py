# run.py -- certified upper bound on the ground-state energy per site e0 of the spin-1/2 triangular Heisenberg AFM.
# See README.md for the theorem (product of identical cluster states over a tiling) and the error analysis.
# Prints {"interval": ["-3/4", hi]} on its last line: -3/4 is the elementary triangle bound (README), hi the certified
# upper bound E_block / N rounded up to 6 decimals.
import os
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, time
import numpy as np
from fractions import Fraction

T0 = time.time()
W_, L_ = 6, 72                     # cluster: L_ columns x W_ rows of the triangular lattice
CHIS = [16,32,48,64,64]                       # DMRG bond-dimension schedule (one sweep each)
HX = [0.013567,-0.323023,0.303513,-0.006006,-0.332425,0.365975,0.324542,0.000000,0.000000,0.000000,0.000000,-0.335222,-0.311149,0.000000,0.000000,0.000000,0.000000,-0.005436,0.002378,0.000000,0.000000,0.000000,0.000000,0.323973,0.319063,0.000000,0.000000,0.000000,0.000000,-0.322004,-0.324704,0.000000,0.000000,0.000000,0.000000,0.004248,0.006507,0.000000,0.000000,0.000000,0.000000,0.319611,0.318885,0.000000,0.000000,0.000000,0.000000,-0.325585,-0.326450,0.000000,0.000000,0.000000,0.000000,0.006769,0.008152,0.000000,0.000000,0.000000,0.000000,0.318838,0.318473,0.000000,0.000000,0.000000,0.000000,-0.326587,-0.327140,0.000000,0.000000,0.000000,0.000000,0.008440,0.008987,0.000000,0.000000,0.000000,0.000000,0.318337,0.318225,0.000000,0.000000,0.000000,0.000000,-0.327358,-0.327496,0.000000,0.000000,0.000000,0.000000,0.009297,0.009435,0.000000,0.000000,0.000000,0.000000,0.318231,0.318152,0.000000,0.000000,0.000000,0.000000,-0.327727,-0.327662,0.000000,0.000000,0.000000,0.000000,0.009487,0.009613,0.000000,0.000000,0.000000,0.000000,0.318308,0.317998,0.000000,0.000000,0.000000,0.000000,-0.327698,-0.327748,0.000000,0.000000,0.000000,0.000000,0.009503,0.009856,0.000000,0.000000,0.000000,0.000000,0.318175,0.317852,0.000000,0.000000,0.000000,0.000000,-0.327704,-0.327873,0.000000,0.000000,0.000000,0.000000,0.009761,0.008987,0.000000,0.000000,0.000000,0.000000,0.318337,0.318225,0.000000,0.000000,0.000000,0.000000,-0.327358,-0.327496,0.000000,0.000000,0.000000,0.000000,0.009297,0.009435,0.000000,0.000000,0.000000,0.000000,0.318231,0.318152,0.000000,0.000000,0.000000,0.000000,-0.327727,-0.327662,0.000000,0.000000,0.000000,0.000000,0.009487,0.009613,0.000000,0.000000,0.000000,0.000000,0.318308,0.317998,0.000000,0.000000,0.000000,0.000000,-0.327698,-0.327748,0.000000,0.000000,0.000000,0.000000,0.009503,0.009856,0.000000,0.000000,0.000000,0.000000,0.318175,0.317852,0.000000,0.000000,0.000000,0.000000,-0.327704,-0.327873,0.000000,0.000000,0.000000,0.000000,0.009761,0.008987,0.000000,0.000000,0.000000,0.000000,0.318337,0.318225,0.000000,0.000000,0.000000,0.000000,-0.327358,-0.327496,0.000000,0.000000,0.000000,0.000000,0.009297,0.009435,0.000000,0.000000,0.000000,0.000000,0.318231,0.318152,0.000000,0.000000,0.000000,0.000000,-0.327727,-0.327662,0.000000,0.000000,0.000000,0.000000,0.009487,0.009613,0.000000,0.000000,0.000000,0.000000,0.318308,0.317998,0.000000,0.000000,0.000000,0.000000,-0.327698,-0.327748,0.000000,0.000000,0.000000,0.000000,0.009503,0.009856,0.000000,0.000000,0.000000,0.000000,0.318175,0.317852,0.000000,0.000000,0.000000,0.000000,-0.327704,-0.327873,0.000000,0.000000,0.000000,0.000000,0.009761,0.008987,0.000000,0.000000,0.000000,0.000000,0.318337,0.318225,0.000000,0.000000,0.000000,0.000000,-0.327358,-0.327496,0.000000,0.000000,0.000000,0.000000,0.009297,0.009435,0.000000,0.000000,0.000000,0.000000,0.318231,0.318152,0.000000,0.000000,0.000000,0.000000,-0.327727,-0.327662,0.000000,0.000000,0.000000,0.000000,0.009487,0.009613,0.000000,0.000000,0.000000,0.000000,0.318308,0.317998,0.000000,0.000000,0.000000,0.000000,-0.327698,-0.327748,0.000000,0.000000,0.000000,0.000000,0.009503,0.009856,0.000000,0.000000,0.000000,0.000000,0.318175,0.317852,0.000000,0.000000,0.000000,0.000000,-0.327704,-0.327873,0.000000,0.000000,0.000000,0.000000,0.009761,0.010127,0.000000,0.000000,0.000000,0.000000,0.317965,0.317911,0.000000,0.000000,0.000000,0.000000,-0.327914,-0.327963,0.000000,0.000000,0.000000,0.000000,0.010003,0.010057,0.000000,0.000000,0.000000,0.000000,0.317893,0.318205,0.000000,0.000000,0.000000,0.000000,-0.328040,-0.327790,0.000000,0.000000,0.000000,0.000000,0.010110,0.009795,0.000000,0.000000,0.000000,0.000000,0.317367,0.316485,0.000000,0.000000,0.000000,0.000000,-0.327220,-0.330528,0.000000,0.000000,0.000000,0.000000,0.011874,0.015854,0.000000,0.000000,0.000000,0.000000,0.305058,0.329753,0.000000,0.000000,0.000000,0.000000,-0.331082,-0.381645,0.327111,0.015746,-0.309470,0.318350,0.008521]
HZ = [0.699353,-0.164252,-0.189115,0.366269,-0.251232,-0.735398,-0.177838,0.000000,0.000000,0.000000,0.000000,-0.252987,-0.187984,0.000000,0.000000,0.000000,0.000000,0.373117,0.370063,0.000000,0.000000,0.000000,0.000000,-0.187438,-0.188658,0.000000,0.000000,0.000000,0.000000,-0.183643,-0.181020,0.000000,0.000000,0.000000,0.000000,0.372420,0.372049,0.000000,0.000000,0.000000,0.000000,-0.190240,-0.192434,0.000000,0.000000,0.000000,0.000000,-0.180848,-0.179545,0.000000,0.000000,0.000000,0.000000,0.372343,0.372590,0.000000,0.000000,0.000000,0.000000,-0.192694,-0.193673,0.000000,0.000000,0.000000,0.000000,-0.179350,-0.178760,0.000000,0.000000,0.000000,0.000000,0.372600,0.372717,0.000000,0.000000,0.000000,0.000000,-0.193960,-0.194327,0.000000,0.000000,0.000000,0.000000,-0.178498,-0.178291,0.000000,0.000000,0.000000,0.000000,0.372818,0.372851,0.000000,0.000000,0.000000,0.000000,-0.194618,-0.194639,0.000000,0.000000,0.000000,0.000000,-0.178282,-0.178139,0.000000,0.000000,0.000000,0.000000,0.372972,0.372823,0.000000,0.000000,0.000000,0.000000,-0.194705,-0.194818,0.000000,0.000000,0.000000,0.000000,-0.178273,-0.177993,0.000000,0.000000,0.000000,0.000000,0.372960,0.372741,0.000000,0.000000,0.000000,0.000000,-0.194697,-0.195030,0.000000,0.000000,0.000000,0.000000,-0.178088,-0.177700,0.000000,0.000000,0.000000,0.000000,0.372832,0.372717,0.000000,0.000000,0.000000,0.000000,-0.193960,-0.194327,0.000000,0.000000,0.000000,0.000000,-0.178498,-0.178291,0.000000,0.000000,0.000000,0.000000,0.372818,0.372851,0.000000,0.000000,0.000000,0.000000,-0.194618,-0.194639,0.000000,0.000000,0.000000,0.000000,-0.178282,-0.178139,0.000000,0.000000,0.000000,0.000000,0.372972,0.372823,0.000000,0.000000,0.000000,0.000000,-0.194705,-0.194818,0.000000,0.000000,0.000000,0.000000,-0.178273,-0.177993,0.000000,0.000000,0.000000,0.000000,0.372960,0.372741,0.000000,0.000000,0.000000,0.000000,-0.194697,-0.195030,0.000000,0.000000,0.000000,0.000000,-0.178088,-0.177700,0.000000,0.000000,0.000000,0.000000,0.372832,0.372717,0.000000,0.000000,0.000000,0.000000,-0.193960,-0.194327,0.000000,0.000000,0.000000,0.000000,-0.178498,-0.178291,0.000000,0.000000,0.000000,0.000000,0.372818,0.372851,0.000000,0.000000,0.000000,0.000000,-0.194618,-0.194639,0.000000,0.000000,0.000000,0.000000,-0.178282,-0.178139,0.000000,0.000000,0.000000,0.000000,0.372972,0.372823,0.000000,0.000000,0.000000,0.000000,-0.194705,-0.194818,0.000000,0.000000,0.000000,0.000000,-0.178273,-0.177993,0.000000,0.000000,0.000000,0.000000,0.372960,0.372741,0.000000,0.000000,0.000000,0.000000,-0.194697,-0.195030,0.000000,0.000000,0.000000,0.000000,-0.178088,-0.177700,0.000000,0.000000,0.000000,0.000000,0.372832,0.372717,0.000000,0.000000,0.000000,0.000000,-0.193960,-0.194327,0.000000,0.000000,0.000000,0.000000,-0.178498,-0.178291,0.000000,0.000000,0.000000,0.000000,0.372818,0.372851,0.000000,0.000000,0.000000,0.000000,-0.194618,-0.194639,0.000000,0.000000,0.000000,0.000000,-0.178282,-0.178139,0.000000,0.000000,0.000000,0.000000,0.372972,0.372823,0.000000,0.000000,0.000000,0.000000,-0.194705,-0.194818,0.000000,0.000000,0.000000,0.000000,-0.178273,-0.177993,0.000000,0.000000,0.000000,0.000000,0.372960,0.372741,0.000000,0.000000,0.000000,0.000000,-0.194697,-0.195030,0.000000,0.000000,0.000000,0.000000,-0.178088,-0.177700,0.000000,0.000000,0.000000,0.000000,0.372832,0.372819,0.000000,0.000000,0.000000,0.000000,-0.194964,-0.195187,0.000000,0.000000,0.000000,0.000000,-0.177821,-0.177759,0.000000,0.000000,0.000000,0.000000,0.372908,0.372909,0.000000,0.000000,0.000000,0.000000,-0.195163,-0.195041,0.000000,0.000000,0.000000,0.000000,-0.177746,-0.177632,0.000000,0.000000,0.000000,0.000000,0.372680,0.373275,0.000000,0.000000,0.000000,0.000000,-0.195155,-0.195249,0.000000,0.000000,0.000000,0.000000,-0.175975,-0.177881,0.000000,0.000000,0.000000,0.000000,0.370799,0.373839,0.000000,0.000000,0.000000,0.000000,-0.199578,-0.261696,0.000000,0.000000,0.000000,0.000000,-0.167176,-0.724351,-0.259472,0.367100,-0.180758,-0.174380,0.700180]
# HX, HZ: boundary fields used only to steer the optimisation (any values give a valid bound).

# ---------------------------------------------------------------- DMRG (numpy, no symmetries)
"""Two-site DMRG (numpy only, no symmetries) for the spin-1/2 Heisenberg model on an open triangular strip.
Sites ordered column-major: i = x*w + y, x = 0..L-1 (length), y = 0..w-1 (width).
Bonds: (x,y)-(x,y+1), (x,y)-(x+1,y), (x,y)-(x+1,y-1)."""
import numpy as np, time, sys

Sp = np.array([[0., 1.], [0., 0.]]); Sm = Sp.T.copy(); Sz = np.diag([0.5, -0.5]); I2 = np.eye(2)


def bonds_strip(w, L):
    B = []
    for x in range(L):
        for y in range(w):
            i = x * w + y
            if y + 1 < w: B.append((i, i + 1))
            if x + 1 < L: B.append((i, i + w))
            if x + 1 < L and y >= 1: B.append((i, i + w - 1))
    return B


def build_mpo(N, bonds):
    R = max(j - i for i, j in bonds)
    D = 2 + 3 * R
    J = {}
    for i, j in bonds: J[(i, j)] = 1.0
    ops_emit = [Sp, Sm, Sz]; ops_abs = [0.5 * Sm, 0.5 * Sp, Sz]
    ch = lambda a, k: 1 + a * R + (k - 1)
    Ws = []
    for j in range(N):
        W = np.zeros((D, D, 2, 2))
        W[0, 0] = I2; W[D - 1, D - 1] = I2
        for a in range(3):
            W[0, ch(a, 1)] = ops_emit[a]
            for k in range(1, R):
                W[ch(a, k), ch(a, k + 1)] = I2
            for k in range(1, R + 1):
                if (j - k, j) in J:
                    W[ch(a, k), D - 1] = J[(j - k, j)] * ops_abs[a]
        Ws.append(W)
    Ws[0] = Ws[0][:1]; Ws[-1] = Ws[-1][:, D - 1:]
    return Ws


def lanczos(mv, v0, k=30, tol=1e-11):
    V = [v0 / np.linalg.norm(v0)]; a = []; b = []
    for it in range(k):
        w_ = mv(V[-1]); al = np.dot(w_, V[-1]); a.append(al)
        w_ = w_ - al * V[-1] - (b[-1] * V[-2] if b else 0)
        for v in V: w_ -= np.dot(w_, v) * v
        be = np.linalg.norm(w_)
        if be < tol or it == k - 1: break
        b.append(be); V.append(w_ / be)
    T = np.diag(a) + np.diag(b[:len(a) - 1], 1) + np.diag(b[:len(a) - 1], -1)
    ev, evec = np.linalg.eigh(T)
    x = sum(evec[i, 0] * V[i] for i in range(len(a)))
    return ev[0], x / np.linalg.norm(x)


class DMRG:
    def __init__(self, Ws, chi0=8, seed=1):
        self.W = Ws; self.N = len(Ws)
        rng = np.random.default_rng(seed)
        M = []; chis = [1]
        for i in range(self.N):
            c = min(chi0, 2 ** (i + 1), 2 ** (self.N - i - 1))
            M.append(rng.standard_normal((chis[-1], 2, c))); chis.append(c)
        self.M = M
        # right-canonicalize
        for i in range(self.N - 1, 0, -1):
            a, s, c = self.M[i].shape
            q, r = np.linalg.qr(self.M[i].reshape(a, s * c).T)
            self.M[i] = q.T.reshape(-1, s, c); self.M[i - 1] = np.tensordot(self.M[i - 1], r.T / np.linalg.norm(r), (2, 0))
        self.M[0] /= np.linalg.norm(self.M[0])
        self.Lenv = [None] * (self.N + 1); self.Renv = [None] * (self.N + 1)
        self.Lenv[0] = np.ones((1, 1, 1)); self.Renv[self.N] = np.ones((1, 1, 1))
        for i in range(self.N - 1, -1, -1): self.Renv[i] = self.upR(self.Renv[i + 1], self.M[i], self.W[i])

    @staticmethod
    def upL(Lv, A, W):  # Lv (a, m, a'), A (a, s, b)
        t = np.tensordot(Lv, A, (0, 0))            # m a' s b
        t = np.tensordot(t, W, ([0, 2], [0, 2]))   # a' b m' t
        return np.tensordot(t, A, ([0, 3], [0, 1]))  # b m' b'

    @staticmethod
    def upR(Rv, B, W):
        t = np.tensordot(B, Rv, (2, 0))            # a s m b'
        t = np.tensordot(t, W, ([1, 2], [2, 1]))   # a b' m t
        return np.tensordot(t, B, ([3, 1], [1, 2])).transpose(0, 1, 2)  # a m a'

    def mv2(self, i, shape):
        Lv, Rv, W1, W2 = self.Lenv[i], self.Renv[i + 2], self.W[i], self.W[i + 1]
        def f(x):
            th = x.reshape(shape)                        # a s1 s2 b
            t = np.tensordot(Lv, th, (2, 0))             # a m s1 s2 b
            t = np.tensordot(t, W1, ([1, 2], [0, 3]))    # a s2 b m' s1'
            t = np.tensordot(t, W2, ([3, 1], [0, 3]))    # a b s1' m'' s2'
            t = np.tensordot(t, Rv, ([1, 3], [2, 1]))    # a s1' s2' b
            return t.reshape(-1)
        return f

    def sweep(self, chi, cutoff=1e-12):
        E = None; trunc = 0
        order = list(range(self.N - 1)) + list(range(self.N - 2, -1, -1))
        for step, i in enumerate(order):
            right = step < self.N - 1
            th = np.tensordot(self.M[i], self.M[i + 1], (2, 0))
            shape = th.shape
            E, x = lanczos(self.mv2(i, shape), th.reshape(-1), k=12)
            th = x.reshape(shape[0] * 2, 2 * shape[3])
            U, S, Vh = np.linalg.svd(th, full_matrices=False)
            keep = min(chi, int(np.sum(S > cutoff * S[0])))
            trunc = max(trunc, np.sum(S[keep:] ** 2))
            U, S, Vh = U[:, :keep], S[:keep] / np.linalg.norm(S[:keep]), Vh[:keep]
            if right:
                self.M[i] = U.reshape(shape[0], 2, keep)
                self.M[i + 1] = (np.diag(S) @ Vh).reshape(keep, 2, shape[3])
                self.Lenv[i + 1] = self.upL(self.Lenv[i], self.M[i], self.W[i])
            else:
                self.M[i] = (U @ np.diag(S)).reshape(shape[0], 2, keep)
                self.M[i + 1] = Vh.reshape(keep, 2, shape[3])
                self.Renv[i + 1] = self.upR(self.Renv[i + 2], self.M[i + 1], self.W[i + 1])
        return E, trunc



# ---------------------------------------------------------------- certified evaluation
"""Rigorous evaluation of E_block for a real MPS, O(N w chi^3).
Left environments X (bra index, ket index) are propagated by Phi^O(X) = sum_{s,t} O[s,t] A_s^T X A_t and bounded in
operator norm; right environments R by Psi(R) = sum_s A_s R A_s^T, bounded in trace norm. A value is Tr(X R^T)."""
import numpy as np
from fractions import Fraction

U = 2.0 ** -53
def gam(n): return n * U / (1 - n * U)
SAFE = 1 + 1e-9    # slack on every norm computed in floating point (relative error <= n u < 1e-11 for n <= 1e5 entries)

SP = np.array([[0., 1.], [0., 0.]]); SM = SP.T.copy(); SZ = np.diag([0.5, -0.5]); ID = np.eye(2)
SX = 0.5 * (SP + SM)
OPS = {'I': ID, 'Sz': SZ, 'Sp': SP, 'Sm': SM, 'Sx': SX}
OPNORM = {'I': 1.0, 'Sz': 0.5, 'Sp': 1.0, 'Sm': 1.0, 'Sx': 0.5}
fro = lambda A: float(np.linalg.norm(A)) * SAFE


def left_canonical(M):
    M = [m.copy() for m in M]
    for i in range(len(M)):
        a, s, b = M[i].shape
        q, r = np.linalg.qr(M[i].reshape(a * s, b))
        M[i] = q.reshape(a, s, -1)
        if i + 1 < len(M): M[i + 1] = np.tensordot(r, M[i + 1], (1, 0))
    return M


def kappa(A):
    """Rigorous bound on ||G||_2, G = sum_s A_s^T A_s (= ||Phi(I)||_op = ||Psi||_{1->1})."""
    a, s, b = A.shape
    G = sum(A[:, t, :].T @ A[:, t, :] for t in range(s))
    nA2 = sum(fro(A[:, t, :]) ** 2 for t in range(s))
    D = fro(G - np.eye(b))
    err = gam(a + 2) * nA2 + U * (D + np.sqrt(b))   # rounding of G, then of G - I
    return 1.0 + (D + err) * SAFE


def lstep(X, A, op):
    """Phi^op(X) and a Frobenius bound on its rounding error."""
    a, _, b = A.shape
    O = OPS[op]; nX = fro(X)
    Y = np.zeros((b, b)); tsum = 0.0; n = 0; r = 0.0
    XA = {}
    for s in range(2):
        for t in range(2):
            c = O[s, t]
            if c == 0: continue
            if t not in XA: XA[t] = X @ A[:, t, :]
            T = A[:, s, :].T @ XA[t]
            nAs, nAt = fro(A[:, s, :]), fro(A[:, t, :])
            r += abs(c) * gam(a) * (nX * nAt * nAs + fro(XA[t]) * nAs)
            T = c * T; Y = Y + T; tsum += fro(T); n += 1
    return Y, (r + gam(max(n, 1)) * tsum) * SAFE


def rstep(R, A):
    """Psi(R) and a Frobenius bound on its rounding error."""
    a, _, b = A.shape
    nR = fro(R); Y = np.zeros((a, a)); tsum = 0.0; r = 0.0
    for s in range(2):
        As = A[:, s, :]; AR = As @ R; T = AR @ As.T
        r += gam(b) * fro(As) * nR * fro(As) + gam(b) * fro(AR) * fro(As)
        Y = Y + T; tsum += fro(T)
    return Y, (r + gam(2) * tsum) * SAFE


def pair(X, eX, R, fR):
    """Tr(X R^T) for exact X, R within operator-norm distance eX of X (computed) and trace-norm distance fR of R."""
    v = float(np.sum(X * R))
    n = X.size
    nR1 = np.sqrt(R.shape[0]) * fro(R)          # trace norm of computed R
    err = eX * (nR1 + fR) + fro(X) * fR + gam(n) * fro(X) * fro(R)
    return v, err * SAFE


def certify(M, inner, outer):
    M = left_canonical(M)
    N = len(M)
    kap = [kappa(A) for A in M]
    Lx = [np.ones((1, 1))]; Le = [0.0]
    for k in range(N):
        Y, r = lstep(Lx[-1], M[k], 'I'); Lx.append(Y); Le.append(kap[k] * Le[-1] + r * SAFE)
    Rx = [None] * (N + 1); Rf = [0.0] * (N + 1); Rx[N] = np.ones((1, 1))
    for k in range(N - 1, -1, -1):
        Y, r = rstep(Rx[k + 1], M[k])
        Rx[k] = Y; Rf[k] = kap[k] * Rf[k + 1] + np.sqrt(Y.shape[0]) * r * SAFE
    Z = pair(Lx[N], Le[N], np.ones((1, 1)), 0.0)
    mags = {}
    for i in range(N):
        for c in ('Sx', 'Sz'):
            Y, r = lstep(Lx[i], M[i], c)
            mags[(i, c)] = pair(Y, kap[i] * OPNORM[c] * Le[i] + r, Rx[i + 1], Rf[i + 1])
    by_i = {}
    for i, j in inner: by_i.setdefault(i, []).append(j)
    Hv = 0.0; He = 0.0; nterms = 0; habs = 0.0
    for i, js in by_i.items():
        jmax = max(js)
        for (oi, oj, c) in (('Sz', 'Sz', 1.0), ('Sp', 'Sm', 0.5), ('Sm', 'Sp', 0.5)):
            X, r = lstep(Lx[i], M[i], oi); e = kap[i] * OPNORM[oi] * Le[i] + r
            for k in range(i + 1, jmax + 1):
                if k in js:
                    Y, r2 = lstep(X, M[k], oj)
                    v, ev = pair(Y, kap[k] * OPNORM[oj] * e + r2, Rx[k + 1], Rf[k + 1])
                    Hv += c * v; He += c * ev; nterms += 1; habs += abs(c * v)
                if k < jmax:
                    X, r2 = lstep(X, M[k], 'I'); e = kap[k] * e + r2
    He = (He + gam(nterms) * habs * 2) * SAFE   # rounding of the sum of nterms values (gamma_n sum |terms|, doubled)
    return Z, (Hv, He), mags


def interval_energy(Z, H, mags, outer):
    F = Fraction
    def iv(p): return (F(p[0]) - F(p[1]), F(p[0]) + F(p[1]))
    def mul(x, y):
        p = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]; return (min(p), max(p))
    def add(x, y): return (x[0] + y[0], x[1] + y[1])
    Zi = iv(Z); assert Zi[0] > 0
    inv = (1 / Zi[1], 1 / Zi[0])
    E = mul(iv(H), inv)
    acc = (F(0), F(0))
    for i, j in outer:
        for c in ('Sx', 'Sz'):
            acc = add(acc, mul(iv(mags[(i, c)]), iv(mags[(j, c)])))
    return add(E, mul((acc[0] / 2, acc[1] / 2), mul(inv, inv)))

# ---------------------------------------------------------------- geometry
def geometry(w, L):
    idx = lambda x, y: x * w + y
    inner, outer = [], []
    for x in range(L):
        for y in range(w):
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)):
                X, Y = x + dx, y + dy
                if 0 <= X < L and 0 <= Y < w:
                    if idx(x, y) < idx(X, Y): inner.append((idx(x, y), idx(X, Y)))
                else:
                    outer.append((idx(x, y), idx(X % L, Y % w)))
    return inner, outer



def sanity_checks():
    """(1) The product-state energy identity of README section 1, by brute force: a random real 4-site state on a
    2x2 block, copied over the 4x4 torus (16 spins). (2) certify() against dense linear algebra on a 2x3 block."""
    rng = np.random.default_rng(7)
    def op1(o, i, n):
        m = np.array([[1.]])
        for k in range(n): m = np.kron(m, o if k == i else ID)
        return m
    def dense_block_energy(psi, w, L):
        n = w * L; inner, outer = geometry(w, L); Z = psi @ psi
        H = sum(op1(SZ, i, n) @ op1(SZ, j, n) + 0.5 * (op1(SP, i, n) @ op1(SM, j, n) + op1(SM, i, n) @ op1(SP, j, n))
                for i, j in inner)
        mx = [psi @ op1(SX, i, n) @ psi / Z for i in range(n)]; mz = [psi @ op1(SZ, i, n) @ psi / Z for i in range(n)]
        return psi @ H @ psi / Z + 0.5 * sum(mx[i] * mx[j] + mz[i] * mz[j] for i, j in outer)
    # (1)
    w = L = 2; n = 4; P = 4; NT = P * P
    psi = rng.standard_normal(2 ** n); psi /= np.linalg.norm(psi)
    def g(X, Y):
        X %= P; Y %= P; b = (X // L) * (P // w) + (Y // w); return b * n + (X % L) * w + (Y % w)
    bonds = set()
    for X in range(P):
        for Y in range(P):
            for dx, dy in ((1, 0), (0, 1), (1, -1)):
                a, b = g(X, Y), g(X + dx, Y + dy); bonds.add((min(a, b), max(a, b)))
    assert len(bonds) == 3 * NT
    Psi = psi
    for _ in range(NT // n - 1): Psi = np.kron(Psi, psi)
    idx = np.arange(2 ** NT); E = 0.0
    for a, b in bonds:
        sa = (idx >> (NT - 1 - a)) & 1; sb = (idx >> (NT - 1 - b)) & 1
        E += np.sum(Psi ** 2 * np.where(sa == sb, 0.25, -0.25))
        E += 0.5 * np.sum(np.where(sa != sb, Psi * Psi[idx ^ ((1 << (NT - 1 - a)) | (1 << (NT - 1 - b)))], 0))
    assert abs(E - (NT // n) * dense_block_energy(psi, w, L)) < 1e-10
    # (2)
    w, L = 2, 3; n = 6; chi = 4
    M = [rng.standard_normal((1 if i == 0 else chi, 2, 1 if i == n - 1 else chi)) for i in range(n)]
    psi = M[0]
    for A in M[1:]: psi = np.tensordot(psi, A, (psi.ndim - 1, 0))
    psi = psi.reshape(-1)
    inner, outer = geometry(w, L)
    Z, H, mags = certify(M, inner, outer)
    lo, hi = interval_energy(Z, H, mags, outer)
    ex = Fraction(float(dense_block_energy(psi, w, L)))
    assert lo - Fraction(1, 10 ** 9) <= ex <= hi + Fraction(1, 10 ** 9) and hi - lo < Fraction(1, 10 ** 8)


def main():
    sanity_checks()
    w, L = W_, L_; N = w * L
    inner, outer = geometry(w, L)
    # sanity: every site has 6 neighbours, inside or outside
    deg = [0] * N
    for i, j in inner: deg[i] += 1; deg[j] += 1
    for i, j in outer: deg[i] += 1
    assert all(d == 6 for d in deg)
    Ws = build_mpo(N, inner)
    for j in range(N):
        Ws[j][0, -1] = Ws[j][0, -1] + HX[j] * 0.5 * (Sp + Sm) + HZ[j] * Sz
    d = DMRG(Ws, chi0=8, seed=1)
    for chi in CHIS:
        E, tr = d.sweep(chi)
        print(f'sweep chi={chi} E_eff={E:.6f} trunc={tr:.1e} t={time.time()-T0:.0f}s', file=sys.stderr, flush=True)
    Z, H, mags = certify(d.M, inner, outer)
    lo, hi = interval_energy(Z, H, mags, outer)
    print(f'E_block/N in [{float(lo)/N:.9f}, {float(hi)/N:.9f}]  (errors: Z {Z[1]:.1e}, H {H[1]:.1e})  '
          f't={time.time()-T0:.0f}s', file=sys.stderr, flush=True)
    ub = hi / N
    D = 10 ** 6
    ub_num = -((-ub * D).__floor__())           # ceil(ub * D)
    print(json.dumps({"interval": ["-3/4", f"{ub_num}/{D}"]}))


main()

#!/usr/bin/env python3
"""Rigorous certified enclosure of the thermodynamic-limit ground-state energy per site e_0
of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the square lattice Z^2:

    H_L = sum_{<i,j>} S_i . S_j   on Lambda_L = (Z / L Z)^2,   S_i = sigma_i / 2,   J = 1,
    e_0 = lim_{L -> infinity} E_0(L) / L^2.

All bound arithmetic in this script uses exact Python integers, exact int64 limbs (with explicit
no-overflow assertions), and exact rational arithmetic (fractions.Fraction). No floating-point
arithmetic is used anywhere in the computation of either endpoint.

1. THERMODYNAMIC-LIMIT LOWER BOUND  (e_0 >= -195958521491202253 / 288230333823229249 > -0.68):
   For any L >= 25, let rho_GS = P_GS / Tr(P_GS) be the normalised projection onto the ground-state
   eigenspace ker(H_L - E_0(L) I) on (C^2)^{otimes L^2}, and w(A) = Tr(rho_GS A). Since H_L is real
   symmetric in the computational Z-basis and commutes with lattice translations Z_L^2, the square
   point group D_4 (order 8), and global SU(2) spin rotations U^{otimes L^2}:
     - Reality: w(P) = 0 whenever a Pauli string P contains an odd number of Y factors (P^T = -P).
     - Symmetry orbits: w is invariant under translations, D_4, and the 24 proper cube rotations
       O_spin subset SO(3) acting as signed permutations of {X, Y, Z} with det = +1. Every local
       Pauli string P supported in [-6, 6]^2 (diameter <= 12 < L/2, so no torus wrap-around occurs
       for any L >= 25) either vanishes identically by symmetry/reality or satisfies w(P) = s_P z_o
       for a unique canonical orbit representative rep_o with |z_o| = |w(rep_o)| <= ||rep_o|| = 1.
     - Moment positivity: For real operators tilde_P = i^{n_Y(P) mod 2} P in sectors B_0 (chi=(0,0),
       N=1302) and B_1 (chi=(1,0), N=1343) supported in [-6, 6]^2, the moment matrices
       M_f[a, b] = w(tilde_P_a^dagger tilde_P_b) are positive semidefinite.
     - Cluster RDM positivity: On the 3x3 square C = {-1, 0, 1}^2 (9 spins), the scaled reduced
       density matrix 2^9 rho_C = sum_{P on C} w(P) P is positive semidefinite on (C^2)^{otimes 9}.
     - Continuous SU(2) invariance: Since [sum_{r in Lambda_L} Z_r, rho_GS] = 0, for every local
       Pauli string P on C with odd n_Y(P), (2i)^{-1} w([sum_r Z_r, P]) = 0 gives an exact homogeneous
       linear identity among even-n_Y orbit expectations.
   The embedded certificate supplies integer matrices H_{f,k} (lifted by exact integer symmetry
   projectors W_{f,k} to F_f = concat_k(W_{f,k} H_{f,k})) and R_0 so that Q_f = F_f F_f^T / 2^{2K}
   and Q_RDM = R_0 R_0^T / 2^{2K} are positive semidefinite by construction (sums of squares), plus
   rational multipliers lam_j = m_j / 2^{KL} for the SU(2) equalities. Expanding in exact arithmetic:
       0 <= Tr(Q_0 M_0) + Tr(Q_1 M_1) + Tr(Q_RDM * 2^9 rho_C) + sum_j lam_j * su2_row_j(w)
          = c_I + t_nn z_nn + sum_{o != nn} t_o z_o.
   Using E_0(L)/L^2 = 2 w(S_0 . S_{e_1}) = (3/2) s_nn z_nn and |z_o| <= 1 for every o != nn yields
       E_0(L) / L^2 >= -(c_I + sum_{o != nn} |t_o|) / beta,   beta = (2/3) t_nn s_nn > 0,
   for every L >= 25, and hence in the thermodynamic limit L -> infinity.

2. INFINITE-LATTICE VARIATIONAL UPPER BOUND  (e_0 <= -0.659851990448981986):
   A translation-invariant 3-layer 2x2-plaquette local orthogonal circuit on Z^2 prepares normalised
   rational 4-spin states |psi_A> on plaquettes (2m, 2n) + {0,1}^2 (via exact rational stereographic
   projection from the Neel state), followed by exact rational Cayley-orthogonal 4-spin gates
   U_B = (I + A_B)^{-1}(I - A_B) on (2m+1, 2n) + {0,1}^2 and U_C = (I + A_C)^{-1}(I - A_C) on
   (2m+1, 2n+1) + {0,1}^2 (A_B, A_C skew-symmetric over Q). For every 2m x 2m periodic torus with
   m >= 3, every bond's backward causal cone has <= 8 active spins at layers B and C without wrapping
   around the torus, so E_0(2m)/(2m)^2 <= E_circuit identically in Q. Both reduced-channel contraction
   and explicit 8-site (256x256) density-matrix evaluation are checked to agree identically in Q.
"""

import base64
from fractions import Fraction
import io
from itertools import combinations, product
import json
import lzma
from math import gcd
import sys
import time
import numpy as np

T_START_NS = time.perf_counter_ns()


def log_err(msg):
    elapsed_ms = (time.perf_counter_ns() - T_START_NS) // 1_000_000
    sec, ms = divmod(elapsed_ms, 1000)
    print(f"[{sec:4d}.{ms:03d}s] {msg}", file=sys.stderr, flush=True)


def frac_to_dec_floor_abs(frac, digits=12):
    """Exact integer truncation of a Fraction to `digits` decimal places (for diagnostic logs)."""
    sign = "-" if frac < 0 else ""
    num = abs(frac.numerator)
    den = frac.denominator
    scale = 10 ** digits
    ip, fp = divmod((num * scale) // den, scale)
    return f"{sign}{ip}.{fp:0{digits}d}"


def frac_to_dec_ceil(frac, digits=18):
    """Exact outward-rounded upper bound decimal string b_str with frac <= Fraction(b_str)."""
    scale = 10 ** digits
    ceil_scaled = -((-frac.numerator * scale) // frac.denominator)
    sign = "-" if ceil_scaled < 0 else ""
    ip, fp = divmod(abs(ceil_scaled), scale)
    s = f"{sign}{ip}.{fp:0{digits}d}"
    assert frac <= Fraction(s)
    return s


# ================================================================================================
# PART 1: EXACT THERMODYNAMIC-LIMIT DUAL SOS + 3x3 RDM + SU(2) LOWER BOUND VERIFIER
# ================================================================================================

if hasattr(np, "bitwise_count"):
    def popc(a):
        return np.bitwise_count(a).sum(axis=-1, dtype=np.int64)
else:
    _POP_TAB = np.array([bin(i).count("1") for i in range(256)], dtype=np.int64)

    def popc(a):
        a = np.ascontiguousarray(a)
        b = a.view(np.uint8).reshape(a.shape[:-1] + (-1,))
        return _POP_TAB[b].sum(axis=-1, dtype=np.int64)


# Square-lattice point group D_4 (8 elements) with exact integer character table (scaled by 1 or 2)
D4 = [(sw, sx, sy) for sw in (0, 1) for sx in (1, -1) for sy in (1, -1)]


def _build_d4_chars_int():
    out = []
    for sw in (0, 1):
        for sx in (1, -1):
            for sy in (1, -1):
                if sw == 0 and sx == 1 and sy == 1:
                    typ = "I"
                elif sw == 0 and sx == -1 and sy == -1:
                    typ = "C2"
                elif sw == 1 and sx != sy:
                    typ = "C4"
                elif sw == 0 and sx != sy:
                    typ = "sig_ax"
                else:
                    typ = "sig_diag"
                c_A1 = 1
                c_A2 = 1 if typ in ("I", "C2", "C4") else -1
                c_B1 = 1 if typ in ("I", "C2", "sig_ax") else -1
                c_B2 = 1 if typ in ("I", "C2", "sig_diag") else -1
                if sw == 0:
                    if sx == 1 and sy == 1:
                        c_Ex2 = 2
                    elif sx == -1 and sy == 1:
                        c_Ex2 = -2
                    elif sx == 1 and sy == -1:
                        c_Ex2 = 2
                    else:
                        c_Ex2 = -2
                else:
                    c_Ex2 = 0
                out.append(((sw, sx, sy), (c_A1, c_A2, c_B1, c_B2, c_Ex2)))
    return out


D4_FULL_INT = _build_d4_chars_int()

# Signed Pauli-letter permutations (1=X, 2=Y, 3=Z) in SO(3) (det == +1):
# S3 coset reps in O_spin (mod Klein-4 V4) and Z2 subgroup preserving chi=(1,0).
S3 = [
    ((0, 1, 2, 3), (1, 1, 1, 1)),
    ((0, 2, 3, 1), (1, 1, 1, 1)),
    ((0, 3, 1, 2), (1, 1, 1, 1)),
    ((0, 2, 1, 3), (1, -1, -1, -1)),
    ((0, 1, 3, 2), (1, -1, -1, -1)),
    ((0, 3, 2, 1), (1, -1, -1, -1)),
]
Z2 = [
    ((0, 1, 2, 3), (1, 1, 1, 1)),
    ((0, 3, 2, 1), (1, 1, -1, 1)),
]


def check_spin_groups_exact():
    """Verify in exact integer arithmetic that every element of S3 and Z2 has det == +1 and is closed."""
    def mat3(g):
        perm, sg = g
        M = [[0, 0, 0] for _ in range(3)]
        for a in (1, 2, 3):
            M[perm[a] - 1][a - 1] = sg[a]
        return M

    def det3(M):
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )

    def mul3(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    for G in (S3, Z2):
        mats = [mat3(g) for g in G]
        for M in mats:
            assert det3(M) == 1
        for A in mats:
            for B in mats:
                C = mul3(A, B)
                assert C in mats


def d4_xy(x, y, g):
    sw, sx, sy = g
    return (sx * y, sy * x) if sw else (sx * x, sy * y)


def chi_tuple(pt):
    nx = sum(1 for _, p in pt if p == 1)
    ny = sum(1 for _, p in pt if p == 2)
    nz = sum(1 for _, p in pt if p == 3)
    return ((ny + nz) & 1, (nx + nz) & 1)


def rect_coords(R):
    return sorted((x, y) for x in range(-R, R + 1) for y in range(-R, R + 1))


def diamond_coords(R):
    return sorted((x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if abs(x) + abs(y) <= R)


def d4_translates(base_shape, patch_set):
    subs = set()
    for d in D4:
        img = [d4_xy(x, y, d) for x, y in base_shape]
        for ax, ay in patch_set:
            dx = ax - img[0][0]
            dy = ay - img[0][1]
            sh = tuple(sorted((x + dx, y + dy) for x, y in img))
            if all(c in patch_set for c in sh):
                subs.add(sh)
    return sorted(subs)


def paulis_on(sites, min_w, max_w):
    out = []
    n = len(sites)
    for w in range(min_w, max_w + 1):
        for idxs in combinations(range(n), w):
            for ps in product((1, 2, 3), repeat=w):
                out.append(tuple(sorted((sites[idxs[k]], ps[k]) for k in range(w))))
    return out


def build_sos_bases():
    """Deterministically construct the D4 x Spin-closed Pauli bases B0, B1 supported in [-6, 6]^2."""
    LSH = [(0, 0), (1, 0), (0, 1)]
    LINE3 = [(-1, 0), (0, 0), (1, 0)]
    PLAQ = [(0, 0), (1, 0), (0, 1), (1, 1)]
    BOND = [(0, 0), (1, 0)]
    DIAG = [(0, 0), (1, 1)]
    TET = [
        [(0, 0), (1, 0), (2, 0), (3, 0)],
        [(0, 0), (1, 0), (2, 0), (2, 1)],
        [(0, 0), (1, 0), (2, 0), (1, 1)],
        [(0, 0), (1, 0), (1, 1), (2, 1)],
    ]
    SHORT_PAIRS = [
        [(0, 0), (1, 0)],
        [(0, 0), (1, 1)],
        [(0, 0), (2, 0)],
        [(0, 0), (2, 1)],
    ]
    anchored_3 = [((0, 0), (x, y)) for x in range(-3, 4) for y in range(-3, 4) if (x, y) != (0, 0)]
    anchored_closed = sorted({
        tuple(sorted(d4_xy(x, y, d) for x, y in st))
        for st in anchored_3 for d in D4
    })

    pts = set()
    pts.update(paulis_on(rect_coords(6), 1, 1))
    pts.update(paulis_on(diamond_coords(2), 2, 2))
    for st in anchored_closed:
        pts.update(paulis_on(list(st), 2, 2))
    for sh in (LSH, LINE3):
        for spc in d4_translates(sh, set(diamond_coords(3))):
            pts.update(paulis_on(list(spc), 3, 3))
    for spc in d4_translates(PLAQ, set(rect_coords(1))):
        pts.update(paulis_on(list(spc), 3, 4))
    for sh in (BOND, DIAG):
        for spc in d4_translates(sh, set(rect_coords(2))):
            pts.update(paulis_on(list(spc), 2, 2))
    for sh in SHORT_PAIRS:
        for spc in d4_translates(sh, set(diamond_coords(3))):
            pts.update(paulis_on(list(spc), 2, 2))
    for sh in TET:
        for spc in d4_translates(sh, set(diamond_coords(1))):
            pts.update(paulis_on(list(spc), 4, 4))

    B0, B1 = [], []
    for pt in pts:
        for (x, y), _ in pt:
            assert -6 <= x <= 6 and -6 <= y <= 6
        ch = chi_tuple(pt)
        if ch == (0, 0):
            B0.append(pt)
        elif ch == (1, 0):
            B1.append(pt)
    B0.sort()
    B1.sort()
    return B0, B1


def sym_blocks_integer(B, sector):
    """Deterministically construct exact integer basis matrices W_k for each D4 x Spin irrep block."""
    if sector == (0, 0):
        spin_reps = S3
        spin_weights_int = [
            (1, 1, 1, 1, 1, 1),
            (1, 1, 1, -1, -1, -1),
            (2, -1, -1, 2, -1, -1),
        ]
        spin_denom = 6
    else:
        spin_reps = Z2
        spin_weights_int = [
            (1, 1),
            (1, -1),
        ]
        spin_denom = 2

    idx_map = {pt: i for i, pt in enumerate(B)}
    N = len(B)
    visited = np.zeros(N, dtype=bool)
    n_sp = len(spin_weights_int)
    cols = [[[] for _ in range(n_sp)] for _ in range(5)]

    def apply_d4_pt(pt, d):
        return tuple(sorted(((d4_xy(x, y, d)), p) for (x, y), p in pt))

    def apply_sp_pt(pt, perm, sg):
        s = 1
        out = []
        for c, p in pt:
            out.append((c, perm[p]))
            s *= sg[p]
        return tuple(sorted(out)), s

    for i in range(N):
        if visited[i]:
            continue
        orb = set()
        for d, _ in D4_FULL_INT:
            pd = apply_d4_pt(B[i], d)
            for perm, sg in spin_reps:
                p2, _ = apply_sp_pt(pd, perm, sg)
                orb.add(idx_map[p2])
        loc = sorted(orb)
        visited[loc] = True
        m = len(loc)
        lm = {g: k for k, g in enumerate(loc)}

        d4m = np.zeros((8, m, m), dtype=np.int64)
        for di, (d, _) in enumerate(D4_FULL_INT):
            for la, ga in enumerate(loc):
                d4m[di, lm[idx_map[apply_d4_pt(B[ga], d)]], la] = 1

        spm = np.zeros((len(spin_reps), m, m), dtype=np.int64)
        for si, (perm, sg) in enumerate(spin_reps):
            for la, ga in enumerate(loc):
                pb, s = apply_sp_pt(B[ga], perm, sg)
                spm[si, lm[idx_map[pb]], la] = s

        Pd = [sum(ch[k] * d4m[di] for di, (_, ch) in enumerate(D4_FULL_INT)) for k in range(5)]
        Ps = [sum(sw[si] * spm[si] for si in range(len(spin_reps))) for sw in spin_weights_int]
        full_denom = 8 * spin_denom

        for kd in range(5):
            for ks in range(n_sp):
                P_int = Pd[kd] @ Ps[ks]
                tr = int(np.trace(P_int))
                assert tr % full_denom == 0
                rk = tr // full_denom
                if rk == 0:
                    continue
                chosen = []
                basis_vecs = []
                for col_j in range(m):
                    if len(chosen) == rk:
                        break
                    v = [int(x) for x in P_int[:, col_j]]
                    if all(x == 0 for x in v):
                        continue
                    for b, b_norm2 in basis_vecs:
                        dot_vb = sum(vi * bi for vi, bi in zip(v, b))
                        v = [vi * b_norm2 - dot_vb * bi for vi, bi in zip(v, b)]
                        g = 0
                        for x in v:
                            g = gcd(g, abs(x))
                        if g > 1:
                            v = [x // g for x in v]
                    if any(x != 0 for x in v):
                        col_vec = P_int[:, col_j].copy()
                        g = int(np.gcd.reduce(np.abs(col_vec)))
                        if g > 1:
                            col_vec //= g
                        chosen.append(col_vec)
                        basis_vecs.append((v, sum(x * x for x in v)))
                assert len(chosen) == rk
                for col_vec in chosen:
                    cols[kd][ks].append((loc, col_vec))

    blocks = []
    for kd in range(5):
        for ks in range(n_sp):
            cl = cols[kd][ks]
            if not cl:
                continue
            W = np.zeros((N, len(cl)), dtype=np.int64)
            for ci, (loc, vec) in enumerate(cl):
                W[loc, ci] = vec
            blocks.append(W)
    return blocks


# Canonicalization of Pauli strings under translations x D4 x S3
SENT = np.int64(1) << np.int64(40)
KW = 24


def padw(k):
    E, w = k.shape
    assert w <= KW
    if w == KW:
        return np.ascontiguousarray(k)
    out = np.full((E, KW), SENT, dtype=np.int64)
    out[:, :w] = k
    return out


def _canon_chunk(X, Y, P):
    N, w = P.shape
    valid = P > 0
    cnt = valid.sum(1)
    nX = (P == 1).sum(1)
    nY = (P == 2).sum(1)
    nZ = (P == 3).sum(1)
    status = np.zeros(N, dtype=np.int8)
    status[(nY % 2 == 1) | (nX % 2 != nY % 2) | (nZ % 2 != nY % 2)] = 1
    status[cnt == 0] = 2
    rows = np.arange(N)
    best = None
    bsign = None
    conflict = np.zeros(N, dtype=bool)
    for g in D4:
        xg, yg = d4_xy(X, Y, g)
        lex = np.where(valid, xg * 8192 + yg, np.int64(1) << np.int64(50))
        am = np.argmin(lex, axis=1)
        mx = xg[rows, am][:, None]
        my = yg[rows, am][:, None]
        dx = xg - mx
        dy = yg - my
        base = ((dx + 2048) * 4096 + (dy + 2048)) * 4
        for perm, sg in S3:
            pa = np.array(perm, dtype=np.int64)
            sa = np.array(sg, dtype=np.int64)
            pg = pa[P]
            code = np.where(valid, base + pg, SENT)
            code.sort(axis=1)
            sgn = np.prod(sa[P], axis=1)
            if best is None:
                best = code
                bsign = sgn
                continue
            diff = code != best
            has = diff.any(1)
            first = np.argmax(diff, axis=1)
            less = has & (code[rows, first] < best[rows, first])
            best[less] = code[less]
            bsign[less] = sgn[less]
            conflict[less] = False
            eq = ~has
            conflict |= eq & (sgn != bsign)
    status[(status == 0) & conflict] = 1
    return best, bsign, status


def canon_rows(X, Y, P, chunk=40000):
    N, w = P.shape
    key = np.empty((N, w), dtype=np.int64)
    sign = np.zeros(N, dtype=np.int64)
    status = np.zeros(N, dtype=np.int8)
    for s0 in range(0, N, chunk):
        sl = slice(s0, s0 + chunk)
        k, sg, st = _canon_chunk(X[sl], Y[sl], P[sl])
        key[sl] = k
        sign[sl] = sg
        status[sl] = st
    return key, sign, status


def key_of(string):
    w = max(1, len(string))
    X = np.zeros((1, w), dtype=np.int64)
    Y = np.zeros((1, w), dtype=np.int64)
    P = np.zeros((1, w), dtype=np.int64)
    for t, (x, y, p) in enumerate(string):
        X[0, t] = x
        Y[0, t] = y
        P[0, t] = p
    k, s, st = canon_rows(X, Y, P)
    return padw(k)[0].tobytes(), int(s[0]), int(st[0])


class Win:
    def __init__(self, coords):
        self.coords = sorted(set(tuple(c) for c in coords))
        self.idx = {c: i for i, c in enumerate(self.coords)}
        self.n = len(self.coords)
        self.W = max(1, (self.n + 63) // 64)
        self.cx = np.array([c[0] for c in self.coords] + [0], dtype=np.int64)
        self.cy = np.array([c[1] for c in self.coords] + [0], dtype=np.int64)

    def encode(self, strings):
        xs = np.zeros((len(strings), self.W), dtype=np.uint64)
        zs = np.zeros((len(strings), self.W), dtype=np.uint64)
        for k, st in enumerate(strings):
            for x, y, p in st:
                i = self.idx[(x, y)]
                w, b = divmod(i, 64)
                if p in (1, 2):
                    xs[k, w] |= np.uint64(1 << b)
                if p in (2, 3):
                    zs[k, w] |= np.uint64(1 << b)
        return xs, zs

    def extract(self, xs, zs):
        N = len(xs)
        xb = np.unpackbits(
            np.ascontiguousarray(xs).view(np.uint8).reshape(N, -1), axis=1, bitorder="little"
        )[:, :self.n].astype(np.int64)
        zb = np.unpackbits(
            np.ascontiguousarray(zs).view(np.uint8).reshape(N, -1), axis=1, bitorder="little"
        )[:, :self.n].astype(np.int64)
        Pf = np.where(xb & zb, 2, np.where(xb, 1, np.where(zb, 3, 0)))
        r, c = np.nonzero(Pf)
        cnts = np.bincount(r, minlength=N)
        w = max(1, int(cnts.max()) if N else 1)
        starts = np.concatenate([[0], np.cumsum(cnts)[:-1]])
        pos = np.arange(len(r)) - np.repeat(starts, cnts)
        X = np.zeros((N, w), dtype=np.int64)
        Y = np.zeros((N, w), dtype=np.int64)
        P = np.zeros((N, w), dtype=np.int64)
        X[r, pos] = self.cx[c]
        Y[r, pos] = self.cy[c]
        P[r, pos] = Pf[r, c]
        return X, Y, P


def pauli_mul(x1, z1, x2, z2):
    x3 = x1 ^ x2
    z3 = z1 ^ z2
    phi = popc(x1 & z1) + popc(x2 & z2) + 2 * popc(z1 & x2) - popc(x3 & z3)
    return x3, z3, phi & 3


class ExactAccumulator:
    """Exact big-integer accumulator grouped by canonical orbit key."""

    def __init__(self):
        self.d = {}
        self.const = 0

    def add_grouped(self, keys, status, coef, limbs, shifts):
        cmax = int(np.max(np.abs(coef))) if len(coef) else 0
        if len(coef) == 0:
            return
        sel_id = status == 2
        sel = status == 0
        if np.any(sel_id):
            for L, sh in zip(limbs, shifts):
                self.const += sum(int(a) * int(b) for a, b in zip(coef[sel_id], L[sel_id])) << sh
        if not np.any(sel):
            return
        k = padw(keys[sel])
        kv = k.view(np.dtype((np.void, k.dtype.itemsize * k.shape[1]))).ravel()
        uk, inv = np.unique(kv, return_inverse=True)
        inv = inv.ravel()
        order = np.argsort(inv, kind="stable")
        invs = inv[order]
        bnd = np.flatnonzero(np.diff(invs)) + 1
        starts = np.concatenate([[0], bnd])
        tot = [0] * len(uk)
        c = coef[sel][order]
        assert len(c) < (1 << 20)
        for L, sh in zip(limbs, shifts):
            v = L[sel][order]
            lo = v & ((1 << 24) - 1)
            hi = v >> 24
            assert int(np.max(np.abs(hi))) * max(cmax, 1) < (1 << 38)
            Slo = np.add.reduceat(c * lo, starts)
            Shi = np.add.reduceat(c * hi, starts)
            for t in range(len(uk)):
                tot[t] += ((int(Shi[t]) << 24) + int(Slo[t])) << sh
        for t in range(len(uk)):
            kb = uk[t].tobytes()
            self.d[kb] = self.d.get(kb, 0) + tot[t]


LB_GRAM = 15


def exact_gram_int64(F):
    """Compute exact PSD Gram matrix Q = F @ F.T as pure int64 limbs (ZERO floats).

    Splits F = F0 + (F1 << 15) with F0 in [0, 32767] and |F1| < 2^19.
    For rank r < 1024, every sum of r products has magnitude < 1024 * 2^38 = 2^48 << 2^63 - 1,
    guaranteeing zero int64 overflow in every intermediate partial sum.
    """
    F = np.asarray(F, dtype=np.int64)
    r = F.shape[1]
    assert r < 1024
    assert int(np.max(np.abs(F))) < (1 << 34)
    F0 = F & ((1 << LB_GRAM) - 1)
    F1 = F >> LB_GRAM
    assert int(np.max(np.abs(F0))) < (1 << 15)
    assert int(np.max(np.abs(F1))) < (1 << 19)
    Q0 = F0 @ F0.T
    Q1_half = F1 @ F0.T
    Q1 = Q1_half + Q1_half.T
    Q2 = F1 @ F1.T
    return [Q0, Q1, Q2], [0, LB_GRAM, 2 * LB_GRAM]


def process_moment_family(B_tuples, sector, F, acc):
    B = [[(x, y, p) for (x, y), p in pt] for pt in B_tuples]
    N = len(B)
    G = [(d, s) for d in D4 for s in (S3 if sector == (0, 0) else Z2)]
    idx = {tuple(sorted(st)): i for i, st in enumerate(B)}
    assert len(idx) == N
    img = np.zeros((len(G), N), dtype=np.int64)
    sgn = np.zeros((len(G), N), dtype=np.int64)
    for gi, (d, (perm, sg)) in enumerate(G):
        for bi, st in enumerate(B):
            new = []
            s = 1
            for x, y, p in st:
                xx, yy = d4_xy(x, y, d)
                new.append((xx, yy, perm[p]))
                s *= sg[p]
            img[gi, bi] = idx[tuple(sorted(new))]
            sgn[gi, bi] = s

    orb = -np.ones(N, dtype=np.int64)
    ga = np.zeros(N, dtype=np.int64)
    reps = []
    for b in range(N):
        if orb[b] >= 0:
            continue
        A = len(reps)
        reps.append(b)
        for gi in range(len(G)):
            a = img[gi, b]
            if orb[a] < 0:
                orb[a] = A
                ga[a] = gi
    reps = np.array(reps, dtype=np.int64)
    nA = len(reps)

    limbs, shifts = exact_gram_int64(F)
    Qrow = [np.zeros((nA, N), dtype=np.int64) for _ in limbs]
    for a in range(N):
        gi = ga[a]
        A = orb[a]
        s0 = sgn[gi, reps[A]]
        assert img[gi, reps[A]] == a
        perm = img[gi]
        sv = sgn[gi]
        for L, R in zip(limbs, Qrow):
            R[A] += s0 * sv * L[a, perm]

    sites = sorted({(x, y) for st in B for x, y, _ in st})
    win = Win(sites)
    xs, zs = win.encode(B)
    ys = popc(xs & zs) & 1
    ia = np.repeat(np.arange(nA), N)
    ib = np.tile(np.arange(N), nA)
    x3, z3, phi = pauli_mul(xs[reps[ia]], zs[reps[ia]], xs[ib], zs[ib])
    ph = (3 * ys[reps[ia]] + ys[ib] + phi) & 3
    X, Y, P = win.extract(x3, z3)
    key, sg, status = canon_rows(X, Y, P)
    surv = status != 1
    assert bool(np.all((ph[surv] & 1) == 0))
    coef = np.where(ph == 0, 1, -1) * np.where(status == 2, 1, sg)
    coef[~surv] = 0
    acc.add_grouped(key, status, coef, [R[ia, ib] for R in Qrow], shifts)
    log_err(f"Verified SOS family {sector}: N={N}, orbits={nA}, products={len(ia)}")


def fwht_int(a):
    """Exact int64 Walsh-Hadamard transform along axis 0."""
    a = a.copy()
    n = a.shape[0]
    h = 1
    while h < n:
        a = a.reshape((n // (2 * h), 2, h) + a.shape[1:])
        u = a[:, 0] + a[:, 1]
        v = a[:, 0] - a[:, 1]
        a = np.stack([u, v], axis=1).reshape((n,) + a.shape[3:])
        h *= 2
    return a


def process_rdm9(sites, R_mat, acc):
    n = len(sites)
    assert n == 9
    dim = 1 << n
    limbs, shifts = exact_gram_int64(R_mat)
    c = np.arange(dim)
    T = []
    for L in limbs:
        assert int(np.max(np.abs(L))) < (1 << 50)
        diagx = L[c[None, :], (c[None, :] ^ c[:, None])]
        T.append(fwht_int(diagx.T).T)
        assert int(np.max(np.abs(T[-1]))) < (1 << 60)
    xg, zg = np.meshgrid(c, c, indexing="ij")
    xg = xg.ravel()
    zg = zg.ravel()
    xy = xg & zg
    nYc = np.zeros(len(xg), dtype=np.int64)
    for j in range(n):
        nYc += (xy >> j) & 1
    keep = (nYc % 2) == 0
    xg, zg, nYc = xg[keep], zg[keep], nYc[keep]
    X = np.zeros((len(xg), n), dtype=np.int64)
    Y = np.zeros((len(xg), n), dtype=np.int64)
    P = np.zeros((len(xg), n), dtype=np.int64)
    for j in range(n):
        xb = (xg >> j) & 1
        zb = (zg >> j) & 1
        X[:, j] = sites[j][0]
        Y[:, j] = sites[j][1]
        P[:, j] = np.where(xb & zb, 2, np.where(xb, 1, np.where(zb, 3, 0)))
    key, sg, status = canon_rows(X, Y, P)
    phase = np.where(nYc % 4 == 0, 1, -1)
    coef = phase * np.where(status == 2, 1, sg)
    coef[status == 1] = 0
    acc.add_grouped(key, status, coef, [Tl[xg, zg] for Tl in T], shifts)
    log_err(f"Verified 3x3 cluster RDM positivity: n={n}, strings={len(xg)}")


def su2_row(P):
    out = []
    for t, (x, y, p) in enumerate(P):
        if p not in (1, 2):
            continue
        newp = 2 if p == 1 else 1
        sgn_c = 1 if p == 1 else -1
        Q = list(P)
        Q[t] = (x, y, newp)
        k, s, st = key_of(Q)
        if st == 1:
            continue
        assert st == 0
        out.append((k, sgn_c * s))
    return out


def verify_lower_bound_exact():
    check_spin_groups_exact()
    raw = lzma.decompress(base64.b85decode(CERT_B85.replace("\n", "")))
    npz = np.load(io.BytesIO(raw))

    B0, B1 = build_sos_bases()
    W0_list = sym_blocks_integer(B0, (0, 0))
    W1_list = sym_blocks_integer(B1, (1, 0))
    nH0 = int(npz["nH0"][0])
    nH1 = int(npz["nH1"][0])
    assert len(W0_list) == nH0 and len(W1_list) == nH1

    F0 = np.concatenate([W0_list[i] @ npz[f"H0_{i}"].astype(np.int64) for i in range(nH0)], axis=1)
    F1 = np.concatenate([W1_list[i] @ npz[f"H1_{i}"].astype(np.int64) for i in range(nH1)], axis=1)
    R0 = npz["R0"].astype(np.int64)
    lam = npz["lam"].astype(np.int64)
    gen_lens = npz["gen_lens"].astype(np.int64)
    gen_flat = npz["gen_flat"].astype(np.int64)

    K = 30
    KL = 32
    acc = ExactAccumulator()
    process_moment_family(B0, (0, 0), F0, acc)
    process_moment_family(B1, (1, 0), F1, acc)
    process_rdm9(rect_coords(1), R0, acc)

    DEN = 1 << max(2 * K, KL)
    shift_acc = max(2 * K, KL) - 2 * K
    shift_lam = max(2 * K, KL) - KL
    tot = {kb: int(v) << shift_acc for kb, v in acc.d.items()}
    cI = Fraction(acc.const, 1 << (2 * K))

    pos = 0
    for idx_g, length in enumerate(gen_lens):
        lnum = int(lam[idx_g])
        gen = [tuple(int(v) for v in gen_flat[pos + j]) for j in range(length)]
        pos += length
        if lnum == 0:
            continue
        assert sum(1 for _, _, p in gen if p == 2) % 2 == 1
        for x, y, _ in gen:
            assert -1 <= x <= 1 and -1 <= y <= 1
        for kb, cval in su2_row(gen):
            tot[kb] = tot.get(kb, 0) + ((lnum * cval) << shift_lam)
    assert pos == len(gen_flat)
    log_err(f"Applied {len(gen_lens)} exact SU(2) commutator identities")

    kb_nn, s_nn, st_nn = key_of([(0, 0, 3), (1, 0, 3)])
    assert st_nn == 0
    t_nn = Fraction(tot.get(kb_nn, 0), DEN)
    pen = Fraction(sum(abs(v) for kb, v in tot.items() if kb != kb_nn), DEN)
    beta = t_nn * s_nn / Fraction(3, 2)
    assert beta > 0
    bound_lo = -(cI + pen) / beta
    assert bound_lo > Fraction(-68, 100)
    log_err(
        f"Lower bound certified: e_0 >= {bound_lo.numerator}/{bound_lo.denominator} "
        f"(~ {frac_to_dec_floor_abs(bound_lo, 10)}, pen={frac_to_dec_floor_abs(pen, 10)})"
    )
    return bound_lo


# ================================================================================================
# PART 2: EXACT INFINITE-LATTICE 3-LAYER 2x2-PLAQUETTE CAYLEY CIRCUIT UPPER BOUND VERIFIER
# ================================================================================================


F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
F4 = Fraction(4)
Fhalf = Fraction(1, 2)
Fmhalf = Fraction(-1, 2)
Fquarter = Fraction(1, 4)


def _perm_flip_idx(i, perm, flip=True):
    bits = [(i >> (3 - s)) & 1 for s in range(4)]
    new_bits = [bits[perm[s]] for s in range(4)]
    if flip:
        new_bits = [1 - b for b in new_bits]
    return (new_bits[0] << 3) | (new_bits[1] << 2) | (new_bits[2] << 1) | new_bits[3]


# Staggered horizontal reflection R_x * X: swaps sites (0<->1, 2<->3) and flips all spins.
RXX = tuple(_perm_flip_idx(i, (1, 0, 3, 2), True) for i in range(16))

# S^z sectors on 4 spins (popcount = number of down spins): sizes [1, 4, 6, 4, 1].
SZ_BLOCKS = tuple(
    tuple(i for i in range(16) if i.bit_count() == k)
    for k in range(5)
)

# Real spin-1/2 operators: S_i . S_j = Sx_i Sx_j - (iSy)_i (iSy)_j + Sz_i Sz_j.
SX = ((F0, Fhalf), (Fhalf, F0))
ISY = ((F0, Fhalf), (Fmhalf, F0))
SZ = ((Fhalf, F0), (F0, Fmhalf))
OPS_1 = (SX, ISY, SZ)
SGNS = (F1, -F1, F1)


# Optimized exact rational parameters (common denominator D = 1000):
#   t3   = (t_a, t_b, t_d) for stereographic |psi_A>
#   p8_B = (p0, p1, q0, q1, q2, q3, q4, q5) for skew-symmetric A_B
#   p8_C = (p0, p1, q0, q1, q2, q3, q4, q5) for skew-symmetric A_C
PARAM_DENOM = 1000
PARAM_T3_NUMS = (-88, -78, 40)
PARAM_AB_NUMS = (-58, 0, 58, -40, -3, -41, 40, 4)
PARAM_AC_NUMS = (33, 90, -20, 83, -99, 29, -60, 0)


def build_psi_exact(t_a, t_b, t_d):
    """Build exact rational unit vector |psi_A> in the S^z=0, (R_x X, R_y X)-invariant subspace.

    Uses stereographic projection from |0110> (index 6):
        S = 2*t_a^2 + 2*t_b^2 + t_d^2
        c = (1 - S) / (1 + S)            on |0110>
        a = 2*t_a / (1 + S)              on |0011>, |1100>
        b = 2*t_b / (1 + S)              on |0101>, |1010>
        d = 2*t_d / (1 + S)              on |1001>
    Satisfies 2*a^2 + 2*b^2 + c^2 + d^2 == 1 identically.
    """
    S = F2 * t_a * t_a + F2 * t_b * t_b + t_d * t_d
    denom = F1 + S
    a = (F2 * t_a) / denom
    b = (F2 * t_b) / denom
    c = (F1 - S) / denom
    d = (F2 * t_d) / denom
    psi = [F0] * 16
    psi[3] = a    # |0011>
    psi[12] = a   # |1100>
    psi[5] = b    # |0101>
    psi[10] = b   # |1010>
    psi[6] = c    # |0110> (Neel)
    psi[9] = d    # |1001> (anti-Neel)
    return psi


def build_skew_A_exact(p8):
    """Build 16x16 skew-symmetric S^z-conserving (R_x X, R_y X)-invariant rational matrix A."""
    p0, p1, q0, q1, q2, q3, q4, q5 = p8
    A = [[F0] * 16 for _ in range(16)]

    def set_skew(i, j, val):
        A[i][j] = val
        A[j][i] = -val

    # S^z = +1 block [1, 2, 4, 8] and its R_x*X mirror in S^z = -1 block [7, 11, 13, 14]
    for i, j, val in ((1, 2, p0), (4, 8, -p0), (1, 4, p1), (2, 8, -p1)):
        set_skew(i, j, val)
        set_skew(RXX[i], RXX[j], val)

    # S^z = 0 block [3, 5, 6, 9, 10, 12]
    for i, j, val in (
        (3, 5, q0), (3, 10, q0), (12, 5, q0), (12, 10, q0),
        (3, 6, q1), (12, 6, q1),
        (3, 9, q2), (12, 9, q2),
        (5, 6, q3), (10, 6, q3),
        (5, 9, q4), (10, 9, q4),
        (6, 9, q5),
    ):
        set_skew(i, j, val)

    return A


def _solve_linear_exact(M, B):
    """Solve M @ X = B exactly over Fraction via Gauss-Jordan elimination."""
    n = len(M)
    k = len(B[0])
    aug = [M[i][:] + B[i][:] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != F0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in exact linear solve")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = F1 / aug[col][col]
        row_c = aug[col]
        for j in range(col, n + k):
            row_c[j] *= inv_pv
        for r in range(n):
            if r != col and aug[r][col] != F0:
                fac = aug[r][col]
                row_r = aug[r]
                for j in range(col, n + k):
                    row_r[j] -= fac * row_c[j]
    return [row[n:] for row in aug]


def cayley_orth_sz_exact(A):
    """Compute U = (I + A)^{-1} (I - A) exactly block-by-block on S^z sectors [1, 4, 6, 4, 1]."""
    # Verify A is strictly skew-symmetric and block-diagonal in S^z
    for i in range(16):
        if A[i][i] != F0:
            raise ValueError("Matrix A has nonzero diagonal entry")
        for j in range(16):
            if A[i][j] != -A[j][i]:
                raise ValueError("Matrix A is not skew-symmetric")
            if A[i][j] != F0 and i.bit_count() != j.bit_count():
                raise ValueError("Matrix A does not conserve S^z")

    U = [[F0] * 16 for _ in range(16)]
    for idx in SZ_BLOCKS:
        m = len(idx)
        M = [[(F1 if a == b else F0) + A[idx[a]][idx[b]] for b in range(m)] for a in range(m)]
        R = [[(F1 if a == b else F0) - A[idx[a]][idx[b]] for b in range(m)] for a in range(m)]
        Ub = _solve_linear_exact(M, R)
        for a in range(m):
            for b in range(m):
                U[idx[a]][idx[b]] = Ub[a][b]
    return U


def verify_state_and_gates_exact(psi, A_B, U_B, A_C, U_C):
    """Verify <psi|psi> == 1, (I+A)U == (I-A), and U U^T == U^T U == I_16 in exact Fraction."""
    norm2 = sum((x * x for x in psi), F0)
    if norm2 != F1:
        raise AssertionError(f"<psi_A|psi_A> != 1 (got {norm2})")

    for name, A, U in (("U_B", A_B, U_B), ("U_C", A_C, U_C)):
        for i in range(16):
            for j in range(16):
                expected = F1 if i == j else F0
                # Check U @ U^T == I
                uut = sum((U[i][k] * U[j][k] for k in range(16)), F0)
                if uut != expected:
                    raise AssertionError(f"{name} @ {name}.T != I at ({i},{j}): {uut}")
                # Check U^T @ U == I
                utu = sum((U[k][i] * U[k][j] for k in range(16)), F0)
                if utu != expected:
                    raise AssertionError(f"{name}.T @ {name} != I at ({i},{j}): {utu}")
                # Check (I + A) @ U == (I - A)
                lhs = U[i][j] + sum((A[i][k] * U[k][j] for k in range(16)), F0)
                rhs = expected - A[i][j]
                if lhs != rhs:
                    raise AssertionError(f"(I+A){name} != (I-A) at ({i},{j})")


def _build_h2x2_exact():
    """Build exact 16x16 Heisenberg Hamiltonian on a 2x2 plaquette: bonds (0,1),(2,3),(0,2),(1,3)."""
    H = [[F0] * 16 for _ in range(16)]
    for i, j in ((0, 1), (2, 3), (0, 2), (1, 3)):
        si = 3 - i
        sj = 3 - j
        mi = 1 << si
        mj = 1 << sj
        for op, sgn in zip(OPS_1, SGNS):
            for c in range(16):
                bi = (c >> si) & 1
                bj = (c >> sj) & 1
                for ri in (0, 1):
                    vi = op[ri][bi]
                    if vi == F0:
                        continue
                    for rj in (0, 1):
                        vj = op[rj][bj]
                        if vj == F0:
                            continue
                        r = (c & ~mi & ~mj) | (ri << si) | (rj << sj)
                        H[r][c] += sgn * vi * vj
    return H


H2X2 = _build_h2x2_exact()


def _single_site_op_4_entries(op, site):
    """Sparse list of (row, col, val) for single-site operator `op` on `site` in {0,1,2,3}."""
    entries = []
    shift = 3 - site
    mask = 1 << shift
    for c in range(16):
        bc = (c >> shift) & 1
        for br in (0, 1):
            v = op[br][bc]
            if v != F0:
                entries.append(((c & ~mask) | (br << shift), c, v))
    return entries


def _matmul_sparse(A, B):
    n = len(A)
    res = [[F0] * n for _ in range(n)]
    for i in range(n):
        Ai = [(k, A[i][k]) for k in range(n) if A[i][k] != F0]
        if not Ai:
            continue
        ri = res[i]
        for k, aik in Ai:
            Bk = B[k]
            for j in range(n):
                b = Bk[j]
                if b != F0:
                    ri[j] += aik * b
    return res


def _transpose(M):
    n = len(M)
    return [[M[j][i] for j in range(n)] for i in range(n)]


def _lr_to_x(l, r):
    """Map column indices (l=(b0,b2), r=(b1,b3)) to plaquette basis index (b0,b1,b2,b3)."""
    return (((l >> 1) & 1) << 3) | (((r >> 1) & 1) << 2) | ((l & 1) << 1) | (r & 1)


def energy_3layer_exact(psi, U_B, U_C):
    """Evaluate exact infinite-lattice energy per site via reduced-channel contractions.

    Returns (E_total, E_intra_C, E_vert, E_horiz) where E_total = (E_intra_C + E_vert + E_horiz) / 4.
    """
    # Step 1: 2-site column RDMs of |psi_A>
    psi_col = [[F0] * 4 for _ in range(4)]
    for x in range(16):
        if psi[x] != F0:
            l = (((x >> 3) & 1) << 1) | ((x >> 1) & 1)
            r = (((x >> 2) & 1) << 1) | (x & 1)
            psi_col[l][r] = psi[x]

    rA_L = [[sum((psi_col[l][r] * psi_col[L][r] for r in range(4)), F0) for L in range(4)] for l in range(4)]
    rA_R = [[sum((psi_col[l][r] * psi_col[l][R] for l in range(4)), F0) for R in range(4)] for r in range(4)]

    # Step 2: Single-B RDM rho_B and its top/bottom 2-site marginals
    rho_B_in = [[F0] * 16 for _ in range(16)]
    for l in range(4):
        for L in range(4):
            vl = rA_R[l][L]
            if vl == F0:
                continue
            for r in range(4):
                for R in range(4):
                    vr = rA_L[r][R]
                    if vr != F0:
                        rho_B_in[_lr_to_x(l, r)][_lr_to_x(L, R)] = vl * vr

    rho_B = _matmul_sparse(_matmul_sparse(U_B, rho_B_in), _transpose(U_B))
    rho_B_bot = [[sum((rho_B[(b << 2) | t][(B << 2) | t] for t in range(4)), F0) for B in range(4)] for b in range(4)]
    rho_B_top = [[sum((rho_B[(b << 2) | t][(b << 2) | T] for b in range(4)), F0) for T in range(4)] for t in range(4)]

    # Step 3: 4-site edge RDMs (rho_top4, rho_bot4) across B_{0,n} U B_{1,n}
    UB_by_b = [[] for _ in range(4)]
    UB_by_t = [[] for _ in range(4)]
    for b in range(4):
        for t in range(4):
            row = (b << 2) | t
            for l in range(4):
                for r in range(4):
                    v = U_B[row][_lr_to_x(l, r)]
                    if v != F0:
                        UB_by_b[b].append((t, l, r, v))
                        UB_by_t[t].append((b, l, r, v))

    def build_E_L(UB_grp):
        E = {}
        for grp in UB_grp:
            W = {}
            for x, l, r, v in grp:
                for m in range(4):
                    rm = rA_R[l][m]
                    if rm != F0:
                        k = (x, m, r)
                        W[k] = W[k] + v * rm if k in W else v * rm
            by_m = [[] for _ in range(4)]
            for X, m, R, v in grp:
                by_m[m].append((X, R, v))
            for (x, m, r), wv in W.items():
                if wv == F0:
                    continue
                for X, R, uv in by_m[m]:
                    k = (x, X, r, R)
                    E[k] = E[k] + wv * uv if k in E else wv * uv
        return {k: v for k, v in E.items() if v != F0}

    def build_E_R(UB_grp):
        E = {}
        for grp in UB_grp:
            W = {}
            for x, l, r, v in grp:
                for s in range(4):
                    rs = rA_L[r][s]
                    if rs != F0:
                        k = (x, l, s)
                        W[k] = W[k] + v * rs if k in W else v * rs
            by_s = [[] for _ in range(4)]
            for X, L, s, v in grp:
                by_s[s].append((X, L, v))
            for (x, l, s), wv in W.items():
                if wv == F0:
                    continue
                for X, L, uv in by_s[s]:
                    k = (x, X, l, L)
                    E[k] = E[k] + wv * uv if k in E else wv * uv
        return {k: v for k, v in E.items() if v != F0}

    E_L_top = build_E_L(UB_by_b)
    E_L_bot = build_E_L(UB_by_t)
    E_R_top = build_E_R(UB_by_b)
    E_R_bot = build_E_R(UB_by_t)

    psi_col_nz = [(r, l, psi_col[r][l]) for r in range(4) for l in range(4) if psi_col[r][l] != F0]
    by_rR = {}
    for r, l, v1 in psi_col_nz:
        for R, L, v2 in psi_col_nz:
            by_rR.setdefault((r, R), []).append((l, L, v1 * v2))

    def build_edge4(E_L, E_R):
        tmp = {}
        for (x0, X0, r, R), ev in E_L.items():
            for l, L, av in by_rR.get((r, R), ()):
                k = (x0, X0, l, L)
                tmp[k] = tmp[k] + ev * av if k in tmp else ev * av
        by_lL = {}
        for (x1, X1, l, L), ev in E_R.items():
            by_lL.setdefault((l, L), []).append((x1, X1, ev))
        edge4 = {}
        for (x0, X0, l, L), tv in tmp.items():
            if tv == F0:
                continue
            for x1, X1, ev in by_lL.get((l, L), ()):
                k = (x0, x1, X0, X1)
                edge4[k] = edge4[k] + tv * ev if k in edge4 else tv * ev
        return {k: v for k, v in edge4.items() if v != F0}

    rho_top4 = build_edge4(E_L_top, E_R_top)
    rho_bot4 = build_edge4(E_L_bot, E_R_bot)

    # Step 4: 4 intra-C bonds in C_{0,0}
    rho_in_C = [[F0] * 16 for _ in range(16)]
    for b in range(4):
        for B in range(4):
            vb = rho_B_top[b][B]
            if vb == F0:
                continue
            for t in range(4):
                for T in range(4):
                    vt = rho_B_bot[t][T]
                    if vt != F0:
                        rho_in_C[(b << 2) | t][(B << 2) | T] = vb * vt
    UC_T = _transpose(U_C)
    rho_out_C = _matmul_sparse(_matmul_sparse(U_C, rho_in_C), UC_T)
    E_intra_C = F0
    for i in range(16):
        for j in range(16):
            if H2X2[i][j] != F0 and rho_out_C[i][j] != F0:
                E_intra_C += H2X2[i][j] * rho_out_C[i][j]

    def conjugate_S(site, op_idx):
        M = [[F0] * 16 for _ in range(16)]
        for r, c, v in _single_site_op_4_entries(OPS_1[op_idx], site):
            Uc = U_C[c]
            Mr = M[r]
            for j in range(16):
                if Uc[j] != F0:
                    Mr[j] += v * Uc[j]
        return _matmul_sparse(UC_T, M)

    # Step 5: 2 vertical inter-C bonds between C_{0,-1} (sites 2,3) and C_{0,0} (sites 0,1)
    E_vert = F0
    for sB, sT in ((2, 0), (3, 1)):
        for idx, sgn in enumerate(SGNS):
            OB = conjugate_S(sB, idx)
            OT = conjugate_S(sT, idx)
            tOB = [[F0] * 4 for _ in range(4)]
            for b in range(4):
                for B in range(4):
                    rb = rho_B_top[B][b]
                    if rb == F0:
                        continue
                    for t in range(4):
                        row = (b << 2) | t
                        for T in range(4):
                            v = OB[row][(B << 2) | T]
                            if v != F0:
                                tOB[t][T] += v * rb
            tOT = [[F0] * 4 for _ in range(4)]
            for t in range(4):
                for T in range(4):
                    rt = rho_B_bot[T][t]
                    if rt == F0:
                        continue
                    for b in range(4):
                        row = (b << 2) | t
                        for B in range(4):
                            v = OT[row][(B << 2) | T]
                            if v != F0:
                                tOT[b][B] += v * rt
            val = F0
            for b in range(4):
                for B in range(4):
                    vb = tOB[b][B]
                    if vb == F0:
                        continue
                    for t in range(4):
                        for T in range(4):
                            vt = tOT[t][T]
                            if vt == F0:
                                continue
                            vr = rho_B[(B << 2) | T][(b << 2) | t]
                            if vr != F0:
                                val += vb * vt * vr
            E_vert += sgn * val

    # Step 6: 2 horizontal inter-C bonds between C_{0,0} (sites 1,3) and C_{1,0} (sites 0,2)
    top4_by_Aa = {}
    for (A, C, a, c), v in rho_top4.items():
        top4_by_Aa.setdefault((A, a), []).append((C, c, v))

    E_horiz = F0
    for sL, sR in ((1, 0), (3, 2)):
        for idx, sgn in enumerate(SGNS):
            OL = conjugate_S(sL, idx)
            OR = conjugate_S(sR, idx)
            T1 = {}
            for a in range(4):
                for b in range(4):
                    row = (a << 2) | b
                    for A in range(4):
                        lst = top4_by_Aa.get((A, a))
                        if not lst:
                            continue
                        for B in range(4):
                            ov = OL[row][(A << 2) | B]
                            if ov == F0:
                                continue
                            for C, c, rv in lst:
                                k = (b, B, c, C)
                                T1[k] = T1[k] + ov * rv if k in T1 else ov * rv
            val = F0
            for (b, B, c, C), tv in T1.items():
                if tv == F0:
                    continue
                for d in range(4):
                    row = (c << 2) | d
                    for D in range(4):
                        rv = rho_bot4.get((B, D, b, d))
                        if rv is None:
                            continue
                        ov = OR[row][(C << 2) | D]
                        if ov != F0:
                            val += tv * ov * rv
            E_horiz += sgn * val

    E_total = (E_intra_C + E_vert + E_horiz) / F4
    return E_total, E_intra_C, E_vert, E_horiz


def energy_3layer_bruteforce8_exact(psi, U_B, U_C):
    """Independent exact Fraction cross-check via explicit 8-site (256x256) causal-cone RDMs.

    Explicitly constructs:
      - rho_8_B     = (U_B x U_B) rho_8_B_in (U_B^T x U_B^T)  on B_{0,0} U B_{1,0}
      - rho_out_C   = U_C (rho_B_top x rho_B_bot) U_C^T       on C_{0,0}
      - rho_v_out   = (U_C x U_C) rho_v_in (U_C^T x U_C^T)    on C_{0,-1} U C_{0,0}
      - rho_h_out   = (U_C x U_C) rho_h_in (U_C^T x U_C^T)    on C_{0,0} U C_{1,0}
    Verifies Tr(rho) == 1 on all density matrices and evaluates every bond expectation directly.
    """
    psi_col = [[F0] * 4 for _ in range(4)]
    for x in range(16):
        if psi[x] != F0:
            l = (((x >> 3) & 1) << 1) | ((x >> 1) & 1)
            r = (((x >> 2) & 1) << 1) | (x & 1)
            psi_col[l][r] = psi[x]
    rA_L = [[sum((psi_col[l][r] * psi_col[L][r] for r in range(4)), F0) for L in range(4)] for l in range(4)]
    rA_R = [[sum((psi_col[l][r] * psi_col[l][R] for l in range(4)), F0) for R in range(4)] for r in range(4)]

    # 8-site sparse density matrix keyed by packed 16-bit integer (i0<<12)|(i1<<8)|(j0<<4)|j1,
    # where (i0, i1) in {0..15}^2 is the row ket on the two 4-spin plaquettes and (j0, j1) is the col bra.
    def conjugate_U8(rho, U):
        U_col = [[(a, U[a][k]) for a in range(16) if U[a][k] != F0] for k in range(16)]
        t1 = {}
        for key, v in rho.items():
            i0 = key >> 12
            rem = key & 0x0FFF
            for a0, u in U_col[i0]:
                nk = (a0 << 12) | rem
                t1[nk] = t1[nk] + u * v if nk in t1 else u * v
        t2 = {}
        for key, v in t1.items():
            if v == F0:
                continue
            i1 = (key >> 8) & 0xF
            rem = key & 0xF0FF
            for a1, u in U_col[i1]:
                nk = rem | (a1 << 8)
                t2[nk] = t2[nk] + u * v if nk in t2 else u * v
        t3 = {}
        for key, v in t2.items():
            if v == F0:
                continue
            j0 = (key >> 4) & 0xF
            rem = key & 0xFF0F
            for b0, u in U_col[j0]:
                nk = rem | (b0 << 4)
                t3[nk] = t3[nk] + u * v if nk in t3 else u * v
        out = {}
        for key, v in t3.items():
            if v == F0:
                continue
            j1 = key & 0xF
            rem = key & 0xFFF0
            for b1, u in U_col[j1]:
                nk = rem | b1
                out[nk] = out[nk] + u * v if nk in out else u * v
        return {k: v for k, v in out.items() if v != F0}

    def trace_8(rho):
        return sum((v for key, v in rho.items() if (key >> 8) == (key & 0xFF)), F0)

    # 1) Build 8-site input on B_{0,0}(0,1,2,3) U B_{1,0}(4,5,6,7):
    #    (0,2) <- rA_R; (1,4,3,6) <- |psi_A><psi_A|; (5,7) <- rA_L
    psi_nz = [(a, psi[a]) for a in range(16) if psi[a] != F0]
    rAR_nz = [(l, L, rA_R[l][L]) for l in range(4) for L in range(4) if rA_R[l][L] != F0]
    rAL_nz = [(r, R, rA_L[r][R]) for r in range(4) for R in range(4) if rA_L[r][R] != F0]

    def pack_B0B1(l0, a, r1):
        b0 = (((l0 >> 1) & 1) << 3) | (((a >> 3) & 1) << 2) | ((l0 & 1) << 1) | ((a >> 1) & 1)
        b1 = (((a >> 2) & 1) << 3) | (((r1 >> 1) & 1) << 2) | ((a & 1) << 1) | (r1 & 1)
        return (b0 << 4) | b1

    rho8_B_in = {}
    for l0, L0, vl in rAR_nz:
        for a, va in psi_nz:
            for A, vA in psi_nz:
                vla = vl * va * vA
                for r1, R1, vr in rAL_nz:
                    row8 = pack_B0B1(l0, a, r1)
                    col8 = pack_B0B1(L0, A, R1)
                    rho8_B_in[(row8 << 8) | col8] = vla * vr

    if trace_8(rho8_B_in) != F1:
        raise AssertionError("Tr(rho8_B_in) != 1")

    rho8_B = conjugate_U8(rho8_B_in, U_B)
    if trace_8(rho8_B) != F1:
        raise AssertionError("Tr(rho8_B) != 1")

    # Partial traces of rho8_B -> rho_top4, rho_bot4, single-B rho_B, rho_B_top, rho_B_bot
    rho_top4 = {}
    rho_bot4 = {}
    rho_B = {}
    for key, v in rho8_B.items():
        i0 = key >> 12
        i1 = (key >> 8) & 0xF
        j0 = (key >> 4) & 0xF
        j1 = key & 0xF
        if (i0 >> 2) == (j0 >> 2) and (i1 >> 2) == (j1 >> 2):
            k = (i0 & 3, i1 & 3, j0 & 3, j1 & 3)
            rho_top4[k] = rho_top4[k] + v if k in rho_top4 else v
        if (i0 & 3) == (j0 & 3) and (i1 & 3) == (j1 & 3):
            k = (i0 >> 2, i1 >> 2, j0 >> 2, j1 >> 2)
            rho_bot4[k] = rho_bot4[k] + v if k in rho_bot4 else v
        if i1 == j1:
            k = (i0, j0)
            rho_B[k] = rho_B[k] + v if k in rho_B else v
    rho_top4 = {k: v for k, v in rho_top4.items() if v != F0}
    rho_bot4 = {k: v for k, v in rho_bot4.items() if v != F0}
    rho_B = {k: v for k, v in rho_B.items() if v != F0}

    rho_B_top = {}
    rho_B_bot = {}
    for (i0, j0), v in rho_B.items():
        if (i0 >> 2) == (j0 >> 2):
            k = (i0 & 3, j0 & 3)
            rho_B_top[k] = rho_B_top[k] + v if k in rho_B_top else v
        if (i0 & 3) == (j0 & 3):
            k = (i0 >> 2, j0 >> 2)
            rho_B_bot[k] = rho_B_bot[k] + v if k in rho_B_bot else v
    rho_B_top = {k: v for k, v in rho_B_top.items() if v != F0}
    rho_B_bot = {k: v for k, v in rho_B_bot.items() if v != F0}

    # 2) Intra-C (4 sites)
    rho_in_C = [[F0] * 16 for _ in range(16)]
    for (b, B), vb in rho_B_top.items():
        for (t, T), vt in rho_B_bot.items():
            rho_in_C[(b << 2) | t][(B << 2) | T] = vb * vt
    rho_out_C = _matmul_sparse(_matmul_sparse(U_C, rho_in_C), _transpose(U_C))
    if sum((rho_out_C[i][i] for i in range(16)), F0) != F1:
        raise AssertionError("Tr(rho_out_C) != 1")
    E_intra = F0
    for i in range(16):
        for j in range(16):
            if H2X2[i][j] != F0 and rho_out_C[i][j] != F0:
                E_intra += H2X2[i][j] * rho_out_C[i][j]

    # Exact expectation <S_{s1} . S_{s2}> on 8-site state (s1 in first plaquette, s2 in second)
    def bond_exp_8(rho8, s1, s2):
        sh1 = 3 - s1
        sh2 = 3 - s2
        m1 = (~(1 << sh1)) & 0xF
        m2 = (~(1 << sh2)) & 0xF
        rho2 = [[F0] * 4 for _ in range(4)]
        for key, v in rho8.items():
            i0 = key >> 12
            i1 = (key >> 8) & 0xF
            j0 = (key >> 4) & 0xF
            j1 = key & 0xF
            if (i0 & m1) == (j0 & m1) and (i1 & m2) == (j1 & m2):
                a = (((i0 >> sh1) & 1) << 1) | ((i1 >> sh2) & 1)
                b = (((j0 >> sh1) & 1) << 1) | ((j1 >> sh2) & 1)
                rho2[a][b] += v
        if rho2[0][0] + rho2[1][1] + rho2[2][2] + rho2[3][3] != F1:
            raise AssertionError("2-site RDM trace != 1")
        # S_1 . S_2 in computational basis {|00>, |01>, |10>, |11>}
        return (
            Fquarter * (rho2[0][0] - rho2[1][1] - rho2[2][2] + rho2[3][3])
            + Fhalf * (rho2[1][2] + rho2[2][1])
        )

    # 3) Vertical inter-C (8 sites: C_{0,-1} U C_{0,0})
    rho_v_in = {}
    for (b0, B0), v0 in rho_B_top.items():
        for (m, M), vm in rho_B.items():
            t0 = m >> 2
            b1 = m & 3
            T0 = M >> 2
            B1 = M & 3
            v0m = v0 * vm
            for (t1, T1), v1 in rho_B_bot.items():
                key = (
                    (((b0 << 2) | t0) << 12)
                    | (((b1 << 2) | t1) << 8)
                    | (((B0 << 2) | T0) << 4)
                    | ((B1 << 2) | T1)
                )
                rho_v_in[key] = v0m * v1
    rho_v_out = conjugate_U8(rho_v_in, U_C)
    if trace_8(rho_v_out) != F1:
        raise AssertionError("Tr(rho_v_out) != 1")
    E_vert = bond_exp_8(rho_v_out, 2, 0) + bond_exp_8(rho_v_out, 3, 1)

    # 4) Horizontal inter-C (8 sites: C_{0,0} U C_{1,0})
    rho_h_in = {}
    for (b0, b1, B0, B1), vt in rho_top4.items():
        for (t0, t1, T0, T1), vb in rho_bot4.items():
            key = (
                (((b0 << 2) | t0) << 12)
                | (((b1 << 2) | t1) << 8)
                | (((B0 << 2) | T0) << 4)
                | ((B1 << 2) | T1)
            )
            rho_h_in[key] = vt * vb
    rho_h_out = conjugate_U8(rho_h_in, U_C)
    if trace_8(rho_h_out) != F1:
        raise AssertionError("Tr(rho_h_out) != 1")
    E_horiz = bond_exp_8(rho_h_out, 1, 0) + bond_exp_8(rho_h_out, 3, 2)

    E_total = (E_intra + E_vert + E_horiz) / F4
    return E_total, E_intra, E_vert, E_horiz


def format_fraction_decimal(frac, digits=20):
    """Format a Fraction to `digits` decimal places using pure integer arithmetic (ZERO floats)."""
    sign = "-" if frac < F0 else ""
    num = abs(frac.numerator)
    den = frac.denominator
    scale = 10 ** digits
    scaled = (num * scale) // den
    int_part, frac_part = divmod(scaled, scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def format_fraction_upper_bound(frac, digits=15):
    """Return a rigorous decimal string b_dec such that frac <= b_dec (exact ceiling at `digits`)."""
    scale = 10 ** digits
    num = frac.numerator * scale
    den = frac.denominator
    # Exact ceiling of num / den: -((-num) // den)
    ceil_scaled = -((-num) // den)
    sign = "-" if ceil_scaled < 0 else ""
    int_part, frac_part = divmod(abs(ceil_scaled), scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def run_sanity_checks():
    """Verify exact analytical limits (Neel = -1/2, horizontal dimers = -3/8) in pure Fraction."""
    I16 = [[F1 if i == j else F0 for j in range(16)] for i in range(16)]
    # 1) Classical Neel product state |0110>
    psi_neel = build_psi_exact(F0, F0, F0)
    E_neel, *_ = energy_3layer_exact(psi_neel, I16, I16)
    if E_neel != Fraction(-1, 2):
        raise AssertionError(f"Neel check failed: {E_neel}")
    # 2) Product of horizontal singlet dimers (|01>-|10>)(|10>-|01>)/2
    psi_dimer = build_psi_exact(F0, Fraction(-1, 3), Fraction(1, 3))
    E_dimer, *_ = energy_3layer_exact(psi_dimer, I16, I16)
    if E_dimer != Fraction(-3, 8):
        raise AssertionError(f"Dimer check failed: {E_dimer}")


def compute_exact_upper_bound(cross_check=True):
    """Construct exact rational ansatz, verify all algebraic identities, and compute E_exact."""
    t3 = [Fraction(n, PARAM_DENOM) for n in PARAM_T3_NUMS]
    pB = [Fraction(n, PARAM_DENOM) for n in PARAM_AB_NUMS]
    pC = [Fraction(n, PARAM_DENOM) for n in PARAM_AC_NUMS]

    psi_A = build_psi_exact(*t3)
    A_B = build_skew_A_exact(pB)
    A_C = build_skew_A_exact(pC)
    U_B = cayley_orth_sz_exact(A_B)
    U_C = cayley_orth_sz_exact(A_C)

    verify_state_and_gates_exact(psi_A, A_B, U_B, A_C, U_C)

    E_fast, Ei_f, Ev_f, Eh_f = energy_3layer_exact(psi_A, U_B, U_C)

    if cross_check:
        E_bf, Ei_b, Ev_b, Eh_b = energy_3layer_bruteforce8_exact(psi_A, U_B, U_C)
        if not (Ei_f == Ei_b and Ev_f == Ev_b and Eh_f == Eh_b and E_fast == E_bf):
            raise AssertionError("Mismatch between fast contraction and 8-site brute-force check!")

    return E_fast, (Ei_f, Ev_f, Eh_f), (psi_A, U_B, U_C)




def verify_upper_bound_exact():
    run_sanity_checks()
    E_fast, (Ei_f, Ev_f, Eh_f), _ = compute_exact_upper_bound(cross_check=True)
    log_err(
        f"Upper bound certified (fast == 8-site RDM brute-force): "
        f"e_0 <= {format_fraction_upper_bound(E_fast, 18)}"
    )
    return E_fast


CERT_B85 = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5<ba#+{#^hl61-q3Zsr8L+49pdt8V946^SM%&YOT8C$if|fYgz}dWS$u4nWgK0aGLK46uFd
D}c0`?6Us#?t^4@%LYg0hX=Fuj1tZjn(@G>+BAB=#=m+?wZ$#?&eTDoSBX-szj~KQgt2_z088(b!O<(@WzjfJfDZ^%kC2DUqxT7n
1XP@!Va=sTYp7I>j}RH8Qv=wUu#u<%Ic<XU72RXNwub6@$o6bc&jz}^u9I)Im;z<M63ai>L^q%N4Cy0E3*{oG0IiL}vGzps^qup=
j3y)Epzfw}{KSi?sa0>7-ST9un`E4mr$<@3fE2ebsic1^kT?_HW|9?YF4om~m0^hKc8A_!L~&V2VooE&uy*$(9id?&{jEAmatm}#
&;jtRXkcJ$haJ%R`Ubi_Gp#P!3c|WjtdNhx61!e33G*5}22h;MyS^mq1-p{{zd~^dcrQPr0<CBz{%#v86*d}jzr5_C5{o3SvQtLJ
<pA2DH{k8bobLJgL%8ue^%LC~fW;v8v;@eb4|FQhiT-xXuSY6&a6ZFmD#FB%?!g`JlB<t@gsM7|X|rDUH02K85CBW5RtF0PE*PS!
Ee7%Im*vobL1<d@A5+Rv4{-wZ1(!v7{y3cD*3wm<$Fe>$Sam%%V0_$i#;Xmj{Bt<8uS;EIK5Kv4_C#$d=2;{va(3MR)))TucAO%m
`H2+)PaK$})AafdcIfJ|WdEA6hP*!|TzQbNN*&^1GyvEv%k0je6$`DeqarqUIzoro_d4{3zpPbH&V4EZjn?G_Ga28i-cA)&RYNr#
-NSHmhp@WkVlB4)!OLCIPi|Q8iwo-Pi<L4!dM8Yq?SG&0qR!<%I>?=lEd3rlJ-*ra^Z)o5Y;~TiPHwE$$|f!=A;_z6Wjrpo1^K`%
6rl0}$S<C2nX0GN#&uP&g&zPvG<!PhQmq&Hbo0!o-Uw=|_iheAImgEZJJQ+mt>D{o+Cz;w@ot_1p_TV;utmQ8wV1Fzed}jch^n-)
zhqiQ`ZpRfPg6!8o*@8ngWT#_`N;l_6yRUzO&5gav?holv^8wqb=_r>WtdH=$VToKn5cGUO{3ia)3PEhYDx!g0X(xy;?+gL9GenX
76J<FT2ojLV-!jQ_x>5^LR1Xx$6n-Hc$E-Y6slHR_+1>E1#BZNwiagpgjz;BmnQX63$JQ5mJ>sO27H{ze{E|lB*f^zB^X#|>al$#
_9OHk)x&5ClTB_9`KTv}Mm%tcuPZp&pq92lftq|rL=TFxprqyK(1hH$2(V89i!|gyATOlyAyd@jlI_e08=`JWm~79Fny!DI{n7RO
rv%+(;t5YQjY<h7_u5>DVX`S6bG$UH3nPq0152vlDlkLdMUl8ld*t#I0d`=v*Zc_20SRn+kxuOUELFE=oPx=bbBE{F1WO?MLK?;6
+R0gpBwURQrph9MyIND_Nf*-7bx3O|l}8;!Sx7vroTe_CQ%>QEmhGwoSd;A>M#j~a%E*4n(iD}<=|cj|jx1t=@6#-vJqTS&F&6TW
?RZBa8pb;MTx)PFdeK{83f88t7(n5mGC}t*>GDW<e4lG324NB7EEI;qFvc<J+UFp&09C)0fHzc1=YLYXQA{J!a>z^g&q$j6RN`z=
!`tRZ3pRTML2yGp1yl1bs6$MCB(TR0LY~lb6+L+al%Ddw#Pqw*Z;CP1k`B$An|aQc87$}z7J0Qny%yt4oQX$_Us@Fc8Z%kK6WmtL
h*qvvNJ83^2LqO*|315<d~$CTs^}_BSURDaj&qI3ba0a<SR>1%Hnn%!TUIbnZi9#(=6ts$Dag>3&#t4>gRxF}xH2uRA}f_~vM2*|
Ia6iAb2M1!$t?Y<LB<;uJp*OaRZq_i4&G4=I;-1Tf@f5|&8mNUq$wk|J*D*2s?`JufG)-!OPMFG&ri>nSTurrtErknbDxlSnS1PM
*zPn>kj}zJDC^PEe_+Y654lNl?#&Y@0vZ>Y02W0*dFQc;(nnc(2eZlQ5<xJF*eq)07Xs#l&=O?z<MtG5OkRJ!XO#rj2!E@+SwIZ`
(8Rg221R}f$}D*9xyr8<y&Uy8#1pcV`8z#y*&9>bOy5D@HDT{A%W<UKnO`l6vmK@$-I;zp(Is@|iOMq+DH!cT4LT843(vNo_X$xY
4nPU3q*Incs^3^}6bL7gDDR|&?a(t@Xh{ob-GUAW>2#6yQC%nEKt*-hamK(qrtDv%BS*`os0UVSD@L(jOem#vDmThqp83TX6WobC
w;k#ED%V%Z{-GfPG18ZI#KeKleF$N<;?5+J6PQ+drHWI(WJXoVk&7X%ccOK<e~3gS);L1qeV=yhE{Esp6Oru42Iq;s30(`Fp=|WR
_Bfbt1cFh3PDpOFf+?7F!t41quyHjf=5`UVL0#)*Fvkde^jcCjys-8Nq))rShc6S=u0~M+dhjyUx=Qo~vXO;NelqGh{w6SI(~ORC
fUy#U)$B4Yt^cH;z?LUS<FaZ;i~8`j6b1|`_mfuR4uMmbPOH0+8`io1S4>t|e}jA{J1;&X0Fi#z;`Rbj0!xGmBZqRkw}+lCDHFOr
V>^j=d+C-Z4)yBB&!0*c%Wna3#X-1}y;<Q4yxM;+<G4mD%FoGC$^$z}kMeV(mU3#%y#iNT&d*eU)v9-63No?TtetkBR0P9Id18^v
(kb3jVI<dFEl67`2p+684KWE<z&w13AE_yP5QwdN%sl|y58eosG%)GdBxHp-Dye%Rz!UBplO-9Au@d$-6Nn#Y^?yr+Li;ghRQc8m
oU0P0t3{hR=NbmMtdFc#L%__`JGcw5PVL(<J=)Fl4AEC*7YPq(ZK4nHfrkioz6&HK2wO95D}$?O+7v`*0#R3zG_X^L<oTO7(zRoJ
<>Hlj1NerCP!uGU?dr)NS5WNk2xYUT4NB)kM<H!+FUG0gL(RNnw`kIYHKwZJq+G=~(n=k<|Nj%0Tipe(H+a&jH^V?93xOsCtLy7F
M}#+KdBHwId%<9a*F9@Vkp98W1lSEDN>Lh11p5yeldw1w_0nc_tx&s<lx>(weP+8_bHox|Rp<<Z**e<BKd81XORisyc7l){*%95;
Tce&d<LEfPXI9&G2>$IBZDX^)F8a%!d6I414NNM9Ie@6K>`^dw>-cbXf4a$GP}hK5*UaG#Pea<o%#n%9%-}bLZB{PlEMVs$pTp;?
hgn5O8#L)}9;o@yyvYiZqE=FM7iBqS+D~zL=lN~=ME>Thtk-t&=>&nEWOb&S*KLmN12AV<kg!YE?DP7?60=r&7$KAKx8+Lx72%a;
Q!2dk<{ViX)hR<)1HOjc0sp}IHzEn;P6zqDR<b$MZ2c8jha9ZP|4j8X#X|;2IkfD0t~Zc5Fbb$&q2`l>^{P+pwtYfdo=bdDlE?x$
SxN&|IpSK?c5`fUp*1X)tLkW9?P2D?){0(8La5j+mA?qYJc`fs3ut~<cvkC%$*&NA_u;3u;VnvN_^_J7qay+Ph^k<JvW%NlsV2aU
c_(wL%-nU)Em8&eycc;J&C(v=LNM60{JwoKv04CoG*hY`^c0^IqGe`;5JkN68F8lLPXr|c7xb%UA#wyn>~VjJu2hQM-1=M*G96KJ
h+3sykl?#u@q0+_s;-)IP&XYKoKev~3#7m7$`Yf*KXS9)F4>2Y33t53-(+c-eS^w15)m<DSVvq=RQ_M<ooH+`K`!6ELiM~6DfAil
lS>1^SdbS&`UWA?Qr_l^G~a$K4f-Y~!i!9VLs@d5{XKH&0`ksma7aKmo>p@_)nSkJM^T=hoSU2N<AZwP4O+_v?x5hmj^HxKthOM5
Y1^sR$wS8Q_$KDIMapNG)0XB!Y5xl0t(y36?HJ5^D`3+Ek^zVL9db?k5-BfEsLB=s)Z=8!l&qcjxSrBeK<a;elHFW}|0qQIEP$uB
B-WJDo|3rSd?j91^<09fEO)PSm~MsW!dz8t5<in=g?r&2&?vl_LL{%IomfmF&(UbQ4_41+T1<Ujs@O~#4`ANuJ794fX|PDP;`g3+
Sm~)U_JT@+fN-Z_qPjF_ia6rfT&s>56*rD<24ZLuhXS*hvcNZ9sh5aY!+6NLlZzpMW@{a=YC+871!e8Lstu6P5W0%?Bhzj7xqqzH
t~E!mY%Y(6`=2+KG+}j0WaLG<kh57%C?Np-Y$y7Qkb|qVDHJ|ukn2MUUsLkYnt~BcRN<(hg2I%v$Y@lB>}vp6fN&O~({d-bwX+-X
pV=m0UHpUgS1TDD1yYr5hDRlD!JLv(U-1aZ8iWlV1uKMyriD39ievU6Q@4g)pz)8bq^vLvUSM#6CANuSqJMjlq$1b0`cX>nA%flh
i9c4qt-bb7VOk&oFiJ~^xhm21<;wr)6P|7D4aSu^wuX#WNLnviv=SYBD0?Q|W4gwnJYRLkCu&samFXvz8n8~BL9*+~sa)?B^BE8g
C``$h@C)WwG#VrjHAIW#WO_R9|2)aB8q}q>vRyb}rLJ3YD%fL80ZfII8}FeprvlHj`KAx{yXm-OFjJtcDU8{u^SOb&nMb!TyMz5^
#&muz*xI`oq2gZYuJktdkMG*)8;vO;1)zxniF6ky7*h<IQqcVuP_gb{sQNbK*0?(o<elFvsn08WS}eO(sU+hVG!qYmvV9q<Lo#!&
mZl0)5aiPvET5dr{Kdd9=h3bI@L59xwXXB9nt$)0SoB2G=N56PV}ObD61!@F@336oiWhO@k+J*Bi$NwYO4J6k`X0yGs}I95jNg@q
cl5f?u6uz5%+<6?uuOC&1EG)r+o0kGrJpEgOlb-W-)%sPV>G*xdgO5!1B*i9dG>tbKu-PQa<*naa)N1C?B}DABEPzSq(BvImC~IN
7CHGfdl|$KRcWpv#UAeN(={#lN*7qp(2X+|SU$S<Bu7*>aI;aAM89m+S4OTGH6G3jo+jKM#dx`?ic@8noriOmu1?$sFt9|h$Ikpb
Wr;*B#yKro6flFFdwv)(;@@;QOmwo1UBj?J_h_*qqJl&0@@EHq*VzBNn=GH+xWku`TA(xwb`JN?o*!n#gvs{LqjTP)Fk;oGdRG_E
Y_!)T@%v+v1BZi~p8Y`F!884`4Jpbq<R-^;3FWL(iolULkF2a{Ex`<bTy^lV<+T-#dTZV`w6gWJF4>DEG+x3*ISu))7C}RUL0&&0
$qOywN_k`XC=b8KA{ijQvIU<tRNmivgukO%2s$mO1w$k5so?j427~4}wuggk=vE^uPSMa+M##Xns_ZNSdQj_^_(K=r=5D<8!C+8O
o{TT4(Leq$K`DkC$tyX#7#`YX*s;B%dLGX5*UQk}VK_-ueVz*@>WRS27wwcg6|1pW6=^SOfvOX|181__BqKFy6OtEeGWCA)7AAu#
fKxZe&8n*SBG3N2-Y)a&hecPoBzvgCB=V8svdI&)<Fq4qtw?O`{^uOlK7kQun{TwxBU3lRD^a?&%trT<WQnoyKRHA4X(kln(RLjE
2_?C=7T||0r7)m((87X5mZZk|$o`YuXdM?Lt{-aRK#Oiee)+7`()ftSIeyXU*bQ#5<%0Y*>KzavaFQ2G+9#slL7B_9Lg)l4*k0{?
1KBsCw^`VlRC2R3sLvj^@Iz$Wm6pGD3@B-*D#LclI`uf&G$ZrH1)!h`8FH%W4C(WR>%Oo!C{!0m8;MBGfvQPmL}dgO*oj}!S|Oe~
P_`aCRTBLcE7Aww@l);)DH9`v-2ps;(?W9K`decnUZ_(+qw)$5K`}fi)sAoK?AX;pWe#()VdKcY&z8Lz0J;#=S@7Xqi2LR1pg+jv
$2DekACo*@1u8ygWXG3##oq^v*Bh_X3iqFC^Z)^@Pn7Pz<S3Bxi-(6Xk~WN!hlQem@p?*!Nopy|v*+wTM=y>=wsPWUfGmD1>?rb-
6y1T0425KjuR_<_8s!75m!wA5T&i;cb0OXs0Y@v0PQ!fqbLGwU%btQz@!QueKDeSY4D}Zjb)iy^!RP0prlp2V+B%=YZR#3084Of?
d4n@Az4UbqD<3(3P4c*-6c*uZTD7Ar_XL-($wJ!9?f$CvNEgjeI^v05rr;|Z2jtom&4{(^LuBio5ql8CMP661QIyq#Knu2S(lg|s
Z96+LO%m6v_S17v7>hDdG*@0OebXudh+#@7$%rC)cOe<!k6?pEYq0W-+XWu6$0~hcU1k^M8?zh_(7NSb<8#H3^`$g?XB9!?FZs1&
Y)^(FEXnC7o9Yvz#<^Kqf6NY=4;B(;ui=&WCgT+p$%yKM1b4h4>J&Tw@1<+sR+GZ()wSsy+<KG<0b(98S=iFaLf9HX_+Wx!<~zx`
qQpT>c%en_nL9h1Y&^a!L=xG@ABJyY6QaAz6?7Xpy!zYmSv*SM9i6JHHiFoA$oLQn=<F)YNmC=SuvRHyn5p!0GRKkyl|fL%ndz1(
k)gU}C~p>h51XP*B*T#KoO8tOqmumX7dQA`-odr<>O(^Q8X>i)yTsjtb<q#KI5GkopSkl3*yW~w8O^0oJQ+ooxaR;}rhq%a7>)|K
UOl3(N3yT$Kc$IsIxQM<r$gHEclrtJ(x!?mMvJjm#}}pbP0}HxeXy!HVZo1gB@54@7Nsg^Vb#HL3l|ZbQ*W2)Z_LRt$rc1n#wMtp
L733iY22V(Azlx&J83<YEa3kV-xgz#?D{;NFvgE@=lgIqUu%SMek|}-Sup4M9XFF3#}IWf+(DQGF#H&Y@UrYkTZP(|B~KHd^3%s+
tUjID$>;ON1k|Sd5<Dc9-wMV1jxNO}!>-?{fc<hqStFsO|97O`lUj*Lvz0awRt0(`Ab-{^JK`=x#gwE;JeTID#51WU<roYf>ns#a
g}^%(YT!(S<R(VU6cNh2>o8sF_R$|0lj|VQ$5^lz)L-Tmw9fv9plH9fQ+P^0T`v`B|8|M;QE5kttbA*7e<RZmN}zCxy5yvE>`B)M
%A{4br7HfD-4u0-ISNnwtL<#u@`V6@VV$4ErFdiv(_?fn4hw`M{|ZLIqo`_~qrjZ)^)?x2X8hf3Z98K-Kjq{P=%W&c8h$3~*JdX*
2YJkcN?Ek&bayepZs1l*t)*H!3w{Qht~hmuPo#AVIXgislxD@bzDt^VU1PHMEvCA7aDFz=ZNyhgQFHM@6AI81d|6KKow%c|r=eLc
_CfksSFJ%f5LypYq&~k0H=;W_`=`vBlUfGtGP+kDlR$v)?+8Sy#c=>xoSkz9v*Q8W-0E9qgNH8-?35S_u%mkruj8IHhTD4d&D##I
_Ha{Lmk;M}4@J~HfMx<OjU2hhuUhr0z{6=--NflTD!tSYjgqI?&}EiT+wj99XcRgG6eeWwC<Wm9ZskoqP3|T#&|0A$EvmRVx>$xI
<Tsbppwu4}QQ0?WHgaD@%n*Ik)n={#$=+yoo4q+2(bNdgHz6Fuc~6U-6L6O@Z%g~MV(=la(l#%j+S|0;Na{}*&oR@{1<SP?hLmBp
<XlP%<-R!~7QU-`cK<F9fRJ_*_EHsR<lEG4#1#$tcx*#g;$L5F>|<Qoi!ez~qbw>xHeOi_jtl2PplgJga=3EX36Qw^Qt}9Ni$I!&
$BX<;yU}*DP8q3%q*dc~ID+sU0AQEsjj@tyG!vhjd2H^g(7J~@EI*n1Th|6}g0LrB?amSi(+AYe&Kwjru12J$BF;s2L<UQRjuRL)
-a&)bbl>bGNxVFDKi{EXBA0GoU*3C~MWrSpYLY#OT6e1PDXB_BGEqI$LLvu1A#zs=7{zgoYoa{xKG;e&`@x0XJ#69Mg+tx$DTdi!
a-$VLJnp0(2rr{za~q}6WAEa{UtBn|#2FIz#V_#biVJ~$>gONgp?8e3N#OEHJ}TO~e2$ODec5nLD<M7YpWT~9nwA9cgf%bm!Ysv%
>#S)T{TI^FF_I1nlE9*K%I%-tKt0ULwUH=jCu!J!E>9jY#fo9DICo8{VHpNmg;hyQ-WJgsE(FXG3_$f4EAryYjOWF-GDtfg-LG2*
ef3O43#0|N`mSm9J}AESj+Xeh7X8>9l0;6fxYK^=E>!=X5Z{|8E2VUp*<quC0jw)-Ay}5uNLKo~H0|kd)%%YM&P7L;Orwjm@;Ch6
xWp}rZve)NMFsuN#IoOR4m7?H;cq!4s!^Y$R$Egb7IHYoJPZ^UpkSABb6dwPH~oI`K4)I{Lk^vmy0J6FWuA26`xkMspWT9~LSGk!
t4FXet&BHkXp^5#Ef$58?0x>6oS|#p!=l<bQwn{hX7^u8&bBov@^(tv%)-M<f9lIGQ2rO!EpTLqsnCi#6UczEadW)Uo*rpz2$z13
TU?b1fC4{d6BtMJPrTTL-UpG0%6^vtk5kT&<)qY>dzY(wAhRfmKV@(z8Xmr>twocxbt1iO-3Q9L$K33-EOY?SBKSdw9WET=dL4wV
DUH*-b`%)$6+XTch^M=!iO)95HZ_iY-xbvIHL#7cIWN8Gqs?nqa!5uav&qP<t>hxG8p}9ZE18Vf1ZFUGV!y4y{XG=8-Wl6#_QSoj
)OTyB8Od6k^}I?R^&I|2*5qvPow|6&9m88U&Bn-h0vlkdO2sB@*m*&l)-2TqEiRF$$kvhNcW<^Uv0ZR~5DjOhh%VSSxdX61)YSB>
#B`W2#j-ay&HMk^l{5DVM%zc3Fmm+N<rR1zTm+b94iGy|{m;DpOEpi7A=rIT(@K+{hyOxZeoXJW3vnL%(6%x%H$0fJ@pl0jTUz;R
Qw+7nm^Ewz`T&dj`D?mejWCjYihQ$zW?kY_v<uD19lMb1&6$3+&DvV|q2;hfqYr9bty;6C-ubK_JfJQ?`6ZqvEH$nlcx~9a!@Fof
Bz{qRovmL(n!;;GX_XN_KAUlN;$IsW8CTHqoEC?HcI&<I>&D^DC}r{H8ZG&oSmMT3`;AT^s3G(SfkQ*^BqjjHe$k|>kEj+VOo^;#
*oxOzk*`|fnsKVg8)gXIP9m!YjWh@ke!mf=u!z*_1TE!!Pri6yqwzT)#tij;D=p?OVqD=(QtpiiA5}(NCNlP%dqFWG9{4sH1{*D*
C9^F>e|F>6_WKG`GRlK7c(^?)9WhldUQ;K;wHLT2t$!ut#W}zNG+EzMg)Zbor!xZ>eoclMJrzAxb=Q89n?9}L%=u`VLf?@x9C(cO
nXM@&$w+}g&%e`oV)DjIH-6P$COmXhf>oz5Q-fKjeUz*Ixsx*jJa1#MPj^6%p5SrSs(j1c_hi^&O(ZLjf8N&_C4K?JK8zX?KD74-
9|2Iv0!YDrcRKen5w3N4RXFfd?l9{8%32vHfMx3an0=F-86}2c@c=4f%ofM9A>#mSef8$(kjy~s^!HX2q8S0pJ)xPMXyg0QEcptL
H_Qar?c(zo^H31=ll|qs8#UDeQ4Cmg(=}S<R{O=2RG2At7ix-K64xBr)_J81pTseyn{L;H14d=4-MK4IFe$sHJ<kd4<4M-+mm1oy
F$3pB0?%{nYi3%DOpMZN%G7cX86-b#-ZyGC>k(lFRlWu<{utnmD6pei@uD9MFK+s5#R!I9XEj=S)%Ckfn!~M19SV_?Dc_M`4)X~w
O#mJlw}|Ysi#WO@lNR1VnY<X{WlL?~cYvQ$Gs)K}eJYo}XfOBvG5zf8*Z(tV4Zsfq&;J45<!pfgik5WCFnKg#!lZOU{(nK+vhS70
oc((N2*Ij~0Uo&i%@=`>`)3o{X`-wotDDb=fd-7lC?nrjT+c-Cp|DEV`t_VCO~YNQd4g0H*AsuLUQLa~wFdo;k7vnh=JQJfQwi7s
(M>OQp)n>$MKPVbu^aDE&^SD(B+6fhc=BKp<5kYUF8#zZ5muYYqg2@&`N^c9EU))pP^y4*$bHTn&-vl^IOnsbDH8=xo5U5l<Ccca
o(5{GYb;|2`r9YBNDeG~bx7b^@Of&wBYxD&mY5ZFQO4iRg^w-+XBo-ZAC+wx2Y8G_w!9+6K`0Utx=;9_<+A=z|8QqYAUC9NSEP%#
0J;05yFW3pHOT=(mz)}zDvgcjTR0Zb@&WqaOM!09%hyA&$?*BkLmQ73o^U>3<*1k2*$~PaB*0k|T&M97)mh1rJ7V-wbGAoY!q>{y
nVl-;3B;N{FdC2)384J)VWRdV4W^3Iaf-4Jfe>pU^7lc;TJO#F1sp>E78N+Z&h9!u#1I5W=3esAc`~SY$)5J+@HLc3TRm})Y+GT&
*>ta>q&#tNi`14wESQ7X!AGl?0JosxYphzQW~Va2nZo_&Wx;0KE|PTrYX_<mFwuAOuD0N(xqbG7mKk}?06`{g7!qwiH;1|_b12r9
U>fgFIMpCG)CXjHty*w5>UjNn^1Rn9w=uKih4J8ZC?Sg}#PDOj?xwp+i!kpbkGj#B0I*-3Wponvp+Nm7YlN%I6FW`p(wvuI`YpJ}
M{eRI=dlHmFA$)jFtw9BO9ooZ8Pr>FWPES?B>X=jZf5~k!0U_&3r?254Cp{Kr-AOJ^I5TX%a`N7_!Klv5IH!i`SS*mhr!>(gJQHW
u*e}2ERfSWUQ;Vc*ROfJ&G0r)9})wz0p;6i58j~RaEN>KC28EJ00E5jE1izP@Xw)zMCKE1iPOa&Kl8`qq3b=&o0=svHs86aMZ}le
8t%Q6?Fjs30%}4XkpboRr3NLo$~Jy_E-dD&7lpTG-s)8te&g0Hx1QHaw7b8ae0+6%*&#A)Jvp(HpE7oOoR|Y8s;}W|qKc0d$>V+a
4`=SLP?0m0Ao@{^NE+knFaoG2iv3`h%&}#$ecTpvLGlDAhsJsT_JSmf{<n9sEKzqnT&=!D-@qYj&#N+8q{)W)2=2869>sA1=&LpN
IH@b%V3X5>{<b%)jmEL;a4gR#JA&9UTJjG!_ohiuXh7P(*LfQv721InjcLm@Yrca^)%^)y79MU8c;Y>c9?<$xjkd###vh#Gg%V+|
#R+#5L_pxCzPfV;!vinY0F>`0YiGf}<O)i=;C2GYi%wBN%IIIU7>dtrDVyw+_RZ3_(zc&$meQC<fGUL2u=B;9DPggLNOWPeg{`?7
H0!j1Y-}W2vZ87dxmYU%TNl-#iz+YeW{hoElj9~QOH8$0H%Z2HvWPoahmT=!!;(;Nn(B*Aeh3l03unM)K7oa9MUDzhwX00Y+DSc`
*8yyB@CW+Bh!=o_DQu>(Mtiqbo3HEs{}MAnfNd*NQ&WDmGzQ4nPXair$l~BKMXUqQ9NBJuF<HRYUzB1jzO_(Cdvv*Dq+=Ui$6fi+
T+W2D`|f052(B{C&A@Jh;?Iei6QbKifu81swP9Xel;i$fp(1u`#YbZHOC4`)R*+6ok*dGtu!UUKwR|xitV=Hz_{n$Lf)->0HLC%>
*1oc&QMl@kzi{G9K>NdnJ$K37x}TkN@-zke@fytwDgXH$o$b2VT?y>2C8SoV_1o1^^sgyEws1CT*;=!n@BjYXE57~`;!P2ZkqE|W
STatI^cM#B?Ybt$4?Old-KXjR7+&S9Ywb5ahwP`tq+z+;^LyQ>$J&^3O%}Hck#VyyK1pVY0V5NerWz-pDeT=#A*eS~&2`a`?(#4}
sjBmBx^~;t71*StC5dvg5QQ2<B_;~|=H{?SPNLjX7nnHxN<drMg1p%a(kH;e$>t+?exWk3*$gs$nCK=4a#Kk2H?{-vDFLn+&)G4j
6iRViw76MUk#^z*)PX>F)0GdfZS}3Vo)!Tn#hTPfJi!C{+N~}01-{Kcwu+uO-<9xAxBSvkeT~2pU@;Sli7MKB!*yV%-zO|J4Ej|(
T^~kg{sPRrdxiMD4W?4Rk|4yj@silueWDp0Ia$spVw7OsEDz|re(|AsfSU29J8o!SiS)RhkMMgvf^W7O2dTmvO+nEcTy*z;l1khB
*i!qmA(ghUcTuk`_xjWI$_U#n`>jV-$$aFih#3C?$380u*<W;`RRrDE;A}CoKCtM{QBSY$72alaYgT>k8-d5$H=H$A_?9rO{+z-B
wg`ZuF6^#|Ag>`-2^Ql4RW^fGA;*^CkeY9fdbQ0KcxhyjhgSV(zs0a|xKE&ULe(^XR+C*zCT&)$aC7(k{T;QW#X18B6ALT&Zi}mN
(yiE#P>`&IAZsPndn55zcXrj^zwA<?`Rvm7VA<Wk*ykT?-(DI(?Hh@$Tc?DuyPep**d8lv?Ki~4wl8Yke)NgMfL-SuW-&FNU}lZ%
V=8k|`8L-e-xn8AVH#m(kdz%O;I6X!a0YeMi)<DPDT*@v8=MB!yyskJ#HXXSgM5}7Z2oc;w6#w$j*AzoAlZ+8CB%iO<yKaV%Ty8N
s_afDGxzgqLW+S>eY`xSMPg3Ixr)Zf)z+U-6h&_R+Q2W3cU<8z2ObEI)P)XDPg%qm*?-3C`_SirIxU;j5y+%7tM4anXT;fL@p%QI
Odxwqa=W|UcATYRHGO<=XWZz}Qh(u+OPL$d$IAClN*UYm5;l49M<mt4+MH+gAKweKkC3gt2n36X_VH&L9cuaG?b1=&S0f+sth&{}
?K28@$u6dvD`nfO92qLN3ot-I!;cJZaD;=W!{Eo632Ka=rc-^NtaoAqu9Ca|HP(F4vd1~UJNZ<gf7E%*_bN9KAhvORZnlGqiO`dX
a3o3*sd0L%IeRYB^4Wru8KAJI(+9{?)5=}O;e>36c{tXi1iO<tS_ivr(wX<Aq<sIUV$*n;6sx}D_sw%zsPQkQ@>yPaxrc01E@)CS
l+pY)kR}@PtHdu7=e+f5Cj)Tq@xe}rQ(4v`WrZfwQ8r8IbyM4y7Ldw^0iQ9WUesnW>s;m!FOfgX=SyLY!7GuJyT_NjY~!)V%)?Mj
S3Yn}ERq(Z%jeVaEpFdvMI+?0FNOB8E3za)wUIe2kjbbpSgWya!P?W9Z*Q|89;^FtMAa6o7p~Bd`;k4Tg2cr-D`f^X2P`I0f&J$3
ia`vWo%ko9M9$=N=`%u$#6C-8ouW2Cdnef3v%6{LLZ*0zUCJ42gPaTV9Y-27QX?zLNv=t$xrQ)0exf~ZFxIGvX0kYloPbmK-5=aA
nx+j|ti4tZ8*k@k#r0Xp`q-@K6YlAQ6hvAbj-t>d;CQae@eM}F1yth|qH$GG-E@8PUe6DYy`t&ru`pJ1n#m@3k$@HxCy2FlRDqV-
-O=2lVz=gh5YUue|6wtG=%(eJqf245@tk$MeVf=%4?q=wG#T)gzuau88KV9)l@%_Y_r(mMI@@g1sEsbQ?(xzQeJuY8<VtImMm<WD
IE2x!V&!!ikD3td`Z@H<R9cuDfOuexy7B|_*A!s+#V8M%w<0*awUtz0$8*Ts)ltfM4K#CCM*Y%;y#zm!kKR@L5`HUBK83ku+V&hY
Mu9M{ZPOmf-*@Nnmf|G01;gEF!+Am+*6CT?u;NG`oJ5wy@BhZd#@i4!dP>*H*m|(;a7tL0Rb~SywDszOD@00ET2v605LIw-Pj6EB
vO~+BrvcY=_K%m`n=<c{3&EFKB2IbMesknP2s*2-C)-!Bj<8S%+&rwRc3bALB7p~;yt8ei5Y7zKJA$MbK8$@v2kAXccW;y~a3o&K
u3U72=V3XLM&l6v!M>p;H7CYWJkw+)OXxzoG&`#m|AIwLK-f)vZ)Tb66I#uw_tm6PhM1qrUPiUB`H<_-n}T_~2FNB=iPaYyc^`Sk
b)cLhL*g96P)s{*kx4os;79H*nlicDPz8g}{(uo$$VoPqN}vW$C<Vtijw#g;l+;uy*G*pe^HEq=7dQ1tA*==Hl|+pj$bcLHWBzx~
TG*31c3X)FO)%$w>sVO|5&!ir;2ZdblQ*j2?+72v#unY?u-Is9L-hQVDiJJ{E}~$wJ|lDI1PrMUE(A%K(K+4g?zRIB`n0!HYi|eF
CwrFP&P$m*wtpaxP+m%#kOSgjr!kdB&xg58qMV4M{JalmaEr;`I-T)Yc8#7Y4^h-9Y~HE~xG*?h(&|9`4#f~YC+M<9l@KGc==GK~
Ah29Lv`aoTiHXz)e)So__Zrg+J7(!$cJ!+9S-(`dOGr0+qGVXzY{Y0ocT{6VBP9u};7ez$bD*NnjmXU#(J<;|6Vah}kew|tqQDW_
fz6ppTic^*k8aT=U_eX)Qc@z|X;;&S(Y|%1&_DW5F4H`L_rPQ)w%i{9u7~#!<({JgTGyUDGBhc2VUe)^PfY2Ht`flQ!L~0RABf!L
a0kK#%SzMU&@43Xtbui|=c3kS?7;iDGS`0Amc4h`KhCO3w``lkf+3wp3Uf8|unCJme-n?-08wg2G%iw-!XV*a$HRyQ-M<*jh)I`*
<jLrzM>)QzV3g%@g3^ZP<L*ODS(~ppAlBWqnuvF><+e!yQUk#!o6@NN1j3asNDVc>hjSyXy4!4sF&H^0C^*ZJ_bI08nnUPZu#AK*
PW7EeC)05sxn0Ggf3GluP`4ytOMxvaFWN2AT#|aO8m`Ez_8vv&9f112ncd@sJw(+r<j(g;2(saJuEamNz<O_5Jg^8qNXX~C4T<xZ
Vrsi&z2pEPcqwseh(Lnekn<!q*t>qP{{3}0uJ(z1R|vPK`XA>@u_O|%^YSRk@yLz(GLshpD7e2y@5M9bO8UaM{{H@wOW>4FRuUxq
-ur<Bl=S38Q-Y5PahNJ_k9&0V9X3&#qyJV>B}Gg4O-aSrtH~#f$9XPdNw>nW?)-%kFdp|Hs0O6C8z<BESy-{j&&2jfInSAR0dF|c
1xTJM50b*As;b;TG&@x};t4)FBc)~~CCYBP9e(D<piciM-Wu2B$6)1bjJw-+LoynK*Z$0COS7BKR1@P9bNf|{B`W(AY+#m-a_ean
><YY}9d#Oqb)VDmB~#2A!6?*b=tX)vVq>hFFD+<@z!?+z!oXB`HsKOWo&qZ*2^YG;Xy`q9_%39xJ3!#<9zX?GRyKZu;r;GXts^@r
J<DvFx(&&|WBaBVzx3w{o*#a=`uXM}TPm59K;{$R!l7cjPj9_F5|GsmT&V=_Idwj;wD~e(l?RIB@$5XKp}#y{bC<F=MgIq34R0(I
i<rM-*?Q_`cX`O+!W~ky83yM}L^RDnk`*w-aEc%s!6=MTs%o>+bKHhy*m_A25`xk>+dvuLptoFCaW5br3yBuBtYU~0Kn-8Y&C*RK
y{>@zO>m*(2IWQY3B7dl^y445O9@9M%fL-E7gT|&vEuv-r?Z<Iq@n=NLJO78rMZE7$8mRUQebj3X_8n2G%?Dc&dT{--B-r7i{;3Y
sN7I&@9#Tc_i}@e?e<Yql!p5G$TmdIyM$Y29bZ{ZI6FT=Y6U#HJ;=qrkRZG@;0}%zVT0bVX(K~8|Jv2OoQtpm!p3T2yy{}{6!P-h
i}Q9bof}N-B5EJ>x-(LR#=}LV`D~Fy;}Gi!hyX_y!OFVymYwfp#znJ7#T|hHDG%{Lmb&fkB@V=5RlKInraUHto?A4+lBT+@>CVMo
E#@Z0$}Kf3_!1NguESJnNtP7B325gM?OM{{o}`3x<m!*U$TG&XV6>;SNS>hnq=v&gOO><LFe>zt{D1*Eesb`Oj4Z4lv0>ALi1eds
yJUl;Ul*xHX(Mt-8$BxaE<`_5VP=3Aq8d~iW)e|6CPg6IvU1Y2$y1xCaC+-)5IO*fZ5QB%b&Tc(H&Rov0}~SYn>t(mG{rZom)GI^
q6r*;7)9ThuYz@k#ags~yaxFRQ4$^%al$}D2xyc-`o*b*qcwyd3aCgyP>%hIPXK~K-99bMGE3a@7rKsepWTFIx@Y3rn5`8YAl#LU
XM5Zvrd(ggedUyNcA%*}Q#*Ao0whhqYxP53gt?Op?j@__&>{(A{Lri^f}^mOYT*#_3BOs}%lP@UX=~m~*{iU6Cc_QQ_3Cb30{-Z!
P1~M3^)!-;_S5<sa~QuxpNJc-*7l2w&hU-@^SqY#<HT&ZFYciJ{47`M%Ou9OfPg-JL;ra}8nSPSY`GO~>IKwmyX3EH=kn+@WDTr=
Hd}(K3mke0TNA_8MUlOQD_u@kS_v2p>q&;S%Q<c;pQY<_iWmgZi3ulu;Sq<al}&OtA6VeTTpCLcfquOgj8v{$c{>o#6&pCE0MP)2
CI)~%E=Mkd<**8&>9a2@K4*yidGFkD#elf$Po^_cC({NPt9g<=m-4Qc>Sk)2mRgN8RXS@O&n1V_`nMbKmyIbGNvBJ{IPT>E%QPka
ZMpzFKPV5U(k_H?p$&Ws2G@Yr8Q5=QQ9FhS={e$=2V@N|^RSdXDF*QO%7cZ>+_+7xa9J&B(3(RwM;snzivEryli_%f6P+-(`mNIU
$rs*%logX^e;FT%t^*zj5<ABpL4s?Z-vE-Dt)10eN=G$pAU5+o+{N~o$z??9H2+sfSmAplK(K{DjBbXbUpcl#Y@sQW%LBm+V#-AZ
UFKEPtfBAU@q!vo)AETlJq&y2D2|X_8u%OLM%81riD483koaLszqhcy0LTn@GKki7)>wrh^Jky;=KN(Z6W8lRHp5=Vgt`qDClox~
3tjz#B9|Vs?$j+AVW>P@M^?%duxjGb@aL|EqG<GhNT8V@)6nt>%k>s<oFUVIgnT)F-c*sdX<=cdVVbE1BI_e~!Lkfo_FYw--mxeu
eM|9ASuJI0Po|r#Mb&wAOk2ecB@Wet8IYjH`JH|5#P-5P{v62Q<_#x3aVK!fk&Sxg{y66BYs+J=BR7^rnedRYAy{`)k`7X3tH_})
6Tc>ImnIU!7%APF@L1!7Ic2`FX>{<tL;6OR3SEMO(YRsS@P*5yEjA8r@x*H+lR5#HQj)dN3m))kf>|?Aqet0*?u4oqzz^;csjxK8
co}RZ5|qHH?wo>;LDFvYV!r-xo&dx85cJk94gVoxCEU%Glgg?kmyBgQt{%6V+!S}5%zR153HtwAV0awNCagWDOf|qZEbGb``uZab
@Zec+#Ic#FDE9bIH{4B<a^ewJG??)_Q7%V1MIc=5x!)!81eUZGDOdVLZj)iAx3p7c9@r_@?UezeF;vBv4UK-yQnwkPB|dX%oaVPd
x-fX7uZrf^=BQgp!o7<^Lq=BTDV&vMCABdPP8mlvQog7ON}K!Ayk91B3xJG$7Sj4QWOjS+Tpg|5q|ta7rn--zUT=^ZkftR01imlB
=gTkB{Uc_9{bF*rf~{4ug3W+60io%h92Yyvj$luPTkV;g5R6SB<QOLz(*WOkW%Ow%VhBy)r-{#h#@i4owzuO*QCt1IxfK@hElEUY
fzG0OWdRU90lm$jC^D|XWN!_MI}IrGh2CJAU@EQBwFvNI;@`Q-L!K4L$(lH9g}$`Wsph>Sy$~L(rw>8BEHO1=%$)qn4kn*oUT6Q9
l+3^Wi|Mbuo=FKSHYypr8>ICK^}^HIWa4!7%I1zJwOVN${fhVt;5R;mv*!lcNV^eI+mg=^^IN3h%A`bg#aRiJ4Ltc*9zrV-@Db-m
41Nuo(Lanbz*6&l>7iSe^3-(F3_JUDFqv8|;2#-p&B$l4gLz0U(MTPB>tdd>A;36?1D;r)1vB4n6QKWBh!QzDX*&zR$Lz=?{$baX
V5OQ7g!uvF0w+~*%`jyA+OUUeQP>%0YWgpdO5(?Tl3rU*{)AHwxlM^Q9x#3_4)rkrlOn%zPlu9?xG9i3nibkL1$+7|PH^T(dF>_}
WxtPfP-xh|8KnmkI06n)gUK#2q@Q%_K9oMlmV(4;#q|=|w$TUrsBNDRyMhFhf^l83>7KR60o=Nv*zC&&b_y?MLmg~J2MST3(*~?@
wJ%t3H5lp+PeW1I3#8C?=9oyWoj&cN4!*&n_d?1R7dIV<cuB-w59W0Ne%54IcYe7E<tEy7lC<<+a`C;rU^%>1h3m-)=(jabt0pf+
=cp|AtmoVac=_!V-&k3|Vxr#G6p*7zk)7J!-i}S>WGwOI;-}T02eHf}6|fM=Yy0zJaGNGUr=2ab$q&>)Y>jGCpxI6y6DIP(zOwCQ
<gcS75l51jGt;xEueac4^Md@6DuQk>F`)dzN8N=fsc%n%a4;VcvyR9FW@da%Qh#q)m@8&>CW01NM?o;Zmk_$gZju>l&t%)GADE?W
#6I<^Rx4G0qu~avR_nFWA{`_){Tv`j%eHsK0^YDq$cSY1z2#P@>ySC#xoj(>ti)Y%4{JCl*&ypInJi-o#cwsUbg7{n^C(w07zXAD
W^ZL@G+dX8rJ-(FT?P8|tfn)`>cVxcT?7ny!^?~hXpj5aL;M`2tphnny~ik3SHc?=@%s8$gv0Y#ZJ>hW?lQsS{Z@WlY1Rzy-P^l2
FqGC7g!O7I(d~h28w1c-K&L(thaIw5fJ*zB)u=g31Z9rT2}z=)$}oD-8<}Elr%B<90RkVFf@`Wz9NI*mm5o;SiTL3i^OuaI_9sP<
RWdogwE!hkh7xxHXUe{zHv%sa6exPt$f(lUQcXH=6`v(yyLz+}l?8x!y&&ctwl?n;VeCi9@4n7O&lh+2?xW<18Q6oaQa<VRHx6zw
5fYE)&lOS*t_S<VgZw3Dr%d&P&qHC;4L_DBMP=Hi@C+ANl^wgvkMu(@+CSIKfPNgjl*+DJp{N(-jy?Q0*#h+A;s)Gx?MHXk5+hXd
T_S_9rlt?TD(PP<3f>;&#yTY%Kd$43(F3Eh`t)FgBBkNEtj!}mS3v8CT?!?&SVOj&e}dypPV+sl9swu+XHZ1$1UlN(#mHk&Jyti3
^rvyfBYv0~N;}?8-+j{q7m5CEqnkw+sUgG8-v6?$JQqxIq4PUOA|9Kaip0!`viV7nNhNN+7T8bnwHEKeKbykYLalS>rp1OY9|tII
XLZQGr)J;h8zj;RiUyt46L1XI*VvFSI>7{U8uwUn<ul4*ZbzEb?g=8c%(b1aEeh`QF^a0R7cV<lWg_#Ci=~=*NsL$x<+0oZO5*CB
(|dN1wHU_83l&tz>`6D5_a5*MuO|{<u++bTiv=SOyb&ML<0D*RM{3~sSS2A%zEIM$cKPk(Fd;iUa#Nks7?L2hZB2cmkJ2#V#}&6C
98(j94Gfp$%KE}I3=-P{GAcKb5+)bNGjr*{`{X#1)o+ZGqO>u|GyJ}56@wlopO4UkXa>lb&=n+I<W(ECF8vLSKQBW!z0@~8$|`M5
yv@KGgz=geoKBInz;VN^IP0}fNi_Sna+Ao+o7SkRJRY)2biFp<bF(_R%?E7p->%`bURN1}{YLasY-bJnsgp!ee8W!Gh?#J5)HdF{
mj8p}4BdBhMyF@byBF%YRUwnxX@d`R3D_i8PnffAn+=Hol8fDy?3(M=f?+K4I@a;F({-LrZDt_gkFEjRT&J`i{VSI|p=|Pg7B~*4
y4+xfSIF3H6eNiq5sNqAbB+B1>b;ivH|LfMRMX_qXzUO=OA<r;8Xfp(X-J^(N;80(WO1&1h0$5!JqFh?V*yNqrS+7?K=g<N>$~-b
z%h_!XG=(Q;;pDkmCZf3XKVMWU-e<r|Ey7p#@FxA{wExHV3f@6E&{@VB?Li>Jk>OqC>)bmOd5np840Op(a46m;H(1L|8wKedT)I7
0*R{gcQI6svqrtP^C$gBXPlHiugVIb?&yy9n+b|jn2<N0gayoL42`obM%1iI8lFFU6d5|K0eiu(drWpKK*omTVx?Yckf8itQibw1
FznMa6~YNQ(uZfQ1t8_?MiXz#;Dl_yXD`E`G4g6d3Or2_lScTa5V6xttFfaU{Dfk{f-*YS6kjXMzv}g9L39@dRwV3daPuV$>-S&v
sEoc37t|KqbTZ<0K6T(lVywq+Qc!9){K!E|&M^!u6B`SX>25QP+Rp26ngB(~bI~ZmS1=FHf@D)eQ2Zg_jELhSPyE;So+A9c=WRmy
#h2wd7|pOtb;`1EVC0K?t8s=}GGyroQkp2Zw&c1c9!`!Qf2z-Aso__Qgrv^-S@PqLab>&QgLGL16z8ok;%!C3J1Bw_Pa~v(_^ktL
k7v{gISW7R2y3!5D-z5L=IQ2mm{Ht5@3NmhUU4+i1v;?(_~Op}JEkYDP4S7&wQ(uK`ymPQknq6dxW0ZV!)EPtrr50PPT+Y!B(z=>
i-i_nzwvy4L6h=?G9F86p#4xtgiHOAhC)_hv+iqqX9*UE9>Ut)IMPjZ{_cWqNsNHSS|gI`YJ^hWYzikOK#DMh>p8A-LMj3Iy2Z+y
KS!&1^VOlSBf^H4?X87sXLtSPq+zo`f38V4vPTE1BUSi#ulw6(7YU-^==f^Q@_8Rl`AxpPwT(ylAx@5;vO*8mPN!L%XyQ!eG4RuM
u^XIKd+etU5eQ0ga$31GY16*&4cJ>O6Nhr+kc`M53uOLKVbEjgQ}(t!g^O=*DL=!u+-m#b(!itsB!x%dJ%d3!dLhw8AL=A?9zu@^
Bh3G(!d?c@FjoVFs`pDPUNiiya;?e)ec+|ZYa!XE?O1KvuU@(f{xb`essCanHmI(d4))_LQ^8VR{0X}s&E}ZfkVk=gq&ne}ZR)$6
ooY1CxR57<#0%t$CMIsSY!<;`Yg}>R8fJzU;Ta~{y4dLW4%o58gKeRiN(?E7#kXI?G0u<+L`uPf1BN+cglY>|AK4^eahC8&1G>$u
Met9~SB-<Rz!*@cln`ol{?iTOqrEwf7e4Y4N#H47b2^<g4@n=Cq#^8qc0`YbjRwdR3C`LM6mhZubi@9E9-<J?xuSKwpdA0%iyjr)
_tv2QsiakcBHuT`#SW@pH7m*Cj#lIdnP>q|Ht@IPIV)oZk&_64(H_d|`J6_cQW#toi+<kpKWDEQ!iifr7kwVdOgO1CSz_6jUoNZc
`_S610Xb#?>PwNIJ5dg@mh1_TjeGtgMG#@1ID^@EgT4Q;kCgnhoZpheOZi~BZP4m8quYjSY(NtzqK{CDnN9k=+<bH4pXs&pOQrr1
8dbq8wMvy`L@57~OpJRc&`npZ*bJ<84-3Jl(jtd(UK!2X)`uOf*rR<XiqYlLMJvd#Jnjjyxxn4}Q9!rXEzj<YXk#a^J~1ZCLZX2l
XHTx%#l97SCSyKtaZi8SK%lsU)m>WznqFPNDM292S>KW45tN10$O6c?zd1?Rv$uI>=k(OYh+G;*AvCMYY;kb;C49nA+@?X95eJ<%
9dt=uD1`IS-DKQ787_c^^|_b|v$4j6G0i?d2_z@2`d{P=0UkS^9Qz!cpZ(;25stk4#31c`C-Xwf)3acGcxLNT+O9bDz2-C3=<QO(
g<fMD2$350LO6t~v3QE@i_U<@^g$CKbxpF%=8L@{SLR{x@K?yfjF?omIQF*2UbD*BYrgMpq)dnb1G}ybdA?m1^`u&Zd+ROo{yFZQ
Tjh}mVhyqQbr(Cdt1SRNydPG;3$6rsW*1=;&h@uNIFFrFx%cqNochK^?Ei4Wc+ficg3B5&ZNK1@;sYIrO*BF@q75tIK%GvYu;IV1
5|Y;K-0vWuGc|rxvB0n7VF#V>hLq5}>}4!a^>iWqOcc8_*M+?k2AXRBK+n#oR1JtRLTl-J139Vxo@{>sG~6Pu$z&%P5GNm=RlRHq
eNI2-057D-Z4>4MXeQh#fB%63LXFlr8YIXcWSn^*V9&{er>Xcn>4dD!?k6R7F$?)}ltFKL44z#R|GzU8N~a2PGe}TzW{+?voat5Y
LcFkgS8hfHLG<I7rbeP$DG3vkpAM|C_{=SW_QRM~P4f2QCM0@>w9AJQE{G9u{a%NSwyuyAx%qAo2Sy%-v;}VIXJDG#oW4e^Hy(@!
MU~I~vHv)aZ!=F#)%&gGt^Zo8u0yJkGV!$}-Zm{WA7&4=y4w4dH(DrGmAbJ!lJL@-+%sp)p~8`+&QdmL)8`qtJ>y?*KjZLh=<+i2
n?W21kIPIuo+Ou~gt&{!Y+zfGL>PgQaay8KL5H!V2x80T_4X=5hVRm-&y2S1@jeQ)hj4S(kh~ax9&2NzptMLr&(5GJ&eQhy=uQ}7
Fm&L{;ZZ4uH{gMb*4&Znf~mens->612x__o*l|mqG|l2p5pNh6m0XsMHDr61RS&W{G<NM6YC2*#ED?~RU<?rTOhpjzards$g6EgX
!1uQt-&I_nukYVWvO#Fb1zi*b7nvuPlO3J*)pn53W6oU0hihW+hk%NthzBJaS&D^D;pdL|DxT1FOP}D+GlPV-kq6bDqz05O9Ec_<
HTE_|KB-~1UU?0@aBTB}r_vm%D&)H39I>WPW+X(Zw<gU;tWIg^hAu=&-mIOB-s_eTA%MvZ&_KpfcZ=pcGC|$6@cmK%$*>zaDOyI7
(t~=kG;lT*Bd`mtj7ry*qb&f_Hh&VxJ99V^dPR!H$@jsi`6M}Kg6R#=#^={Ogf)$@Oz5NlVzE>Y06NSSNB0y#y0IWBlX(5o<&?$q
Jo{MBQLbWmfy<+aJ^lvNGKa>_&D_Z+!WLN26NGk5ZQ%NNJMtaw)a+-}l(rinP7Z}J1k{F>m7?>B4~(=H2iE(OtX7fY7UYyEgNpYW
usS}kXT6h)h~Ofa50H<hleP5u<pr-|pUb??*}t?*QzyRSNlg%WJQSN;L->m09Cezx)=e<K%F#yF2Om(w7a<e2aIjNreKfg)Fi8c|
{rANy(`&5<9k*@f+mmkHFE+5YArkyYDPxbo6#BM1>^#k)uTs}|7;E36BOY*|IWpKxr>1W0*WkqSkpo^C46Dn{&LJX5HVjq)CAW(}
&>mlhIy2OIH}!64jV{I+%ZF<}%>^xC%O!0Zx24I;KoHf!Jv@5uYYkj4;;HdJYjGyt`8%o0;xj;OT-KW@&>=;4?}$Q~JgSP1x$FML
bIxn%qNKDk9^$W3zc^VH9=(40EOu>3057XERwd)eD61<@jEgW+po)3Ax&&5BNL)s+@~09BE?7CxihPCclRXC@uk(q-p`67M5Ux`U
jRr0gdl+wF>>~ASFd&-t0*zYzP<@|#9R*HEIxqP-H@}m4*;X&^ibtX)Htd75f1o4OZvE2!O==f6`*ibrRhT}baSAnVYd(|JFW5t3
j?bo<){p*}5^yuB5PK;()HQL&(i+*NOd!83@}GqBMlBR?%V@ypeK;i#Cmzc7T*7vcFDv2KV5=E~nA@;LcMmIxaeg+SlAtq`+i=Ye
Q8jzB%_?~L3=4e^3y=y<kA!FvYT&byF^rBQ{w@Sgi=8%xs5NiD3eHmRHAYV~w!p7zy|`i4i2qLx?eB;OnMU%#Z{~7YI&=_ji_Zxb
Sa)pBQe)lgy#-#ZgYHcxPn14RMxNd_!!fa;&3Je7;eTr|l$XxwU3uOC4wj}jwk4!7HYDz}Sl_J;PC31*9zoT?!mDR?dpPM1cMS%_
Sg`(gc{fm(0tS`xIHBGWkJ!|dRP7<>&=K8!F=e|vg6w&=JpJD$=<$-NPX&a|VM+{L&eRw?Gue&e|E1hP#>1$6P1-*Y%p;il$c3A8
IfAmbyTj8cjLfa7Nc01=O-f)BF5?;=nWs~E$}J2xaTCk6#J{Oz(B~5ZL-ecld>fScDtP9hS33qM#nrz%8s?t2gpc4w?wx(lYwjDR
$;4!mnIcQjP=z_f_I~7|Z7Sd_H!nxE2>+fi7A1Fi;MB<2_vipUzzw~JgzTcrz~$?{TvbIf4gwSS@=rc>sF1%jj-EP2WrE5F8m$Y(
6>?%NA)ji9oE)JR_m?klHpU^j_f}l*fgZKMdNchD2bLfAavAo9W4^qX3Ol0Tp4+z0q-J0<g)^%d;ATFYOlVuXr>on02s+Fec9S#%
)?~<npjA&J1NylOS$!KbIVnrX6u{%(!uk`V3s<Tzof!oa08Jpd`6rdvvXSN8HaZW()fnj%SNgSe7TGabj8ZDs^t^!#s%dc8mgrR%
V81AeZM8@oSrF4yAr^$q`0S=ANIHMOEug&rb81UHS`o>GHLO7z&bTygW?}DP#EC)g^jq@A9^kgwSw0!v##p!6vSyv|>PEq|`HGkJ
j<sSb1WR4=$!!3ofl>@MwU~?2m{feiza3KWY8!}UD3NX9k6|``D+D*9_2zVj(eNeewNEI2L%B!TWn~)Uga`@@d{KFz@#CHN8mVYF
leKrvHg#&4z46r&&70g@VhqfqpuT$0!x7;DM5I-TLDPS;tJdGmK&Ys&70uaji9SqUeA_p{a3$l<Z$H_C(N^xQ1cVs~A;4KoXteox
n2fPrP%vlrRc@Q!HCOs2={LXU9JXrfny)W63|+Vd^JUhEb^D06hLvcpRE}r{DKZKnpt!jt=EO+-E~n930RU|e04~1}xa{fHlK)Pn
@3m#NO>CtTpimw|gce@~8Va**z9Er=PeOSduj$VvrmAc>M!dB#*opsvFhe;=T4Cnq9dW<cnU0h6caI%$CG6s@^aSM{^2dfNexhjZ
rAI&OrP0Nwx|Gn$89+qMwbreJA%h6+`kwr7p4OFCeNk>;F6^NdKD=}A=%AskYA`L$b*J<a{Y5#|zErp}1})QMK;<G>z3iU%&Hh<2
Kbq|&avWm@l)r#>xawEHNXyfupA#z@dD#htERUFV?pEHU(fUw-1ShoKuG^`^>0>gHhtvL=7X?d|kUU3jz(*b~ke>#yb9rWL^RwL6
%ykL!4{#dqn;QROk3fg)QmqyB;bR3rVh|<%WOKIDf;}cRGVnhdd1CdR5HI8TV2TS7dlDhA0XUT!w6tfhsM|(<IwVrm#J-riigB!}
m#Gb}TV^8K7uMVjIF#dZ4@6h+HbPX}3+`9%D0zpgq8_x=eDOuE1D+kN1J)cna?yyr1M5Ni5IdHs*!sQEq9{ytJQpo-N?p*r&!9#`
_WE=M>@-#@#{;n+=8(Gt#C7QP(Z=EL>RVH4w!D^73wTB0h*cbsGQx|e7V-*o5kG>;M*i3d{zLmzkF!&LoqZf_t-G`Jo?CyL>(z}}
qp70Y;XioAH=fP!`vFG((Py%wnki7SJQ2CYq~RZ4s@{d@w7?Q74)!h3z|}u{3V*3)v>0+PIUmr=;P!L;F)y4?qL1-!^z?m$HWf@g
a<mf8X{%tMeopKo^h@?BS1hvNYGCp!apb>7ESkL^5239Y)(OShv6!}MKi2%0ilu2EIqFNHD`k_AqXd2B5vC4ZKYH{;19USgF@e9#
gvJOhdV{+?C<JecD(k0@O<s0gTiz9<m2Y3#@5bJ+LSP-~@8J$fn$BihX6*xEj-igACc}SQFUCFWB+&G?76h~6QzDhbny1A<clR@I
G6gV8rpb#^p~eQjV<3SB%_v}Y3p+iJp5-R<($RJSYoJt}siveR0aB}xGXs@=`KQXjqcb~C_7Ox~aPQR(y*=O5IdSyajkSXfY2`-&
5ZjfJ6Qje(bT>xe^+pJZfV0!Ud+D<>=RWfC>gUC0m|)WYtlj_`Xc~wfwlaS6312t~E_YD6xnQHC1A$^$SXOg(-X_Zaf6^&0z=ByS
T;u>yJ5v_oIs{gu-*)}P91IA+hKh8GkDwM;a}o3;e~v!nG8>W)!tYgQqV@A@Vy-`55lTr9{UqAV7S+LJ6N2l}rD-9HC<Ecd4(B}n
(Wl=ms2`a2g?D-d5n}&Ba@i^c=VxG__#`ZU@uebR4zQ=}3C=CwsaGiUhEo-#l`Hc*Fh!|Co91RlEWAEWHr>J5B7z+Obqdm?;vQb4
Egod+`FxImC{ldyM_P!$vEJrl9Pd@c7%yrwG?Y-7@XzeR=u~;Y$V%6bTw<Bh-w1ZD94azoYT$50o5k-<Q?7q^*)k>9j&z5YR<2$&
ti@A`;2Z)D-K(@mrIyO7-e}_`f`JF{QXNV23mpfYEp)zqs*2NZm%9a6c2uyQ;jjh39zUVn!op5Au3j(KLec(SD1IlmTK($9H>VB8
$8PepM1c~HC@ByLymx+7ZbdYsrky00A{B%rXbi13=-UIn33(x&QV^nKpEqqq<dFM1^Pns}jd^$u#!N$vB_n_M$tX_{TKTT+hh(ep
#F6IoHdV*Z^WRJDO4dYRtR&e5XSYr5`!qf)_*`EVV}^%V%A`1yY1@-HSP2P4NVSONzzI0IGWdqLigv`@hh!zXGjia}o~tz9kzaG?
<04~Ee$0a8y>w8q&Fk+QVEgO9Y@IV34J#Q=_Wp1vF3NEaz)TfKqkenhq)l8TGt)5?;=JYy^wDu`8bw~A>}#G)-=|w7KgxUlEo_+P
T(&7VT8XJX;VQqvw}I8h#G5!0x#(1w3+-k42s0*&HR-K8#lFn36BN{a?UwI$in`IE$xElL%OCgf;VaM@PfCO@bT{VbdqpF0n|_Ke
2yOYZx7w@urCgmnpa)5dp2hL_v<=k~i3I@PSA`x_HA^IbvvLw-L?o9~y^%PUzsART_mQ*)K33J6fka|(0OZQawV@<>1Bs&V8xJkN
nC_S*9-5<p1UWP9v&xm6j|g3@hfY;<%w1Tw`2c&-WVEhFQH@aqkGbrl7YSX0y4`8r_y|<Y(5aX$%|@1;yU0~aH)bVAxF_y5?1C3=
$F4$S=G=U|o|AOvF~t^@|IvC2%k~ReuaJfYf`sItJI*;q0!UzWGDtNX2X=sp0!nI%{n|ky%2BjH=iRORiUH6`jGe`4&||QrbXfES
iY6eBA`u`5a{|XhoddvH%%~XCR)TN9@;#Idu#&ROI<{C;0*)LcJ}t><+-UD!#0%Nl_U6`9=0~fjU)^F1`war&RP7J(<t{xS&o_&I
qvU)}qAxj1z$S+AFEdOsz$KwTbo4xk$2M2Np`jz$#uP<3^^*z-zO0yTTq~CZSST+$*$t}i$vnL|6bbJ(<Hp{a4*ltnNgRhUJwW{0
`Ea>)iS1S@?rsXV{D}BxAyNo<e1A`ka&EKT=5>cZE*GCxD<KNoX2vMQjU}ur4X^R46X3QyJ8F|M8*8TkEBKmP;#02v#FH6HVQGM7
44v+Ui(kG+F8yN_rTRyge%|IcS+31iyc$8$RnngbY9_KS5{pqE%K*WH^<yM%H6yY7WVSva1amogxf(kI-Bd|}_0~dPxTkvMGZeK1
Wb-mth~_~hnH3unjIEHCxKBZY4CpHU&~!!glB%<PX8kLAwvwM%`jKyqn&MDa<g3cP@mZy{O#ZH^WbW2D9~Fu*9_wT6X(V8Uo(ax!
$@7}2x&#A|)6$^uy3*&&3pHbw&&8H3FBJ=xXa3>UaoNg3+wemobEc2!aUBM=y6s$|4$u%D6KR4e;h-Wcxj;cIZ$F7za(e$4&$3Qo
Ib1~j(<C<4_~IB{#xg?Yb#n$r)EmF7otk)ytJ;um(e+86IBge{NRD0nK!1yH6>%+tt+_@fXx@+@su=lJkFUs=hME+}hYT*3lkfH;
{3tfXC%r&4dB~-xXo1|!?RMP=rL)e{;NcVrZwk<b6^OWSSv<FH{iW^37KsF#%}q?Cn3XfTcinJEsPFHA0eK@}Twn~)n`<Z%3r!C%
tU0Bg&iFIJtZ6}}B$SY=`}z%y13u#vGMx9(kL*$q{plRPqGzvfXGOWwnF^C+w8|}l%<v+TdqlL-c=JHRB(R>LSjzVhcZr9O6ws2@
p1c80EVn|%$DqiJwg24n=sk&Dv@cg@C(j8>fnj}3<3;M)@U|5MzABG;UjYUcL`M93Qml`^V3qn37wp`fjrYT1wQa2xP=d#pI&KhS
L?lm2>DoDVr-4fM07?w%j8!{1_XW(}pMF&{f;+1v2>TM;V62@>co_o9BZIK%F^)61)#I-HhW8_A8tI1uc`@4p3M~j8uGM!c+&92J
xq?9|7FLIEYJeys;TdxN*gJ$}_mX+*DdQMNT9I*3<s`s=Lpz!PmJSUt&i&hIykpL|4`tJ~p40hOWY1tQKVM<wa)~jNfjNLHGra02
6%~ZCB!N_#*3$<qw{yP9^WZ6(2M%9*^_#X@)21ul{I%zVR2%w--%kOv>c9PW&~z!Z^!R?RvZ-XFFCNVc*>h*8;L+mP@nlt4@S~ul
Bg}NrUX)~DIly-l=vc`F`B4`H-Ap_@H<67B3bTbj5sWBXuLsm9&_5jwg5beqUA(9d;AwiOPHd3w;=xXmNF2bX1Hv-(RZhEROY5oy
j)l50i}M%exf`l&G_$){rl2GtR@`?x4}_M}<zC^vIE>;87J&ih(j}42*JZxq)1ck$L;3N4V|HL^?b7)Nh6q-Q_3*UvpgB}Cd}q^@
dGs;oC~kM`V_*Ynrn7vmR{FHWbyJmpK9M$RcM8i+4)7a)(+00Zv`#uj!g*XEa~;aO!(L6k1Y6Bf*pc9fu$mAa@kb#KX}Vno?%0*r
1HaqpGdv%yu{u^Lr}<%5{F{RlA;47{nxgALUSS+oxp%=M)z&+QcvIT(puj6;wn?tid!O*s(wT|R3^XHVB=K!EjgSDevG#T3d#2gu
UdHaejGpNJDz&sz6^q|oG(}-IirQ+)*6ATehoXVj@WRG&ix%`RO%xh3YPR_U;!s|KKxg`^(12J1jVkjm@1{Hv;$Vy@lh0co5_Y4V
(6O;;PG|{`$&H~AQ_s>(*qW^v-;kqURCop5gZ+8rp<b0DZ!37zd!mFtuL_5q$BT{ZJa(Exbx<xKpK@f&%s)^CK!~l7u|zuOd<x=M
JHTkZa%H|U9c%~}(_t)aJr}t&YS<z)pPB2cFB{BmrsmN?wx2gA2fgbD4PtJX^ibwIk=Ba@*5YvM(1H3rGDREwQiax(>9D^+j0%v0
1C*-+lR$gW1v7Hf(R%ysaOsR3Yfpf_MeS-S8sIY9IyI6OXxV*{Mo~6mvCOv>8!en@g)o<*rcPv1t;BnddJMjz(xm1K+h7tf0-w@y
b2H}87NaS5?3c>NR0o3<#Wm$QC&Bw-UIvRP0^=)@L{Gv{jYvpouyJ_>MsBcqF@R8`qR@$vT;`Z8ksMD&*82s3dKLy0)>kqQd<neN
xM?ol0}qCIVQkhh5LSJgcj%NnUt;=jQX^=D()=+=T-C7Q)+(I5BH9ki=>5*et@>g|_K9sMXw3o$O@g+19V--(HWI(!En?lP&+lyn
rZform!$%)MMYHryqJ&*Ufq9YR;bDwsD;#TZ{p~hmuKo+A3>|EdrG`#t+<H>Je|xQ7<DoFPa;W7FBfbsy9xSJO;iQ;vW?l!jxE1*
uNl*b*;BEd-_l^`7WLp$Y29`fTE3{3Eip0K<{R(kqIR!W_|zd@c1+TrH#C`-OPqIBpG74%O4Y)+j`Ekbc<RZG+aMnjMzp61)I|xh
J&*mN<vl##PtFwzi8LuUKc9_^-PVpox)ZJlQkGEgF|rO#K7dpZ$ew||O?yA6s<DG`8>&zgtuKsJB^Ee7%RDT-c&TW&h}6YdMbI9K
xfPA+VuD0A7`peqbXne!Fk^HKmSI)7gG$V7S7!%=ylrsB;wQ8ew%?NpY1*QgZVZ<LwKw7ryT}Tt&Ky{q##slfE}u;utAoI|2V?V3
M$2S)SsyN>QOHQ~GA8_iHJ42jKN%E6kU`q0iDtmsHX8HbKtOdyjlj|^<uE4sPMxJE_sBILB;L|nm78CEq~AvGXQxN;Oj23a67y?L
^>^@@A#Su)G@rgAKA`c=r<h-S+&%mLjh7vF8mpAP{Ix3q8`0-@lepAqff#I|m9OL9?GMywN`N>0KN-xdYkEY&$Xnk&>KY@7)Y<-+
dkckjNk+Uts|dw~xDj?bxIlaCf&7=3UwxN}8h2(B=A|{*ARg@CvK|P}Pt0_GvS=xj=Y~7FDMYxEl_>h|W0q#N4e>=L0^{;{7RqSx
WLav=6!Uq&>hgC**=df92377iMx(;?!TIdP7h`Qt(gb!zJ_)3VK5joTM^NFh;#oEFBhphn-NM<~4S%z<4WnSR07X?BLD$*ltq5Ml
GtH9xCJ*niBu?t{4D(HR2cn!)j2Z;Y1zV0%fWxtZOqkr7v$su~zf?k;_=Z*Z@`(e|<DzsknzfrTCWHQIT=vboBTxOszikj}W=dL~
yu(=dN;_rL;1ODB^H<x<{rssjZty8f0K^>f^v<VRzl!bRpVPW>pzNglsqo~LKvIzOqR=U)V{WuvaC3yqN4-92H=^3(LS0JHzFl3_
etX=icna%aYUAfQ{R+Q?p*uc~+esxC0t*ft2Q-AJts(*K2nVG--ak2`p)SSNA=Vte*icrFj0*to{5{2Ej|L`uU~PUc29x^s>>e%!
M0Pj;UxKzX2sX0OnGjpX=OhU9eW+cMb(tA2foY8VaL2<f$c=OEtv~#(L23Nf3y(4+7sd_YLX|;aCT!E^5h85TuA*<>9YAsaR3JA<
S%wtCXwHz=E^(Y&LJv7J(k=i8;}CT*u3lnN7?mnd@e(sON?5B)PbVFbP}4kG_uECT6<q4O6SYjI`_O0RD}ZfRl6&2nu|Gtj<w``p
-c(-=E&g)+|EncN?AA^aL%`$E2z+KG<~GS^29ja0iYN3c-`G8zdyxv~Sm+M#1Y70#8Mg`di9|Qu_!*lNO@ctxNUsoq2p@Vk29ae{
goCt0<`Av6jGOpM_{WDzvJ{^t*Y+=UWc|R8`lgVoKZF`u{ibI=-6Y$v-LS|Yco8Uz2<*`G+OUstUlY~Q0kV`wUga<)m`wzswq|b&
5BE&@;s7NW(|E3Hfby$VAN?X~o+2Uc_@Iqs%QVWcS==Xrsgrep$~@Wm0%0aUd=I$VyD`Il`aaKecov0e@KNTLKDEp?bF_JgE=?YN
9?O$U3aYqiXW^`y%e@-{fMXx3bGp3hbaaE>UTp7YK*#ZuWAgj4uRc^UXZjX<#vy6)FvWgyAQ;a7@D*?&L0ikI^UZyi=TVaWEN+(L
U{YJZ+%5)r)gL;3$LznY(Lt6PRVLyB?%7%Ri%NssOletG=_`3PNt@?UUUv*T>(>fL+#E--OVRH2;HXYk4&_E%q{HXnxbvh_Te^t$
SsoEi9j0g(78}94^k5%T-Z5qV<Ll?rDO|ovFAb0@YUADC`_|FE3iwH_)O&gBwpY^F%!0|cs3y$(ozHMuAJDbs*0K5$c1C=!nPGPU
0$hb@hlo~N6xu;xw~FlS^J7x&>h^5AWNTAR&m;g%`YOgZ6!SgFn8(OQJnXf3KFKct>A<b~90GKK`|3I$W7j-KJ+C1Jt6gCPiP#R?
!Pvcbjgf+OvH24K2PrG&2N$uS@V1}3BpmEi!20bP(h8y;*AOTpyUKXBg=g+Ao!EL0D8_LjB#VnPYQM~Vz42!1uK2TMs#+0r7k}0r
T&$ie!gChug{1TU58_Z4(i7B6XW*fstU@O-SaWt*ni0>>S0~_kpy=ceeRb7uzf7r#awl1LeZFxH$LPskfZNI}SOxB3mnXv5-k2$^
rqGmID1O6D{Y=rZWRC!z_(~SZFhX%yna3ih$bniP*uoKxURl12aLl>K-{1SO1Dj?YH`is{axm>7D<|)5pbC|SH*Hzrx4Bn*U-vol
B{n~7em6y|3$FFf)jJ+s<Kw4Vonsc3X59Faejn;1WFzV~6_?O9xzKUf|Ng%`1950viDud_rY{>A`n!X$<Q(e43~2UfD~pzeJcRK)
WRc`XhRk3!80ZLq>um}-WnZomLa|&j)gJOdXe*nmDHmMb*gKj+>>oW)lH~FFTM^<hoE?%Hgn^<k*{oT%)540wOi4)X1XPF9Fv4F~
7O1uxBT|1dopZoK#}p{<iRl`J+=?FE5OrBM<;X!O7(sQ?Ue7+pg=3mutgK|91WzxA)1a8*VPch_T3@?^(UgT|hU8VLJMUeh7vKJ&
y2BQNG|$)_U8>hC%$zjENF!CgP9k!5OaDOEGbJuDp-y~Bf~}MuG_i&5p$#DGL3m+KQHLsI>Fh1%AArp?B_mL2UCmi+4HMYK*-CQ5
*E@2aa<2kPaz2L!)ins*HU?nOT$CVd5#9se`(}vg5&aeb!9!{M>8;tiN^%{HiZvbNeA;M<!r(LdWE2vSyz2394#zUf;&Ug<-pTIg
if0J`b6$9o7_3^PZg+k9Ez|kr&}Us9m>bGYhjeaHrrn2K%R+O_wd4HmY1`1*9{}!76^cYE@;a+2Y9h#5n!?<O?hsvaP@eH7Wi)8l
l9oqW?A=9Qk-G_}CL8L7T(n}2STNlyPFn*^B=zu~ZKFS`Xu4ay+^2nm`1)wLhB&s0>qkL>-#=$9*9Jx#fn+mfDEk!2lu#-OsVPT!
Z+!&BCwBc$ZaZMaJJHlf*Bv3p@diabscEB^s<AL%4XmWBm8yZK-vk*L8`8bpts=d7F`$FjOGfWYZ3;ag$PQUYT|KWiAZnf<PEbgr
pY=m}FkeD-_+Et`j)``ada*SK6_-CP|J)Bc#r^U1L>z9{rYwn`1d~y8ak@5R^dOlr(3}s!ncrl*IZ9wwFXK)URb8mFyV!At@eT7Z
C%u!O%iRwZxAQhL?T%^`i?L}?YXP1MryhRAu_a13n=}^VZiPoHJmYb2t)%k51~U#AnF=Xc-1JNm=wcawWDwMW^cah`G?bEp_oK0T
HY_kE=9Fco*||#+0^Ur&o6NAk4(LC2qnPz7gS8Xqt@C+Y`^Tb)vVIB4k8q_)_HIU1bQgqHd*@gn(XNw+sK@f>UxZT~9x@*&sMzz4
GRxnNYABWQuslEzQl}Qt7mN;`;iP#fZkh5G?*Xxmt`N4M1P;U|POWf0mgpCTF)68CM^}FTS#t9~Xy9*cMIB;7kw+iq#rZSY3@+_I
@ikG$Hz-5$P6fy|sYvHd(fesk+>Y<4^?%el5wi$vRa!pD01S;%dTKwMU54ngwm(tlU+BNNF<xK^e2d)LdJiMmQkJ7Q0(&b*sj3L`
Ai(u{8P5+k`$=|OTXSdSp5zrALy?nvqd_BOC4&{6NGVY9tC4>&hNPiEbaK+TC_61V!?&#39zR=r-Z&_RS$P8Sp%!i=0JcV7Ao-9o
xeB;myTSAL5Y#E+yd8r#Ko6SZmur{&&u~`tPaI*)h??5a8t6W3lPZ9UZ}5gB_+rf}vVR^HkW931xJ2uOjX&KxN780uONg_L02f+i
%dnFJkAqiDzOd`RN<0>2bPBYtSgE?%W~uoz5yuX3kK~T>tG94TYfKD7>@s*B(;eTpVaxZ1uyB$^Xio-`HP_soCSz_<8P|#E7yCBO
C<0anf&$*?xqX!H>VZpkh$kvXg=M)EQ)GcCoXqn|u6nLX^}|@j$y&IWxvbnoA2ECjC}%kD&f14A-wICk3;#-XdTT9@*SKQS&xgX6
d`n^SdHbAbn7`1|E9gRhfjk6y(BW<XQgp}spr8j-fkKVg4c%=cUQyQv6`cQUSqd0`s)y=ERs4N;0;fBKlKgSJ_V-x(C2Lxwg<0Wt
*VnM<nYdb}VPwGiQYSN)6RSxCd3MVZUB$|_jObRIyy1001jix|jWZVFns2OaM;Ih8KR?AB15Y`W-0L;iVeqwBI`iXJRC`Z;@E)NM
`gkdQ07^VKGqyGbqh8G7-C2D??Uq|oLFc*j!MJGAUb7t67a|Fp^@!O41b^78jzrVCt<h0GEfDB}p~#A@_Hw5IZKS~|T5po2QSGL+
pk*olm8x*23N5I$`R~kf0?^d@xa=6Tks@sfXqz@?-vRo&2YempuU*5<^`8LB7Yz8%GDmpYo_ZTVy((9QqV6zXYGS*Rh(^lG3{qY$
o;GfW-)JFJ<yk$bH`UQ8_l4_=Xu;_!&Zr;U#x8jRKa??e#h5y+NRFuT1~DW!H2gV*Rfcc!E5mp`%{-c%Q)=XLo`UUH#bH{yuu*o{
U<-K4EYy!__p26DkV2{do1NLL@G9N>-V2^_(LsL<K}w6qgC`i*(UK>KOt;zG2$KbbSq)#?Mv{H#B4O{$WfH>WrsD%el5{@64n<_4
k7j>Zw*kKZ^<DpRvvU^&XPW`xFPnu7>7qqAvPoPnni539782N#YjJgOw8A*FIA?kV-p4^)pgaOM*>CWLB(*FFRUhF6d4~TB&xxsu
0ndz6!U{OjeBkl~p)>*N_*K|1dOtr*)ic&L{w}m)>+rgbKO@#xSekdnJz5y+`tpC41ww*-_spq2;P#G}sj!gx&JyJ=r$)<|<k6BR
4<y_f;fw%7bd6WtN59^a(HvW#X}m~-4$2YL(wDF#xun<+hgPAUAnQC@Wm@!sS+X0L4yfAmwYXKq=hmnMs$#}HMgM?Ew<*OTsOdzA
<31;1QK>-Z86OjVQ+}&#ymb^84!OrP+y?-tUkKvvhS3Z@8w4lh%p9n}QAmkU-Z>q?&!;&X*I_ORQJJ#*hG;~s`@F&=c&fTv6^-hb
1hW~sN^bu}v)gWIUPabYo-7Kw|8=!^k1%fR6RVZIi$04q!Ig&D|AOnQ*D?t)$clLghQsXPDZc$0e8Q??o6^FklnL>le$1XJ+r~Xf
aHiM5r?YQC2Ku*QEgJws8fGvpeIYT|?oMyXj2C2egt<l4)vCgjBz}=s?)9k7<a&{N+iB4Y1-+_@sAQpKHqd+rAr>sMye*BlF|RR3
Fqv$fpv8a99vjw@d@Wa`(Nn)GgKRt1@TI9V;O-);Xi-ovGL92WCn-NRZ{gfdug$y@0aR47seECSC!3+(?Y|e_(K|=^IEgbW7pP-Y
-<6~c%K2t_(V*jB!5V*f^T0wcU;wA>JUN+nlGUn?Bw3O>GPZxN_5o<c9c&Nf3SR~N+@rEdtO{j)EPw-`LjDpdQFCcCrW@Ovz*V+H
3Dk1qmT=I=vZw%9S%nXC1|F*npcY5d$<Becsr)#wf?foW+AQ4TDO@!*T?V#5i70&754HyC_k+;g!3BV{pj{6Md7%uvS(Z6KE7kWb
zx9Z<h1W5e^<JO0w9D{X94QParS(wAz1O<|+|?;GuMh$yB-TZ1fxjzX7mu0qVULBMUws(%cBVO0?t>ndY-59^)#d1z0&j06G}X%e
5zwZ!io4}Uh03~Q35M88nqH4+x@=iez_GHPzC6)U73X?hFJ_$ovs|Deus<bW)55shGB8@<003#03jm+sM2OH->fKmNw`&s0lI3CV
ZeiczESbHv+7IG=rcA@=1(G9F7tx*LNh$|1M4!<Oq{6&e{)Fzp%7pM8cD>GMm5BM`VEK>hlvm)**tKnq`K~EW;@v5?S@mgZ7Qu8l
a7+rvVk^gOb{)NPyLJHUph8fhUY-@_%|48PV!O@EVj5K7g&)$*plejlQz~Z-yE4D?Zd>!hH?h>?DjN$?J<ugmL+Pkpd)ma(PbSz~
)2hSh<u4UQKJxTvI?Y|`1{=&1JmjO8XPSBNBwi{Z?@$&oo{63(e?j%Do$8;^p_&35R?;GN(#Fzg)TG`}^+5~YTTEa^SCvN^dEov^
73YbjUMtf?iJ1{&0!BCOYc2s9U;EDgIiS)YrU~{mJ%8#w5RDSep~fT;@erYrW~k!JV#gCmZtyHop`5!i$#(nQExRDu>!L03njCk9
LY7f;M({89`0fg*DO|1z2oo6C#6eMLfY_iKQ$&u1G*IEtS)}^V$7EH6QZ$LX1rvd-T+3{<nR|zxST=wlB~vLPbO<m6xP4F+J$>2B
3I)BJ&sqMMR+?c#W?Dkhk|0H?nfNSb6akxQS!FukB{?nLX)6x)$0kKP3IE45--ckA2`+b%6}mNQ!T(;g6akWw3t>hejqcPr&JxE6
s7Si2qnbkObWem6hDbj|c%om0`YiVmUY6VzHNak_6xe$T7Ih|qWh4798pH5L(Q*vpGxwEfF}X0F*DzW9*_;HIEX%P27|$c#Au;%i
OdktarQ=vU6!e9eu^8?SfQv5=$>M3Du{@Zud-=2wQds3s#1BjeU(zSV5<oT>b}Fv`lrUk*NK77WWwpV(*shtb!+)x720-UFb=$!c
SOA)DATI!aTbd~aMlu|}@mRcPtXGz9%BqZCTdWvP$4vS6HhkRdS@bZqKem!)g<LA>(xRuZYerx*KkfdSVDQcqxTaexUIXDJR@6TE
*bo&~Y<}?r_+}l13uDYgY(D^5J8GY+2$${}t*Kn<*R<TbV)R$&z!c5$>JVpfzIWNzW&CL8VT3)h>68)z`!Xq68sQ^Kei~&|EV}?P
pTs6pK?|-@OJTI0`JBeS#A2Ea#VOB&8cy5rYwKNW-HNN%xE%WX4_%53xD#!Vxz>MkFe!6;ZDoTB_fzlLEP+HHNW~=IxFzGuFvV=C
x7X&~OC=lUE!B&L5%@&p&Wa3ay|(l#bySz(YLCiPqsvUA%KhtKK7guM+(bxOv@UU!^E0h`?=Cc)OmM7N-o@V-!c1?Usk&mpRKmaD
V!~}EhXNRo3FuYS@BqQulIgTWsCp)eE%3$6I;-g-t5Cj>Wzg!Gr^aql*}v5{o`+f5G1F1LE=V<TF1KKa7iFqh1yTAJo?VM6QZ{ev
<YGsMa^rYK3FG`18jcJbfDNq3iovDR+bwl`=f{8$&WouoB99GAJ(m42yT}E02<}0<{}Rf*w2tBW)e3PQ9sneNg|7^4h*?nWDo%c^
G}344MX>bPLnr{Za4Obc<Mt*OXc#-YWgfeIj_K|WTSQT%)nWnoldVB49n~8$dPj=vhM*x-F%Wl4XL-c@tr`%kg7DY3#ev-Vg40aU
kQD8r!d8&YsDv*swvlIAMuaK6Qd!x>PQDlfEI)Olb0z@2=iB!k(66qio8aX01#BGN5hVL-dMu4h<LA-Z390M^q=#JVC%Tn<z+uUI
3l&B~&4-YE^Fe6JU79a`aq_s^ZML{o&9vB<{aLj{>?uMdtNu8lT{c}JLt0lpVtm=3Y5^z}f?B=ID2sqel(H~4f{iunKb0IS(j)DE
%1qZuc{yzjr`ArZ=?>-6<ZlcnlTAT%dBZ>MlGzrlZcsKYAes%Zp-nH4@nq6Y*3c`{4NHFQ=4h>{{BODs5eMmQFf$3CsRJ9w&fHGK
hxqqL=eYna0a!U+(sK4Cq88U)a^4;JPOU4pbn;L(VQ``4rT3U)pAs{n-f6$|yUc>XWb25t1?+3V2)k6DlFBCYfXD<$%+-CDyVcxF
Bm#v;%-7hF3z`BdNaz!d_sEt9;<M<$Mf#i#5zx`S3VzPVYDd0Xc0gVHqQ&*Slvnmvj;d2zVWh)L{2!p}?lYQt0Y~C$o3Z4?DgN?M
5(1IYcBi(hJgB-*q#>Y`itqS$)=eYwh#2n~KMDYx^P15`#O?30Y)i<nI4DRTeI==K3$KET^*+`uH0?L>7olyTX)$iQ&P`U(VH{X3
lT9f3F=uoU4r@EBq39=Mri3%Cvvjyi>zx9w2)B}U8p6}l;Zow(wcFl34O8h*Dz51CqdMVP@nrtf?!jm_b}@rCKq&Bc=G*`HnK4Fn
$t>6NeM034ZE0_V#^a%HQI=`%n#6LlVeH8ximTxMbH<rt-X}WSk;%ggw+)bZUr&jF=n?H8&$hfj`4<sbxeZ1;!r^^n-d6ay3NNBW
3bar+T0&}bt%L|wcP{r;`MNAasAexQvmwoCoy8<3$e%mc&DCw8pPnMKr30@b$<y2+j>qtZD>mLBALyG225tB41n4N&p?P(tDBX1<
nkb91;994|{)tkD{ke^hVSMz+w&Jwej?pdnwduNMK2~JzG*LlGOEy6?tuVd=aO$itb5g9o5(t1S^|ArFy8gB@T+2FfJp?1xvw?%^
GR-9ISUnnU%qDqEa7fNdtDl@ZV{^3QohtV(VNW%FQ+VZ^wE@=z^TZ`Z5gg~$nE?(woM7tii(SFvF$2Ha{YcFd08m}-zlO`s)|~yB
xRCDXJUmayZWjGysIGk<OA_Kb&yXaQ!*UV4Pa;ptl&#$G2~=d-;&n9y3ft<$z~leZFcow8$s;_^urcb$*!Gik=7;r%D5X8fNN@ZR
4i#A@mhc0o_@TicutWV-FS1jNp%8tqYKvJJSuhc?rfFI1qSkhTi$^uM+U9Gz2I50L7wY~_bWGMU9d7?Rmx_`>|9R9M9cwhqk1!us
?8*XGvcp93ZdQ=Ua~M(5!NKE;5Fa%_`xa7<8DJBYSnN>Mo&k6EZ>4-J56A(3nni43s^xkHFo&;SWRntki$uKRP|+Kf!go0~4k{K)
2-GmQq^y45I!-~%R&8NMG4!qTat(Y4F`ygu*Ru!M+Ub)_!{a{+MXOPr?2d&@a%13f&^KV*AQ@l!Sb6WdRJhwo!1syUrVUM<wZe#+
t{i+G1J5%+B3Ns5eOh-b1NHOXO4T{a)jpG!kivI<Hm;8J)xr;H|HNf4&$A8XnHGd2c=4DCz*Hz;w1qvFA@x$X;>f>H#^?XTbi~H#
hV^X{?0T*(@G5u|?W?BIUqz()$k=r`9V#6H2)F}pdciuzzKIgF8Q1&R1u4M}{Of}RIL~L}G!*paT=_7SRH!YIFW@L59AeL{;^`%2
L=aHg%T>xn^z3!6F6G6YqWj>ythBKD=|HgcSP$O`I#$Hm#zz1_SJ<2~UqH2~pj_Uztqru)PC%?VqDEd(_1J*?tJ#!+m#wa%`@s`j
-485@BzlMfqE=O$Npe;fNmwR=8Oh<==y(uSCB9a^UW$QU?im|i-LMdJsf*u4uk4#=ma<u>ou0>b^OqCxH-i8&+D`i6IjqwI?dj+)
g}&5tdN^9|IUZtx&%n-{o{;6OXFDw#8mV(Z4BJ}6jj|K+>Z;P2=c{6X`eGh+%Q(}68Ek$a9B6bp#)&6L2@u95ZFF98fwhAZzTM7~
S7Du`Ze!(e>4(VZ$cen!lb&l${<<WApji45b>J?b#XyYGw2im{5|DaPOdgvsN*y5u-(-&tl9vfFw;3xF$mthMlox1~Q8n&+Cs47+
iKhJgj=bBLZn;Q@^q?6}c*$e{L2I5{J>aqZ?Kp3-l*0`U{jCtQ*%RTcg-w_CQvP!xGvmnx<3$t&mrmM=fH=+6sMD*n(tgM~>SSSW
=4f+Y3}qV?fV+wKTUv>Y%)neExp@cv5iHJ=8dik=#R-0KLL1?a$Fk(np5P|b6e=1&>RuC1A%!Rq*1@G}R+V!`d1R_1iktcAbv7`S
vaWQcM)ZK+o4FA5!X-Vh_&R8^O0p^aQy--+xyK)?O$66x(EN3=e_0;By<PBi-iZ;j0#>KCD6=caGeR67WCleOhR0s1q_rv2Xt&Y-
_6Ljlg0MRDk)b@GoiupayDu^k5XEPEf!h+$A)`Ky()h@1aLh0-6^~{S$mxq_qq4HcrEJvEwkTKffP<)emCfu4N;NuD)mMy2TReGK
o(RE(t|^0zzs95{mu?sxP*;p3Q#mPZ8QP#`s($-+{4v~2Q-=uSR|Ag|5M#At13e(nsPcTkGZyaLYA<0%k{&bJM<#I{wfziPOd?Vr
>oC5S=+{siN+TC9^2{5b5&&4(2V0}@E#0jC7tJ6CEMRY}KmxC8u1HdnTY*0dN!Eacsl&v$BKwrn<t4?UY+!~g-SkG|srEB8z%tiH
)5^CR>9iy}Zaya_oALyGN6~+3q<W*H<Nv<!jkb8u$``ggPp|1NpF4u4#o)|uS_W)t1ngZaYK}}$WfU~1b$0xP5_YSy#N24H#uk1<
yKH-9aWTXWp5apW+mlPcDspv?1F}WaRwi>vs$<m^pAE=nsST8ZHml__6S}6@#WDY%pvVzX?OsYt39GnrF$!KygaE&KY}d9?Lvvj6
zkyMJSD}L^m?E&6m?xpSelI1ymX}z`;qL+#Dr^6E;IKd|b1h-SeEin~or^Jto%vGK+5x<1rJxQ$&LpF=dHyFYZ*HD=CQ@j$%bfi@
0^aOZcCgX4#{2X_I}ctS83EEcjV;+}QxxGB9k-@3;-O*a=GRVGX8m=n_PDI_?cmS|6G$?n!YMj6PMJO$!xbS7NjSU7+pt2l&<@;!
{x!3L^IKXBl$~G9p1~`=C1e{@?a^oi%P9dyws1b;Z1%APbqOeXpl|ND`%g9Grb1~2cYd+rZn0%$-qN0g2=>NI7yKLG5r187i-M3q
?a;zQC(@GK%eoEZg#*mLs@CrvnC_$Ppw`<fA$>eRcRB{b*4JO{G7u(yO*y4yEP$BXfC0TmV<vq}_vm2~h@Hfha%oM17Ct9->?Ogs
eD^L}=KP#vuy@H8v`AkS76EN?^G;x5Ffx78=EXi;8v@gWjXx&VJG@{A58VhU7<5769CP?yjFa9kk0W(MhCnLEAvckj2Z(;R=-fhx
;ro8&`K#jD$sWX*Y9pPSEB8CCK~>p3#es(563-o!I7zi7MuNj~<^e1qt_++6!_HQ@Tf8Q-_D}941ESqBk4RM~ECq7AkyHvs!oJO$
N!Nm1OSSO^;r2Lc&kSTDyaVUSZ!H^9_c9{VmtSRiJ6HFHMn4Yc6hpZHYrnCI#5sgP<r#Vyml(o2ds=<yXQrbR|J^!%4WmR1tKaaL
w$c3&^7s}8JH?imzb(2XOMgTD!t}~4r&=4AE>AcjTEXr|{xJP1OIR3XsUua>gVf8`;gELekPKI)k8U(cmPo~_UD(~1VNJcMx1Yo0
%S(;r62|7G4c9+ecbc-)pkh9BzjaV+In0LLzLR#RjFTE=5tq=_HpLUa%UKL{2tm<AZzi^3jh&@j?m~~5qM%_j3#Tb8WwP<P96lLh
J|xy88<ie7jT&=|Spa2jR#_w+o@AoSJufn8GS`^J7|j-96Yi|K?c@OL%l`Gd0dAP|Rpb|}u(^j|WBU0;=9u_)i|8U8v*vSPf+Ioj
urm>{S9IrCs{-QzZ!<|Ym+Y)XtwL5pXQ@knjcE#lR?2$$Jfy~8?#e>?C{2d2uF8vHw{`_(qwx67F2|$~#`Sy$F+WRaPL>noep~qw
{UT@1$O^Z$ZJFdu{e&U~P4HgW8xF7J?b@S9f=P+<bj@RIVvhL%xi;g0wjb_L{#;#(fjEPhF&2+A<c$6^$^97g4U2yg;y={~G?{QE
iJCfYU`_n>NeVc~O1ix_v;>>%9VTfzohk<geoq3)=IneF{q~ZkU0Z#b2G9w?A%pMtBK_wGE>?!t=H_F2^;%76w(~<Vo>gMzk}MFo
l#Gu_rP_%z3gE$m-DJR|2eq??ng_FYJN}#W2*FoI%?-58v`w(y7)`yje1Zmz3N^@zBSwU3VCyAWI*pAsqJGC!#3jz_ycoGM5SGy6
w0wKOmDAj0rqm&qg2~KYF4+QX77&M~90h;3`M?b*U(ld&iA<RV0DGBAgU7~~cHMx>XP}|I!d$u9j}*QnRYFdd*|5l!`@l$tdVbmI
mmv^8B7||vb)SA2hEy{b=4|M{Z7}qCM$o7W_uI%eS#Fn4#=iV7)G)i?RVC`@{8ympAGhH%5)YU@&M4m*(+C7pr3qlX8TpNTR>J7$
T4bv(YBfwTLdTSbwzjgnaEp*mpN&2vd7so_$(+v~sQE2gd;P|3%E-267gGYc1~39b<Ls{<WS6{Op;?LMLdBg=6xt_$OX$t)Eie~W
)O6a=%Pz=ds%F+!*Z!Vdk*r_8X5zT}TxW1dL0t#th^n3`Z4D0Kw}5JiaYaG6=7#qj6%PjSbH@HdP#i~gsaD7pM=P-|2}FNezW-_2
jH0oOpdmK<QK``yms`nh`h?pdk-<A;CJ_fqdWJ!DSS{z%LHSCum*R)<9li@Ms*X157Ao+kIRHkoczm)C_U^%-{kF1h86u{9ZRr*<
=gA&4KQN2l9r)#KQNNU^=Emw|oY|-$X?YIPbbpKX9Y7@jotsr9{)(v%MU8aMda6mwu6_$#8u_WBg<3$8gv6P|t!xOagAA>^XM^#o
V&lu>#f0h3@|g2{2iv+MaOvud>L0b1DUpfdYW-st1pZ>R@x|_whv5t12*)Mp7B<%va;S>AIygH^O~P($YMIbL#1xYsuYSEUVRh8T
T}@sZ+?fje)S;dR&W(|dBYitK65cMu-XTX&_g2^;NU%!r=h~|8AuZ(uI`?3X+7_$}pKMG~Tva(HMf<-&M$k5$BE+=Y`YWp8$iO9d
PMw6larD!mbv|PNe{XKX+Z(#soCNUke@}VPG?Rb&``BP47_7;E(S64!wwBG%0!wnRoR<oJ=%gb5!zzvjku@}8_r%j@T@6pwqs&mS
U|~FM$V}rgauPn#Lqd~ollcyD<5>OM#U#fBS{3r0@1?snq1QK7uO9J3xOlnVmMnKEYb({6%|yR&6Z22rfrbS{_tzE=^1JJXZs3-K
swy-o$_a`x@-lzI5o0CTU-kUPrwQ>fHRjPi1Yd9fdZ|ok-CJy@{*&|KYJ*83>qMC2&*E5hMO8nH{aq^uK0OZF@Nx`LM57Y<I%3&?
r)D%K!hoNDxPBG(-hdzn`Wl;jJNSdmgs1Buu8x7rO$@ftyk&;GbR=6!(NMD>I=%>afYO)A;Ibg)9R4q%e8A~UI<yQcRxXPl@^3H^
S>zARB9R7I$jMK#@dOrqM(I^&B`Q!E{Ftc7sv0wXD({5JWq#-R_mX}}@oeI@DlGp7GPWxeH0k%BxBU=@ug(?r|9nzwQpvn>P@DqO
eWPo4<rYYtK~C}|{jjSEa6yF2nmvznXD5X^cQ)e>CV@}+Uhl{`fn~jL?rZlW%n~QXk25ZdU_4-O+3AQ!M&F=^lF(kON;dXGx$-R=
X{!^LQ4<au+^?5K@z22hXIfTE?zCPqnaP2GOH<-CG(}_}JV92UvE1pW>VAlM?fqxA!ECu()`qL5Nc89))nj?0kdh|(aQ?Iiu!<qY
KY}SQmp5ag7t4d!t;#v7^*(mVOFk}IhV6@mgHv=NBpX%Muu~Z9amTGDyIX*<6egxQ0Cnw&-YzinZh=%?H2)|a1hR_zK67cN9EkU0
gf_hm!0+$?LYZKNa88~|odWpN^2ECx!=~F-CRF_B%XQ?t>@Mwwp*|m1;QT_+%ozWn>`%ai1?{k6Qkl~CCOMVo%ezjJ&IRif@@@NG
VJ*m~ddDN4AFSQ7hSvRpIBq>2cz=F|lhv?m$3q?f_<-W%W-41Wx}Op@MDtuz=9{1iP{hboQ`oLLzy_M@9ghbElX-DkaPIDQIRZXH
juyu9gjoE_d)+-;%kGJ$b$M?N-<tq!!AJCj`uIeFwXoDM!22qSbrW>TV+RmjFqj;Pgzjl!(X8RkMKyP<<S=Ude|HQx%M7ywah_=0
ANrtzfhklyvvSR3v_@d(>FD{MU2xJ5O8lhP{Wn9ldn{TQ9I`Hs;~~*a(ylAu39#{;T;$l4(4-bZxXg(eTfki)b2JR8w`171qr?s+
*aK4JV1W~r{f`?I8GVYB$7S585AxTT^5ymOX)<8?-Y!ZfULm<fl*Ixo<3=i`wc9j%F55qG?00um{x$2gnqni4U>j|?MYIfZNwF?j
I^3h?cvDce@|lg;DUT3`)7|eyHV}z>{0j7sPkfvF$n~8BlJ*9Hee|;EE1cC4%;Kn4`?1xvHg_wft=QH;m?uMS!*{8EoqE(X+97qz
U)C6-P?}^>frg^PXk;J1?{WgDG9Ou_^xME$__!hbUuwNm1aKbh`K0@kyl=Er6RJE&0xF@kEhES;VX!AYRDlW~k$*a7IpgHhP<`bM
@I`?GmNPNPc+qeXV+```?fQ}t9H?5{Zd#L+Ggvt~)po1TfYtidLm2L1|DMpJy4yXo{I!BW&*n=9jIVTUZ6QQffk^_UB2=zo-J#J5
xz7;NwS-7BadH=1Ye(D@<Og-C2znbzqh`-*`v9Zd`u2QnPLquIN-YiW^WKgdvAxzS=|Ng5;pW7Mn}_!_u$V5^pTOirQmgCmVGJ%j
bkInOR>gG|xnbGVMU_U-&Ry*;Voh1oo}z|QbF$b46&P-PrG{U!o9`2y4y8d1&^d{Z9c3puxp(&19Hv9mWT@u%UEV$=2anTruW<(f
NBn0AaN(`Lj<*eHEGi0g{|Z0JAt9F7Y{let|Ek2w5^|1ORH|jZxQB+V)-8g3YkSJg1=w-LyEXd=rek!_YaPeKVRP$gli_xLt`Fg^
bQyBZ6h%#X`gHhpY6kDKT)ERn&L{Z3jUoR|vz_5r2OR%jJb;eICRVZlx51bh;g;HKGj8&4^evN6u}1A}&Vf&UGLFUCN;9DyuYfb)
Q*=ZJKod4Hv${*k;YV6gT3FSzyifNTUEEGJvnfTUaqOHlnXZh#>d4EV^{Min5%$3;6r86nzWgAj83T!0f?wwurl=NP+8=IlZRTK;
2>sx{J9?z5W=@jzW*-8<dXivkVN>DjP>4C2dU0o+$Hw_CT{DhO*Sn10IRq||TibJ~n~@AG=Eb0H@6>$$2yelpKw$}hO$L*f2t-;`
Hsoh{G-`+O!+0f__aOc^W8a7(IkeZLZayT-d3DvXrB1+QJ5#DXEx=2K$5>Wwjsy-rF{L1XymgQ!agXbrT(YY+&`@eVZwM%?9ojF-
VIU&L`0ql`D>|>2bKos2Ps?rex!{yMcS3v)JO6ld^a7>Lu!8GvTsDc|ucr1*6XH?ZuS@(T)lF=&{QMpnOkus(z@jf+!pmPPA3oZK
eElZzj`zj8-W{LRa83=ExAv2iwwxE*J!7rM_gCR-++NeyW-1MT=N!KdLqk1kKwzfIz`19adjkDflENmDaNkFS!N;JIb+%Eaq)$|L
*~v3I3`q{hDNyu46{XA1pe3<a8NpmCG-~ldV3Ymt(NT;gxmEEM<Dy)Ih^u(d3W0Yk@$TmZ&YcaZ;2VU>`mcK@jBPTLF;hU$g5Jvw
P!tZy@Ae&!p9<7%>H~^{!A^k^ImKb35qnSx3<*tEr_Hs-b+ExWRQA4;pqQ@DWR`Cz&fmrlw+77ij5*+X$Cl#289F_^Lqu6y++JbE
<dsVPcLM3Czv@m1ZH61*_BX<wJ4^%DtP6vYF;Kyv#MC(7Cu&H$iW>we6t^*I+Uf}uO`K$xU!&mL3ofX}u%7-X6`U3*<LXbBM5ju&
E9F-?+jw&tc!_)8zqkJCy4xfp0>eUb@c8Ty@YD%U&_i2OJc`lQNAE2^mGVNN{$TeymzVoyJ<c^6Wp;Zs7bJkNE6mMXo)D`*`{9iJ
=E_BgT{@Tk-kYAWw<k;AlI_GlzHaExzQ&WwgrctGlfxh|+`QO*yR|6fChvxq`{gI9I)_^20AX-WKacJzago5H)3&pg9}yL2_*+xx
>>ft7GksE?tb&YuCT+KrD))B|9=lq`1tj|_6BXv#U6IG`Vm+q@bTb4uT{+}m>Of|k-n`9u6T}G{7z<PPuNTI-i#tx!r@ja8qon*|
6?LlZ^{&&YJRqF6O{}PON`y<g@Kg8_VddWA8-m}vaQwk$z&<%FmV7aNm!w@KxoO~9<T*!iC!x%9h&bnIlX+Lo41US{_{)lI_9r~m
yg1ZDwjuOF&+~=g3ilyX-0@XR>IuU<&hvi9JcYfyIj*vMTekM<SK+4ol&6qe<5dc8{+9XM&iXH#ea)9%E|Z6d+5jW6`dtti!yq6q
!G_6~5Td$$Ch*zM2}Z1kGVJmQAL?B%>6`XO{6xYevHi+Ex#*2_v{8H6^gfYAnv`O+McMlsS_|=TEhWl{?M{G}sOhL#ZU7T+PP@KU
JZP3W<+_42)XLy_LC`XeRXi5}ZRA;!$#U1mad5F_X->^5Hu@Wc(Layvb1J%Wq?o~9a5PfG2ajf)DUuH+@Nriu4bp!W%h>?RPh#`D
c)&E5{1YuN)%5_maBPK`J~em%CCZX4<2FzNkxiQPnw>n9m(SX_hib&fuLdKVZeBESxjyM?gpiR)DXBv=WH3Gop9{&^$988{*R9pP
zOXuiXu#R9T?K^m)$<=dzwUiGWA}^f$%$pW?qCmSi$QHYp0mA;3Gn^T7wQo+)DHF<c#at{GrD!wyU%74SdISemNL3b-K;8^Os5Xa
LbXq{;c!E(o>EdJO)UUv(PXHjata$=1xRrHl4Ay}Vu4z}AnD3hq9ZSq|E;Pd#)e`1e2v6EeT5o;%&d4X4@~8|l`af4%V0hHBdK#a
DvgyEpBUX!Uyf#nI$>qsF1YLL!?EQB=F3wc;kl%IY=lYiRaM)OesqHh9H%6xC|Y^Xq8+)Xm$?zdI*tfc`}?>C=BVtGavjn5GcaOm
Yvhr$`ZK38Y+~-UP+<H$7-SPo!a}_=hf22M+w4HUEa=0s+3vSy=MT^!(Uva_uDVDvQ6_-LJgaFEmBM8_uWO+5x`;}EfcCOSJd0$^
Or#U*?q7mRnb=_Kx`M&K)}w^o#||7`ETpdfATRhp1UIi5sb1yhFd`-2Vz6?`(7#2aXd6_&cokH2UQVQpSgHi_KV%vJcG0Du<QHGE
q12gSQ3UXJx_z;44~5SuFE2|yJPrhQ4-E*Vh5Lc1>e~uDX{awDzMQsndCzH$#=oMT2S0YuV7J9!#6<gm;TyoTBK1cJc)b`QIRX1A
_<ce3)Al`;2;d>&L%lC7obHdv!!lq(D)OLNdMNUDhGJ&!;=|elu?F_?gh;+4R=5!XZW)8JUqCyj{Q}g5+VT(U`S;0LxDt`)VDCR|
5<HPDFsw*A7rNHInBSJ*fmf=`far9}2y3}q(TJ=CrH#|+aB_kgy;(TOP`=I!J>&{aQs<osIK+dxo=_VPB$3H2J{~tg*>EICXoMIt
6d7^YmXRmBS$KNQM#_?^J?Wselkwu0@Ou7?KTpQDVJFsPlA+|cQeZ1^&s<&rGfcecz995I^8&84Hu2*iT6yt1!2i2|yga$pm==MA
%>2^|owB8`01HkJpdg9%QXJo4HE#ZSWU>+Ow1<Q@s$XRBA>$jjy*Zp*+1z&y|K+8P7vc<}L(H0)f(R{9P6x3r^MXxsEz139B+nlO
V<^Qk(Sc_<1e2I>Hprihw;|Z)|A0iC=(1Tm<ePtR2u<&q|5E>qJNj{1om#w)s6&GXb3QnA^sl`9eZ-1CM2%KjlmLt%OA|7p&Bi=F
u_dNIL`x}CA@RQ;DcN=AaY-{pLV&uIbY;=$%5+RYUdm5foA@n%30q2$S{)?rhRAJ&07S+8Iz5+Cm?n$4i~i*HB7mW;RVJgeLojLE
!6Ih~Q6_jDGU*tQr8Zd(cN<b||D+YNKn?}iCFXw94%4*1wUZIKVMmtvnhGr^MlG`Gj1mIGm%16xr_yi8=sQd`-;|#L6|5no%q8$o
lOx#nZ1CNhea+SD6bK^{udqK`RBen88$Q3=E-vzXT9d+5Uz_=2L9m#fx0$6_q0HI_qp{2zbs6=NP!K%p_dmaKjR*T5)X#nmkm}y5
adtKwlekYx)n<moV1vysLs<Ehe1C{bF$sGi%+JV(zsPWUU;DNqVGVo6g+RG>^z(+7UM$_bEJ~Bi8Z*sCFbeUV>>3H3K5GRblM?8Q
X(_J>+klsO6eqjBV}czwL!{QpC2^Cegh^X@eGkM5w*NRx8Krg5@JH=^jRJ<z3Ja9P(7^HRm1e{|%9WsdZV0mHe)MODwXMR?p{;|E
!E0jK*2wiJ(>mVliMvvZeCc&qS-i4#fuG_zVr{eN9X7kj;W)lp03K7k0+B0J*Md99k`$(Vwuf@o=TjGDsfm=XO#;$ZY=McAh?4K&
0+@&@n6mPj0`5?S8#byy@+@rYU$P|A3PN!FA$+dcg;$ZZZrW2il8vLy7jfEatj4;CJNqR=B~e{t@SGvN`|lVRd=vahpj9>N7R${v
w|O$e2e%xI;_NJEqkpx|j`+T3mt?l%L)59yNv_rIw#s?h%v~ndK&hQt+AsKth+W#ONbf?avs>I#$Q&zEA^p@c8K^FRVh%=tv6*Jk
9<N{}tP%yqmv+-Y$`UHPYqB$U&{;5ZHB-evi~ks!Pom2I*%N5V!0bLGnLv3XES7YfMr85rg8UN1cSc<U!?3f`sO+FVD;R$Ut_{?v
?C@QfP5SVTJXM}-jW$m;fZA(g&Eg2;Hx3Ml;>{_YV+2EggDjca%8bti2AAe#b?CzTYCbgwcNed}U~#+;o#jE)62>UNbruG6UfC&$
MtJY@Yvm%K!20#=E$1RkOTO8vaXydW#AR-d6m<S~0ug7_GJlP{$9=ikhT+8RY>O@Em<)$OzepoLX9JE9(+*II6Vz6n%7Pe6E8K#>
XCQLSyZ=FKC`00?SG?1EE@A=%94B9>7ZmgYmjxMJEHACm84s$<gKJG~YV6=&XDn#msl1%OW%BA>y%DtPeMTELbRh+AB<VB|8dR-+
JNEc-l0uyE3hG8HZQW(k0d#ekZ+)5yQghveP)8$Z(Z(4KY?ZX|G9U)kLR5n=ukD701egT{Sw-Aq6*lP|^(sAtrxvbEpn(*-0<KA+
0Z9P%u0qMqGQuIxClRP@1*ZB&-+EU0za<iJ(kZb$gkyN3UvLa>3NX7Q^LfeD(g3voR;nYm+#QYB8~oX@k$`a^lXb1hx?)7Y>~T70
Q(0rdahrp<78X{DoW{)$5SV2Wnc^5SL;)4xSpd*`wGt%?e+pD);Z&h^b2QcRB!W&cgBUImcs&>sq`P)LH(wqYOGV8H*vR9AOv-tF
fPG0RIOi)1D6kz`6052K$wbu!iv*N;mi)RQZ9fjD`Dqxf&1s1{OWb0hAL!y*lm6Xcjd?<a+xkHPN6+yMN{x?oRde8eQ4mS3Gw_!D
fZiZrGY0lQN?EB(P;y*CA_uMvm|G4JRws)U82&i?u$z@~Fl4E4-C=K4BWdB5{FKrX<|&TFQP|ogL_M*4-SRoh)lw9sQy}ujzN+9D
TlARSM$r!)Ny+0OGaOPc<vZ1FftT6)x~$V(n2}0eQJWzUN{G6gE}ALcyL&8vCWcME%oM_XyNw`G`k30LF&xKq{LA4O8q3Cg7{#F(
_$j7OPi}T}Wx~uQr3G;-q^c3K9WL|$^Pmo-ni|^B&1e@3e{j2x_vCfe9$O|*c3KvAMZeXL8nePblBOJDK<wVi)>HA#JDDB?uMqvf
j99xK^rd?PxXT+)a5Mn|U|xaolVBaqhv2U4V%NH;M*S!io3cDdcRM(_8N6{#?R}M5-JR1Kuekx}8&ivibK^snduCnBUM);yok9^R
T(axrxK`_V`?j7L@2e%O1L|f?8`Klou!!3$pJ5>`6@^Mi<#8J3LC5zIEUarI6%T7qOhLaLMYSXY01q^|`8GR(t#NVQ0Jq8~<XX-<
+u~$#&?r`c@-Dm+Qxy#h*B5>X`)CrXn#hVgecO$q9$Npag4=D%VWA;g?!vrP8^z<+IPcol-`$o;`H?Vk2_;M&8LQ++TJx!^KFU%m
%0wc;+!p^Cd72l@76q97lw1vkbkYn(bez0PfD{;RjWeQz)&{2OFOK}ssQ2}9PvXf^xVfN@2z$Mo-pzy-LjIU)zX~S^*X?p6a20W&
W$}l3E;%^pXK&p`Sy6z44K8cb_JkBy92(Dai;<B2jO{Jp)L58JlkqvYE&ds>?@Jch#CyuP5m)uPalH)+r?WkcztB^PWs0}}<IVRm
(iJV`clOFyTK6P3-FgC7%z*lliX_r->-DEM%}2SjO5SE75N|DX_by{mPoZANzG?3l-9I+|zxA_)+fxV#p0=WT1Rp@KVjUwcqq+i7
?2NPGDQQgXTa#9t+%K#p`U4dH9iiZ4=v$aXW<gbAwxV07K|CG(_fZXc;{uExd>ViTE=0O-O`KJa>GyT9xQ0Hv%k7yHKk$D#A5R<$
s>@KGu1%IzDeaTDo~juoX7~eYgQgINdS4{SdtU56Z&l0Ofi~>2{SJTf<1$qXRf8o6lI;|U$0+I>V3fw2w~fCU*wP+gdAja}lx3*f
e9r4RvYXf{v;%X!C^L$Rw2L<}+sMypU57X&T2qpY14W9))_4AL%>j=^bOHQ-YDP3jYe1v=bD9V2zCz<BVhHM+LTep~Pvo3&vdZxS
NG8bs2y^+FBL{<RsMizup9{<vDUzEVh1#dmM8ra?Rq8-wl&!bT>7Hnt8{I~oWR<eLWj%1dvV+T%`X;+3r@_?zTPo<n5?Ik%xol6`
VbT}v?M_^&h?M0b3}}avh!#^g^IhY;B;$!ei#CoetIQyUCCBhPof?KbTix_T$;8}YTE%3z*sMi0`mJAwpU4rewc2yYx{UiKuxhhX
;#3W4R>lJ<G`7&Wv^@)TuO@Zlp=<Qqu^df+z6a+^>&RmtYfuCXsA={db6<gu#IQkN<1MzZ-H8z2?9%`3Dlr(>f<RPcg(##Wc^fTZ
V9qV2m(ROp>wtHFsB{Sxoet?<AdPo+bI$y!XDls{Sd!;TV9u39iiMB6ISGM~Op+z;4VcP#HqHsq$^Q%mE%&*xwY8Jozt5<A*2i1&
MwS&8wH;e&A62nnJJ!2WB5&us!H|SB1wi$Tm>z{sr#Nv^Gl>TDFz|RNBXiUfKd-MR$3hVpZs-_Ip1gdHxWkKbdUwYB!uZj|i!49b
?Z{YahoYB%OEg?e@1}YYL5|M?Iek4|bt;$TO52uyc|U^VDvl3k2(czWQ`M{_0aGHHWx3v!gg@5t{I+Uk&X5ntY!^tYk8mYUpP2X=
kw9n#C|U}Cu~X>24r2%658)!srkcafV560gQE)+Y+=E$9FblMLL5Na`Yjdu6xJ_pLA3sCAx5I%DwXUGU{QMdUQ=~;%@C|g_YzZ?o
tF%By^Vv;4C_FN5Ro6;4k^}_lVLDSprdO%cyf{ptF@4?6lw&t2?Gczm#n$MIwbZtp3#<Z4;{DLVKWpD01)1~t=@5vwwHe+v@mC$$
uDZ&8{jrX{6IKULxJky$;b^a5nY~dA=pnh?om7nG+a|~Md;M^gSv~9%mugdsmF@hbu^2dh!H`N;ol;Z7$0OC|BClxcbB{lUgej{L
O9!$ipPPL${3Qd#p#Yw8(gs3ziYl7e!^k=Ae}*0J2=O2x;<uv=PQ##MG=->M55zdV`+^XRFm-eE8j!rL`Ky940)n?iSbR7>9t!=3
{YhT(mno)oml7@|({GKLvOYbPLb!;s_`#%LfvsDGkQyL5|67TiF&<aWMshYaS}#!VieUk4vClQqJ%wbW5KniT%+iM<+c*!{PR>sR
ckpYnr}_{<!-9XrlbvT`d^}rT8WCG93T#9c<zbjdpl)%a5);xqs<Yxe?wl+9Qw}4jM(A&v28yz&FTJ+(mbrmtfDu&>$Gf}{JbG`v
J(gz|n$5wV`zR;n<vEq8#Fe<Z#A)=u%|>8>XS~EZVOkbo@GemUsm6!;K{s$r)d|u_5HB+}o@M>&&I&RY+POTX(LDCDZ9vw=K3Xy3
{TRFLY`Xtf@}am8&Pog=k2j9NFyT}9c0?eYFe{^?g`=R1=s<0UhyAdTLjfF$G|CE=i41dsHEC}{FvW1S*kL8w@V(<hO}=&hoO8YY
qb%#shnN)2Auv30{h2#kIO7S8zZxnl4`W59Q>#X;es-~VzN@n_uYE8-{(DXuPu*KwJsxv6h6)1n%<5`T^Tf(O{a&gP$Yu<C^5MJw
jO%~EHahNo;8<BCVw-j<7d27awB7Da`ig&0mr4-wn>k)C{A7M&vl5;L$>&maX*yhCD#2ei;Eg2|vsJlbBbkDf!Gxoyv4S?PJ!P8x
?_|6AC`(CH{1;)yNR*WvgOu*uu)k98sXbsFM0XwE<_Wo~f&(D>Q7`N3E+m)j1|4lvs7QdYY6i9)o)o4)%VGL~w>xb;D4avu!J*|J
qck0{b}*0^t9Ip6DbP+s<rlWgFtFfv*CpKJ^EO`aUxnTozP5qSX6G($2qv1>El$CxnIMTE1ddjrFFJHwKCO?Nxm8JY?a4hUj9cxc
_=+9y#f~m#`&lR!d_j@;B&Upa&`E9@;2n;;jQes^r3^5fwa}8baP(8AZa0G3HY8h_@*~&^!{cOn^$JE2$;wTMn?1mwfP+iWRO6>I
cka|48m2#YL7E9^6>ywx9MMkzNK{)4?)SfBSh%dm%A}oOh;*FYhcmjvml1X_b=>TrCws7phT>b!!kKb$t4*2RIt*Ud4KU%96ZuqY
Zn4ppcf8TvdA|b!zLi(DzQH8qG4>>4h`57vgd%&B-47Guocb!s=I;%AGF|ClGcKHs>(MAQ1-`gvDE>`^w%7ZeZ2?1n@?^hpR(pDn
CUXfmwcvE-`f$x#=pqlQVDxOpv}u@dOElk;DDu?PV*`iT;M)_i7|VCYqn5_ZXzU)*&>NcVjvmmTG1Q|EEgA#8Y3*hk@=_+&CkLy9
j!ww@wtn6)J@e%(u9t_TSi1TqOm}-hku#MI`0j)Kzm=jJCE@JVZw7!uCnTwnz9wkT28Z=8XK2NY|1UyyPKrI+TATwyrQev+H}YVZ
$jkE}P)6faITTUyGOJPf94T31(HD^s(?q7gxX^0$Tc#=0`MdxpzM{9S@<O&l-CU6krYu<9t~;&m*{6w-`-Nx}|B{L5L&z#O`wBYE
2$ErC(xC&D|MTh^=IO*xKpMY$IhmKbpgAmAh&EbPDew2K0%P(Fw2mRs^A6E>&egXxwx(fKk-={mUl^^S93X&(HAKg4-e8}fBE>od
!@V5`#&?hR4doEvFz3SjB9>&hl}i4IL-i2Md@>pRI~cE8|It+etohhcIg#Z8p_FNd&!sA^M$1>CK)Q}cj|Hy2ULGWG{7ek$=(J>L
hFw^zA??INv&9yHt*uiTS)Ehgk6=r$lw~Dz2#m-5%H(5qNeWT>+y}0lk^1X94v+4a3o8wGU=*9~B5L&mp#^O0leq+c))y6w#PzKf
94;PI>4UaVwZ<nal-1icko3Dm2LatfJk#GKYq*ub?x`b|e*}5L{b7A1t#iP}`RG`h3&{O~7PHSJP^m?4@ohrB{Y~LhVN`OLdA*5=
VKX9+(UmEN!3ZNT31h}PR^E{UPiy`a*`{ddq(i?US$}CYCF>Lx72hr<c{*|x>B;;18cxjo9Ht@Jn9nqguH=t%$^w7q2bLdR0B2v%
)YTFW^%CElYbpp1uWJT6B^$o`^u?hD_7g9xoclMg{XgSHZ|6mZzf;iJ<@t;GANwU4d~a@Y>!0t+lL!1drJ%Y%m01;rb9<o}$xwDS
R${%O<i4)5$O*b7!C7<a$&WmelXF6?RM=;YGWAcw;U?jU6$gf*sZQrHna0rgpQBWgE{!(NccB7coB4NMDcDVcakLCw@PHnr$m-y2
o2)JEK!3<c%4S0}Z%)4yy1|owhFFSJjnx+cq5w(T>~LkD9AuSthW>^fMC3TLAeV%8l-Z1}@iY79Z8%-XD-6!1Ws}{5k!66DSC5;_
j3D~wV|?yaj|h?fwt6kqvsz_7tV2xy2&EA2cd%h5a^CczW_P)#uQr1(@%Vl-8ovH{H*5#0RqC@x-V?q*1yRmBggb<KfztKstHdAZ
_Vv57FL-4bOLgSPc8n)A0e$JWuaV3cRmm&m+~0?F1z@Rhm1T{M)8TRG6-O8PhgCL>#rbl01J_?is3seNwK!5m6{$}#e`5w@e}Vg$
Moyf@7Tva)w@(BJdLJ*?M<q_de~1LOy@5U$I@CEI3%_*>x1jfC)rv-_D@hfgRf?=W&B)RfbAs9tU`S++#@jk61?7+IqS&I;99lta
YYUZgR8o!a|I&B3tknVJnf&*NHvhelzZv?++wqOTIBl#Hi0^q`3y8CzTxw4S2#2|M2z*WYe4_|OrTW`TT!A30mKD5<ZczP)bV#3u
&XU(<i)}5EovzI$Ngu6Af9LERSWe-BRt9~wxoec2w>)7$TrtMU+XO3!5`+1aanr({7AAsXXxn|`6+t~bv{dpy7aC4$>D>**JjL|l
cn4sE*PfWd6`7@E$?@TboJrT#%NlD}DyPLPM|rZvV{$d^W(cH!BD^N5?@>IOcOG+1VL02$?}RnxFz<1<&z^RE&<9b9h*j3i>|=P%
lI0@Ge?ugen3l{kRS=~7H5^rOU-6ywM<0=t;Y)VkbUqGNxuWBxji+y<UiV`Nm<K=LCzfO}wG*kjtF;-D<c1K^7qcc9P2Jf%c;d6U
%Omc;$wA~fzHSNty`xp=A%KPG1RJ0P^O?ap3^fzFV1|SkZM!D$LE7q@^{`#JE!o67Gn6Ze2J<8Q2n9BzeA_Zep9eb`L<IMQ<~({K
hXq5=H9(u7xl}nn-)@fHC~-e6`v3lIo(TPbBcGy#f==0)QEZGyX&yCuTa5MH1r_07y~XBbaTAqy^d``wW!^OBDqW)7JLoZt;FdT#
QJij-nO|PKluM<H4y99=2#lI1`tcwLE_U0W@t88%SFCJ$O~mj;xldwKf8;FRlu0??WFR=rUSZAMb_Rzf6nAg~W*~|{;-9P!2+1lA
A(qsmu>}nm)o(4rQMQu~4<ytf8?e>W-Ek6U*rkooD<rEhl^~Kyo21T(;0di;BK%7?frc%77M}r{I`$5Ke&A}D;~Iu6WO%}Mbnhud
?9xTsy7f_o#l6Tl0=J#@>}@n)k}<#&$c-fpi)OoQ(FWf-4E_&)S3m@hrdn}1aQmhN8wO9nIPb;AsaNj3jwb@L^aggZhNUaMPuw{2
e_5}89B!xVn1v@ytmy8V49DCZG^!y_%2gUWY^wMS--OX|tAaT8gh{V&F4GI}7sWWpB6R@cviA%gjXY6JbPIoGPXpl#Lv-<kr)zB7
nm5fi+&~^E>^bvQiLODpiL~eB_FJ|POt~}<eM0t^jjU!ZUP@D2I>T$trmB}F^i+2<AbXiG{YV~??t(iRFf)qnqsqdJg}PaZ0)Z#C
@Lj)+{_c-~nBxPoTk7C(g}Q(Lrm&{%AQmt~(}-dgHKxpcIQryse7!MAF+8g(Ix?8mv2;7Af8~EOIJ>~GSng7iRxvje+FEo+BlPgr
Rx=$=2Log-A!5*mPN-MQx@kEq%2}-^`Bn*Yi86W2T=NY)+WoCXdkF|a&<~J7y;}jRzEmpeCS@*>5w&Bsg*vher~au&+$q-`ZQMo8
F;$u<=dZwo>0CTqSSjf}!EaJaQHCQ2pR}{O7n_<Rs_8On<H+nwS%x@-)81)`!GDvu*F&oY!%CksJ}roF=~-l7I!(6mykKMxclLzW
Yc_Mdgi9Hl0p?-p96_=3Ju9#Fx!;OuNJs+_7M<C$m4fg=duq|mlb7}ePx|qZ?c2u|ob#!L=e7EnHfw}0?_x#SNQ1kz1gJ`)3h2kN
@9_mbYY*)ITOvieLVCm4w_!g`3@K6n(ombK+YMnaHZfg{!D?I+J}_v*-O4U+YI4VxGmMx>j=NbIxL=B{F6!>}4>|ZU?qOmzE@aF(
ugYTSPBpfVHCu)d#W#X4pQlEabM1$AM@^g^!#iie*;qKZR=K4F=W}1s4*|UZU&oM2L4w6(9u$ms&`rfEsJ55bLX6J7(h|iq-B7Jg
@AmlimP|{nx>A&r6;ews7YA&>leZbSU9=ZcE4T@#TJb(DKZpN*&4hqoC3y}ZwaVo5AK9?;NwYl`RTGDrD+v@$slnA2G_Bz)xx<}H
u27O{)l_pXtR3N8$!bu<Ccq!YXq=SCtKGF(Z4Y;v)1gSV;;C|OvWl@2)Uc*L&@onum?V52vBFxOcP!Ftz>LawIcIl;KYB4_t6uGv
x;Vfcspw;RrEtpp(W7y9hQB4|oEREH^bKSW=K;ae<0lGp`EOhbu&AQ~<5%&7n<k{kB)!j1tQ9ZjkwIVYRUpcY`%TH2XmWvGI^A?<
Y7}3)A5>>Xm%?AOp=N(c1l)6G`4yJwZHO)*4xmUm9tA}y{V0V=@x-c?>xg5t+v_#R7p!GB_gT3VH&}1$u{o+}kpVA`GTB!WxcIOV
$5W?{s&|T8%>MY52Y}|@%SyA_)(;QCZ8Fh1$l7ZHw)BRM+#dy?N^r^vOe;4t`?K6#MV!%o;mD^Z=NYh-55xrR_8@=nj2xkevMB`4
#_W0EL7T@7<6)P3$iC?==_5M)eZ?G*B?Rt2g<~!li&Tz#w<Dj`Q7|L@Eho5-kGrb;>{C{2gJmLQ8TWmgP)445YIL5E-Gz$_uu%ff
>~VJ=Su%1G4?ET3@G*COB@d45X+(YQq}j1xeFNAT;S=jEf$v61uXX!US-RY|XO1qfbOA3c>E^%U+UGIbF!HncH<sQSo8qSinMt>T
18IosK7Xb7(1@S>&}EP9DJG`afL}j++|w+y2JqJZ#)@cVp81N8=J3@3ddgJLCJRt4Inb7{u~3w`!+<{A?zSPf!%-a3DGc;a*PxPk
@X|f;Axw6gD6<do$aqXXZs*PN0K%LCL^U>Fp9Zb*_ZjuqOS}iXvVmT>_EgQ%>jLBdTPma5qYx2}i6X2P^ZOKhrLHI=paO)+=FvpD
Xg>MTbi*ufw|Iwy!Hl}Qjm+Z9fTKptKcm;8lYrMn;(?3m#}dh0mM~sOPf+-lRvCtj5?|=gL2*wo)8v|9cV_%pLE@Rg`M6Lac$O#y
r=IK8)Fd3mAedM*_BNQ2ysJDAJ`BI}kF;5;`&n{cZw(O(BsoN$WJSXZSWPbk;U7>SD6HV6?$evHs)v<-p;?0C-f!r+jKBtxJ=Av2
SSR4P=VB7eecZq@1Yd@y?nF&lr`Nbhz=KXcvU_x{Kd|rc2gE-OZ!?QQq7h`SDDLm|iel5j`P@Q5dOum|V&UT2&}$(d$vpk?uXy1a
ideg!G#wqw+?SEXx~d<~#?Xdj2eez$U`2cXCLk_I&ox(L`57SODk*WYvzas;t@YNT!cq4YOK#$G5`gc6@^uUHgA)yT)}b6)%3Tmt
O6a(4iS|sDGhArmM@BWaF*lrRaZWwpcW25C+5}RTNnf_4wit$ki9r-)x@5V_6g_43#W3~9rmYT}Gi`TTat58zN5t4D3K7*4HO!k%
eNwvn>ZZgy8#yn{%TTe>^}jbM3<ClYcOU)EkM%Kr06)~2Ge==6FZD#Yn6(sG^koaz3pw~UCuM1qu8|r!Iu{Y7yf6Q1_(h6}PQP2}
Q|v9Dc$g-ms}L3o118KO)?yi4HF}3tPwyYI&8FHh?CO>edm(=mN6hPbIP>XI@_kF-<(964t>Hr>gu&GfG43W9Yy@#kf4G>g*!vyD
!oKInCjxsLhzl-{MS1KQ?E{SARDY%1;sZ?Ks&<N13Z+jnxiQM)76y+AALdG#-hgxFKRIOAf6a=#iiMhQY$@PHo=rFTm%Ph|-HXnY
Qiq}Jt=iVTFW;D^p_03m$6W>0)wl?1Rk%y`eJH6*)EzM8b_q7F3q#5E-lskV3b}$x8^=41G%#47L}Y0pzCI^?SXD%X{Y}DxtCh1x
Io_5^U{I8qUECC8{}j$mwLL>2CR*7Db`tkBfbln%W!cj<9?B|fk;b!Z?~{u;a);U|(lk}MtxETKut=$|CGoyFVLyRbTXnyk$K*;3
MMWvDlaDe;0I1N-%h>@qJP#mBQ#ko|LShI4y&_@+?Jol@X$5)3U^|`9w#KtF@=pf@8d@(NII50bZ|6V53%Ov1ncoz09=1yRwj1-E
Rvck8ECIZj`aVq@C@y(XACT5Q(w2>CgsYgvK`KJ@Pc@yf;{3E)nOLz9i`t~uo@cZWydlmpp6!EZ2wfceXXN3zo~^aDQtHya{B(Q6
)d6D8rxI7lf5S!h$klQDln_g<S|ms9SxLf>n*8gd=>U^J7rx9gZ2xbin*jLflN>~5Ef?a)XOGUi0P=QXz;D|~;6V9sja8pnpSvv`
OD$(E+@c%pJ?%!c)gs3pyWq@EI48UgjIc(5t9zoDRhhQ+`m~z3q}R8|+UX7)mLnU?qEn#+I%oG<#oS1m{$hzjDiP(+cUTaiQZ?1z
pz>0(L?HeAIOhlR=053Q3U|_%mgk-({7@@}ft33BOm;L62j*l?Kh-sZOtRlbu3acGUSnfW*-th~jZgu&@9`A&dw3$io`>5lD|U!y
Ip_&e3KooZVpp34X=4Wo#8*txk+1Wo23)ukL0p%x^x+qlM$882b?J6HL7d-8Cq%`coD`*9ek$tzS=%Y5^QDv}Pm%w2X<_lmIk;9t
?Cq<F>}<C7##=zzlYjsc+;W<|`9g}}<zQG=)-cwm9@caVhV&2u)z=piEzs|!$)b}YTOcSiGbL%0lHj2Eb$2(a2!a^H*x`Z})5%El
WZLf=86g}3Pd9IrW9YGuEkXEACt8#7F@sHPZQ8)#L(DmzAnRae*<KI9dOX3LT)6tBC!r5pJCpktf()98Hh9|Ovo*dWy~kINXQ)#R
zoH<Z)fhNDp*ANU@{jn_(#VA!sa%BE0=A*gWuqiq)Bk<8rTAi8OUSKprwoAG4}F3CtJN@E<>LyJpYH}Lr2T+z03n1tbXi0xyaEEx
?O4Rrxv#InW5uyHwk3p?&hGM#0%OEP*B!yXdkIF3+F6XWvB+s-!o{97r1oWQ`KtyxT5CoxN(ebb1dhxyU;|L01LPwCPB;zqw&~7X
0m|FTQPT8HwRrANyPn_2YV?lx)S3a+kfr8wPw3k`r4D8^J`U#0Nn*4J7wbZHd~mB1X5Ab45%RlH!slj%8U$mxESR)rrKu`Wh2B{@
PWq{7Beqlc9xh5uTtyxfZGgaCk_%=Fm*a<$Ij5{!@W%H<hG-=bj)s?Wd3G*!j+mSbg|+KJJmH(AReO@163)L9LGf`{(+2Qyn{|sm
prASV)tn#}=~DFk2f>_4?1o_@X_`YJoTCXpGK~8AaFXd>_v+-g%OF?adQ)?~CA9J^8G5!7Ii!Amd)23~{M#}gCAK|6P|KG^%E}ir
C=FG1?gZrT3TsKc5omUw-Bpe}&`x#(PAY!xnlJto_XmLv#j75nWjhp7hgtZ5u;E+jU`sU;5%!{7H<a%%QH<DqpInX~@2p9obpUK?
&C-{VmLBkj&18|?sG8oCUPUiCQ!oHkXbhpM&bdO3Q=@~9(#n50xe_`5G~~V+ijHRih9_jI;%{H9I<kH^MvhX2YELO40ub3mDE(9b
t03HXDq+vybCx3c-ZF98^8h?Uplb{hA<)8zk$nG$J$Vmx<B7|60wZ>6BpuFBblupvy6w}Nl)m+2n7}_1rkZeQ8P(2N-071m9=B6N
7sd&K<RDK4`-jjl)zS{8I{=mv75g(Riw{PDZ`w{69wyRxBH_e!^b@CLg{kBp(Ocm$oiI57=VGcl--pFlH;OXOD74&p&A%z7!z9wd
>tKC5#surW%3U9t+T|`xYD$N(<NkD2tob*W3UAM3NB^G$65{DQKCUrDs9r7Wdpyy<g1%-Evy-#I?PfV>c3~<E>Rn7&?TU~|`GVo=
r>51C3Gu^0w<xgR3bxu~1!7ybt_W;41YdmK^F#stSI?{sdyTbN`Eh2qYYp}FuoUn@nbuwp_+HCj=s9p#Zdx9W&huXTZ|Pv1PqvS#
Tz`=BGM3YGsb|q^zF}_njH=IGDi$FKz|)itb%{s7lv&AlFmJ2k?p>_pYG3ko?6iT0T`)z>I?iL_Pt>C0f4#toC_VFgQKl`scraGi
PCaNHXAcblC7&XFfi#=-0s=07Nj%4<o?sG!#XQtqVCcqYi3m~)4zxr1Q@8k#3OlWI6otiS>TZfwnZSoF6g+uJY@5Hx)N+{Ap34{z
E-5(%*91N~EJ-SAZ8D@Mx3eIXhj@#215#J%dq0Te;3NH5@bG3N;RN)o50JT8AYgbKAN5hvfe*hi9UkT$`z;x}DybKW$Ud0X^Bc`<
!Jd&)vGLxQzLVnLU1~=9K=JJ#)ToF7Bc&@r*hd9!1wPb$H~DW(G>VX?fCj@x%3os@)?<E`LC9GZwM8Ydtq#iE-@=lMWC4H9g2IKw
6S|D}r+bHIqOCpn2_g<6P-0abcea}g?rT<OYX@UWFsG5`U1<)PvN*FK2}Xz$-_%~71{kQGK!b~TK~m)F{SI_kP$uQORl!VAFlQ7l
9yYtTb$U_W)m>Y52*FrzT^nN)%-uOcyr(a-Ys{z(iKx%~WLs|0Y~M_#fah(vuwOsLJb<ZyU(E4JP59%N;8`i$jj`BMc%{_taU2JI
Q>ze0F<5!L8iNOzHOp5zT9aT(!Eg&3sNW}P3(DK}3-Cf9j^LD9WTc)#b5yi7ZrMBnMmUkCDD#<oD~XH01FXSo_G*#V!vK_I+n8DR
!iMqDMUX9dOkdSyvZ(Py1qXsavm4dK<mGCcLx-rKdX8h~(H5~j_ruWPF;iSLb{0BQy8M{c2%$|@dGo#yAu3T~az^!<T8oi@i0SgU
ZTGQeT8lIhMSitxe@FRIq=?a2bMusAfo84)M$v7~Qm_|b;63m?9UR7?jFxXt;v{qMD}#CBX`w^ZmpJ8_oCaxnQ1Kx?BX}rMKEI4}
x@|#*t#bN|T<;dc15Xb4@eq@f7-Kf>0rZecBIaA3O*!=ydQ5AjP<gojqhy3Lovv_imy({dNBK{lS(LjVN6y;rgTy0hr#&+h6aW$V
)()rcZ3G!2fA+UVUPvphX~DZ$q#kq4H@7k|<hLH<*;2J1{by46Xp9ex?QHP}CvMyyu|M_<*TeviT@9c7*tu1Ibe7q5*w7A$+@ILA
l*Qt`y?wNxukjQ>gD)XAWVXw|@=*x#Mm@mb+v)%XK$cWoR<<rp23_1ecYRm)GyM#?o6Nf23;e>;2h(+QnOCbRjH+x7L9+HJM4V{K
YE)>{r>Lt5<wm<KK*lEXv_f=6k&76nXaw1_@0|o=&rXKZSHJ1LO~zs+Q_gsC%gfn&ji4PlRKcLm(njwWkbH~QL;^5w_*=ECiGWfQ
dmbX1?$xvkO9$8pEmjSm|4r9hbpG2?K2TNf0n~hae!N=$n6<i9kdYp0H7KFhm>u#(qy^Q+A3S=6Qzq_2q{%w$zb&IMZ=In%<(nZG
z5n>ssTnDKJMsF$ZP0s~uwna_WhT=nlC<hM=oChdfh|7Q(=SpmSu;|T^S^Rp2UfWd#<wxF22`+O4Ev!T6AlA^0Gj}Q3&FTvY{w+Z
$=-B1cPCxN|J@c(4nzi2EfJo5mQ-EsHSGYj<)Gm5eGaNX0}1#ry~M(6MnR{M0Q$O4_tehttSg0cvY|_td4(VZNg_8a%r2_Ge_6|i
vRLWujP+QP*Qp^X?y;@Lw|vO3dF;iOZsUK03Kuh%6JTJDH4QS@JUkWGfAN5PDduK(SM{d>B_FZ&gtDKz_doPS?_!sUzm~X|%2jhp
#TOO?@C1dG(}Le1YJUK7jP{cz)QM#mj(<GaGP8h{)NuH_*37Al7ihP(QhUbi_s91=J;1&5`e}>uFRDE!zHo8N8`duF`|KXT>P~8D
5q0(2%D9JVG;6;F2Y~xd6!xS$j#mkL)?M`1=EO`#w`%dHLp*bI$FI}m`)(6d*qsx?n8zSW7e6yN?d^$-609<OB@!nl5hzi2{)P$G
6r3?vo)dla&|0FjPTWn?W&URix2$OY`8UWi9=msB;f4>IDR^$GCvCS!k@BKcimh2M1}M|ec3X9lkuGeSWoWiho^mK~^ke}rejG*|
8U+~xkp1(C2LuJ(cmA7n%uU-kwfmfBUFpuE*r}5w&b==`)<Va3GQCKkz+Ym;(}aJ~xBh&qul3@vT+qyUsiwYOV!m4Mg#yVfv6J+*
DIa*OYZ$X37@n+4P+d@AQJ&02Yj=*7582uJN(<vNeQBcOr_2H?&*R?glpuYH8RqMVCbS9KZJJa*Ugf0C=Z4BYw_rEYr$KBOA#U2^
sS7%)bNRn5>u9hm`L)Y3KEAAJaXqeTj~xRajXe}dTt^1ov=gnm$y&0?$=OFCvx-j#E$02)0eX#%p)SP3mdf@wO&8qgIVgUk397jZ
$?wW+<lU&(1JF?8?u=5J2X3BvO&*&GWIm*Cx>7xu!TxQ0dddkCT^>lR9nnX642N9*DfS%b<IrVk#4B+28HQynO`rO3pUX_g(JaWt
*YvbIZeDj^JjZ@czcem#@v_hIuOXHBHw&`SE$%r^xj8f^h9lwqV1GEFsEasZTUnI)EKR_TSQPlN?~9&XY7tFBmjIDZgMH#cNQaNX
Cx3|16QT~$MFPP1mJ)DluO~Q!l*yQQNoSUr_xC#t8vKx-VyYUQvLF@dd#^93`;(G4EB2=BMMi`~e2=niFffUTB=}Xqn<0+toNV#;
C%;;6q(B(`M0|t{1UM+{Pv{wD<nI~Nl{kf1=V8(s^ea$cS!B%-J1&T{YLGjDd9;+88u_;1qcmB(C6@$W=9hNn>;UgDHq%R|ge{Xz
>=-jV9h!&EP6PeH8JlEUss_D!Hya-J7D?o>x-C5sk}11vynOHNiBiY*l(hW_Sgvk^mMFO%JAw9XuHW^3#NX%tNCJZ-482Zo6KKKi
E*E)A6r-G00%~w~JCCp0un9_{)Yhb}q59w{FwqCTbiQr8SiGYs+_+;5>cJO72^3L!m9!^^%WFM(ESaQhO--r0FbjREsTrY!=7ZS@
{Jb)2)YijDZvoU1Y#l+!b`wz}9N3?Yann@ZQA9BKDLCnoI+<uWK*{3S7oY$wc(Zb)t_4|m8{iV4fsuG%I`R0C8ldZh1%UBmhxfa~
W!S&JRV!Jn?Q_K;@baGxbI_LFnavv`3HGP$xszFhmA_T9xfVC%TQ=Pc(}bGlcPn#CvlQNG4tf9szQwWG9><EQR=S(ac#K1%-y`qT
iwSp*YZe}R$`$oF_Jii%mAaHh$p_7!a%{Ymqj|;)PS~@h$@AZv61~L>E=5Ad&@6*0WF_kuwT0FqeA#*C4b_-WJ<^p@HdXG^;K3%I
L+4MZX+=w9;^t{?`Q$}UTAn0ijwC2x#Rw*%vePf7oG5?Wh>bSGuXyS8bL}%EK{6=^A~C#3Rc-s94~X{<;z6=C6Im@8S5h;$wTMdw
V8fip$dmr+Rr>&?YZ7ZN8wja1ajw4W<HV@wze%ZPpVhA)cs3ED4(hFLm?WeQ=Y%^`=eRGNLhab@J%N7ypk|V65-vMB)uF9<Kn%_*
_Bge-Yrp(2I~MFs7Gc+r`DecykmTKmzX?)*qB3c`2!}ZMZ84N_<j!eEWKut^ju3Sfco;)_cti#TCVrR@R!oJro}$xpu8^$rtSuv^
*|HgQHCB5h?5G{PZioM>MY^zc#YlG2f>s67*!%<?ldd~puSNma-~t6TiXU7W5{@|9R}!BYr0GimzjeRlWL+dH18$_Vw8Y72#0H1A
Jkusrqg}gV^7s;}3{w(cFQ#^WYiQp^usg7_yH9lU|5&|;HHkA_FP$s_?+n+DgT2_9?C5`w=VNVt8P3`YX<j^M8UsJS@_!^gdfWLB
;KwiFh$$c}%m4KnvAUxbX=JDAf=fa?MfF>Ub=JMC>74xM^TbT$VImWF$1qLIWY@3)Xu?x?go1SK#DpN8K1rVhnTwVb9o*xZ6;{x|
wygwe6Fh`vjwLc>9+gJNm?Y(y$+I51n?QE;j6$&XO%d>LCJTbg<`?_dg^Cp0r1m2e2@)wx0%YNSY}3HkA3(fl9+@kd9U7DsxCV4%
zf5UTbYl=NFpe_zKE}PUUtwk?-4dMK<#0Rc-55?}NQ%dC<w~$3RcjBYUx8etWRJ~#s(h<(*edDR|MV9ko9rheCYS;5<n+<;U}d9&
0%*if8+k+#Y7e7`4g9ZDqy6Xy>V-A#<RrYp;h-5EH6gQCZVG>B-^}Lg#V$JT%n@%MA3i23ZhZLA;X@G0^Pvx^Mph^2iR{kp|8=By
*SIXpI4)e^5O>?48S~l!;%2^{feR+6$EQ(HKeP6D00=vz;aT8poA|{i3iyaI!Em@O>eZ)@J^Ulgz}&=Hza8BI*8==@*3Z*Kwl>-b
yTw)@IFgu$0y0_Wqsu-C54t;O5u3;l6yM+zRYhtq9HQi+l_ophB*_T6eZ4M?3af+Edn3x2`cq1Q_Su+6_=-d)5^eFPkJyeJLpHdU
Fl0Oct4F~7F9MI}t8UOP3MG`T1xKrtK>Hh6QISkGEKA$aH041ZoDMS~H&67bWQgdiW?5yVJT)o{NP<1%`0o-h4)S`vZ~yCSKL;If
V18BX`)6ixapXM*H)&j64j+Jl>K?JfXfn;tYF&P5^)PsR)1vN%inE8;`Fxg=d+>EJOJ?mV<L#u_`IO^GC&A<(iP(=J%xB(^@O-@V
s*f2n(Jhg)a9-*lvOLrm;~a!Lo(^*3bAXz`jCa<6X@^$%Ry<eH86ig;w@LsY;{DR}1x|BwOe;yiW_m+tZUE?_RaHifkwDr+2{JX8
&5ezDNoNEye;YqWlssZU1z9xm^LpH*k^I;bPk!p}x?kuqgXN$c$rSF!UVjdg{K6U|XIHeAz7~w+yc*JQhJ|TO8kWjYp;(b61_M<J
D;;sQFv8_!2E@ab^5iTrja7N9cd<H}Ur|_QFnWbooufifZaIM{#Blt2cnr-tbX)e?1HZskS%VjxPgVWE%R)7P)vbvxp&YYk16dJw
h>#UTS;kz00g_G~^(Jk5On%_|mE!=Xs9Wn6I3e*4gxQd}y9uJkR5yw1k7b3>B}VQMheZQ@H)BF{NQiG||AG>S%ao);g81*LVf#EA
|C>i3R$U-iH$K+>1?e0yF<@3cZt>Cr_nuh{&@xWHw$<J-)WY~M68#QfB_sQ-2j#%s1-oXLSjky4in*bUxtqe&88hhjGXEs&EHVTH
BPFCTB!Okg3<U_wU5~5xRAD8QOQb=fKq!D1WpqS_W**}BUf1E*`DEwhNL6~3do>ZFiPq<w(fqGiIFb3Hey{dOYDMtjhh5BGQ|9th
3+;n-MH3(h3s&m(BQ^ug(yHD!pRR(k^%=l+(%k`kpC46ugrSgccdxpE^!435`|_dbFp9=Y%1^u1q<m<Yv$5F{8EDEaeSgyt_#}f7
H^k``DZJpBQI(wq5V7ctD9)=Cx-wo!Aqv#}=|>~5+G$M&GRdkcsVb`^h4l^46XGtNK-oagYGq-TYsthLN{9a)qfSR99AzhG_4IBe
N#<u|QL_nbDK>iJ;F<VC`Qhbq7OBtD>$|F37uYr$fEHtL!kjo_jHmZc`6JaCj+-0ogqS9#+xU9<v8nU=#@M@CYZBxtLNjq21;m!>
L3~}x9c&-f{pNKwk;|tf?NcKae0t=ec}IORaN?&hw3YUJXP(dlMo<in*YdGxr(iWz&1rfablPY@Dtb;>i5}jn42VvytUXb89uHax
Lt#KD-HD}y(N>Htd*5Yr1XyDfb9V46a^klo06Ue3Wydax_Dp)XF8I;7xEnwYy#v=$?PTtzM^_r@sC?~MFrq|yTdJf*!fq&n>m!Yl
$<+vWcWan{M2tPuVkxQ>IOJN$Wv=*EFz-(7y93O6y!&M*1X%ma-s9%`%FOl8wFZA~ilhsRuQ6|s8Zf=P5+`Q06(gI_L78+-+e$`Z
4WuNi;`6d21?+Jo(x{=>BWj(3@BsG+VuR5!`ZZNGbgf}>x8jl_;lh!mh0u!2U1VWxK>-gW5<L5e1|vHtr&9|oIY#M*rfl?8djp%P
pfnm_hy0SZ7%U1gdT(Ai!a2I~30W^#5XuUBZLO1~@GzpmS?5<~@2zG>Pu;O{=m%IUqW>s>+l>~&s!6t`Gw41qiBIB{|K9gaXw*f;
9bONK7-#;Ll~>;Y9@XyFBvbWfmKR{iQ+@nki%izps>C-v$Tsv7G!rMdU`5TZYMX#{ca{q(KI><Nizy~CC9T~3EBXz^bVwh!nbhH%
OLoFXg03zYj(d7RQMG#4|CFelAOrQkB#Yn-qHH#3)tW9_R#av|wsAoeRF+2+^O_#OxsZwV!Ije48tWfzyVu)h#joK-S&mokI9Mq~
JaxfurG_Eep_b&RQKc&9T|kIp)smt8Q3tzv3}FO;l(lDy-o#XKdp0wwmM(nWCaLb17*YP##-(yjzQY%Bvv?@LK&T8;kM+51;OZ9<
aFxSlHmFJ7ToGqk>~!Dj3FQy5+{@ueR4v0PM6ELD)S6`i^N*d+*bO5mgN^YXU6Y~#>i3q>5=%y2p{)D1phZH!E5M<Aw$zYL9P#E{
C#I_Mm*~uw!orgvN4!>#M$tg*Xu2!^%|d3r;#ODYL$xw?0%?8kO)k)Sx^Md8`y4K{LXKZlBO+h;@~B6&p1^t3#%IzZM7}C+kX4M<
ViL$S@hi)6gb13@bR~a0a|pV%IZzNVmxqELq0#Co|5Vx(lfa>KUS{77r0?K{ADw2ZDtT?my6D!g`bi!5=3Yt@VuH*9`DuYbZq5Nh
nP+y1blk_^zx=>&kM;n8*fr?C1Pz2_i{u6a+*rqGGM=I7=UggUbhW7(_-W(ZD)P5Ih$<d1JXHz<dL|AkvLYi}O1EhUOz^7u`Qe4W
m`M{PFe^g@{;$J{vrEAdVSaox^Ggo&Q;e7x_SpB7a$0@I->qiW7+-7yDaDc=S#02iFjMa7C<43N-J!87nv)$YZ17Hpd6A?Bmr4DN
F-O=3+bW>5X=?mKS9!0IU8f=%kHlw3(D4Afi$Vq#0@Tm~gC2PbGFiy<pLupUQD|XX01ekFrf^Jsup{YSSp&rM_#S9`ul)lT)KZ<0
H__VQ#ngrRYdnI2+c7t@w|h9O(HnuEEWbX1qtZ_V9qFw4^b*giE5c=2!zSP`%VaO-Jtp2``+&~lE9~t+mbaLE5z?H~>h@PY5z0R6
qbLI4;y#P)c=L4eT7tJaQJZDA9dlU0O?_>NYGIO_kWP)9X&KQ41Khg9OZbYxUPGUL$^+Thm>~`M1dkJ$%_IJ6e>Im@YR@FlJ`RR{
l^5@S6nn|cMUt{%dibX5!aT~={T?mNwz?znPfA;k(Hr|3O5QM62PtEY8w1{Wg|h{GR-!gQ#K#-gS-rvRdu4UO(<RoL%AUFE0R_$=
{~sZZ_^iGu3c<3UOqXC3Hb(DTIH1&Dynzo;#TB>pEm$nj?)Q_96K_2y(rz+r`4xrOV1IC99p)42O^-Ebq-zkXDXI5zMAMrgV~uXu
gLp>K&Ax131Kv--QsWM?+D=-I(}MHm2k^^<?VM9{f4{B5^VICMWRYW2<Psr?jHkSdN~>gTJ2;K}3E}ofN*A<9c^*aBB(s}|K1KQ5
94|WUqQCZxZW3Q22TuKLI+IPjpR!@knV`Kjs?Rp+(z9d#335blh!}~^`l`(9%;x?75pqTxPJ9H<`FOB^Cg;oIP==Tejg>uiSz#+T
mEL$>ol{;Q_kbcIye<9~FwT)LwvIwdNN-bfgy*IXtiU=Tk{4SBhW^%bgy$2aSzsoJu+93<$1ztc2E#4T$9|0f<`%~j4nrrQl@IN#
joz8~OSKPyNiMe<$5jAb1`LWU%y+B)e`a42s+HnSj))_qrx#yS@=<cL?Pj@RoKWPZ*>!#N2F!7rfFV=W)^?Jv9&didSHJ0@GmD^q
J+D}B#q_QB;u9gDL*#dJz>%!+92}tgH=Joq9Nd1~!^o&}SRpoBDlbvOEQYSX@XfO~uBu=coDoX80m!QlzO%TVs#rJ<viWKoW$Y9v
K?D%)yQ=l2iS#KA4-grje?vIbd+Weq8%?Hiuq?*<@rsO^J&F#+H<A>q<8$`O4_$ul$qqqaD+UQ9Sd*RR#u&v4R)!6DrQMtC^I?(a
gGc;<hlxjY)gpeYrNY>v@7Zc3&*YNmU7&?gCH+D>e<1l7@_xL9*97_giKD%$M;KR<#4+HT;$lWh8eX0)$g$J)Hzc1e29Kg73~BI+
Etb3f!MMik4m)%NDyi7J=U~2tWeMUuzyoP|;SSIH<d~sDkCpi=_}8hs3{oKuo=4wkYi2q6C1otbNUTTPTnGB24E11wYQG%ZZTWm>
F<urLWjuayBB5hUw)~qF?YHXb<evYi(@La%#ibm#`IwtAt$+TxMXk&?&5T}v7}T!f{yg90n?bQ&$6Ko5-omeDS>Q`~+=z!sLyL>J
CrmPMC0sGP93iB`xh=H}q?tuVMTaT{(L<2Z^DKATPa%~-&QH=83r7J#JOB>Pw;6rhz^yMHkFy_rJ>(XN5ECJYnrA!Qm42U^!%Ej&
zx@8;u1G63&@M=Ne!e}EV2T)!z35|`z%e=0MQ`qLz~nb)Y{W}cEfZy?vN36^(nyHe9!HPf9ky?Kxp;!t325?BWp$q!ys|P884aw$
wOy1Wuic4wpO>rAu;VP1Vyyqact6J_XWp^q;E!@6b{wF+ec_(jC7K&TDMBkDnUk!$gh+Cv`jLzCD#McAR)T0M+Urwx^8<OR(K74e
tne#r#?l7mh1yb*Q}g2Yd}5BEic&k)3KBc(4GALkbBd8HSgT1}v@6Kw_bsIjwmCAD-e!Ir?8Ge1KapzP*r^?&r7<^`uCDg4sSfd&
bmB%=^uA$ti=c^{5b3O;xuG}OqD$9xI-`9+@TI6n{zs?abK~BAQ#r=+29K}Bl0ZD{-aF|tKb`ute@6+x+i%7^w~8&6lp>2HCvNpK
9Mi9eh+HG7U{%}cUL~U%%aAT*Ho`3BZ<96mWytCeO*bpKbY77BoUy*>4}_fmGbRLLbkfuW`it&s45C<I;s_Uv{cHqfz(WX)_t(Qh
f7z~-Ni4$72_!0&$$5XomL?4TZqQ7bBM)T5u$qb*ED&KUDxB*;{lC~-5)P@?%PvjYJpctBJXe9gRbmi+;=Z)#nS-55rDq`Yn>Diy
?#2Hs0u*X~u6;4ULOg(-mwUCC6NB6|pM|9?*NAy`c!KP}Pw-m$b<ny%)WZAxHv{hYobztc&}feNq5?Z%Uf-B=VJWp|1EO_^1w_jR
Z#@?9#*JIWYUeq+dz290h(qgR?|M(^)TPlAz>7Qrnb`EYB#m^S74>FobA~km+<r6W=L4)K{s_p5Xkz{jsmYft!8~B(zwkS*;|MEN
!&7H5-aRIKTh%|#xMi2NFS0I4<&oRhug(ojJ{Dl7#PMQ&cINDjrb^AFUq3Na<?N9nIRG0{xh?vR0z&Kl`f;K8r;!O%0jNY^!}TWJ
0*G2yq$5;L0ei;9Is3E3O*3-ewhK{w2?J`aAY=)wLS3$(qlm~U?7U!sN*<y0SI^)4@zKOWZKOC3iGQGGN}q(5slk*`yPeVwo^5^d
z#$f+Nb>O(tZAX5&fx}wMWGT`i-gI|*7k+wO`cEdcOTP}-6EVqPmh#%j9HpUq@g2L#V`!%vdg|#RT_@8-8cpT)aUH06;omTU6go^
SV(jye*2%O!#71&bDK#MEJ>RFs9f7pmbjM!H`7+b)4Q#(!2@@55*2~$H^q=*Sqr+`d7@I9@zzTpr}A!d03Z2t5T7Fe%k)JNgq&ar
l`>Ug<4^?_PITI1Pw#rAjmB42W4m{yFgktu={!Q_tQU%SeIYYAZvkSQN04%$nlXlnp{f%gAO(A>X7f)GwNV7oYY#hS?D*?)?FKw<
-oGwpg9~`VS;vI$vI8zXQS9IYGlWrzQcyO)?6lHwTZus;H!hs*gO*QWgh9}shhPOK^-|shnwop{zr~-X!P!Ihku%AWo#t@hC~q3P
5I$NK+v7XkraPpRpTy?F)*feiFP2Z~pD{mP;`%VdMwgQp89$y8=wD;)>LrG2C9RjwdzZzf?tDqP%I@7)g2wy52(uJZP^^w{w|2x~
MLQtB6WdaJO%U5szj}PY>y{u=R83-*RO&99oRxXbd8J$a%~Ebp8xexVwpJ`c$OT%D7G)H<iextldv9+yj7Usz+zgO3H>a|Z*$Ip6
$pw<Y6!mSlPgHRU6hfP*SQ^;mT#;FfZ=7l5W}h;DDaTKxoL@E_I`5IWB*e^92H}9nMiQEm1mQ0p#X(#bsrS@jmgMbNe;}E|QO^>|
sIp~V8g4}CmE5gNh$8J=0%``h>D0Q)7qZij2t^N0v2<E$m^5!u0l;u(SJbS{Sp+U~U+T(R3H$`$8xi2So0(xj;K{fyKkt*X)YTW!
!<l>ljHs|2ewPz*Pk+CX(i3M*zHujHE*ZB%ezTB$ekTdrijtk7YAefoy9kvNAV*HSwZTrouuWm;&$WZcho!bzyrp_4zWA7-(lA7_
btp8zVoKUdnSuoMYQP1E3?r>E`VbX%>8`sqXr`&0dj+G-b?eQrw76QC{6b8K=KY_}E;|>VY;*4e5=COGW$io5YtaFq#wS>k7_h<G
a9i%MlS$*!zUi&blLjH)*4-e1=RkX05gk6yxRp+lc!Qle<C6y(ftrxn_)(4l*+*qe&09khN{wmVZla`oF6Y@;FS$#;@XGSM^NS1$
dN88-uis$1l;e`EXzQBgF6kj=Cs$v~vX{ODsbq3L96OvWNHZzd?c956A4qbD(*F(?2$O(k#oUjQixcT=!0mUni|j=_$J*s?@EXQt
k%e!K)c!Gkk-A=yt`0_QSB3-(!<5b_t2(6Ru^4zAnJUltDs{sJ8^>ZpTDKf{7+Z@@@7sWCG|iTB@U1Qa@0jx>bsD3mHv~6k=xSnP
RB*QId?eRc>p9eiVKZE{do2?O0eEzceVQ}fangt`U=GlR3d?(puQ^du2*1wZYxIInt32o|7|9XL&qwCcPHrlcXM;XUxUcfSE@nwh
P@D(5aPXiy^itJ*)f$7ut1ggdqk#Nrn=~~Fm{`bzx>)F?h?7)~U8c}G(XDOn*}IfsnH2*bQ}q=_3vUnN@6Z>);DDACTm*{Fwz2tc
#a7GyPzGr<x4(qzjEQAu1Cw_Eu-N&taJT=N{-tpRQWHQ45m@qjmptV?QIeu%s(>l{#GfkiA^zrisjL(DIu?^eg#_+^<LIn_5XOk4
h`ul3TQeTP)Zzm$hH)DL487ldT)D7M6wq2^`Mb)mm%i()_%iN{WAG1n7R45OHegA4sDF~0RXIM$Zlqwz@tY@-p>sHu*T?R(2?{#2
nsE-FH~Q=}AeNFv4iQSrvQy><2+DGO|J4|TucB5^K$Ja}A!!t@cTCw-vB(enMiK37hB(bu*DY;S@60yg=`@i!;uy&!Yj&vWGnwM%
-R*krLS|+G!$GG?K>JfK*User+nNdtG~c#2MmkL?OJJ=ZQE`i%mnz!Y$XHa*wpiQ5<k|)6$`~Abw6;wB1XAij%RE5#KkhyhV^$G(
GesbO5V%r^Bd#!A!Dq<t76rrN%-+RA%6GiJDbIZC5HQXm8~2+>8+E+H3D<}zqpRZKIiLZ?M8*GOC0tJn<WW;XKB~XhKAjQ4`*Lij
z|1QEq`(g>XM^RK=6H<@rbwzKeOS8Iov@m*3g`uT@vhD09}PE7vWKtogw8PcswOwqTY~G53`!#ZZIIbAAqH^q)|g)!r|Kj4^8?DP
ev1{Ppr~2i^g8#^fv$f}XSbO1*_GyzEr^gNNlW|BU#vt`AQE$<25qq1aQRZnYFVV~E&a>%g!N)jW!D7$dJgL&cv-=U^}9V|w8#-k
@}e*&sYe_zsI0SRAaf5wF?3LE=WPB<C07Tvt!XoG*G;>Suvkrh|3PE_ik+vD#HeK8R^(}e0G2dA&y6lF(!CdFelR9&!}QQw!rvMQ
ssQa=NxM|DN`x2(h*sOp(NzDor*n*p2-2(oUdS3@BTrldsts>=cIZtbwcNcR3zj6u5vb_;zvz~SAOEN7y5Ul%C1W&(S(Y$j+ziEX
+Wq^bT_CaSjaHsDQfLF@&8MiFjtd2IPW))svuhO&t<N{s#sXw3NmV172|+mO30jm)wI97VDu8syt&JXCTPWEsJBYp;)o>WfjshVs
i*m=*QjvHxMvNh?PY<RwXz}1m{7`%KU9S_YbX4|v5HflTXXQ>7MadoLIJoA1J2_+!j$HMaG>bte%|{m>Qz;U5y+DK;G(pVG9c!dV
LW{2WJh6T`d9k`Ko3lr4$&V-^^&EI{iv17Cqs|_6q)(!JOLkBC@8tGUZ$v77zg@4}-=MLz1U}o)tsqEvL_+9(V;e+u{XEl2BI2XZ
qCC$woeA~&qhYMSKzEbnajjWRlCr5Y@*+aU!&o8zKY!@g_)!bxliu)Ebv=s_*c0tSoP|2X3`pz$nes^Z8``nK_6SOk!TkvKQU${z
5*OhEh~?@J$y6)q|6TG3X{y6UrQOo*{WT~r$&iAB=NK~PQ1U}B(;m9@=Ih=3G)fr}#7FP~VE$IqdF1b@80|bAA<xu@Qmvhud6d*n
oy}jstXPKoF6RiX*-@r1VLk~hcYG=<);64>R655u8p1nq?j)OsI67Cl@EZBf8j9^qWq!kuobXW$Bb|2wY`zEV5d6JoobJkAC)v!H
MK+PK>Y}wcWAIL>+sT>qK&^;Y($sVKZ$#N%7mz8~&9Uki6UHg~x^j$o?0sSK0-OdWz7d#VG0A^p=A)Z_94#nqFI$<A>51Fx^D^7g
I~Wp?(St1LgVm!U`mittQGrw;!W%|<XTC|6J*p5E>pN$cREH2U1csW0cY-$@$0r?@hANbM2uwAaeUYvR(`i>jRb{;wXw4KlmN?Vo
(*QPXFYdCed()Gc`GsV)N9~VUm9Ec?PQ`V@7Z?&1su}hEi-DB$66~$P$~C#?YLoS6{)qP?;STw;E}e}8<wa{q>~Kxp(-RlfFp%V<
ZyO_#>lj08nxr(lYrCAsltA02(y5rweOq^=ha0g8m@fYLEadT%3<9<GR_1%hucxZB;$3t?kl62AU`vHV@^RTb9Rj%S4WwbgcYUIn
ZYi|{v^KCZ%Tt1Hv?IGWO~rYGIw!VpKx#zk8yjEr*R>BdgLYtXOb>_k+-6;5d<S=-&cy~s#&!ZrchYyXu4hWL?VGdilJ}%jm#i?t
?g97a)kw0|>=SxSh~rzRGG-#WsV1((^Y{Yx!Jgec4n%}$J+D1{a#EvPP6x>^!pSk>PN|3%D{%p&R%K;ZRbfV7xiGiOde`B%@e>*<
h41l%en{TAgJHfqw%qUC-|SNrL;H^j#wdBzmoez58Q^_ZV18|!GqH4zg3?R)+h5vzXgCPQV3pl)Z-$mz6biXY$?ylp$W)R}+}@!v
$g;DQl08UD2%Voc4rG{MK&_oW$hj@HxfabAT9L71RB-aPD+Uq)S)kX2q&2a2G-G@nSU$`J;RxJKTppOXubkHzx1k@4G9x@{0?W`k
fWLvc*GQbO8%5kw(Fk8P@#Ko5rj+~Ti}inCF8}7XC)E>T0Iq=F@vUj6sSoDa79^{lpU;o?a_Z4P>!S&eRzEz0PoGGb#ICQLk}ta1
@jD^=1G<M49jYUhDe14<HrqIl*#Do?=9)ogtcVVE5FJua@z>UsV1G(Tb1z?J9zZ}1Owlc;c1a(icOWGD3z2_GXtoNjq(=iZ4z?AQ
5aI%THt+*hh(+kaTHg<LrgA{AhzlWiddElOb#Fq@TNd6vWrSejZa0@V#*c<e%cWi4-`NXWx0>4TThZd4MkS(VP`^&uA#kcN8zQKN
XuSd|V$hDqszV@<6dx)W)?^w5DHz_!$mv8*_k@*Lk5bde3jbsJD$PH!%BU*=WvJJtpUn0GTaY;UIr=-zy1|*pN6FQK2gmwleB=Dk
SbOgIq2We!n}>`d?0QsYTMakko>QCFhNOZFDdpBuYNXTYfgK5?p71@@*u0t>2D;Bfjx%2L$xlo8hzNLzJ<*sW1d}7CBe%m0h>N0y
m_W9+Kz`zth5JI-7lw0$>hCHa>}jr1=)9tvZm7jxGXte!6`u0dzHgpav?c^DvGFcXpBcHwOTp>6;afO`Y}4+<G_;jV9(@m(9=sQV
+tLwmMKxy1C2SwCm}&MlXRRF=PPK_+m8_7v+bo3U>jbzI01Ww&K=Gu>m}-g;thYN=@fb?H#&OVYOH}-r-ZGc-A~YpF$Cav+82peR
Gmm2l37@$x?z0y3M&jen)UD|%FQN{BWS*-~_bC#9eG8$KyI0G3M?&)y6G;C|sSe*nV2I?qe__qbF-K{idBq#g2OqKuX9A6J=p{bh
VpUiVUQOix)4+vL(Zy265d4FRn4M1SMt0hN0vl-R%YQCnn&n_u=eg-*4)QePRTGww35je?V)Bw|9uLeSx%G6O${<9rjcxVh<3Pa^
)9n5}<P|g!JT7ZL3jw2rI8U7~Lc?+k13b~J%IprAFXAlWE&p3jJ{rGE@Q;$wZ!XHA-L~XIfw;zJ^`b6aNkZK#TIi%rlr3hPEdEc2
tUc>Ni~GfshdzTHO7G)crW>m~E+VFD(YR%pNf4P$<@^{nCLz{qeMP26;|~&Jy{arklz#Ey0J)nU^?{RQ9ILU7=ZZ;A1KwBq$>BDo
x{4UYVNfxMg4Ng#@IF|CWjYVb1qmN~1CN@|l|0u~Gajf>IT|HF>YhH4LTg@$d4AAqu;*%VlPPW$hsLKaTGaypXfpYKYNPDxmJsAN
|Cbs!)@cs=kjpw$8tmR}5BE-IL$&5y^8^G_@(pF)7a@+_pv1xsq@olF!y_JDZxI;MYIG7PC+w~0*L1Ls*RxM6d*o0%gXlj?T=cKY
+i0pvTFkz_#^(2}n!+)93t*BlPY*7hto3c{7)=w-GmH}D7OZ?9U5V;9m<2qKftXLjV>k?{KR<Q!@ikxo4m<-}NE?eK)Tu-5zy1oJ
Lev;Re{K#u#i=9b#&q|D)V;AiEIzOKnq7=|%iNrGf1b9G6W7aG>@&swQb>%h=Cd{O>HVE7m0}vrNH=R>&tMb%is#SqU@(7}+hS_<
purP4oA)6Wz68xqIVf<<9?9>#tas2sJ8$7U|KwdxMUO2)D!Y1b79jH$DP2b^_V9IrwE@lYkmCA?=$qY$$UUVnG#5eb;^yt*GVmiA
6GkaUga`uYyfHp96&qRiJB5Lm&?%!Ar0C%^XsM;w4qCb;So;Td{6ZOIZ4H!dDEQw~G6V6!^(@c!K$Htf51TB+ql#``5L5g|`o}IZ
zv6BgaFg(tJr&FNDt>N{;F(RoX+{Xa9b{0{=I{V1a)Q3!FtK~?ifWB3FhEwHg>tRpvcMbR+v819J$-Y(9G}7W_Q`X%<?nkp3Ep{)
q8WnBUj7Md%nrZI$pKSBH&Cg05%m<oVcp2=WLz>xi2{JDJLgbN2~mNz{?a=(hyre}MBR(%55goQ((G+LgONK*T8Rf@+Io~B;x74(
+?^`kpHZx@-i2wIF(zfHa%R8Z$N^}UYvD_1Y!<!wzGH$Z8o5vgfUyouaE#dl1{}uZzlZ#~8_tEAsI8eBpxRPfOmzKcNi`YtL#6FP
#%cEvvNwMFtDg_1Luy(d3F$_kAnPYPkWd(%yyYw1SA9Ei8=3$yKyNF1-V1e<%j$?wE}_uCJJwir#C^PS2kyxa&@pYP<lk9#We&7K
*(Jh@hDr<`qEfz4&5E^q7Gt!TL%zm&9UcY#=mwWdmU%xz{INrFGMSx9ql@8OQyN}fS?W8I8s`dQw$m;8$UWrDFQ*iK$4pv)8(J)$
^L{Dp#&OS<!`ZF8VPNSe_?A?DWqv-emRB(Dq?z{CsAvI-@qksa&;HEmMwn<`E_y`3Q}uvcS<-^lDvdYAc7-Kau8qw-pD)qimw7b>
Zuv9gJVp+(pUAzICYAO(v?e#*NA4&#cL2O15=#_C;2qwSJ=nE)<;}w~7zjZL^W8o_`DGOVO^<EF)4>|e@a?1l&4ZhM^l=J;r3MAb
t=r_5$4RUi<b2}Cpq*R~NpVos2pe2e+5IMv?zV3{VAlKW_Qz=CLB=h|3Q+Ot+^QN>Au9FjTZI$PX;%6r5=4AiR*H-aJQ+=rYPQrQ
4DV6z9xj}k?CP<o_o-R)2(gXkHvTt6pDt)j#WqZ&kawhznRf*5xqS_aGDPf_xaP}*SNiBnvm1q!sIWL^<>PtYYuCk9c@;v{AG){L
lDh_Vl`{NR>^`xlMlEOy&OR_*9ML}qm{p8?gC@_e;^Cn#RYUF}XTSoIyOnMCbfj7oTUh*=KL~uUSQB+c8ltueslF(^5F6fcm=|E$
2qE826ol#tx8ZUr-O<BLWc`yb$MrZ<B=9of5wE?wvRwVY?Q(7IAMCA%I$@LMg4&@@t}!o;b&_JQLU%L!r#nFT8sPs6+<=Y()fQxi
iQiGJ1K1{y=1?*EPgC9-vY=p%Zyr?)R#bsa<md7<yl97A%u#J9sVE%hr&)@g^l3nhm)3nm2Y4Fml2{bxGHNgYn-y0ok0NctBnXK7
gd1^ELy4rc513rcr8v3(eo){0Ar9NDu1fU-7~fPT18C;Z=4bMf<o-XH|0Ns1u~{$-acw;hAs{CftZxIiNwOuAdRqI<dpE$=ljQbx
6JdxRE@lO4)8;C7n`Sf-<qKXv;y)KqaCI1fxrqNJtDqM~sbDY`5s>~23+SuoogPb}k{klMMA*@mvWWH;2~Tu8_9?{zp^Ks=eg(NS
^V?yk*3iD>I;R2FkoAQD#fT(W#sW>#6dP{`TWsgj4NBv6*@IS7{SPDllc{lc-Vb;N;=)VHg`6?m>_l~<ix4sfz1<}?LT4>+$ocbS
i?vLYO7W|6-vAkZ|FL#}(Wic!*#GCq;yu1gSJ36c9u#RW(a}idwP0RdrO0(*FO(xLyaNNhVB<MQH$91T8Y%R;c$0*O+!v=MooB1&
pFoRoNGDu6Ii2DB29KZZxJr17o~U=~`HP?GMeYqbDB`hsEa%RMJK0vKC`;XEEQ#veVeEQH?=vBg_J!B|x~ovWiB3e1uIrFfrI~96
@<hWdPL@hf$9ORS_3C~9I5wEu5)elC-u=ckV~JoEB-GU00<xQOQxr|!jCBc-9`4~KmBIE|Mj=Iv;`+6MJ#C_~?Q=Dg^eeHg&J*IY
Z9f`AqGMxXyt2PfLePZ|2Xj33;}xpZy1nwGmyab3_4c-WuW<k;y8GhL+#nz%!W}MY*uO)$a*T}%AILM?VpS1{CNQnyxR^p`<_t>@
4Zs8%tNiCpSeVcE7Pp+$wSNc^kNkd%?YbhM1=r-7Xn421N|5?#ri$uV{M3ecd5y;ZJkO02o6)=EI}S7Sly13by<!pC7_~fs77ZJH
Hb%0zL-wV&FBduoRS=88lG@?h_Gt&&ZqbbZBR=uIgs51-1(jpLm;c6P4nskyx~q~*H81i=<~8E#6c84j6QE*b?lhS-Tu;NCG2#8X
%Gbq$MZ1F;Vs$wfeNz0Fn8%spgQp4rYvRsoPL2-_AXTR#EY>{ENPQ5$q%Ze^HK^7oCE@?A;UhptHpOI)ui}0_$K_2gdFTNLZ645p
7is-?ygXNOvPKJ3cJy`h7g(?yy@d8}JDQ-=h>L&6#kXy;85Su?)bWD{E&ZH^AsU(jKy4@CNyrW%CSW~w@*-fH*_~NzP>9=!1lQvK
iMecq>$HPl7NVWDkYps$mBK+vURBAH&1UqE2aAWo<~<P&4Bj6Z`k_)lcZEl9W-`=)Fm!72J;0!&p&W3xf=Er$BR&BS_v(8e<ln&^
P;NrJ?Q;V4%}FvP04VwGCAftgy~<L?R8<DyxtAkaCgz&v#t8}8RW2x;7cDjgddQj`GngSPU7^Z`&7(|kNmYaQpzu+{brgd0dA#fr
lx2}TX5oWWXuPxh;#W)-ut|%K7kdfK88R`b%GEfDl<D#2ieKp3D7-7K^BoR35x<(q`}N!$wp#Wh`Cq4cm8=Cy*k(3F1m{Gz^O(eV
OetGOx!KCLQlqXz39|zm{-_Aqe+yT$(nPEoMO;_xB{)D7nDaZ~IjPm$5xQ~_%?{t(G}Bt<uS)M$C7V6b2q51!l5jIA&-unW4qmo*
ZzDaO1mBU}q`$gA*k9jdh%ZRO`9F-uHW=$uuq87q(gs)WwnDa85xy-qh{q>9GE-p1PXS1G1o!_h(+rq!ejvY>p@YJf355qgRA07G
?ENCh=)V(fpZ94_W~A{v49d45s-WWr9~b;)v#o50dSJbDAj(h2z#p5&>41cVW5!U>L<Aq1@QG}wK7mb63N(ZA8COJ=>B8dV_tUfQ
1O1KW6eTjsi|&$$2aBbY(Pkv|c@a$@68{j6h>Q@2QQK#%eeUc5ALlc#?K5V+xa^tfJ*Q(HFMs`I(^w%{f{AR<`K<7SsjAJ1m-AmJ
{RL$!>P*(#>jq)wix@3AzRR1CRxPh;rSkyhi<+YR8?Ep7N$0%j-wgI+^_FTA3NPJIDiQ{|t+>2?6aC>!^FkVQxrdkCAF1R^I`kz?
Uh=9EI@!}vG%2>2N5Ok5*)!z*O*@*?5y~Ki`9t&aOvF*jryI7$Iv!Vi2Fy{_OLk!z0_*66dRv^5-`nT!n-9v;PiT?kDKqY0H-0}%
u5ib~u#~Xw-j6_eAnz5#yse-ArFxPql&ur-GY@zH+e9<qHi0$I6hUG11^vH4_|5s5X&8gckt76(EZ!dY$xg}T*#7GaS<WH1@dHTn
fqxjySZ27XGHo)r(!$vX&1sYI(zjB|Xu|KI&sMkSQWQH2YOag>Hm+}br#hun0gd-zv|XX(N{t^U6=9$*VAxM)i(e)wx~T+RZKF%6
D?GlVb05@iaIzt+GRN$95?h4ql3kbtmHdEZMG@x_Iq6a5`Y3L}8%V1QUP62;CnDHizbXPZX4j&5me6H9-v%iw#l$Vse%2GGKtOKd
{IRXrsYqB~M*YCrivJiX$JHb;%`!j0Nqb@|Zp<TKD(2`v&j(UG%40P9E;#bXQa{(WcVjmhJb1xRSIe46P&6WBvGtLk4>B3Gddu13
uCi8l0mbo4r3^x{+qO?r26pWR^<;55--51%of2RN%&#-t%T=?}5K7Pg{JDPM?qplAfY9Jt&7yy-Djy}bpXmP_pbbPJHtr4-cgg3v
QqrzdbX=RyMh>HX%kMw=ztidr*7|Uu0azf7vGJ~%W41e+7}oinBtno$G1w_?U$woiE@+?LZ+50SbDPjj>$Lvw)J`gugn2#*@jH&|
8|P!HvgJ#;oRZ6vjA*JM1;M$?zikSNK)m?BG%SMSqx=GF)z&x=dAh3u0A85p1~^+WL^B|c@^LUP<bgkDSscRvij#PC+WW7-d*viF
&>u^MXvey}KwFDw&_7wdeZlB;FwAK0n2LHMKgU;6E@03!%;0G#qx-UKS|!IXNtJkkqk1OKEeFomgc6u~#g`M$o~R$`*U<tE+m)%|
SFV~|R`OfFXyksccI`8TVM4S8n!jMG-|8xJlE&dcEVi$soUq&4W+$G3A-gG1yfK6U5rOY?EQM!;ECtkI#joynadl3L?G)F#P?|E~
5Ws;QYgWB2km0<UWplcXaNpzQvDOS+wJH~w_*8fg+SRFF8#JoU1O{)>w&Mv2MlD1l(=1;hNI81qrV*y~l&PA=E9_+$PWqCgsTQLQ
T?|e~KXy&+l5^#CKf*i(ZqL?x!d&bFYT8Kt9ii#;r{fc?DEG|4*%0er;r1d3A%~*+FtP4xUNn!vCLI{<*Mz}^JMCRi%0B+xN=5j>
fJ6NYUltYS&>{Djfq-`!g(Xl9=it@>{1>9Z=>ji#xSS&D4b6Yct!?#P`3><|HOmdh%28btg~1T6Dxh#(4q;m{C84J@vdMqHpyDGF
X$UN~^lY@$8UF~k^$Wc83SlX8$zM2}j<#y%y}<}q1o;8z1{o~UVQ+C^co{WrNjkY+B&v_K{%s|ZL!(JmEx|V^#%MX(S^-YYfJQ}K
^F7i!?-~1ykkZe%asHDD5<2iPeFyht3U#%AM$NA9*nK<PN(oj@!5vP7Kh)*mG$wJf-1A$kmuDriBOQ~aig!7U(RdXnJj^9b8wP;1
9OgvIh4Pi{=B)di=JnyR*a=H?avQt6axl|0;Y;--!#xx-5Wq=rXwD1c#po$?#I?LOeuMsmv{Ad8wG(0OC-MvDILqnuUQkEv6qs{5
#aZ6ZKt$Ltpv%hgCEZyLnuAlmbl~jAF`BmIP8L9l@ybKX(u*f8=eTI17n*~`$p{Qwx*flz{n{GROKG77g26`y_OD3e9d`vFRwjMH
|0D9Y5cSNb8LP%#RCUJ-{8VXssZp$*C@10c5bp9#XcXaN0Eb{6%F@(7{a3{iHf77nchU|5A65O!{HIKR(9>1*A@~YGP(OegB#r_Z
D58LcI|qs{LB4Dq4GFv4`;Kfpkr`!=Nk%!N9nKNKie{T%4|w%tRN4h=`|UN~ynTAswdb1>5M$tTH3RPof_sac6oHSK2~Q>>n_!Ip
l_+*!UkH^m+f%Q+!Fu&g+OPP(lK9-Ac3^7+_a~DMS<06@PabJ&#@)ls8nkq3-nkk&F33!$%+zck+=BSCW0gTbqfNYaZTlj`q(cdY
AF16|5{oSo)IZN`Zd@I&RUwO8j)R!Z`;lCk@*ClEue4wp*RERr=2O(I&BtUpfUzuop1iMp_+ho?Kj<RDh(ni!)ojAM=San=p@zQm
UriEm2yFI}vtqv3$Z9%ZMlRRKuBv6ms5yVPgA%>OA`xsWC76x-GUSQDG@;SD^>0TW-8B6n{ll|Z;H1EbhX*QRt<}x!FgKR13SJx8
zdlzyLF#q&*B+GVy}2YblS_lM*A^uFT5jC?waNsUewFOQXhbz!q?-@Gy4m)AhJL`DHHBmEXMRN{PM^Rm#foT0aa2|j{QUB?E4zkn
DVx7SrVVyumF2PliP>vVB}1XSL7YGB97dah4WQ_N6vAhBN4g;6+$6xKLFz-cuQI-Gc<z-|ukZR?z-ESw@xlJK#QIoL+(AiH)afl>
t8qNc=Ush7N6&WUrD$#^XXeB@#%upw((ZA`8%_;1KjjiKy07|MLMR1|l8FMnk|@mC&|79sDM0{yZv{dF6~)l@l1vKue}c90-pTj!
jbOMG&gjtB`bVd`ABYNny%#j!W;N5~l=DGZ0D!nph0Fle`gnBv>m_e+x_ClU^MrE?2w9mgtw}lxjgj9R>X?G!U4^0I$BBS^<5VTW
Jp#@ct89KR%b?#<f0^cd|FxE#UeoD#F~NB(FLTG1uD_yYMv`4e<xLd*2F4%UiWuH%a*qoFM%1Rd$S=TgO5ozvmj+-Dyz+l82<5JJ
nTAGf@TmM_*qo2Bkw0s*E1TC6r2?{d?qn@7;ok|qDz6qkhsU!QgxL9{U&mV>bU0@%M8U>w;fTi1Tu%W^Mybw?>M?V8HB0kh&NJKQ
zGf<KTiEmbHEY=usx^84i|_rZp!sV|r5`MLk8Y2`;|{{2Xdx;pLR%9}N&esB^xVFyraGq(eBmEoI@`V-Sc*`uU&%^GAr7RwPwV}5
u8uIy#CQaK;zm(WJV9h6!%FPFrW}p?eR;^7;z2>ie6?G*wBhH}WjG;W%zn&kE-1gwtKl~1b;HG3h=sVmanZU9Q<Yz;r*3`#C`n7s
u$ZfJj$rdcJD>HiJ0c3_ue8M_!BTAjl5R9*t4XjjS8nQdfyl&fd?=J%#8t&*5Cu}6$x3KT)3`1xrbJSGDo-DNr<6N6?hfDRA>Tl*
xzLpfWk+*ES8>75W|<PuyRkZ!T0{Cc-9@E~@#`jRkmoLR_lz?*yhLu}eM3KTBK{B!#B1Vx8<iAOvpn|HFfjtc(rzz5nSz7C-|dT5
;$1_423G~9Jdy-KgBsBjU3RRQKoVdTzxGE1*D7`{^eXh8sISmvfj*8UJUO?|jOT+Ben_2~fZ^qz)EmOyhfydD{k$MkYdjy=(Ry%D
sWx({qx#qyAB}1#e?{`Z)Zd3naUG~EYGyQg0B~~*h5?<Hu;&>uQ5k>p_tvXn3AH$dPH;h^1<e$bS>xr@a4_>pQ9zzzYf~vMg+0?M
h(|`@%p(KL7pnAW0H~VrhD!U3{D>Smy*rszSQ-XMcUk2n7B3O)1Qa@d_4q>Fqa#sr<Mx#mxfy$q#XbOgy6gQ4rl3)!CD<|0Ka0A@
nY``dQMpBqAIx7V8$Gmdv)pI>ArxiG$`Wp_Tx@DqEBju>DHD29LLc;)GbTDonPNCe;B(#r$LSc(=#oT0`|vq$2=4Vx*g};D4kDPn
z{5F0*yw~1)N*BZ8PvmNy+xK{h#Qb80GVru9vbWKj1Va#hH;4hgHLS9jfOxs22^Bp86ygU<mS9Tm(it;4i!&gTHwjVqXbRK&9G~S
M9(AJO}jqaQ<NHLBXrj1qrkmu1q#89+m%qSz>MdF45#sDOFsi&K%F&=37@W_9t}&|+Q$x;`Yr~_gQT^~V{!<DF(YT{8;b!hOba?}
5&dB)=r@h7BChh6)#uJ@W+S(eoZSRyuP+QI@PW<sj(*fL(EXz90I(G4M@+!Ph3C3OE4f}!xGL@T1TS#d>A&}!DY=jJ4)N33*7;?1
?Q+4w-|50_RYz%-UJap8#=xVQ?g2_)k?1?8_=UnhDK4&Pz<plw8%|r~E@I0{D@+CRaQhTy_n!>jkQdA)Ze35f_TRYa8qlF=Ng&@w
EE_1GpjtL>@nTIGV`?uP=Bt-)pt`ns6EhfC^uG8lCT&2{Juh_<a(@-NowIkqmGw>!)r49poHb1y7Qy>tzP0G>Z?UsPgG9<(!C39^
Ovb#I&lM2Lm=UGq0z18FXW5DmYHGxp9MEC&hJm&+A44UqQb>J`KJNBM(jg|5g?Pj9Ns;NPpldO1-(u&geo1ecmq?j`(u+T@Q}|Bj
?Q{<H!eRE$b99@jQxw2gQ0AhigKu{i1W!#ty4%HLd~9ufl$h43A|4{GDSyQBfR*pYQoRsYZeUptF>M$62atMkF5mEfMB6pYIa#Y=
KnR;a56Un}c!7jBx!RW+DV+k;r;Vn_j1*DN1GivqG)}shg}hi7VI4W@3I3@Y<f+yST`vmT`frZkuh-ym(MrbYY{Cng2cM+FVvt+_
PGjAuFlFxx=udpK-$fM2{DSP2*tzZgT}7D^iPalDF4x~tUaJ%Dw#j;-C5=cf9$opCd@mycmyjuQMMy{A4p_>hjFk$w)*W`HC;-em
>-Sx>TJH^?l~@(b)#uH>RHfsrp8-l))9tkQ!E6fI(uI)SHNn1?29g@3BJ&4M9e26)4sgoV0t$KUHxn~ypQus@6S@%K50^YZ1vk#j
As3;_v%zSB57n2Vb$R5U3KiSfgtn(|;Gowq^)A^Z&|Ajn7jw01TMtFPu~(Sge{oWq8|+f?DlIxrT`OT4-T(_LdP1AGbv12BJLWH?
;}`>j2wm~=ErBK7v^lepe8g|F#n5;MK9iXfc5BI8nXqxiKU|PU#>>qO5*V8N7nAKj$V>l7JeAIs75K#iL=0wj9RGbB_U4{eY=@77
tYqUZtfkc5&UQdoAZJQjfb|SsbXt9@5i3E_b-V+<)@*Ryy&VQ95F(oWO;x=8FnDj*{ap_$($gK#AYp2AG4ju$K25e?CsEPz*|MG%
u!4WlbU#AQ5BJq*M7q5F3McA(JBW@eLJyL2vzOK|)_<4E7jV`UfhRswQ{f0=?!x5H(;S#t6+WI7;?X6HgnfS_!Xx?Mfp%~$V;HE%
+2B?oLz>}EIc%+TgX}-T5B=O4Dy#+-EOyolW5wUcL^N%JWo~s7EaQ=~F6FP-A3uX$S1@%Xi;YO?Rx@^`rYw1&`FK+u$QyBaReZm-
KgGrNEl%SadRz0yv8N0dnT+{aw{w3AT1cbF7hS)@fR)9hqiReGMxW8)tR-=;k1E^Iz{YUne86vqDy-JJS;h!F%PktkU@}Je-m=si
43DTVzC-pNXkhvnYK8n;sj<5Gzt7f|;t}=?pKKATfS&)0uTh%{cvt8#c|9i{6mLqk`4k5f#9aXkQ*)xoIO-EUJD8)a4@7T3T65B2
!oEEYQ&S&nVMNm3<&s7w1S@+)dj^!vvuNUoT;92SQoq4ka=bHGeFrZP8oc_>q2lppcC~hiv+-R+UKiI8a-6qNkXSh*F!#q)=&W9C
){-e`U(>C?LZNN<gCo$#`3d*&uzF2Qry30%F_YdHNp`g9SdW0Q#F_I=eslUMexptEK4w%GaJ9#g#eb36r@8VfR)HPcjyTf`+56LC
b?bLUH9~{y+0zXXlx5|V6}Yq8=G56aU^-?vO&wIP>>LYw-b4#u)^Gj(G=Q!O(R&bx-d*e&b$HbEN}pa<kHt|`p6#aO($p0K*CqJA
hH()i5;0q&AA3%stn_Mv01gwS11=ayaPw5yhCu-)0f%{({Iu@Fu`#HDurP2ULe?XzTNCfdFOS}}qg{gHqk9aC%bjmdQduAIqUb4?
W#1C{y#56nZ_7lC6LyvsZ+Mjg>Mm;HHU$4fzgn-)nE86tXZXzlVTRL>IQIB_y4uxXv3TL9R<flk^AwM~)pZN&qjO{{m)p(8#OV2|
<e>23Dm7c}8jD-XxK^JJ&>o<Q;pPH{TrC#`?loRc#{FDtx!0&NQx<2L$~Q~{Wzuby2!OgXfXQVd{=IF8fn0|tSM>=$?Jv`FZrguj
k=4XV12bqjT~*eVG621K<zT}+T@PcB(0C#<xW5A9H&wQp9`-<96qpoH(d3oc9YIW&1yt#~S=ZSWCQS2Uw0xsl>oq`a0_izeMlR14
qNFJ@P`Lg$#<5C77=dBb#GltqS_G2r2Nx?$GJAU%V=s+VT|s&Havv^oO&;cl`+vJ~>%r3Zr9Pe-ZP>6jUsf)vs~hv-aS&=FuqZe(
&ooEJg;@16uP<P&UC|M1nMDrIyxzh0cZAtpF9`Ej?K=@nN=os|h`Zn&TX1S?$BnMqR&M@9sdO<9F#!fInKu^v>o0%PL*!59o-e{d
<scTRareVFYVk|Gypb-*N2W_e6{mGy;xmM{i(kXhn*$V=u6Zb!p!~ouE9oS$y4l=Fd^Tk23b5(JK2qq}66KIzm{Z7&f<c+nER{#r
dK8DtFi#iv@*O4eS35*p(}JF|oo4R;#*2NrF@(XPaDUCsHs)!K5r5CFF+8=9&;XO_{FkxGQ5Me0jzT?_t%%Qg>O!#-4DJ25tJpN5
X8G?jkp@aumf?4C5Hb2G=jp$-+}xo_b^)$=CL)sBej#9)bUa5nzeS^m<Nh#?VIatV#zJ>E7baK`8u&vXuN+vq-$nLojRIHA4+DSS
_ltFBE<pG*Qq{&kPqd%`T3bT6bB50G!j^4N0y>l}0-?k5=X?LtyJ3PV<t>103n!E1MmMWBQtvp{PPqy4voB_cqUQPP039?Q>SfaB
UFk!z^oZckUNOoVjG(Wes1Qd-OE)6!rG-_Y5?`O#d{XrD^^)5EV+|QAzVmCm;J&b9geBF9>)02onB$Que-xug0<<%wPVaj#uAvHj
{>Sz2)77nlIb<6&_#)F+N^hJzDLAySOb{dOT`1xLB_8hX_T+-BD^ycsf?XtMSdFin9u}|>$FA-s(8d+XbBMO=S24mcEs=Jcy-sL!
?bP!Aj(iC72PjaG6q`5Sxa<>8j33vL1{#f~3AE2s410x!F62#<u32Cbem9u(bXz_ZHd5KKwIy60{-zE{B^%U(^f~jP6BJlEFyNEh
EX<}snOC+bmOGyH*A@)bITc>vH}pFwYtAb$cDTh95c;H)W<{31|NKR5o#WzL`(n=K0)mhB8`Ong$49Gmba1w?zNF*Ch=+nBWNvm>
+|N~V>lBT2a+Q*9sT>6E_MoZd^!%!fQj1Jcnpj+pP5)=HeXAslF^@gjSr|O5)UoTH(c;GhYNRO+uy1}CutXX?kYpvo4|KCJ-P%61
#QG`Rb$qfH@&ocquqJ<S*9hRB3K)0epE>~d(g-iP#dC+%WuxM4+&_fiD;n&N8_Vxs(a1%0bZpOEGnGhaKlLD^i6QAvmrYo)d2gi~
0O*7>Pbz_d$IWOBpsAqz<jW;`33-Zy>}xWIZ6@6LB>yjt984rFeu#5-f|90mvH9Y?u()hK_r>|OA?V@SoqbkHIOwARh|&Mx%vrDN
4Q60~0lbjfct{dBcjiG_G*b~IOh~k84ErZHCv^cg5TrMUjM45`XQeB18MEnG3~WPm-}U9`iM@=%mN$Zjqc;fR1XH!ke-MMNV|e>Z
@K8h1aczTmZEuI5LVfYwiIJ9N7`;H~kIs8qHxkNQCCQV=%FAcrDNxw!eS|ILiTP$Cqh|FmsqX!0#8iZJ^mcz*@|aPSNN)0YC#UbZ
67nRUQ`QQ*cG<U`P&%-SatDLFen$rAv*T`uBaGtgE>}(qe_YW_Y&MfacJ*;5T@|XU*VD<j&9Or~%sDH<Mo1k4^Ld$O0M(Dvfeo~K
*G1p<?6^}C<0HVE{cc!Oz8xc<;_;3Bfvx-G&%%6j<|jFKGo;~iF~umBAxZ*MRkkc=GI*Bk@?gjTFJ>n;mNQtTSLo_6o`wFkf)Q|Y
;#h|}A@a3FGewCUy&p+E1~RXSY;9rx0-h6v<Fe{^kYDC`*Z--N>Iv2Jk?^GN!5(H2+EZurkpEV`b5>6(x}u?MJ$#gulnCGSLa|TC
sR!1kb8E7=FaCxrd3zaVB(kW$l`C>Y$0#OuEW4J?ij$RF1o=ezH_MO<g?Vrt=TMDtCaXG@bMpYD#UJoF0)}QfBN)4`bhb9v;j<i+
lfWwPIo%o*aR)-Y==S>`80jcVDnLs>J{}k@KIDI6XtOcD#XLq^Fru5!?w&FHT`MH9nwu~_+!C)w2q!iQkB1U8RuH^YfG!$eT9KKo
P-^s3^BgtTX5MQ3<X7LU8uFySL}e81N!a*0Qwl(=#o`n|o!5jgCjJ>^EvD_ImBf=;)4o{=UE}^}=V)$#VpD7xSb?E#lEEf2o#E?h
Am&wm(?whG#-gi(UwY24YO6+W0Z=)H5F$#tHp&Zx`^bzhSAUGp!6GOU*o<{RD%|_8uGKW=A6-)hT5lvj*IDOh+ZnA{;N`X-yzm0B
@k4fqXgWZ8Su*BLzTiaQGE2WlvD#jE+A?41)J203DpW<%aZUz}_fdjdU_pN`Af)vt5s){R<v1|UZt+I|R=d0-&Tx+#e8UN(q#fm5
Fkv-I3E-4E0(hQ$RF^}ZA`->dw#P4a@bVSXwGMn03j`SPB9^0bPns_goGYs~nr3+<6&an{9~x<sY5eZv4j}~wZ4K&`iy@B}S}QBI
PEqybkAiKRjr)e$#evQlyUICY7vYozLQvoD{W)`PzRU5@P{Q3`nY_(IRt-%Vf~w((6ZB`9wo~w^eyY*N5{B?7F7Xrj_6$CZ0DUBT
2+m3PpvyN7CuOcv45PhhDuQltru((Q%RZJtXk9tjHIo5h`buhwG5D7$N2}FJ2cxi<Xdxb1^Y3t(Of}D5eV`5XMvLPMMZpuQOH)IQ
vRc*NRWtT3?6PIbof)$o6C0^^Mw+orr$c>=3q=B^z?ri|mQhB+z5;C{s)|+KM~z;6&`E`4X-eIts;&3KE_OvcEliW)7}Gn@?(~Ah
(zbNBjasP(&#vY!FSDYV5bLYR$(FWPKpZg8O{{P6aG{kNus4ev2g!!Tw^E$7%RM2ku#Ib>)NjdHR{d^1Ni!=yV^jheu?m3sQ22Fg
h95r#2e<?}G$pvhcygh_r6u9Sy&XL8%B#n^t*SQf^uH;9tTvNH@Y8I<#v)yMRWn>^SOLt9*$cQ+>0=k<mXi!RXmhDK=^%EuCoZUp
Cb}VrenP)asYYw*ThALd#>%3f(y;fv>L5e?@L5q5!RiuIog0!pi{h-yCHx4bR>KKFai1atfSsvHxtsw*)$tqR05;n8-B<mt-~ba6
OAxe}FzHf|y&!&2;wrrEseiElggYA^HTcQ6PrF_XS*y7iEXl)_AH81~xG@?=bLWA<XqZksyZ$tb*e{Lr{&My?3kh|M=h>iGnIc`>
Nn@CWnLDCIKLy?7DX8?f1ulH!CPf)Q<><aW%x>&F4V=W2IDA=*`%#Db+eLOYRN28Xz2%u+h_H7t*^@i$p}|eI5hK#r7>zt2_^wwv
+jY|(nyq5qdcr?+nxLb#_vN5GgF9d`4RheOe92bdrvrqiL<i{RWdXz0KO)Mnl26v$GIlGyIKP~(Jdwtb&6RWwjA6&k6G+FjuXD~`
&$sij3ZI`t_WL&mRg|R0(|WzWxikZZoBh&I(6^z=LfgJwFo)t4@hd()U3{0ipm0&T33mQa7zX(8JN-8P*+=$8w_nu>q!0HenQoa-
JaoQb52|89!ux(hBAUwioHQ``+kUo>6F2pBQ{h;%6#$HV#!@%W-6ib?Wf^UZ6sn7J`*Kt~FK|;!a!b5^MG~Vqmr)3BozWeifyUrF
QBn0WxhE9T7_B!Mo50nO4@w;37CAG$kIHO>hfPeLQo8>|gi%J+&q!XdYM(Ui`1qdQZ1TB3Vi6npLvuroV!@M9hrheaYL_PysI!PR
nSGB|5w+h3W?5UUuSXRB)xJB+3@F!3Xq(|EZS-vkA%oh~X|Q8TY4k4FOrkKw<1tGxxA)!}`DZm}f#1B42!)vHH1o-oqp%owmE5zL
Qx+e}ufYD1a9m0tjQVQ*8KETCEyEAG!a){m{hP>dzu0#}Lea}3I;`tv4u9lGqQJ#0ng)-eZBpkitO|BtXRpVHdAcaRG|?&D(Si{)
s%7u1GoMA`?vSmOwln<X(ihe}gx3D`hb=5{cwQy8Yiw8B6EEZ8n-eMn_dg2(KwxiEYDC~CjqeH1StP>t!Px)@j?`$bo=~17KW0yJ
nDIR)=Xr4i(pFKHelx(e?v)E97g;DyhGi5_{{Aw$20TtWE5C=s@!75r7w6Jr8JGp2Zi`<f58wVM^BG%k1dXzYVc(G<SUqX;8TG+q
r+AGq&z<&G+|5EY$t49}N`z!(nKPj}Qjr+gYE5clsn2eag!*<FzqVdh+%E@8RJ5e~7a#KM->^T7qREY4RwJdQiq9otXXOH<30BK2
d<zmfA8Qu~OP*O^ik~uHpOBQsluBi($kdB50)x<E=Et_0(<*{M>&h=l5gx{T4jgV5&}hbA!K@ZX)!^Ojf;e^vJD!*ssAMvC@N2bN
PyO^OPLr0DL3lTgF0MbMdrulJ9mi#%B1{=De4MwIBPtC_xIoyg=TjTX(`Z52_k-1)kVl+)VP|gDQT3Y4l8&){XxSRH-gIU4vA$ol
)U>}&<|jeaHW8@xUasQAeyD>+u>ESLbiN(14ARi@Q&ctfHuC<;lp(@D-#<}}(ANJqmE|5nsIW+t4!jx!G-yC^GMR*-DeK_Q=(&Zm
f<ne=C_{I0qH3v&!icnuG0<<M^<np_zX>%Sm)m>Ebxm&?`$6~RfldJMd7QFG7O~eSd<{n$Izt1?UF)Oy%D$7d0=RaN;=DXpbu<Om
EQ{;Xp^_qo#3f{I`16?bHh?sAxT!L+hf02)R&kOVCHZGOo4~0=77vdzJp%-BSiL!N_nh?@*-0L$w8}mKTE4)I%nm4`mqYb+d8mwF
mQ2jHYA4fEWk||!i;o>glr8|ac?Tixek2NerwEz3Kt_0CzYbX?8$MNQ(!k97V*1E%Ho?rz!ch_BDaDz#*Rz(Im$>wYEph56w4^-i
(MoL}8ek|bQ)mfNfzD2`Ho-;BiHy^3`aa_hcQ>Nnq5AmiaXn5%)G(38A=iwy{+LB3@?-tU>+Me~CyZG8vsQ^xZ0bVn=DmXkY6M8f
Czw9LjJ8DaUW`>2@HREC0>u>QWJ*aPNS5(;72=AZK-{7;a*WlhFloAN0PR;-GB-vTQ4SM~;7x*M_B4mn<S??A`H|eAo9@p1^7AsC
JGnTe8Rrqw<)3egse-&m*TN^Fz|g`%lp(0^y(f*9y?p8*>cQ^IbJBN;q5_Yq3NB>u(Yo%@+Y^$I?%<oz1`MKC2w!Y6%!)q-W0VyS
x}^9N69yf6iyQ9}&WOJflNEJ<@*v2zg~bvn_2FzXecLdn{XGF0_+3U!N%#s0N4m2&w6enlwJ6wW)Bre&g8NC`Fm2#!k^vUMsl344
7;fAPKRv^S9y~@4s*4pwi0F=yAaPyDDO$Wa&%rhpoRP?|?Q?&pf$^@-eLhKPiLpl{7eQh0Yn2UCKuARE8iTJ33mPH!MV`5AKUoO&
G0xsf^;R0J@<Xd4X=-h!-Us`L-Dyq*S|!m;PK16tq2%`u4TmzfUO`Qq9g!4nO*-`D|0?MIq*4jAa0|U)yrnKUuz<c4tpMeh5BW_e
4niHOqU0mxst@-B(cKcQ8Tp077%>|{>uc`y=P|B2RbRsPsE7j~_s!NPrYIj$+b=r!fv>u9X%2l?2OXmJm}L*iDZ=d>X;Igh)S8}P
&Bb4Tm6lUg)_xZ6p9|;0H8u*T6wwUbMi!CCPv)KJ@XQ-#v?K*;J9}@!+VJp35?|_@_G=mTkCBwQ3yCLeoWf|x;o$tOAx@%ms*@2S
rp>mYnGotf^_52Xdn^|-L=II|2dTNk(#s_Z&CnFFT)|M)O!gTRdX0y|`G6YD>*7bhU}l>oa_UId0FM~3%-29|f8Daca6GQEKm}L3
u8~R>Csbz6lvT}*wZTN7v22VWQ=eqk)VkbO2{<Rg`aK^LYOcD>yfMHJ3T0}Q6gAM}zbE|j)VDNmN2(us!)51nqd@V==Z>X(JYs4U
XZsUIrjU<YZ^{_`os9I3P-231kwPVzJ4wu&BO>DR&B<w4FeK;(DIbO;kO;n>rpsO%Z-%jSAu4T7QAof%(R3vn@<=#G6gaD;h?K~`
08VABeXto&XtZmYf{$^r024F7nHOIfbk5a*2uWZWcM7SWv4Bch$Sp)O4gh^z-1an#bWCvZ?NHIAt#jk<t@DMt`IJR<;~Irvc>0=m
j)ysEK-l&YjeV2|bBOEDqLKVtt0ioi^%7=cDjX4y9F)uLe871`YF}zjNp(MTVa*!!ap7aiO{{Z+b*=Rxegz82WVRC`HD0{D#3&ee
(qg@Ei5nW}41uoa6BHlW(-tN1Y`X|$v3*+gHlTmDB~ND+o8^o#FDj$g&R7g~Vf^0Vnph0ueNpk>OCFM6$Z_7>Z43Zp!ApgNmE1~T
79US>5r3MZR2_f}W+RO^K(NTnbV-E6X-YXp<~0DA1YGD4aEa1>NsA8mVnMN_)S9<t;Q;7LMsvzT1a&4|`$Q$Ou`i3auio^P(uK~f
gB0XcEOp&0P#ykg?0M)VqxwAVScAi#J3nlIZh|<cV7zyUs>Fp9PPvx_c6H?~$Om=+7+cQ_Vhu-NxS9vR#1^GQWoJC3%Ia_BHk~ac
w|^_PDM7%zz4t`3aPD*-Xt2Gsp;`{CjZEkq9Vw2PIxn0KQ-8&E^ov=6q9?SMW^hnU@eT;CP>8_wXfRer%+DND8ZG>~n_F$;I`JFk
Xo(~+@$%?dCyakztfy(=^($XSXy3e35pNu@UQ^5*=0~~H$46qcY$<X7K){3O<;LkHvu45hv#CkOB1mkoQCC7Nlp|}!?z6^fNQOY?
5SL9Ed9uz|f*4Ob?2&U}<&gQ2;2}==mDdj#<KpmvRWdQ)Y91cixqj)1U|n8_SEJ%!_-@Kg>LW_LMdZbU7+WEkGe;k^M0;ev8;XlC
_3_8LMrTP!vtov?$95QGed2rSbIGXTjpDSd%m@mU>#7Hi)nCTdfAt}#Z21XqBl2#rXTWZV=C_&8b%FH6BE3a&BEqe7sYBB&drV$>
ahZ@i0n#C5A$1Wgn<aLMp?7vnvZ>*l_2;OWl>|T?_a~?4^I7c$MMK@=^1+EsA?;?o-p?>I%H-Dsax8z2({;;g1=g}`y!-1}!8^=c
-O|=`<wd$$fPddfI-|MCd@4TJ&3)}1U;sqY?<S2%0qxdX6G>!ZmQ1GTP%neQ)mtx}@wKZG!Vs36hHuO^K|l3nDr-b_`{+&2F28lz
n_tPH5}_S=9N?njhdU*~XjHZb1}eD91cvY4XWlUV3P?L_r&JT|eZmxS>l$(M5?!>eVM4!`FRvq^mPKNaW3Y8_<uniZukC8k6@alK
i*IKkck)Ep!1IJQ43$dzMzNQ8i`+c7+CiWe?qn<GQN|h^$g0~n2$VXqz$d*8n8_VL_U1>a>z$^)7|NJ%^>xD~!aJDu8{Cf;$vdf!
PHZs{9$p~!>CjMzskg$P8${8k9l-v>8${Giu1fhv{ocIBYbvNJBVEZ}KX{GLM-nKvbJ)ni1|nUmZG3VSNxtPfFrPw&oPg7<U?<iP
i5DC((ekBu%N(iBsqhw<GRqBcdw{Q;@6-dI_iU>R=5=2oth6gX4JaJ?d`th)tbG8U5$0&|2ikRd6%f>`2$5vZt8VG0%A}XDx8|nr
FbU!csNkMbZ_1WSqei*1UMw5M@N4l-varJu3dJ|jBt_4vsbj3=j=1!^U&*xPcbL%CbTBJU<)t>n-!@KJ@A=mfp%yW55S+WP1x>`R
m^O-D;PgeF(WQW_OQg6;HExkE@h)a11o+?H{tL4d$c2Q-%1okp3hQ6S<YdFbICI98B<`~aVdzsm(<5G~zfmq+QWw`LsiQRkRM`ah
X;cTve;{ZEwCe3^PuC<3gf4wGGnFLIL~UZHx!$ztC<l+aqvjE1^8OKPTd4VBABxOjDX5(Jfg|6?zfvu>Wu$t0X)ZLi1Piw`)Ib7?
np^;!Ode>2HOFhaMfgF|w7RvosVis2pOIYy95LLv?%HcdU$$5RzC+>;Z6jZ{;HmReVOP&*yFAZYCB8!kdyF=qc0U<2FAgvi-zTt!
bsuK&y5C89I;Z*Me|{Q5wq^o1MP!ucOB%;_7_CDdhT+qxTe?qU>IGF2U~YLqc?>BZ`Uue`^p%9Cr?Cj6dCrtpcL-HI2^^HCk-dvZ
x_`2Oe<mhcG(=sJNKaLts|%|GoWyn!_-uur{iwbat5D<V_EzD8^1~33F`)5dyTi}U@BKC)8JjNX_4bCG{Pz0PkP4L&(G$zL83Hj(
1gs*pot^L~>10Hu*G#4m7NC%a8{hi^tX>H=ouNX{$;*{-eAa|X_}W|4YJerEJM+#2_YKlpxDr&pynZ9S>5f$>k%bRp+Fn-&g_eF)
vvx}(hchz<0zGwV&a-f2)ho&Zy1<usk76f`p&#k{LShQR@FY_MdaUu^Ysf%uKOx9<*_AsRi%Yq&!7uI%HE^I+jEQn8=5yCV29&`|
?}M=%9t(sJ4cjjHdA&7BN>+G&OT5{pH#wbQPXs-=ri7Mrl8Xfac)O(bju%1xK$WNC-B{~HNN}yPE^o9a#(cvr0T!%~@U?qlqz=mM
tK+v(YPsyTBF`MZ`?FAVd?2=Mbs_LUK$>77CE#IMYT4WuTLY}?x3)B2ai&5d_sCv?k%z?k$p}yEd(Yz)-x9!Hs}LXI4+izI5tfMl
eh?m&FDeK51{!L@BRuI;=OqLLZ{W+2)2KuO)E^S2v^28`nh?_P3TkT;0?V#w2-QXp<if9Npx2&q8k3zal!@6Vu}FP)9mN|h__o^4
tD|WP)+)X+cd+#Vn;PMsA|M}|rTUudm<vl=4F|!jQ3D1nd#UqN#f<_h2_*6M6-n<s?lSlZPSwOfE_aRSTSnEQs{!i%|JfU^k1d2I
w8S+;X!6FNXS{nIgVrVDSoq=^u6|dvqd>u<dfC?Q*!|G4pW8<S<9sbN_xQac#X35*L!|yGt6IL)liGIoqQs_CnLDS7;F1LwNyHGT
S~ZOOiKtfX`7sI9_5)nCen}~pXtWr*-ICEYwtv0=<YOk1E>3M9-tx4OJFU$7AUr(vz^s5<(^Yk@>m*Mu(YYZrr1rZrRhpF~i2|Ks
kUBH6xlS-`s#Wz_H*zBfhVCKQd1x`@_hStsPOqtZ%TuHRwF8n3#zrvY>%WJxBglKU1#;q5Fe?Z97GYZ^gu&<)$Y_Xv@^6posHR;b
DWlLjtN6~mYk_tKpiP(`@&1W`ddpDud&fwk)u}B(0tO~O9G|%Bl?uH-ti-TzUUnO&aoZEhnZc-N|Hy2A8ooN*K$-t6y*rn5IX!$(
d8|p-uSEF=8_2=2pJwN0y24_wm7nbUBkSfIV%QenssdIuQ6Kn;*0I^aVrS4tb@%p{ZJ21{mJ(c#kOv<)$2AglAFg+f9e!q_OOYDu
fJIgMJJ-TJAKm``_i)Cv)--}TobOS`G9V@_!L+%n{LP?|J^KRB3?UXsM!vqIG5^0<ikj#iqMa4c+<HZu|B`LL=1W8S_h}9FhOHI`
0o*);@cq;c+6rD{brlT8R1R<Q?r<R;tD48kZl0L$fEv3S7v{uL+`NS1&9<`}tR3{QxKf{aTi1$&czy8^WPXLA#-RbBOcdX<sF2b=
i4IdefkWV6nIIkFI-8Mt=<6NXrvzjV%JB`4_(52vnX|qH4)boBguQnHKVXowr-9DI-DfGFd;DTSemC3yo(AvNmFTk$9^gyMKrt%4
7CXzeEPTp_<y%RY3|cica3Ov$Qo_}de*H4MV`-X}0Qr{)rp$|h`Hf9&Hfe-^5XFqzA`ye>XN}L(MUAD>SjfJRE4{L>U>`t{udDY7
s=F1gu)I?7Rl2nnJ(m)UGCG(4XCMS6HjW2mV2|)Y?1kF)IS!J~80yri=SlV>Qjtf%sT5>U0Yz-bx;NnY-|w5H%f8tiXhN$crEH_8
dbjmYS6{#rBt5~h=;)lZ<vhC;kzxMl6tA+;W-!erGewa1KZ`egnj8P3;;a!C;qeAd`U#{!6P)+iONVtMQj{_Omk>KQ`#=qQ3H0Gc
@Z6AEpKRL~98?TdC~`v5;FPN<nsRm%jMi9yk%WHvzBG^>zDhRV5tDCi2jrZ+JFF6Na#|chvuhWQF9-m_cjko3i2wBwEY8A^mu}uH
?E+x@2v7p_!p0rMK6)haZetP^VAZ6!OxR3<tgQ^Z7qWQhXv~xIEt3rzUNH(YgbZB0s$+vTJ?)r9wXT{dKJaiCdUjxZS&P$sp1os%
`<JtoKGa%?(vhG6=AtjL9v%3wCsh(M40t98Q3~Efl}6YYYA1wgrvG<nLsu>DSm?CPri>94yr#+>e8onrp@vGQNaw%hAi?$;=Kkfh
DepcwE)}x5NyaifM-R610(8XJ!hfCn-)Ue(t4ksRV=jNYg{2!`&{4>rHuTUqhmc3c@Y90)yTIE4G*@7q7`g%GVD_Yagj?q5kFR#<
t=?dN$Dv8-G_<JC*KSe%R8Xt&mC*^;-Dr#|2Swx-Z>W~>E&i{x*^MqGJYDb|*?8H6>Rm;uo5mpkn{?;ECJYR)yM;m&X}iBV9jE9J
=XWk}zn$mtDFRLrf1G2@XXq|7iz5zj{EJ?@tlQHJ=Ruy<T`+i%FK(9^AIiY*d>asNdw&{A{mJIQ>Cdvy+E{2c#Hg3sWV!{0keS*D
c#IgbyA^6)N02d<QH`txwrA^81igFjUU<|KaNI3xgKn7Sw-CG)w`s3;u~@Lq0nmw7f@Q04-zwPeHY1X-aDOk6_PYu4H5pUxtc(JG
y^RUOJGEgC_!x?_Gq1DGsvJs@XIKv0SlusOSAcQl{Tti-gLkS&-?=ZUF`XC|!ilUuRF+$pZS6|Q()uNOT)#u@uQh7(E7nQp=F;;S
yOnNDmUo{w(K6j4j2ctLQwFJ5c_#<K=HO~;=^a*VT;Qd1vhf+=4PuuYP1>hS-+mz`x|vj5Ih;Bgb$?L=1h2uCC#zJ5l88-adfOr9
iTMtziI&+@VM4&%Evy_5m6;q<_J=XiD{iGEI9cm4_dCf(sZi~Oc{ZK6UP|>5d4YbYb0kxBzIr<%bQ~PbkW3yZ1Y_ostXG9hb{z-!
!%(<KS&9w?kba@GB&9LoH=elX?g;Df6#?JzLxL!_x#fq(;4Rb`!xwu;E-<}U*^v;-*`0E*l#LR2;FmEyj}-)=C(-kE<1dfEn34cN
QN`2VS(enP>h}mLvaJNaC)batpi#5`XW5HSVoRDfUcEe-F4yv=?>ssP;*zo#?-!>9QC&I3M45evN8^MF2<CO=eq`rLNW3z$$`XuR
eDyb-vlBN_jY{+1V27~rX%IB6zw;w^pqsL`vwns}(3q5i4+g9G)SC*W-7TE#+t|iD@P(1>^RgP`(NEd!6^AQn*1pcVenMzQ8R-+Y
7k;Pd7n>~IMwZTIk=us%l{CG2OeuBa#eu1s<7lp$wl5%Q)Ox!>2HG#FIqf0Y`kXjEi#5I^`25zu(JfCjV2`sxC&D6j8qfsA`+EeO
+%5>&eyo{MXvJUBQtX(w2U|*akTMZ8%^5B_ec+jw@_AzNHnb8u01tS2DCf<eEz1#7%>-a!K^H5p_O6=nMHn5-D)kcyH3i5AwRGrM
Ir6j`-EUEtCSKGem$^_Pe~UMZUUBf^?pY{O%nO9D_zBIe>QKQ;fq5XU1*&B#6-mOmjb`mX@6S8mi#ARxQ6pr0c);TH`2aRp3h6^h
K(IdyT=$Nsue?Boh(eh>#cG@3S^v{N<^JZg4Sd*6paYT7`>xMm`Qyii>=f*vUBZ1eHjV)3;RUuF&ztzXHDw`E&9no|EM4@&oaA_z
>t+YDj?jC2kwt@`L=uQvckK)pgXp#>7a!v&$)E><Q2(5po(Rt<Q(I14FOZjZ6f!@6lazZ+i=Ji2P)H>Yz{X$}R=gyrzvq#*o_pu#
Br{=ot`$l#RdjFizSRj5+BT1;UyiN~D?rK6TyD>h)Y>|kmsqjFQn5SPLR7(^m-j>X1Zk0NYTf-Suk-+_P77K5(D&>r&W-;rlxS?_
yQvl<@K{U#t_h-yf5c-cE*k#N_HELlLLOA<>Gfd8>k>0lwnF8mSgG|kq1^5H#K<W+wrpaD)2jvn-3C<AGdTByK?j~DZZ?g@G9n<S
HuN(NS{X^975#Dr7rn1{mVeM?d~TF~*H&R=96)E()9D0b;4GMcyKA{=I2ngo$ff=GG)AHvm$4lb4%g@hB~5(TDoCkk<t3n}ce~g~
?M8BS0?J?nVu)DlDN5!J9m|5gxFb7^=aG;6_c|iB|E4=yDKp33^9i2<(Cd)cN08KJ3|VnI#)6gSiYe#C&Un;({*wis<(`VBpx_(m
3{A6Fq);j!X*)cjnRP+Glw7oOkj~-NH{C9ME#^{{z%|66GG_vL43RuC`9QX=Bv$mQ=u}@Ct@lA2+DJfbRkLsI{hAP*`E-3~4$HPG
(!#$W(*!hA7!`_uTX}AKf8`Hv$Hf97K9@UsfJ2R$O!Nde-6^f`U}*qLjrYgRvATdBjdto9`XouoFu9*vO3Hyuma%FzFm`80E0B<>
S=y1pO4KQh={#o#dv2DdZaD&6E2UbGeLLGKQiHhsz|RZhUD(6xoSC{)!YZE^t`?=9ej#4e1oy(ks{sCZczNWkm+LAVybqsjc4kxL
bIn7$E;GgVHF*ls0Ky*^rqLJF!+s)d?vB7H?p%G%11-u)!FH@98}JTAdU2j|3a3lb$MM{>LB7{x*;^@*<bX~Eg3wmS0>Ae^c&e+e
eT=A)jn;Xb;PBKSf8til9t`sHW1pr<9Fd~N8e|*cfBfUL?BO1zkP=nm91}BsJ=q7YLQDEMJ$0xa<I&EHr=O$vP$?9i%t8Ed8j*84
pE_%~^?p**=bq3WdzpOhdG#{!rM}%cVoA(86MR=IJ$orH!J*1djD`Ou&CmI+b(FPNSC?RZ3aHKKHlBCUq6gmKbN}KmY=oV&GU%x=
)*&%hVs20=NgCDfm}G}_-D0_f5q*4T{j{2F1gMWG!V=tbi<eAj#vxr|uQ`q1iy|6kw4)Z>U$U;8efLkp{tm%);$?AMWU}Ex`iP2*
u>z45Diy3w*4`SicP6U&q>9n+MoqhSDZuREP8iESW1kve&dwjmf!~@$HOZ0wljWPSA<9Lue3XwJm}<O$mF6YDf?I1(Qpd{o))5N5
Lpu4SqvU#+$Di?_sPvF!Y|a#~ne3-2;Y|aG@|89r`0jAt7BepW?HN<yG+S=FG2~ef8cK68u#j(#;HIKW56S3^0zj41XM`DqId#x^
i#Yw&KlZk<U1z%#0@afh^A)!t?SszT+XyGVedln3(x3LjuAN5M{IPlKvP}Oh3}|{RgJk}ow#&P3r0?<k$a59^G@-5tr_#)$h8`;N
fgCD}p)qxZm1n|!m`*)F%z;q&*6npx^T-A;rg}<zVe*q~Wqa<dQX#88kO|QNo_S`4RksqSXo!MFp<xfJbk@#{AbkkOa&9KA{tuc3
%%z6?&GKGqVRcc^o>b?gbi2=23MQ1Pj;*D4aMwKLM#a|3o4~P`7&*l+cFlT6{-80FS)wQ$%a+alz5M$%E*Xrv^B*H}F{begX?UKz
3w!fo<-@2EZ{&@@OA#gA-$8$&SkRW}l><#pxwt38kDooRJ#JK|UDD%9a3nrH#S%h01UPS3@G75_$}|696sxO2t(*a2U0wTzrXx$@
+sThm<61wa%IQh;@qNG-0O!)#(b^k|b?PtbihyGA-zZiPLri$Q*^(5hA-3?21@zlcpj{2KsdnhlY<{_$BukA1G^qQ03f>}=K{jc_
aOJ8qg11GQg@|csqGk82R<3ztt-?qJ<|p*%6`mMG4^-;jO-0pta-DX+R06VsQ*`bby*Q8!yxRy;|LPG3Nw0f2vZ)?+S98fh0F)`l
121X8$EDQQiHcn>6QtY$Eh!F^HMsrePcpB;2piyEW7I24d&Ff+&5S8cUfMO~m(|*^1BTL+4HL07GTu(4XKyFmfJ%zE#(of?eIS=>
>)9yraScxREzxYw>7r@bX30se+=1yu622Lo(ThB?kL(X*9=I+O%6=CR=YJg3Gckso0YDUc#Ou!U;q``cRU?`SVaQpQG$~(#<>YYN
CGTMK=cYgS!3($an*v0PM{@%Yn5>%zWZFhFKq;pF_{H=0{#RGk*mcdqCtE5wZ|N1*#G2&=0c<Mnx7*r>756Um)xK?Eo<j*3cFmAw
;Vblw9%piFc77C_rur@>CEwvTgj8pa0a=q#u^OV$4~;t<z^%i^P-Bk^=x?cP(lqIEZjUS0bhURY5PTwX8TIrrdPF%|fi!}=ZeDT_
cK|v00d)7tcO};5Vx_aManHbxc&BtVtV%0O0G+t~PqmPS@2xu0-}OnTz?exo^|V9kp3MYjjUHd6fD{Mv<@QGL)GLThvJI!P21bh}
+|MrBn437u0h#HaYkai?t}k-B0;4%r)ILyPh<Idr?`EH0j==;OBauGm;7ig5BX8&Yu&a9C8M&28!wF==k6xX{!WIJlf)t^{_~b1<
XZRC3?Q(J(<WEfa8u32SPF_t(NeDxQ_>6hdV5ctNtkV@=_?9@i%m4{#_<5G*h`%dY!o0<uh#<~6afKJ_Wl=_a?vV#b#eH#XUGjAz
@E!)xThs?I3Rg%_o1PIc4iUhy#AocE9K+WW$fDnq?PwhxmYkqIt8(!27$!v^e8;V0{NdSPBM#dO^$eX2O$=3O>ORL50%5qoCKA?q
!*OQ3%6~lS`S(b(NXj}m$|_Gg<4pp-a@#ErR)Dpb5F(clPU+I}v~6FC^6@vHVC>+t(gzM(Kl=1Bol11DRODckB{QVQE$KO*E@@h0
O_tEi!c59p_`;uRo;W!K+`y%Hkc#hMeeqAUyjjdD5|9i(`W5PRhg2qOJPE})$<RY*3<}%Z2+ml(i!4P$+>5ad8-(rR|7G7^b(1f4
?roz22(YFwn~JBOh<b6m!qgWcTS8`UKZ~Pe#EDSwU$$Bh=@SWr0bkns``tj`OB>Iq!Jf%SfEwodhccq*gkld;e95<Ll+rAAJ*hvK
8{*CL?PZ+Ag%i*-V#`rbQKdIGh{_YR6lz7G^JAWWf?kHS#lAh=fX;T$hWxg;l@!Cq7eR_&ytdgx`j_FT#A&6U0cS%W-srWxuJt&e
mMKpbkqwvjk#eK$h)>NX<FHQJndq!8uDaAN%{CA7Zesb-?p${le#s7Od@tii)Wr2Y`w#pbN`AY3bfOlNdH?;qAf01PbFOaLrPW>h
OG&?89bV`uKnS=W7HOIel(U9!jr~Jb!H>H~knr%wu0dJPq+sG#vD0m<I_Ocg%m1rolYlS3f|U-(i8uhjl!_jP+caLBqDgM-%s)4H
<-HHY727PoI?pqY@_#4fwMvb!Fbry*%UdC08y=?_Y0IT^&oODITv32^W{Q&zkStk2RC!6k!hHy3_E@s=L814Pv9>AV74htpA>^HN
o{i;qcA@>wEQ8XV#;D}|7xxDJF7)Ty28XtJU6ust;RW#?&tC=@owuiW8?7(*cBh`f%z)1x_r;-TUiqdyA3Y!J4ym3Ei_4|fiMT%c
*iVcRjYgSn`bq=bFhLvs$j12x3q0<cleKslGu&;yPPNYoCbC$IOhU_1<QZawyiBka{eBm#5a1Xlf3NMQX-Nu6IBrG9<suN(1DhSU
jv|(gqGPK;49hJgVh9LUzQITJf;KzY93?psV5*NCAf#?RQ%%w9h>#_;zwDw!@|xB|FVeOJwnhr(R@sI1rAo(oN_7kfniYY$kc#~K
5(w(bar1Sn$00548+@d}5Xda3VpH=uO1k;NMv7H;fg6Oi7s4SMK!Vo?;m9uS(X}#FZY;umKaa|KEg0blB0CQ$>U;XQFxN~QA+?Pc
aD%F+Sus=};`_pfWd+1;M?ShTOsN~LpsvZ+-C@BX(QHuy-zbU%j1@Nl0di@_V0WOO6g`8QC{ggWd98EfNi(jT1NZ$MYvsr8vtIHW
fl9XPRmsc4&Qg6(y5>px^-=zY`%1SGQg0pk(;Lw<EtjnQCx_tXs=Q45#0q2{pa=_2@1iga^`E$Yq%M>o#rXtBru)e~_Z;P$>rBfj
MrRdjUpt+-%K1_(dBqqEOU?edRk+X(PWGfc(Z>6qoqpP!mz_ZPGLz0hjI#paCE4wnTjXBnU$z5!<)Ejl*3_HYd-%wSvP^G%7Rz|0
LNvWT6bL*ceS2XH!ql7x{KH_JEGjqy@``>7G@eAbanyU(A9nGhE1#w0kQ*724D`nF+9WnF+q5+P9f~FsJGuq8`lY>F;y;93fOsBS
i<SPV!9ot=ekE3Xt>NA}pYtNJuqb+a)4MendQ9UqWzO{5owzH_X6_VwlG8V&C?9RsI!vNF5!5`~B?Jh36ywb~N8c=*k$==cW-w2U
OhWw@+o*n&id)rLSF*}r>0NBQaOiTB?LddIal81qy0xfIJkbSo)`~fc^`cN;zfOInIIH~|wkBrd@{#34w&exe%F!v5c9b`z@K>GG
T11xaE%W)xTIuAt`I%_eK2F`qVqXjS)DjM!T~TFTVD=^t+yULNSZKH*6GT3mta~kJ>yy@`McXjmVSis{2zm1H9|_*X!}U|po<JE$
$(v6XJ0H8&KdSl>Wl17yhR^=7TTh0<x9F_cHQLNY@EQ&M`{r0HC1g&LUi$%Nt)K;nx>OKlq%kHiW->YNW;A$bLSCQ-WSj0Dv#|(N
dviqRyk^HFaC_xtT%p<ksR~MS_Bb0PB+mctVlw}Zx(1X2Ov1G_Qj;Qp+Pg@gbDa08OeR2{N2@`E?`c6<3WfXytT~PA=r2CuW*pOS
*1w3gpVL)=wD3o7PMXrqt+h|LWmGFQ4p23fa(qb>2Wbf9qs6Xjrx9N7-%L$kd~8fmdPLFA2LZLxBrs0`6ct0t^|!5?T5xL8Q^*5i
4%qAf_5KJ=G(2lI@T1BKs#|q*IlEgV{8L0JrF~*ywX#^=k^~sNm>fLh9uAx)(8qN@y=e>PFif!phS)s>n6SqMKoz=UChKN1fO`E=
AH%=vs?eM*XwWmOl(#wC-*<HieWb)`tU`4&qwei_`R<wScZrF%YZJ|1YwF^yuVfGze#$t5oOafr7mFNi6VtaIU6-H3Fw~UWt)I!!
D^F2ODU+=OQa$yH)HtYuAf2znH$XT`abtu*+&OYzhgH&Wbur+Es1hQy)nX>;au|Z}GB{y*-Y~P(D)i2fPJ`9v{`wE!m>eUn(gBnd
SeUk(J@_2hx880pp7`u}`EE|hCE=mh4X+y2>{ka~bdW_e_vSg-8Nnb7tpenO05`v4+8qFlDsnfRwpC}jxLb7Ap#5uncJrdd+Csdw
$_Np&G5=%BxhcohRo}G&Zs}xjap^`<`&w;JU|3TZR+NF7ax5jcScT)t=Dh`3P6P4!DgW~a$rdOD+RX-|)rf4j{TKCDleCL_T~YLB
q>QAJ^MeG4XD2E3F^ygN1y`G@yXdf3yOy_C&T|H10zKuA-u$i@5|e342$C2PkY^=tzZ)_lV8wkJN=M`JbJoV9zB5>v1sbU3%ytMr
F3i3=oG>k)h-il>E38#thq9^{1Fp3s_##KXvi=Mn&1<cfv};2Yx@3%94HU_Y#U?Tkzx-KBEuQOyNBgB(%8@m=l!JB)Pc+8ig<9rO
noIvFGsiXukI+9>J1Hcdq2j^ibfA)5;au@0dfx9=HRX=FtPXDhm?6~~tibCyC?HdbMJ=wxNzJ6YlHKUgq8d)*8z-f4h)#OY95#OY
i5j((_}aGbkEh$r0O6Ey-IRqc6tAM9wbU!eS^*;%z#5k$dgp-hReDju99_jKF*UHYIzYaki*996)fMPC-W#_VUl-ZTu=#|7u7xU&
Lq+rzd_gCm{6PE%HZvI0Hb5{OhaxUDqE%QPd}XAnb?vEhFTQG);DTL2NPDqw-B1YVj4|v^Uc|-^|B>Z8HXXB|ja5Zu_ThshQqv8Z
ve;HeQsJfgU_3f>EggyBkXl|fw||?gM1-b;kQpI^)87GO@R(aF@=ggA(1Et&f2b6z;?$f804g{bUTr+IdTc@^o#NH!P-}rW8xi~7
UV>{tVNb?gnc3F5`kn4x^4cS9aP!Y!LsHf@=wzew`|#@_6$M*m7H_(eN4fMe#WxCkoTP|+M<=8T@1v#Ygn!{ASwiu|?SPwU33Jp(
GJHo<-UaP}&%ssxwfoz@)?IP)&Xfj3WdkTQS&(ZEf{!HPf+@7e_`KcxB9p7>ccB)So&N6NBp8U&RP&s1<#8J6v1F>Q1dwfx-39Ca
LTXgxYZ1J=$q5SBtr&_t&D8Sk&POsMp#r1XF)my7tf?ke#O}pVL+ABN6XzSo;wkO>`~Q?wB+~pBXEwZI^4L0R>q3j%hoC?`9udxc
u#Yd(x&L}Wt7pe71AEM|Kf4a})J9uOUqmSz2p~sCn;;8-iAGP+Wflo4f^me({DUn6LlFtjB6`!cysKMVIdwj*ArXXqqr=*#C)iKK
$!UXk&}1Su0|@UHy69>*6^=PN6tY-#1upO@*tXZzD+7|0<C?}0Pk>ziJ#D*#qC8%dp!Z59Aj&D4cMi}SK=D|Y|Jk<!iZvO?Bg7yc
W~G5|SFVMR>bq{ybR6kKv3jyZ83As7ml~%{NoX+diOdZ#O)l7#1PxcsqgSkcrmsg9Uj3#9?LGr``AVN>#=?kgex))xv!l#g89%&n
D#H;=iJhWd(kl_NOF2b40Ck`SqrdVTRsQQoVbpoJSm}`)YKda0V>6(ADF@;{KN@>OpZ?h334=LE>?PmSuD0RwF{{j-km0RAM)Y`4
W<YZXJuss4#U&4tM`Yol*&RIU%<y^CRS~vQMt_fjIG<2j$xoKCCngO_sBpHEB+hXit_QI+mvONG>~nkw_>N0%BsX@0-aH1Ql<cfJ
jf}Wq8I?EsfvXIh@m+DeHV7Ctjrq{_;&2%_eWfXFxIno?ibL>lW+YDtDq7q;^r3f2b*hIhFDHSpys_X5wvD;(Wuq#XI{XXg?>Wa@
@DDHvT6DAFZv7UHO5#vII;IF*qVCtn`7y0~CWRjFozibO@-Z@&A>rh@HOgj=WHafqs`c3BEtI!BuHeU~zr=$4V{}-$&Rt4vi1DU|
IId7jJEo(<boh@~FI2x#<)#bV^`juW>K6N|z{l$U^e&kG_-y$gO<$|1{z_f}Tm5{mdX<7R^dfORglL!5OXuW*v5#d`thG!m-0&hc
<NBnK0INi(TlJCgEs$#em_=-%6T9r3I3Ue-iBW+CYEA4eh4hA8EG<<tM8vBbT5>mG-U4<xEKml|k2!x`jR+U^ybS80p(FLZ8=u8N
UZl%ft#Z`9C7u!=ZWnST!hL5j_UJ#|5%3X3UOIT^Nf+vK{I`Qst<jhb1gSgAW!&e(3~DuDS|&s5OI`_@$QTiEO5$AB0+BVj&0PNd
0RRZ#8U>AbaQXadTUSO|Df1rOCBmfM*V-x-p61Q}wp=wFx2m<iTh2P2hJqfy-sFDdGegG*1cxfWS(-P`(_arGiWseYIFE7?A>bYZ
<Irx?48qiU$V9@Ru=V<kfO$cXRd*Sk?kh5|Y#(%pin~2}PPlJ2%|F0YcIfTpxZ^Q~MEy5~{krKFg0}OXDWC}Ty`Bvr<VduA9YDJn
V6jFIp9f^<P}w4KY7!coM|mZ%(IJ2|h<x<{Q(k*nFa*lWNOf}!+F;QPdPO5RNqrN0%R3q6DNleUF;?xAZl{Lvl?Qk?ZRODrNcfQ8
eKT96BsNb;pr^cpijT5JL=^#@Cgs`UNclguJ9vaHUlGTk1;VuRaG>Gc>dB$cb2@8a<Y<TUeGFu($%yln?M;^29$4AIm|vCG^f`e*
s6T7Y&JmKdc#U*|jxX?AsL5Wb&R?d5mzWEJr68fJhcvpsE<ax6cFP7hdtV#Z0{5Zq0B&~tk5;b3+}btM@pQ#LdG@<Xc8}`n=w?>{
`GK{L#4wKs!iI|@ymtbqOt~`10M`k}9~hF{pwnb>yP-1kf<9W25H0{DCAxNe>8BdFOvm*KjYD1aJi+45QTq`~MnX&cC?yX3YCDQt
CuKqqx$Ei3B5VNqIKi3lOysmTqF=_Y{gr<jzzuL(Q$Bi`&Y{78qTmjuIrDEmGEq{?G%L)`Z%v47@%YHci#Muae8Uqj-baK%8~C$$
eA&lNRPX!6y0wN-@Mh+Kzv+x>9`PQ<u{*jlN@H8^wQi_Tr9u^i!x8(z!;%^;y&x!e?WnJbP}C@t7&k&{oncKRUZhlJQc+DEia=#)
Y7q-~LeS0!KuNq<7KR~eat!n%?R=X5W<h2B{oe~~^}7(SD$ZHnqC^ajjIc#DA_?Xu!qm?%eO6icU4>!T#MbP(<|Rxk?v<&cy^@Nu
g5woF>6O|@W&`NarvFMx@RR*=6Kt0F^N}gS*oflDYPlb&6I`rTS(Ytn4bwcRZivMTX0FAa`Xu5@nfyQYS{Y&0f$ib)^Ia`S5=9Fx
z9orgzlg%0YCHv?I4s0<oYK<+0PhYVz^f}lO+(ubA3hXfJV!MN#mM7%N!)LTAogOy4{zdB7=RMswKOwv&*d&+-afpWghsF%DH2*b
VwoEj`uEKe+@+%KHsWFU813@tTydql98t3e089jv0KP`DfrkLBk7sN0?GA)X_J4k{q%DJ?DkEktsaZ=9@1PY3NryQTZ)j!=!S?gX
r}tUc1y_9#)QShp<;;Sx$todLIQ-u2)qg{TEoQhu6rCGLJgtw*>2;t(sY3mTN~tgAHqnK2hLnbA_1rUamO%M-C-=JOG(#47!`5Hw
$Z(Jb7RzwKad>|AwCa$xVtkR;3TjBIkI48>C<Lqy5L0i^?+leBm4{4anESqX!6T&W*>WMx{KCBt3bUw<+kwF?c_{%yniEDS0xrDU
dTLt7ds6cSM_b_Vam`-5w;aI04&H7Hg~b67TQ)qa*dt=~da_o%*T2T_p~xI2kR8-6J^Slhfcexcuke+Mc|_f<AS0s4pY@BH;=4io
4%9k2wul6aO36)O_o|03)FR>)+EW$2ehjGtk3#4?jfc}5_<=pgeWPV>mD1W8^>^9_%`-#!faol5EXl4}t`1Z7L?x3@bG?XeJA7Tf
Uu|&+a*WoiS(c1v*;?4#spudpHPOfmK7lnVil*SsW6m#N@d&9FBx!n3w}1rT$1-Xkd>JQ@ffS*#I}l2=&7w|;pSVfv9ak4zbTg3z
G<mOYDaBK27i|)?glzrbQ<c`Q_Z=s2EeGJTAxU@Dq%y)UqZQvrIGOWSk~Ah_ED@_B@0pO;nDBVZ?|w2?7eYDudJo*YqLy{!+WN_j
=Urk>&>CkdlysiUIb~v3QHO_Vn#lU40DpcvsWn<V(L~l#8suUYgi!b(*SL{G9upuwHn-S^ofpFf=@T>&O_qbG1m?>l(V&6;y)%+C
_#5%Q1wqc>z@NXCF~_pVWphKqyOF4sXgRbraGDfx4qTf<08~cgAGBMfTCV*G?46-LtN#(d?tg$INezI5in=Cd^-)gSRIbr>LFvL0
Qla*u_vk+z_a(C44NP$*bR!S2r*<4xuTvZ#mTOp+8z4j`xam?rVw|e>dwd<nFv}9l-txW7Cn5vI@IMxtp`Ah27U9*5>4=t81YYEx
<7-(#tm|jzS=n~-P2T$+_GkeXX8RO_z@(+I7Ii&<wsv$UVs{gPIO1)mf}Ii52uYeYcYd2nepuhDzgGObB?tieYzK`2@1Z#Q97{*x
i@ElU*MAT=Tw^{<J*_8l^qa@QMM1(D*qcJC^?o`J3QBco5UAWME+s_iqJb!cVz!Hk830^l7$0l=668jBtFCKtlf9GSD2jCRAi0TS
s<zHe`;$ugE|cQD+7I7mI^0;B7klUGbenlc>s<hvevSxWKl9aDbPCdY9yQ>KU)gBA86E1pV~!gm6KN7+!E1R<&s@k`hSyprIt8D2
$sLK>Rd(+qqMMII@DwRft6<`TU)-_np+A?n{q$UgDb}rR%vYo)jfBR?*j9Gs$X3MDVY}iy`8$H0ZadKhlb&l#y^sCs;<5_|qDDiF
$Z=-j11tikUEvv`qvzYa!_N8|*EI?d{`4;w8F|j!y9Cs|r_o&+zqr*{2Y8x<h|`9ilhPfUhupJtE`F`qFxbaikd`n-*qjDPk2R4Z
xH3Qbn!pnQp)tN~mF6;?lzboTw0l?@DoYabP;(tkz}0g`bk}|35)7+m)cna+b2*&~&5VH;9Tip~Ofyq<83*>+ayY5n(A2Wb^J(+B
xKS~zwTypFgKr*{|9c6uuYhcFp=QA4=^94VH!IK%YbhySCz->pxSYh)y3ep~{q(q~t!7<3Lg&Vmka?-NWQOgH&iU^rl7BxR+r3x2
k)GL?p1y99jtA0s_x`zpXq-fizo}^h+~PH8pxT`{P~Bwb2z1sLyXgap=<1DJ5v~t!-h19Wv5F5y{#U3=#n1f;SP3~uc!{RtMJLt5
5R_i@l^P6UP$Az-3|0OpOhw3rMN)rr=8qdNUPid%32}VThM$3osA+D!e;}Bx+om-8-CqSgu;7*{IGo9Cs2M(s7w$B2G4oSLh$%Bt
S9$AkaRxB#AVg6vzj1iCL15RWj)kp;%6Bj&i$wNtE}T}WGx}1*@;ChGt$~B)q7OF(ZH4NtAT71?s?3-fLTS&te4|FgkkAmrzHeh!
c7`S&>p>+Vnbpp&4dxy~+-z0Jnw}sgwRK+c!()&s_M)BMm5UDTa%vk;$x2Vpr@5cgY1EibY=?{HR%FN}m}i$fmmB*<3l&9s##!xz
`oV%9ws{%%jGr_9I!#jnPqoxo63{8UqIs=pO$9IANROMHsnG_pf;)UC2W0AK(B~Ra4{c?&7FPs^)aB1zhJzL~&dUsgh{nJz+Z7tz
z>}|4S?kZW(cT^$7kQBqo2VpM_~3=pj8;=&KIwG5eVOA*rk5KXFql`lO7ae4n4*+v+iO^RI=`a&sSu0Iw>DV`=Tr<=VkGpT(8VeZ
t=|nKv6h=<T!!sSb3!oyA|;c|?3L0-gi}oP@@gTV-P8`fo;m=lz{DbDiBom1voo>3_y3U4)Du&~J0NrAzAHV;%!+<f9k+S({9%#T
*gw1$g1(*70~BR6eIg5{i<0<nDAuQuOtfB_@ras51T(I%P~G+Ge3PRxuAn>Nz|PEe%b<y2?yhJFL<*EM(a?~iL#;i4d3P4*vND#$
JQS3jT7n}v1>ubVm~<iXYkho<royIU*sU5titutrtg2C`!Z4|LKK{I~k~q$X{R+zUE@go^`eH*AdVya3hMq(P`M7{bad3YzmqH}h
6gZ%*k`?~$sQz$Z_)<`>kuo3-VO|Z!nM9w<Dt0$>?NBxdxh4S{6BHNcUVa5g)a*$bzAxj6Wk$4al~+kj;?r-L?B@#g6ls~V0X(99
kHDr==@-z;K9-<V?>0w?Q%_c0LR=RxLl|<iHoZp0q_$<N({1d)a>04jEL;Mfi9h;Pkp_Ll)#Bl6`8#qse3wq=I(X&?P4FP4H@)2d
`KG!8G^%Qgw<6H!6g2^k%F5I*15t4bpWV?&fGpJBj@@i0U{}1XINr!yt9Jnv5imvVRRY)_(mmIiz=tM6ypKDE=CTnzn0DT5Q#+;$
^Rc4)xx|pY&(Z8r#3;c^7X;&KfhJJz2*g(<(kBo`2Fw>gq)yr<G+<kuA7C!zq#&1rUpV|Xm1rat)TlmJF+B}oPkYkiiSkA~HysCn
ZsvmU>7*pcu6g_+Le5Cy|M(vxBl-YD8^_TlGLrRI>X#o`^@sHsz`~D@@aqYbAmHR6E`t=4*&-J@v@!-I317D6fP&+_Ap9^yA&gYV
@W4i=Cwexd&@p&Ine@}Yq3yUn;}FOO=<XW6D+Fgn?8yzi+paj&x~B|la6B=8a6DYQ%wP`krUGRLae(8R-~M+;+bjogN%;LpHCHHx
Ya`klL*?m|{z3$6U{&s}78GjO;iE5^w{CJ*W<m3(W1sd~TWNNQEMC3|@818hVdJa`YSk7gn8`OtRTdlMam|8hAsU>;gl_MdHlI&a
!$>IV>@-jGY`so!+4JJ&VnfS{5W;gR94n@2#@9#cfN^$g9{4J#Og3H^<?s;XvwxbXOk#~q8CTao5S8A&K8nU3dt`Mnd5EZk*;iHk
@H7_(@*si_e(tCspS>qX<5FUzZn(GG2CtJW%TtYdkz8?TF3io&Oy4tJg3#jZ+pzV$3!Lk+JliRX(#P@x48jnfmX!=TBCD<o#(&XQ
%<Rrn1-QEZ|LA8cgwULdGR~lY)(O~y@M#!4wd{kVt&t36#*n@W@0?6a_qu`1o(C+vu+DKR`D-Q_ifH5kB`7t$nvbRR<vlpD5cL(3
AlJA`T0W3<D|7E6El1tiv|0NDkqPrwN;sMTI@CZX%{_v?7NYAz@LUmKB+?BH(|ol0q+E*i=ReD!n!2YY`qjEeP|HXYFggdQ0L5}|
3!(X^u&+Ky2Kdiq(@Tnl5L4-c`nb;g`Vvj?Yl7IT;!p$c+ra!S)u_yxzvuS!)p<y#*@O4%Xst(eAo0Fy>mXJ^2ZrB>b?cs9rJ9_(
VTUSoAa=Y;d%(33^veoc(J5Cbs}RI`c+uvKbX1WIMvvt{3T2zQw*{xL&Dw=TD38wn*$Z}aztVsY{`4c(*pnr**)XSATh>x2Y!Y^S
BV2FY2fo5^5>GRm!0;yyYfc82xwwePji2<po+M?*Syx2R=%OGM)s*x|%A1A%?Hs~)jT3Vf>r8%`T@jyNuhDc7?Jf{FZ7J^y0{HQ|
OJvPnA*EoNy3>tM;inf_%`Yuv%ws43W5m>vE5no5Q-xqV5g^s}k(`5N5<UT7@4GUB1AnH>Y6mpd8hAE{aXlU7T2bFM{uFfE7&kL+
d#jDtc##8uK6nphPb>_y-JZn|51D(a(_%(cvqlHk#Y&#FTo09I+6(lHbpDBVJvXiTY=FKbzUf-hM2<j}jAO{$4?@vuP<uvny^~pU
TL#bX=~tmIY|F!T2F5ZM>HIL)c~t_sg^!sNhmd7}Nu#sh2U=z|cvmF^Xz9)9(3yZ4wsUdKRgeL+L3M<Bn#9&611JFj@y(w{>i?a~
a9AT2HepG3*5LM+GlkuS#I*GqCM8p;!nKXx(Jq=vUTfs_?5WLzFRvq`_|mquI#qErZOIJ1U$i|{FhcAvhCSgCf3broE!XUzcGpUc
sQ9)cw;R}0rmhTLN{HoZw~3~5^H@AgbfIHtbfO3oG`;UPN)|@8`B>9i%K8%;DlvY^F*%jYF=?h;=3N`_1#XK>Lc9_v{y^<%{CFVn
J^%dsux~xB6_4vIlImz$*4;&eYM!S)QIDjCuCSczH}_f6HP@+nu<jT;8{@Sw;n<LCvr$Iz-a~kyHmG4u{4D#&-bf?C9NmKOzMD0X
cr0_8$S36Z(INg)LA>=Rsc%E_B)x9VLnuLCF&cL?$7#!n4t$?m92}Eu(2Jtf;GJsd+#KDS+<|o=0rAQiGj_^^phqU=4?nOMp~*}I
>4@u%EycbLV~kivBahsNlEP;SFl?;MqvH_(V*S+{ki}*TBw(`1mrc?e7!@v8=bW9UBiFrSV)qm!(@}_OUr0MPI^J0-=Z(Gc09xQo
v_T~->N%kEFq8ZI5qUizU4-83dn|S^_!>%Rt}j6$h>qPB+j5I6xhynBHf{>@eXm;Fi*l2*v^FS73Fj)H5S29+L&IcFEEK193$*PA
bt$2P&$m74y}6P6m?N@{7UK>D^lZ5<JHZ~9oE*vufN6rl>aC#_S=>RQol5r$AZzc`_09qcVTt!{ql#XpXUh?~&|3V_n!`$fB&WbH
W}46Mb+WOd{UL$f?_}?o0-b~&;S7nFrK;a2C|w`)hJB6r)4U<C4A9ekGGV(oU){BaI80_A@q&bbqC$iGUlEo^AYV!Fr!Nb*4Q^_E
{c*5I=a9*pdimKi$2nxGp*u8Skiygi=FX9Dzn@8sR2CRjM-xU6T+mWa)DD&m8?>1gvc^?+{!u(>o4Px&OcHstG&sCt_tFeaOZXVA
dDmeK7UHlOZ!@HDcR0k7Z-BY!M-eK_bQ<q$53roEmv}|U|2G%bX*jpNzMJ3_^hNRB2y3k*DIhSVr&C-N6Y&IgVC{l%iI?MFIjP}U
6<rbv#5sLlcN<dquY`cOrQ}cSSPCNQMQPzI0KzcvbtOfcK#iDch?^0NN(V%U5q<;YfZo&r*WgLA&W&FhUVPvQiMV3%r>Kv$2;k;{
TCyuX13!#=yiWL(^75k#vOFv>&{AaR{#SC9+Lh(v<kWR1vGl1YUx%u0I?JdCamdBeS;`_7NTKzCcMkN{3Cf(LTy8Q<L%QKx88cA}
H@+q;ne(z7^a?_2d=UjiSR41E9j>E;jsYtFHW@Fa4zZ^3OS1_K1`a@BEVAkU>`VY6b+wd|kNblwRm>0sdy2d2N3U5~XT?z$MZL8V
nG<hD=@4x<{tPtYF)fOm;g56j7MIR<6e>U{l#+rypZ6Ak_E^?5-fBUcH60+Hhd{8#aW)b}xhQDx=bu6iXa=$3)k^wlk`7H;>s35L
9`;UcFd<dSH|cC$SCW3a>=x|2dsMyG><{8Y0?=mLJCa66eo|#vsB`-1F^fbI&mF<abhnuJl)%5KwRxtff^rer5GGPf6#m0=LH1>2
g+J@U?@SXk6{z~C7ZNR_YGt<QpLGR6yA&~uQK(-8+BgSsS=o?@e0@2t`QK|e4)=5~n&;6PH?+`Q&T-$(OWvDUof6@tu+GAGN4*%4
U}l(oy?UFR4Tp*z;YwkC*`i$ga3K3Ac<95dZKC!S0M9;<7mNsddFUrxm}J*F8lR;A4xIWB6XGgs_u;R#j;kI4r^#j`grU>hsIFYm
%USd3oI<&f(TN*Irbor4o~t<?W&6<13cV=;mB$zME_!HLx`(`k3L$>hVntIox@??n-0%(^_^zy)seAVWLF8XA9z!t~UdYpjBtRtr
LEtL|dtN3D-Yi<xQOX2gzC*EOT8Ff|8Xpq(62d+qyHGK$!$0UhPm2wU-bz{ifM33|$WH{jnh}6wc#jMn9cW*@WBmv=cBm7D=pnSf
V4D^t^Lr`=aU@RszL=>`WSyb3LId|r0d<7Dw#B-+{HT&$NGJxmgam*6SV%?k`k9e7`ZIoNO*<y&xZDE86NJ+r1edI<3YJM%KMh`;
)<Lx=FmM8&fa&mt6sIrT9Yi(gf&v$gzl?p>S~%Z~xcxO}hg?7rR%>t6mrxpyqkY@hnY>@ZaC{al4r#4faIR)n)|IA?_dUJBw9z}k
K}G({=}8MHbkMCQgu=KHqvijZ0K#a#p((XWsbu?5BWNgP+iRq-1(2ZRs#-RL_<csuF9^a95O$wLC5z{Ni1vGzl^JMFw45^}vBC6@
%vT5SllqtSWT4gjuPrF3Y-&{tq7svT2Hmo{eLR6OS(w=ZAjHdWwh=pvIQ}T8!cZ7z-j&;!F>KE>Qn|klfku#1MuTB%1w_>?8L4uW
F#Hh1oH0E0%lNmj!piWTwvev6qg&uHfK9kgP)DI6DLYoPLH*cZ3=uTqpA*|-n;~u&O;|yimG6T~X3BUU4z;6M-uNglKu`2^uk7+z
K>%aid(kbd!_FUejH;H_23@`;qOE^k4tU|(=R>o-LvY~FGw!oL*^Xo-1ox44kA3B5#fhxYM8C!SQbCT!g~&#*Io@l$LsKY$(x8co
djrwi@a1AFqdsW@>4+DKQSuF0m`(6*M?J>QQ~8Qx;flFJ$eS8x6yFbxdC~20ZqE}krbyNu2A-(40myv@O~4LKHralbHc#V#4S&TO
y$|_>q;Ep4^K$~*Izj_K=;Nu{8yeC|#MoWBzkuGJNVm2@RXdS8^y+ir^LZ;nb`jYg?JJ}=H<%0!M@ta)P&&T|^ic_EUk7~i`&%hY
{(E!!hOh=2)t2}??bg;V2M)kPxdA_-F#5->5fc9ggao<Xb&M)w*L9`z>E+rCh`1nRv@v#3d3XHW4LdVtjTac~Y$}^^1L}IB9*jS@
z6=5N;m54dqYzrX$6IVBj6x})P^pyAMSIB8VcUU|)zm_2EkQ(_<E4r5Ajc{Js&xEV$^_FiPPuQa{Gv<fFfXV;5sh#T+sH@V^K?wT
b1H54PVCSa4?U$nKZHOE9q-h*DUA*;0pM?DN8_9<o}M8cNz`YwV$hrU35KApAeLrb$m3{7_Ui#feg*2lh*%cJw5bPDt6Li9La)`Y
OU^Rg!-H<o;%i&~uaB*2{dR)OGgr#AxLJ#WT9&V^5%eh9tXU}28na}q54}RDC~evv98>#5P%oM<fY}6vY<lP-*?yJRG286x?;VB~
nHAza2DCi*=_j(w&up+$3#<N<IDn|tFEwyANTR~DWk^}{(9h0ts{g%}k&`Xn^dHAOGn~^EUS(7Zi;IGT11*9J=q4&VJpsdxGC0c8
zI+hq!16HIgHrOlRjkzzN@$S%2W2TPL7go`d{eS6))Ocr4T7T0){cd&Lz1{+HL<7H0LukoVwdGby?Z_YH(KK8i=#F#(RhwSghCtJ
0!!Wn7|Xs{`+6U}pgw<8=rm+HVntV+NOBHeVxN{!ith2tWGKwXM(9!!`?Imst+bxu+saek2C`2(86SyfRLz}?@Zb42-)W0rF=6Lz
OZSEKg*MomXYVVVf9pr{K@SQ++ep6Gcq%k|IszHldT2Jch03`1y)6DshM+7tl<2y)D2GY=_PM$c(;s6oZjAoaEfbtE5~+hSVbc*0
6%in9tKe0KY@iPYCGmQ{v^o|#l<I2<nCcF$?JTk}DMYw>9t{+EW(#E14aRhb&KO;?!Y|!w^TYxj*5a5|kT;}be(flefLxADx?CXT
fBRXE3@5D_-#rnB-xr%k`oUKLnyx3PRe2EjF&$wiP*S&L0Td`O72f|V-L?$&ix!WT>Qxux(2Dh{Ak21-5gsuJQ5z&dc>)+<E`yHr
H}#(B9uX!dV`(ti0yZEP->|*a`L>%-%-xzA|CkuzSiWp);&i51(VTZ|Q<MlMDcfQNW*j9WvzlZ@=}ubUhxa5xpwuynGs#B#IM<FH
?w-kosCpv+E>2Vn&o1tXrD%Y&&^E&_E;z0h8iOE=F!?3z=@oct$b3M~NwoF0$S3!3YzLT1@a>2D@}W>%mp8idevGz*S`N5ShA@KW
{!<+VS)L_!(vsV)qosxHfd%Si2;+PY1Fb0gMo2qyBb!Ej@C%Z`2ng!iVnucsIFsS57ha|{sw<K5(Pn|LfP;zwJB+fV0v$}@gSLyw
5rP;Uh#7d?^Ep!hDVnsqh6btwyIyDDy!2Q=6?SCpod%`$YLHfAt8YpitINK><B}8;Ecof^xav2e$9>V@g`}Nu+;4#iP6pclNwWSk
@?9`P*ax^oPC~CKPVWBVq*1clU18{*8>$7a9d1l}PB#(KpRp_IqPe}VY)3gJb#=t;_?ejk9O#Jid38z`VM2x-Wh!d%)0Jh2KL+x7
KD79>5#^4RfX;8O>$fp>pnN$56QU~4{U@(T4MJDg9L<Nu)lobdrXWR*jP|RaV*#zrGjb`KX~Ek6MI*lgo-pJn`_Q!0VhUZ!6c}N0
TTcXy%#HV<yQ5den4B#mVKA2lDF7K%PvjK<#1GD=B9)!c+{L-5FP7RvbfZ9DY)B{folhk3Y)*o>Ag}Qm)}n3oDQ=ru9C;;ZPC(pD
z96ddl;cER$+8=U;Q~|HU|75QWBDc9(TN=;^_eL~-m1A-qh~@K%NoHOfQDz8Q<tu7^>K*=|HrXq62<`d<E}wWgPBam@2R~BuP0qz
&RO*6KUEe*7O=)ejXQ*{T!yD-t`Zm)M>%Dx^EG_VJ>92DO`n@H969cI8=amEKWOxf$uv?_^AOg2m8~8$2?cNrqmwvyo#OilGv0%|
JBO7F`)m7ATlia_F#Hg?@myQ~+tc?kiw<t*Sao5dqR?7d&t6U~gk`+Fh`;W@^9y-MqI}t;7v&r2|N1Y4tm(^y_|i3Zu|BBqW8736
Kq91<eLh)fk0ytyHMJN&aC;j}x`bXqS>!}YVi<+38O6fiG=n}X2%SYKMJTRlsL?cVM2Yex)24E1r<PQJ&OH(sAT${#GgPCF2{q5B
_86>SwCC7Wjvw<3m5tg-+(hE2&zmX<;a*<CsPQyW3OK1mN!aAOuxZ|H6_3TJ;Jl}?LIeRm2#vClRlWc?=+nZ+#OAwro^WFjz}fG0
EN6}X?G^t?l`)LFl&<b%Be3-Rw0T3S$%m0)zpCCG{=1>l_c$K8ViE;!rFpk9HG&;F;KU0dZympmJV%sPt0JStea!Kgh9kg^*U<c{
yw{6<#;Z3(gALqJdlkhA@PBm914ADdHM-~YqrgF+CmwZ;?cbu;2E_vn7A$OS-&aw;6=>{5BphMDcU%DB45o@%J$B$^Euu2!jcwi!
rE3rH1ucs3?0wrM%NXNeOi7S&ywO|H8Nu%tQt#wi;(nUMG9y7&a3k$V?oP)zvi5_CNz$Kw0tsT6`GY!rM6tb&EaqY`?umJq2RS9N
@9iNg#(0gwf+H?Fy{LZt0mdRb56RFi1ng+^zi~85Ujw`2d?4}WXmSi--o^Y?CAl>-cgnk|bVry2%0B%NKqHyNIFw?V9AJS0jZJ?=
td(VxU!y@2zfYxhxXxNIH3~5>-^(;8hY$hQE0CS>5!{L&0ZS4&)|G>D3FLK%daDO0#oVqo*mFyeuZYn{_~O?zsw1U8nMGW;OxER4
vw<hYUp#R73djo^t>+;%B|gBMYl4H1XxGjCy#QXUmGV^_AK;>KPh?pe#LW^4>Nzo>lS~;sq;8HmSLMCu$Bz?GW{S;FOk%!7Ay(&)
jYfQ#23k&lCWf^(+=UymIzogL(+%o7Fpb#=4IpXyQH{ggRZo(L&)cBI(kKGJzB_1LXWw(lc`cLS@~GMmFV<gJ(J>Vt9F5W{;(sAd
8!{IjVk#7Go_ucCIxiNgp&;ZuNvu`NH=$TOSN69S2*{>MH`1z-DYhb8Dj?-qjHRb+AFqq+GBQW2iBKrx4{)f^ToUE%T}^K<0ygw_
ZOO>a4}70_1xbU@b?xx=`<jB_HA4+<b2r!69n_4qkEL`=@z#&@1L&EEoHiwcUe#?(6`6im1P7P3+f>}r&c-AsPqzP+_#O@<^DS|>
NCEk7QAWSDV5_f2)`#aUB8HHTQc1xD=VBuow!05tOq$p75KKzE>!UIjlFetTaRCXTQAdJYmi!WhuPw-2UoqKWQUr<~w{*tml`mYW
NJvbd>Y`c(ib&;9EO9CbK(3Ha_`a=&?AVwz*;J%J#v;p`bC5IR<s$;wK*`<62FMHFfTxl+`xOZ29Pri8L(uR}>|TQ=K6!RUx2Uh_
VcZnmSOI%1VeGU;)y0;66Y$(`B2f_nZX?32c}9X9kUGLVQ9jjTrkclBp*4Dg-FLk0!y0(?YI%D}zdg$@m6cRIa%HewH<%QbQ*&9Q
27u`0Gfee#i7HbfhAFJ`9?L$rp`fQ*c?x@F0liF3*auD)`!^oXlg~>UIoT%QfSWd~b~7ECShPyf+}s`3a#^ItPLzqVkVb5KL5j$O
K5p*;PsuZI4L**TTD(SDHGvDHK3n57<+Yu3g&)-5j7jj)w#DI+I>%m;m!d&R1Ng&kp5x9D&bI(qHM;n1H8^~iB$83Bd>qst6BsTP
V^Nn5Hr$aXiIH(RZ0sI6F;_xpq%_7fFcb)Q1_qEB5-vxK&b$(y8@#7nDGu(S|EJcj^fl%CMO7Q1Yt(S~F-+!JeieVX#SFIZkI-8V
*{?(ncy`P|aZEd28^ih+bI<sXQ0&aftNM9gRS=g!CJ#<x&8;oQ5&X)#F@j==CdW9Q_7<)yVvx%Yk!5~F^C;?V9QLZ8)T!_X4gs=j
Ff>TAg<Ow5(~MimeLF*+-o@>0CB(TgtY$jyMD@rwGZ}Sk<QX6yDtj{BH53OP9{iM8TmgD;c5$7L5x%%>L<D0zJ-xuy;QDO9$@a*k
?piss_np>u3`hFO@y&B9!0`-Mc?TeiB3p5xxkx^AuPx4rseZkW3YEeN<2pJJhP!1!8KdJPWfoJ`6P$s_HfU_AZ>|sx>yt;-J?tt7
3Vu8PzI<Rbh}DQ}b0m|j9abTzsw535ijL;X^1Ek~ftVoCJ{4nR0MRc;bRKS8IMy}}UVe^G|G{ljDh@HTg0xhMCKrvNB8#^Unf8Z8
PBYjkJeHcg4b~0Mu;~1o>O6&aZ;l}l_BcG^EVqZDheEcUpPzW%MR3JYuZfJwKzxBYN`>WLaQiSFZ^iL+I^u&(aB#U}1N9?8pgE6W
tz@~vi=*MbQy$=_E-uW)FmkTy^@T0B!t6`QQe?0PXxa$f0h2T7D`-5_L=`nN7sTp|O*$cmX5bJ?S?=*b$z2{iuqJ;#Z$gMx)-Xj-
^8|3UdPZKXNj+sVAZ3hv;EK*C?XMQ(24(z^scWvs0^>Fn6?F#Ax*@y>LbpC=VTvjY{N&-*LO&2_P7c7J*tXdt7xs21sWhSbsV#_j
3l1j?ymI*!KXHRD`Gqn;_md$*!uqioOMP!z&lImU*hfwc8xBoxPuwqzPXTf9Fj^T5K3X`vv@YqvhbK$bRk*aN6De!vQ$-NY5(2Yo
&=DH_72m)n++MNwo3biuwS#6DiUD`yx?t$_GKhS65)%f4dbh15iv#aoqO(q#S2Nm^I%V3<hjLZ!!^t2Kk^M^?6!9eXt95?FDAc`|
)xW}v-RceSzAts2rAJuf=48MkGZ;f^^lsuGgeuCdqiehbd1Y)mI1E@v>YmN1BWXgP0XDZ@Np$sOUymrs@AeU!NOGS*=PKZwtJ&Va
hHy*IG07@$k2$VKNx^)(uQoM**|x~WOtQ58h8FuoOWCg~RM5RZh;k%xA8kX##bL58DVyl4rP5oF6<1w<K?OJ@P=_pYV5A07lX?3%
qJlKg`C7afFg}Eya%ZRw2T5feO_%rd2NtIJn%VFvP}ag$iKx>LOlW8nynC*^+e8Ngjg;ROO2XI1(GYc-ah@52LEyz!#TT5L^c})|
r0V%t@ejBsAzYc}zK7}Dj7SH7;|e(CI^4-?Qgnxd!91O6l9DE-Ea~uk7kHfV05e&x7b*f*&+XkQ!;Hf13x*zYdA}khm$R4NIGrYE
Vt=tkvFN~{i0LRBb`X`?w7L^ss!v6=bU&wcR-K;ePP!yFm5L4naHrPa97AN~ti#X6YKB2YpB^t>kz3Jok>8-co?j-)%*+B0kwP>i
?smV2+3y4&zNhB<wZ`BF>I>X6t_gI7JwZX~B)Gr@W^H~Y3|ct!q+5yiUy};dKsII0a8Xn<lH2O`@tfuFC%Z3p0%Xy$!TwR&`EM<u
cUpB^`6<BdyiTIk%=+kVtoUmfaRp#a=YpRK@eHK9GwI^~c8}q$ob8}We4{UAdA}K3@43G}$l`R$#{3?6Pvrz>Q9p6n51EH~s1~!+
m2O}0@R>PHw*rDaHa^+2cC|-5K??uT?ob$vPLn25KMz$uDDfjw2xDV|I{GH3*R(PivU3vVTeBUKG@kZzjBvN=0e4%Is(uST$wAko
XHF{DI2{lFKC1@0uP7O|4M{*q?ZQxaPP8pm<wBq5kbyo8^D3onN|1uI&Gq)X0t@?|;~?$n;yavCJ2-aZG_E(1<jScrI_{X-Ba&Ip
dRHqf!bfrj&M&F<VkFC_nPskPXwimBDM5^i7(O8r1J?WWcx9;jTf4JpLx{C?eJ}+dE|5}CiJ8O*JI_K;t8*~KE`>2PK+&59!rwn9
QCCA}2X9uI{pky9R=^3Qun;C#unDExhtJVT8IL)fds|lzs~`}ZKe<%W7ngH1Ir5=u)9r!KL?7J1^OPGH9_sVd;PopL#%-BxYR%e>
#$`2wEEn-Rnqp=go9^zfiU$u_hE*?K=;GboLKc}Zd@gva!@L5eY&QC-yoTBk6fzDHwa6QO_<b$loTC^kg2Opm8R3aO@a88_#lDUt
u|9<5rq?xG^4a`c{9~Evjs{qceeGLzv)t6(sNhQrAjQkZyF_6g5Y!Q)2Iy_wA7u%Trakp#c?)E)+yv>@*5@JMtxgxOj@k4tT4}(i
2xS*V6#V!RVPDX|b6}Z`>_dtMYagI8KHBrG*w-2x*X0g7;uvNbBbk++X-c`;p7+7zW~=*xiFA*~l;m4+%;LwPM0@76t8B!&>oGlJ
tpLRK=69crDF81ba_X9b8tiEgbHsTqI173W!TR~tRRz_IrBq-gT95)j{nC(dQmkmwqB4j#jpUZ}AF#t*p5MQ%^Mt$M;?4q70_$vC
xBt0Wf%jTSe<r5L;O{F{*-k<)uA11rH}{VAj;6T)IQL|lDun8c!3Odn>F7`n&u0zPpIb2dgE0U54{8JuJ79^!xv+Q@5|+CThqBfo
oxO-3ii%KEjL5c!);lLGPEARa+P~JfIZT*-39THb7{I4)*9L7DwAd3Klp3Hq$XcF;lA%wt8sMg}ridSA@iM4du=gj>sp0^Q(vN%m
8G|v~3T>nlG)6?>qW4w96k7Vq?kK#GE^c<*HPW8HU1^Uu=2}=_4~Jc*W<3W~_QLo^pWvyk+iIIA9BX-sdgePxGRIKMN2_Y^-s-TM
jRfes$>8jksZ%cPgghkp&rGg1?n>j0sbDM7KP+<e6UH)T`75J{pgYOkUUM9&>(@QPh)TL$!Xk;BzcUDR6ft)tp%pj7^E<Uw3@+!J
abQjGzf!K?JD?ih45GpO2?&O}3)K2nO*Ta9RKp(c&6aKGAcdNd>=A@0D#|18e#GoWG?g9HuC-&J;<DN7LNGFK;_vqxV+X2^Ho#EP
^Vx#E-Llp_7_8nFoAkxsULJqf(qT|9!X+X4CBimXhD-K_N_o)fkg8yO3!_!|U(FEIjGbNrsfR3-A>(HDop5>bN${;t>M!=j!ghIw
;Z9e3FKM94Ci3`fJYbWv(enrjt9p^HZ7KZT<g+2&seKnNx^#il7`D{PK1NvV<4o2@I$qm1N>venXE=f=++d&-(w@Spd{>dAHhkyX
Rz_oWw_caH&nIMb4)5%`4kiC79+`I4u&5>}7=do6TSG{m0m+^Z>Y8wh`lFt)*Wn_4!EGI*IOQ;(VaZ>Z<$TlA)$KQbA%;3?pYA`d
B+{|%_Xgr373&ugVvhx;l+dEQzhgIdvXq0MgXzhWR4mEY)X5mF?v#Vw%b0hKE}A|DH!v^O-}4?h^y`rk;lnv4jx%4;DsOM5hbLR)
<1k12k1ysR!SfnRxZT)uf?jiVj3|WtwKV$=(I*^;1IVqlAG~`c25{EC4JqBWXoL?+@tkIwA9m6`MSD%Kf|UucO&SzOrj=6I^(JSd
W>V>u=3yOV{Py9`4q+V7(tn-{e|rHdBy^^2DBA&HBnT3zoAiD;c}2~sF*ap91^POhFMren%wRO$Wx3VeD=YS~A5PsDNZU-?T}~KT
#M)Z4<B>)xb-TNpM1Wc0q_2=Oa@f)80nBFR9HYL$zs~S-h#tKHM@<HF63~efRK4$A@Ya?1(#Z^FiFowGbC$Pi5GW(N&d3eRZ#n7f
j!+#Zw2VmeF5K$O66_BC#0=0ZPCEEiygK|SABkrhM16ii-o*VWk!3o^g6FFf%dsgGWHLWd&jR-T(zH}QxCGccl~~5?lUT`L7gA(A
l-^i(<Wh6q1=`r@^Y((7c9!lR6Mz`wK-x6mm3WjAo)Mt33UP2|qSMX&Sq3+Uf&U&Xbs|^b7{f`zF>Yx^#(#mP5(ua@*4PkkCt}a?
89}~m;!S$z|8~cVHkGsv7GU);xfHfrJ(Ol76fe9+1rt9%#D$WXVYJ@L##D?yr~X^UNV4<0qJ(;XmrN&|A*5nizUWAqM}f9RpU<^-
h4OnqEF?6VxpUZkp3&1-?ikFAfQf`HVRzb-Tt|HOXnvJ)(aC+)u*gC1|1<7i_~bDE0dS5$59L@(p)iUAEGTttg#Ou`*~A1v+oNzV
1GmsJi^u9Ec>p#+=Fb-G?*4~XOx#WVYq~0+F#oFH1fn}b&^QV2yoTW-8X|zj?+PjN9V66}P_8xK^3OVTltx^ZVK6AR&A{fpc~H<o
Rn&v1&k=8MAqe(A;~>Bhm9Uw45%Kbxgi1Ha>fnO4%n89e)38qM4-1FM?h3y%Bej>w9nrtZU-v5GkS@lOkRKmF1*Q8N!zTrxG1~1r
qgPDyd}no53e*56KoSV^U*IWbjSt>3d0f^A@)P?3P2<)X2FF^5E$YDPhkJ_$%Eu?3BVLWO!sx~w^lIclJNoTX$ab;j(t9jdtDA#(
Zp~kMMTGZ!g2J-7pE7D0<3tl|(<;zO0ow0Eh$d=evaO$O#l(!~;QCe|W`R4<p-@6yq*p->@PqBSUw>%0_l`6oXo9LA00Nha0MW*@
FPl9Nh&#M~(Z!@ng?^F*$BfPaD@BOcEWer|t#Df3SP+r9AjU5P1uIR&MqQtA;|zKo6F~7F`#)B@u~ZHD-Z8|gBY<BfW3mBuETi1l
3DZng(XJU6Lp_;30Oe;@9arfA!9hy!VNjbeiSF;uCz293Mz18H-Npgu=3lA>t#FixR73kt)!5f@qjC~DD+wkYG!A>C90@I(0X>-P
;&+aoj0Z;vh)TwaJl}AHLl46J6ajX29uf0#I{}-}<EdrDyUG8j*yboVX^tP>up(UiZ&eq-Kkpbu=(QC42Gn5xt^=fTgChD+zBESH
&A@ojAH#T@T}gEJqL+!fC({|9DE%Xm!6Vg`P3?SUwm^=D(4*E#I0_%mJJbsJnQo3>hqPWb8P{S)(1!g6_AYA=6t-V7;gNAT;#w3(
aC4od#HWd!q0+T5v)Q$$cJ9yg{6Ici!F@_bq{VI|L`rlYndqU;8sfl*3LX@QJGF*8u|dL?;Wo0Mv`BZ<t!}claBG9WySD0BDQ3^{
^0_)wh9v3Wwz6tjH~AqXYUu_6lA3sr@5Qoc*?_@mP42h4PU(OhkV4FE!m869PL}jka>B`NQb;^=*PZKUlw0~>D%X`KY<yM`d(asC
ql9s=cdVWR({UIPl{+rN)eSVwAeUd2&`!wh7E}(LhL<{Hu$}B$#K%;K16SaM`u3dMYQh)_)j#9WLVVAqIVAG2zRX)5gCuJX{ZIbd
j0UW5pZ`QNv9HTJ)^W<@@3BAHS_G1&vXO5gg=$E65}6K3<OCxqbY5fQEZ%%Reo;(8#l~pyYZ|$mf$IQItuUTD&hH-V7IgdXgmD}%
UuwQoyve~@PhNAbspcXO;>B;OV;=!gtve&IWD_6ra^ziPRX0=9A*$I6u&2#Y(Xl72AAE?pX8r%3cGK+Q0i`N0%G3!xca7O!WHrCT
*>xA7=a?*Gz5Bj8CP0B(OFs7^md71JQCw2PpJd=(kCg#zK^*M&b%Cx>>cGRbX5Y~IyH5E;Ntem<>KpIRF$~_G&Gfq!;2oSl7t3a0
)cx`wFr=eH+fhxBbhs7d|5y?ou$9+C(eZ`4{X{=rDt6pUhNgq@y@C;pqfc9MsI4o3f+_nPK?lBK1j7MTQik{}=GM=xnu(eN#o@17
-5^@Z-I1-P2j=n18UvjtxYF6wsFzSNwRQ%K!qF*tTrZ7iF)c+LGP`}^+MZc)8>kT+d`Vw|A5olCP&Jt`QdDLuV5RK~U%cnfSh|H4
d`mTw_cEIKRzr67iBstfC^hlo_csAsbXfU?KX~WGZS6Onn-Gjn5Oog(6$Z0$#UpLKg6*1~Oc>)lvj{qCDkYe@s#Tmj+gjLzgGgJ^
#1qD+F2_0Du>KJ9!BMR!Gq1s={h8pa+rJ1(jI%_-g{lw5Pd+67!ckrWLuavyp*A$V*Y&(yDM$Ck5+NzwU+p{-0f6X)^*(=ubuClD
RWT{^YmC=S{lSGujaD8H98{OW6m>!ow%y3ud$-h`>P2&uf2p<)^2~4RLeFrGSIk0sIk0$)uw@R(Q^x&q-(_9gZvai%zL&g<CA1oG
<-YotI>8U^D63PzJban}qnqVYuvHrObqiHW@G~UdHuLAJgeetr9NpVWxr6Ps&xJDLY#W9%d|l*%0TCUNs-)?~MC%$+D)ipNWBpH4
jx6o!=nY>vZXG-7*}#`x-|T<->=@Pjl7{{;O@QAOQHV#+A<`IcOP6Du-m?=Ek!P`WbvPS2X*EUO52t{~6m|JUNkmN9>0i`uM=53%
xzkDr;QlFz;!p!_HZ+0t=lR<*XyNQyDXi@}q@W!J>m=Ul{VPraJN%A(Njvgr2j3vnT;Ge>%E~CrX6?hpAYQCU*nF*(rn)$}lMhAg
t>^}XV!8Bqlmf0ZFBx@dU!f5w{c4u&$`;LPB$Pt=3E{so&sfk6diFYrawkmZ={cc%7UGjZN~dTUX|Q_y`$?F58{=I-Ri+Am{g2t%
h{qTElM<PdP4JEXZcai`!Vm|BA61Oj5hDSJSGyF9$g@%r%lwDXnTwfsQW;XGmQ@6Ll~Qm6zCz~hKm;1|qN*{xJa6>{zA6F_UYmoT
skUal7gP}Fz%^>~6LgT*X9QXA)vf@n_}C(6`<k;qz$Polpj<d6MBu}eMnKcuDy4{vhnwXYJ%Y2N_Z3fqVq?=y{02AumShOzj{m$V
;T!7}D`1&VpsY(vGcH9wAp1KVLTY{ATsDvmM!m4paY}AYtV6w$VR>Or15~ACdB=Qw))~$&LV)#v?Qdyz+@X~r>O0~YmDRq|Av}Mv
;_w+<;Sx&O-02@jFn?0%^h>c(gc9mG^8AqIJ6K8U0lh(0V*VG&v0Kp|3tSh^8mUqLwE+S*@fg~NJng7R4ZbE>$z3YyJNR8cZf47B
>!LZIP9x5Zleg^4$qxtD@=LS<0k*6(|M>#1*TS5LLa5Q8uS0WbZW2(iv^XQ7+|Z6C$rD@LE~?)X=YTuL@BgXMLIm8DiLYkh3&FY2
Vl?ZwP`RTph^$?s4<p~HXH!>c@%~@ozc%06Q$BwJs+yA}in#FF@$MMGnoo|kynB!L2SL7w(RN3~@D`${wRYvkyUV8L_mp?HjLUHx
pHyE}k~cO0ex+p#Vb-07ta+}DsCk4aA$<(DVoA_CrmL;{n526EkReo_c2<g=&Q_IPLQeO&VQdtMx7(}%>2I2<MhSa1gDBD{1?}Dj
WaKEg*)w3FUzzSLOmSs7xi6UOAHS`Q??#*^z0B3Z&fDpWeZH~s0H!o}&~gzjEy8CI@PBcq0kam8$xi!!?XXg0c`9O=iVV}Lnpbs~
wcPiW-z-F(X{L~f{gUBb46Tu@S-~-B-jlHM)5#n;U(%i#%GhZ_Sg#=%v9QTjpzWe3eQz@rwtdjURED4VZ{x>k_Ys<t5#>D??z|7v
%k-)gT>&iL24g%t7a59xSx{Co4WDHTTTcLsL)p<7Su7)!`;b&Obe5f@L9mIsmtpgUEsBi;u;)S@`c&BMhs2JZ=bDSfQe7!_zmgn}
i3jUs5(bI4sR+u4VDc&fRi++`)UO_|-q9j1t&>vWj_LgeU>kFKoK1PU8t3V#ZYQ4-ZFI{Em>#Et{9o=@`h=7torvo$6`@Hcg$zkZ
E5O*_80i>R!_npg8hT2+b9>O-kRb2Ql}(6Goe*%-d=06u2fAFX?eir9F&>^4d*W`!-o<mTedOgI)G9p@NiK+s5Rt%BO@ahV{P>~L
LDK!Zp{t)WFaXZ{Li1`WD7!m4dVa(^)9*Z&Ponw(Fe&-$J)=O1wW|X#qth7#6C+Hfl}^jdZT@sJ6Vkzu#bW%cxEmBRZs&4k()KsP
<OnfBTgNw;zWz@TH7IBMG=xFUr-P!PjCOVIiBC~ujZ8-@xRb7;WhM-Mdi|GW?X1@1)RL+5LC=rX*1C0Rs)k^dy`iB4!qJ=u2-#s!
EH-sl+z-z?sEs&5O^u%^uTN_q0B9PyLY9KXq@=;Nj|S8jOQ!b2;-J{4oDlpYW1}R?D>?W?yw)76f&{DUP?drLgIj@`rQJxFkd#8C
z~%x<)?IKt#xm=66<?hp`@B&4|Mher<FqXEu#bF+*>B=R(tpmfM&d7Qw)k^i_{L@{5yURzp^%|^j~RLStvsrin^0CB0Y4~}XVE^G
u-~YWhYuq3J%R3!r)C5JsTnLA)qt~I&4=9@3#oe!Zgu&!I3n_QT#iHb!N?UK!J661rx`Ys6@+Ahqkad6D$Nk#VeFmq2uyQvGN3L=
GG!lMWN@VbC&<S*ghI~6k&$RtWliANIA31P@NH-$0BaqnWh!d{SPkxj{(Jw}*kFecg-ClhKq<@`B%hiHQ-ok9muzAu?UgY6jlc#Z
G*V_wyTQyh*<v@B53j1sp{3wb`$rp|)Kb3p2K_1iad^YMm$ip1lQZ<f6I6|!;#QJmpuHkZsF2&uiyVl76&#dR=P>7fj=>hvP6x}(
`b(hAH&q?o;=xPkiyTvxMvVU1G@yl{4*m|4>cghhcRviWtZVfaz^=V&zG&B8-9qtp`=>uPu`NyIE<Rku9lop9AXQ=%QPd+q_Bjzy
U(nACi%$X_*Ab3}gFQHvCU}V>K#V!ZOd`=Olb_|swht*xZ#2gZc)LCBb;rD}q$s%G0DBi{AGh1qA5tA`jh1yI5b+w3?}xWO<(Lyc
`^mv(%RX6@2n(S6IWWLY`Fh1&bpfR<fbe%O)(==V>1P@@<eU@(^kbyr{eY?2?0}qpR&@17H`x4*41pEs80BttN#l(0%ZD%$+?R&7
x0E*6ihk_i`Rn@Xp|Z1|FM4!<Y&bM(ptOf35(x~sXFfcw#Xd`F#8!N*HhjE`&0gpLOLS>%5l%Bwt-|WTiT*`&HSfiC0cup(7m7{x
^&ncTwS4;%);@nHE`>EFW{*fQOH<QN@heLi$f1P4sRcfm+>xj(!eleF+S01}Tx!=Ob8QaLY0=cEU%D_~J<VQO{<GBurKsI8mTDGv
<N?6#a%c6bto}1TJv?~CGiM}PtqV<zYZvua2c|}z<GKdIvM&wZz#vmiOCH~aMQqc_BZ3&7B8D(loF=*i*b4Gu#y#u$Nv!TqDpL9P
di&^7AAGn;<1{Qt2SD&{mvnYcI%sh{@$ph^*@j3d&tQXN!IW9km!sD>KR3XV5DTXT*m}TZWlN5Hiv`~+${1AGVdnZDz%~ZUecrPe
gB4RelS^dsrO`l2U4z2w;=oi*3w6h=9Fh$@?MD>k*wIS&40ytOa#vGRT#^6)iMy*{Qj2$000Hdl1?=$@og|EXvBYQl0ssI200dcD
"""


def main():
    bound_lo = verify_lower_bound_exact()
    bound_hi = verify_upper_bound_exact()
    assert bound_lo < bound_hi
    lo_str = f"{bound_lo.numerator}/{bound_lo.denominator}"
    hi_str = format_fraction_upper_bound(bound_hi, 18)
    assert Fraction(lo_str) == bound_lo
    assert bound_hi <= Fraction(hi_str)
    assert Fraction(lo_str) > Fraction(-68, 100)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

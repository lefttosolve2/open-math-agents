"""Certified lower bound g_d >= 127/200 = 0.635 for the spin-1/2 Shastry-Sutherland model.

Proves that the dimer-singlet product state |S> is the exact unique gapped ground state
of H(g) = sum_{dimers} S_i.S_j + g sum_{square bonds} S_i.S_j on every periodic 2L x 2L
Shastry-Sutherland torus (L >= 4), and hence e_0(g) = -3/8 in the thermodynamic limit,
at g = 127/200 = 0.635 (and thus g_d >= 127/200). Combined with the elementary Neel
product-state upper bound g_d <= 1, outputs {"interval": ["127/200", "1"]}.

Verification steps (100% self-contained, zero floating-point trust):
  1. Exact symbolic wallpaper-group (p4g) identity check in fractions.Fraction on the
     periodic 12x12 (L=6) torus (288 group elements, 72 dimers, 288 square bonds),
     verifying that every zero-sum dressing operator cancels identically to 0 and that
     sum_{g in G_L} g . H_STAR9 = 4 * (H_L(127/200) + (3/8) N_L I).
  2. Exact D2 x Z2 symmetry blocking of all C(18, 9) = 48,620 Sz=0 basis states of the
     9-dimer (18-spin) cluster STAR_9 into 8 blocks whose dimensions sum to 48,620.
     By SU(2) invariance on an even number of spin-1/2s, H_STAR9|_{Sz=0} >= 0 implies
     H_STAR9 >= 0 on the full 2^18-dimensional Hilbert space.
  3. Exact congruent integer scaling tilde_H^(b) = D_b H^(b) D_b (D_b^2 = diag(s_r) in
     {2, 4, 8}), eliminating all square roots so every entry of Q0 * tilde_H^(b) is an
     exact int64 integer. Checks exact symmetry M == M^T and exact dimer-singlet kernel
     M v_tilde == 0 in exact int64 arithmetic.
  4. Exact positive definiteness of tilde_H^(b) (+ rank-1 shift on the unique singlet
     block) via untrusted float64 Cholesky followed by 2-part Ozaki exact-integer
     multiplication L_q L_q^T (verified bit-exact: every dot product sum_k |a_ik b_jk|
     provably < 2^52) and exact int64 weighted Gershgorin check
     sum_j |R_{ij}| < mu * s_r[i] for every row i in all 8 blocks.
"""

import gc
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import numpy as np


# ---------------------------------------------------------------------------
# Certificate data: g = 127/200 = 0.635, exact rational weights x_k = num_k / D_x
# ---------------------------------------------------------------------------

G_FRAC = Fraction(127, 200)
MU_FRAC = Fraction(1, 2048)
D_X = 12800
WEIGHTS_NUM = [
    4322, 3093, 2825, 2560, 6635, 4225, 2894, 2502, -231, 574, 236, -36, 95,
    53, -443, -28, 79, -189, -41, 41, 797, -1455, -573, -577, 33, -128, 193,
    23, 410, -100, -478, -126, 570, 284, -71, -77, 68, -608, -994, 1070, -755,
    -255, -39, -392, -570, 269, 589, 389, 430, 52, 169, 44, 80, 163, 107, 1,
    -205, 190, 72, -85, 1, 179, 478, 679, 1321, -165, 101, -486, -510, -123,
    67, -146, 211, -246, 365, 291, -13, -223, -534, 1919, 747, -1803, 866,
    -67, 723, 63, -350, -1481, 259, -1794, -112, 124, -248, -931, 547, 159,
    -121, 82, -296, 206, -13, -44, -79, 119, -1262, 1740, -918, -758, 321,
    -2145, -801, 1070, -505,
]

# 9-dimer (18-spin) D2-symmetric star cluster STAR_9
STAR_9 = [
    (0, 1), (-1, 0), (-1, 2), (1, 0), (1, 2),
    (-2, 1), (0, -1), (0, 3), (2, 1),
]

K_LOC = 48  # Common exact integer denominator of all 9 local operator tables


# ---------------------------------------------------------------------------
# 1. Exact Shastry-Sutherland lattice & wallpaper group G (p4g)
# ---------------------------------------------------------------------------

def dimer_sites(d):
    px, py = d
    if px % 2 == 0:
        return ((px, py), (px + 1, py + 1))
    return ((px, py + 1), (px + 1, py))


def site_to_dimer(s):
    x, y = s
    if x % 2 == 0 and y % 2 == 1:
        return (x, y), 0
    if x % 2 == 1 and y % 2 == 0:
        return (x - 1, y - 1), 1
    if x % 2 == 1 and y % 2 == 1:
        return (x, y - 1), 0
    return (x - 1, y), 1


def dimer_base_triangles(d):
    px, py = d
    apices = [(px + 1, py), (px, py + 1)] if px % 2 == 0 else [(px, py), (px + 1, py + 1)]
    return [(d, w) for w in apices]


def apply_point_op(op_id, s):
    x, y = s
    if op_id >= 4:
        x, y = y - 1, x + 1
    for _ in range(op_id % 4):
        x, y = 1 - y, x
    return (x, y)


def transform_site(op_id, tx, ty, s):
    x, y = apply_point_op(op_id, s)
    return (x + 2 * tx, y + 2 * ty)


def transform_dimer(op_id, tx, ty, d):
    u, v = dimer_sites(d)
    nu = transform_site(op_id, tx, ty, u)
    nv = transform_site(op_id, tx, ty, v)
    nd1, i1 = site_to_dimer(nu)
    nd2, i2 = site_to_dimer(nv)
    assert nd1 == nd2 and {i1, i2} == {0, 1}
    return nd1


def canon_dimer_pair(d1, d2):
    best = None
    for op in range(8):
        p1 = transform_dimer(op, 0, 0, d1)
        p2 = transform_dimer(op, 0, 0, d2)
        for anchor in (p1, p2):
            tx, ty = -(anchor[0] // 2), -(anchor[1] // 2)
            q1 = (p1[0] + 2 * tx, p1[1] + 2 * ty)
            q2 = (p2[0] + 2 * tx, p2[1] + 2 * ty)
            cand = (q1, q2) if q1 <= q2 else (q2, q1)
            if best is None or cand < best:
                best = cand
    return best


def canon_dimer_site(d, w):
    best = None
    for op in range(8):
        pd = transform_dimer(op, 0, 0, d)
        pw = transform_site(op, 0, 0, w)
        tx, ty = -(pd[0] // 2), -(pd[1] // 2)
        cand = ((pd[0] + 2 * tx, pd[1] + 2 * ty), (pw[0] + 2 * tx, pw[1] + 2 * ty))
        if best is None or cand < best:
            best = cand
    return best


def canon_dimer_bond(d, w1, w2):
    best = None
    for op in range(8):
        pd = transform_dimer(op, 0, 0, d)
        pw1 = transform_site(op, 0, 0, w1)
        pw2 = transform_site(op, 0, 0, w2)
        tx, ty = -(pd[0] // 2), -(pd[1] // 2)
        qd = (pd[0] + 2 * tx, pd[1] + 2 * ty)
        qw1 = (pw1[0] + 2 * tx, pw1[1] + 2 * ty)
        qw2 = (pw2[0] + 2 * tx, pw2[1] + 2 * ty)
        cand = (qd, (qw1, qw2) if qw1 <= qw2 else (qw2, qw1))
        if best is None or cand < best:
            best = cand
    return best


def canon_G_tuple(dimers_list, sites_list):
    d0 = dimers_list[0]
    sigs = []
    for op in range(8):
        im0 = transform_dimer(op, 0, 0, d0)
        dx, dy = 0 - im0[0], 1 - im0[1]
        if dx % 2 != 0 or dy % 2 != 0:
            continue
        tx, ty = dx // 2, dy // 2
        ds = tuple(transform_dimer(op, tx, ty, d) for d in dimers_list)
        ss = tuple(transform_site(op, tx, ty, s) for s in sites_list)
        sigs.append((ds, ss))
    return min(sigs)


def find_star9_automorphisms(dimers, sites):
    site_set = set(sites)
    site_to_idx = {s: i for i, s in enumerate(sites)}
    dimer_set = set(dimers)
    perms = set()
    for op in range(8):
        for tx in range(-4, 5):
            for ty in range(-4, 5):
                if all(transform_dimer(op, tx, ty, d) in dimer_set for d in dimers):
                    img = [transform_site(op, tx, ty, s) for s in sites]
                    if set(img) == site_set:
                        perms.add(tuple(site_to_idx[s] for s in img))
    return sorted(perms)


# ---------------------------------------------------------------------------
# 2. Exact rational local operator tables (exact integers after * K_LOC = 48)
# ---------------------------------------------------------------------------

def _sdot_frac(n_loc, i, j):
    dim = 1 << n_loc
    M = [[Fraction(0)] * dim for _ in range(dim)]
    for c in range(dim):
        bi = (c >> i) & 1
        bj = (c >> j) & 1
        if bi == bj:
            M[c][c] += Fraction(1, 4)
        else:
            M[c][c] -= Fraction(1, 4)
            r = c ^ ((1 << i) | (1 << j))
            M[r][c] += Fraction(1, 2)
    return M


def _eye_frac(dim):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(dim)] for i in range(dim)]


def _add_frac(A, B, cA=Fraction(1), cB=Fraction(1)):
    n = len(A)
    return [[cA * A[i][j] + cB * B[i][j] for j in range(n)] for i in range(n)]


def _mul_frac(A, B):
    n = len(A)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        rowA = A[i]
        for k in range(n):
            v = rowA[k]
            if v:
                rowB = B[k]
                out_i = out[i]
                for j in range(n):
                    if rowB[j]:
                        out_i[j] += v * rowB[j]
    return out


def _to_int_transitions(M_frac):
    dim = len(M_frac)
    trans = defaultdict(list)
    for r in range(dim):
        for c in range(dim):
            assert M_frac[r][c] == M_frac[c][r]
            v = M_frac[r][c]
            if v != 0:
                assert r.bit_count() == c.bit_count()
                iv = v * K_LOC
                assert iv.denominator == 1
                trans[c].append((r, int(iv.numerator)))
    return dict(trans)


def build_local_tables():
    """Exact SU(2)-invariant local operator matrices scaled by K_LOC = 48."""
    Pt2 = _add_frac(_sdot_frac(2, 0, 1), _eye_frac(4), Fraction(1), Fraction(3, 4))
    TS3 = _add_frac(_sdot_frac(3, 0, 2), _sdot_frac(3, 1, 2))
    I16 = _eye_frac(16)
    Pt1_4 = _add_frac(_sdot_frac(4, 0, 1), I16, Fraction(1), Fraction(3, 4))
    Pt2_4 = _add_frac(_sdot_frac(4, 2, 3), I16, Fraction(1), Fraction(3, 4))
    PtPt4 = _mul_frac(Pt1_4, Pt2_4)
    T1T2 = _add_frac(
        _add_frac(_sdot_frac(4, 0, 2), _sdot_frac(4, 0, 3)),
        _add_frac(_sdot_frac(4, 1, 2), _sdot_frac(4, 1, 3)),
    )
    T1T2_sq = _mul_frac(T1T2, T1T2)
    P0tt4 = _mul_frac(PtPt4, _add_frac(T1T2_sq, I16, Fraction(1, 3), Fraction(-1, 3)))
    P1tt4 = _mul_frac(
        PtPt4,
        _add_frac(_add_frac(T1T2_sq, T1T2), I16, Fraction(-1, 2), Fraction(1)),
    )
    assert sum(P0tt4[i][i] for i in range(16)) == 1 and _mul_frac(P0tt4, P0tt4) == P0tt4
    assert sum(P1tt4[i][i] for i in range(16)) == 3 and _mul_frac(P1tt4, P1tt4) == P1tt4
    PtSS4 = _mul_frac(Pt1_4, _sdot_frac(4, 2, 3))
    TS_ov = _add_frac(_sdot_frac(4, 2, 0), _sdot_frac(4, 3, 0))
    A_ov = _mul_frac(Pt1_4, TS_ov)
    B_ov = _mul_frac(TS_ov, Pt1_4)
    PtTS_ov_sym4 = _add_frac(A_ov, B_ov, Fraction(1, 2), Fraction(1, 2))
    PtTSPt_ov4 = _mul_frac(A_ov, Pt1_4)
    I32 = _eye_frac(32)
    Pt1_5 = _add_frac(_sdot_frac(5, 0, 1), I32, Fraction(1), Fraction(3, 4))
    TS2_5 = _add_frac(_sdot_frac(5, 2, 4), _sdot_frac(5, 3, 4))
    PtTS_disj5 = _mul_frac(Pt1_5, TS2_5)

    return {
        "Pt": (2, _to_int_transitions(Pt2)),
        "TS": (3, _to_int_transitions(TS3)),
        "PtPt": (4, _to_int_transitions(PtPt4)),
        "P0tt": (4, _to_int_transitions(P0tt4)),
        "P1tt": (4, _to_int_transitions(P1tt4)),
        "PtSS": (4, _to_int_transitions(PtSS4)),
        "PtTS_ov_sym": (4, _to_int_transitions(PtTS_ov_sym4)),
        "PtTSPt_ov": (4, _to_int_transitions(PtTSPt_ov4)),
        "PtTS_disj": (5, _to_int_transitions(PtTS_disj5)),
    }


# ---------------------------------------------------------------------------
# 3. Canonical STAR_9 operator basis & exact torus wallpaper-group check
# ---------------------------------------------------------------------------

def build_star9_operator_specs():
    sites = [s for d in STAR_9 for s in dimer_sites(d)]
    N = len(sites); D = len(STAR_9)
    site_to_idx = {s: i for i, s in enumerate(sites)}
    aut_perms = find_star9_automorphisms(STAR_9, sites)
    assert len(aut_perms) == 4

    op_specs = []
    # Alpha: 4 Aut-orbits of dimers
    dimer_orbs = sorted({tuple(sorted({perm[2 * i] // 2 for perm in aut_perms})) for i in range(D)})
    for orb in dimer_orbs:
        w = Fraction(1, len(orb))
        op_specs.append([(w, "Pt", (2 * di, 2 * di + 1)) for di in orb])
    n_a = len(dimer_orbs)

    # Beta: 4 Aut-orbits of base triangles
    tris = []; tri_pairs = set()
    for i, d in enumerate(STAR_9):
        for _, w in dimer_base_triangles(d):
            if w in site_to_idx:
                tris.append((i, site_to_idx[w])); tri_pairs.add((d, w))
    tri_orbs = sorted({tuple(sorted({(perm[2 * di] // 2, perm[wi]) for perm in aut_perms})) for (di, wi) in tris})
    for orb in tri_orbs:
        w = Fraction(1, len(orb))
        op_specs.append([(w, "TS", (2 * di, 2 * di + 1, wi)) for (di, wi) in orb])
    n_b = len(tri_orbs)

    # Zero-sum family 1: 2-dimer PtPt, P0tt, P1tt
    pair_by_G = {}
    for i in range(D):
        for j in range(i + 1, D):
            g_orb = canon_dimer_pair(STAR_9[i], STAR_9[j])
            a_orb = tuple(sorted({tuple(sorted((perm[2 * i] // 2, perm[2 * j] // 2))) for perm in aut_perms}))
            pair_by_G.setdefault(g_orb, set()).add(a_orb)
    for g_orb, a_orbs in sorted(pair_by_G.items()):
        a_orbs = sorted(a_orbs)
        if len(a_orbs) < 2:
            continue
        for tag in ("PtPt", "P0tt", "P1tt"):
            r0 = [(Fraction(1, len(a_orbs[0])), tag, (2 * a, 2 * a + 1, 2 * b, 2 * b + 1)) for (a, b) in a_orbs[0]]
            for k in range(1, len(a_orbs)):
                rk = [(Fraction(1, len(a_orbs[k])), tag, (2 * a, 2 * a + 1, 2 * b, 2 * b + 1)) for (a, b) in a_orbs[k]]
                op_specs.append(rk + [(-c, t, idxs) for c, t, idxs in r0])

    # Zero-sum family 2: non-triangle T_d . S_w
    ds_by_G = {}
    for i, d in enumerate(STAR_9):
        u, v = dimer_sites(d); cx, cy = 0.5 * (u[0] + v[0]), 0.5 * (u[1] + v[1])
        for w in sites:
            if w == u or w == v or (d, w) in tri_pairs:
                continue
            if (w[0] - cx) ** 2 + (w[1] - cy) ** 2 > 9.0:
                continue
            wi = site_to_idx[w]
            g_orb = canon_dimer_site(d, w)
            a_orb = tuple(sorted({(perm[2 * i] // 2, perm[wi]) for perm in aut_perms}))
            ds_by_G.setdefault(g_orb, set()).add(a_orb)
    for g_orb, a_orbs in sorted(ds_by_G.items()):
        a_orbs = sorted(a_orbs)
        if len(a_orbs) < 2:
            continue
        r0 = [(Fraction(1, len(a_orbs[0])), "TS", (2 * a, 2 * a + 1, wi)) for (a, wi) in a_orbs[0]]
        for k in range(1, len(a_orbs)):
            rk = [(Fraction(1, len(a_orbs[k])), "TS", (2 * a, 2 * a + 1, wi)) for (a, wi) in a_orbs[k]]
            op_specs.append(rk + [(-c, t, idxs) for c, t, idxs in r0])

    # Zero-sum family 3: Pt(d) * (S_w1 . S_w2) for disjoint dist^2 <= 2
    db_by_G = {}
    for i, d in enumerate(STAR_9):
        u, v = dimer_sites(d)
        for a, b in combinations(range(N), 2):
            w1, w2 = sites[a], sites[b]
            if w1 in (u, v) or w2 in (u, v):
                continue
            if (w1[0] - w2[0]) ** 2 + (w1[1] - w2[1]) ** 2 > 2:
                continue
            g_orb = canon_dimer_bond(d, w1, w2)
            a_orb = tuple(sorted({(perm[2 * i] // 2, tuple(sorted((perm[a], perm[b])))) for perm in aut_perms}))
            db_by_G.setdefault(g_orb, set()).add(a_orb)
    for g_orb, a_orbs in sorted(db_by_G.items()):
        a_orbs = sorted(a_orbs)
        if len(a_orbs) < 2:
            continue
        r0 = [(Fraction(1, len(a_orbs[0])), "PtSS", (2 * di, 2 * di + 1, s1, s2)) for (di, (s1, s2)) in a_orbs[0]]
        for k in range(1, len(a_orbs)):
            rk = [(Fraction(1, len(a_orbs[k])), "PtSS", (2 * di, 2 * di + 1, s1, s2)) for (di, (s1, s2)) in a_orbs[k]]
            op_specs.append(rk + [(-c, t, idxs) for c, t, idxs in r0])

    # Zero-sum family 4: symmetrized Pt(d1)(T_d2.S_w) and sandwiched Pt(d1)(T_d2.S_w)Pt(d1)
    dt_by_G = {}; dt_ov_by_G = {}
    for i, d1 in enumerate(STAR_9):
        for (j, wi) in tris:
            if j == i:
                continue
            g_orb = canon_G_tuple([d1, STAR_9[j]], [sites[wi]])
            a_orb = tuple(sorted({(perm[2 * i] // 2, perm[2 * j] // 2, perm[wi]) for perm in aut_perms}))
            dt_by_G.setdefault(g_orb, set()).add(a_orb)
            if sites[wi] in dimer_sites(d1):
                dt_ov_by_G.setdefault(g_orb, set()).add(a_orb)

    def make_ptts_term(c, d1i, d2i, wi, sand=False):
        u1, v1 = 2 * d1i, 2 * d1i + 1
        u2, v2 = 2 * d2i, 2 * d2i + 1
        if wi == u1:
            return (c, "PtTSPt_ov" if sand else "PtTS_ov_sym", (u1, v1, u2, v2))
        if wi == v1:
            return (c, "PtTSPt_ov" if sand else "PtTS_ov_sym", (v1, u1, u2, v2))
        assert not sand
        return (c, "PtTS_disj", (u1, v1, u2, v2, wi))

    for g_orb, a_orbs in sorted(dt_by_G.items()):
        a_orbs = sorted(a_orbs)
        if len(a_orbs) < 2:
            continue
        r0 = [make_ptts_term(Fraction(1, len(a_orbs[0])), a, b, wi, False) for (a, b, wi) in a_orbs[0]]
        for k in range(1, len(a_orbs)):
            rk = [make_ptts_term(Fraction(1, len(a_orbs[k])), a, b, wi, False) for (a, b, wi) in a_orbs[k]]
            op_specs.append(rk + [(-c, t, idxs) for c, t, idxs in r0])
    for g_orb, a_orbs in sorted(dt_ov_by_G.items()):
        a_orbs = sorted(a_orbs)
        if len(a_orbs) < 2:
            continue
        r0 = [make_ptts_term(Fraction(1, len(a_orbs[0])), a, b, wi, True) for (a, b, wi) in a_orbs[0]]
        for k in range(1, len(a_orbs)):
            rk = [make_ptts_term(Fraction(1, len(a_orbs[k])), a, b, wi, True) for (a, b, wi) in a_orbs[k]]
            op_specs.append(rk + [(-c, t, idxs) for c, t, idxs in r0])

    return sites, aut_perms, n_a, n_b, op_specs


def verify_torus_identity(sites, flat_terms, g_frac, L=6):
    """Exact Fraction check on the 2L x 2L torus proving the global wallpaper-group sum
    for all L >= 4 (STAR_9 has site span 5x5 < 2L)."""
    M = 2 * L
    def ws(s):
        return (s[0] % M, s[1] % M)
    def wd(u, v):
        wu, wv = ws(u), ws(v)
        return (wu, wv) if wu < wv else (wv, wu)

    torus_dimers = set()
    for tx in range(L):
        for ty in range(L):
            for d0 in ((0, 1), (1, 0)):
                u, v = dimer_sites((d0[0] + 2 * tx, d0[1] + 2 * ty))
                torus_dimers.add(wd(u, v))
    torus_sq = set()
    for x in range(M):
        for y in range(M):
            torus_sq.add(tuple(sorted(((x, y), ((x + 1) % M, y)))))
            torus_sq.add(tuple(sorted(((x, y), (x, (y + 1) % M)))))
    assert len(torus_dimers) == 2 * L * L and len(torus_sq) == 8 * L * L
    assert len({ws(s) for s in sites}) == 18

    G = [(op, tx, ty) for op in range(8) for tx in range(L) for ty in range(L)]
    for op, tx, ty in G:
        assert {wd(transform_site(op, tx, ty, u), transform_site(op, tx, ty, v)) for (u, v) in torus_dimers} == torus_dimers
        assert {wd(transform_site(op, tx, ty, u), transform_site(op, tx, ty, v)) for (u, v) in torus_sq} == torus_sq

    acc = defaultdict(Fraction)
    for coeff, kind, idxs in flat_terms:
        if coeff == 0:
            continue
        s_coords = [sites[i] for i in idxs]
        for op, tx, ty in G:
            ts = [ws(transform_site(op, tx, ty, s)) for s in s_coords]
            if kind == "Pt":
                key = ("Pt", wd(ts[0], ts[1]))
            elif kind == "TS":
                key = ("TS", (wd(ts[0], ts[1]), ts[2]))
            elif kind in ("PtPt", "P0tt", "P1tt"):
                d1, d2 = wd(ts[0], ts[1]), wd(ts[2], ts[3])
                key = (kind, (d1, d2) if d1 < d2 else (d2, d1))
            elif kind == "PtSS":
                d1 = wd(ts[0], ts[1])
                b2 = (ts[2], ts[3]) if ts[2] < ts[3] else (ts[3], ts[2])
                key = ("PtSS", (d1, b2))
            elif kind in ("PtTS_ov_sym", "PtTSPt_ov"):
                key = (kind, (wd(ts[0], ts[1]), wd(ts[2], ts[3]), ts[0]))
            elif kind == "PtTS_disj":
                key = ("PtTS_disj", (wd(ts[0], ts[1]), wd(ts[2], ts[3]), ts[4]))
            else:
                raise ValueError(kind)
            acc[key] += coeff

    pt_terms = {}
    sq_terms = defaultdict(Fraction)
    for (kind, payload), val in acc.items():
        if val == 0:
            continue
        if kind == "Pt":
            pt_terms[payload] = val
        elif kind == "TS":
            (u, v), w = payload
            sq_terms[wd(u, w)] += val
            sq_terms[wd(v, w)] += val
        else:
            raise AssertionError(f"Zero-sum failure: {kind} {payload} = {val}")

    assert set(pt_terms.keys()) == torus_dimers and set(pt_terms.values()) == {Fraction(4, 1)}
    assert set(sq_terms.keys()) == torus_sq and set(sq_terms.values()) == {Fraction(4, 1) * g_frac}
    return len(G)


# ---------------------------------------------------------------------------
# 4. Exact D2 x Z2 blocking + low-RAM exact-integer Ozaki Cholesky verifier
# ---------------------------------------------------------------------------

def build_g8_orbits(N, states, aut_perms):
    ns = len(states)
    id_p = tuple(range(N))
    non_id = [p for p in aut_perms if p != id_p]
    g1, g2 = non_id[0], non_id[1]
    g3 = tuple(g1[g2[i]] for i in range(N))
    assert set(aut_perms) == {id_p, g1, g2, g3}
    for p in (g1, g2, g3):
        assert all(p[p[i]] == i for i in range(N))

    def perm_states(st, p):
        out = np.zeros_like(st)
        for src in range(N):
            out |= ((st >> src) & 1) << p[src]
        return out

    full_mask = (1 << N) - 1
    p1 = perm_states(states, g1)
    p2 = perm_states(states, g2)
    p3 = perm_states(states, g3)
    imgs = [states, states ^ full_mask, p1, p1 ^ full_mask, p2, p2 ^ full_mask, p3, p3 ^ full_mask]
    img_idx = np.vstack([np.searchsorted(states, im) for im in imgs])
    for k in range(8):
        assert np.array_equal(states[img_idx[k]], imgs[k])

    min_idx = np.min(img_idx, axis=0)
    rep_indices = np.nonzero(min_idx == np.arange(ns))[0]
    orb_imgs = img_idx[:, rep_indices]
    orb_sizes = np.array([len(set(orb_imgs[:, k].tolist())) for k in range(len(rep_indices))], dtype=np.int64)
    assert int(np.sum(orb_sizes)) == ns

    blocks = []
    total_dim = 0
    for s1 in (1, -1):
        for s2 in (1, -1):
            for sf in (1, -1):
                chi = np.array([1, sf, s1, s1 * sf, s2, s2 * sf, s1 * s2, s1 * s2 * sf], dtype=np.int8)
                stab_mask = (orb_imgs == rep_indices[None, :])
                stab_sum = np.sum(stab_mask * chi[:, None], axis=0)
                stab_cnt = np.sum(stab_mask, axis=0)
                assert np.all((stab_sum == stab_cnt) | (stab_sum == 0))
                kept_orbs = np.nonzero(stab_sum == stab_cnt)[0]
                d_b = len(kept_orbs)
                total_dim += d_b
                state_to_row = np.full(ns, -1, dtype=np.int32)
                state_to_sgn = np.zeros(ns, dtype=np.int8)
                kept_reps = rep_indices[kept_orbs]
                for g_i in range(8):
                    targets = orb_imgs[g_i, kept_orbs]
                    state_to_row[targets] = np.arange(d_b, dtype=np.int32)
                    state_to_sgn[targets] = chi[g_i]
                blocks.append({
                    "key": (s1, s2, sf),
                    "d_b": d_b,
                    "reps": states[kept_reps],
                    "s_r": orb_sizes[kept_orbs],
                    "state_to_row": state_to_row,
                    "state_to_sgn": state_to_sgn,
                })
    assert total_dim == ns
    return blocks


def main():
    t0 = time.time()
    sites, aut_perms, n_a, n_b, op_specs = build_star9_operator_specs()
    assert len(WEIGHTS_NUM) == len(op_specs)
    x_fracs = [Fraction(v, D_X) for v in WEIGHTS_NUM]
    assert sum(x_fracs[:n_a]) == Fraction(1, 1)
    assert sum(x_fracs[n_a:n_a + n_b]) == Fraction(2, 1) * G_FRAC

    flat_terms = [
        (xk * c_loc, kind, idxs)
        for xk, spec in zip(x_fracs, op_specs)
        if xk != 0
        for c_loc, kind, idxs in spec
    ]

    # Step 1: Exact symbolic wallpaper-group check on L=6 (12x12) torus
    t1 = time.time()
    n_G = verify_torus_identity(sites, flat_terms, G_FRAC, L=6)
    print(f"[1/4] Torus identity (L=6, |G|={n_G}, g={G_FRAC}) verified in {time.time()-t1:.2f}s", file=sys.stderr, flush=True)

    # Exact common integer denominator Q0
    Q0 = 512 * K_LOC
    for coeff, _, _ in flat_terms:
        Q0 = math.lcm(Q0, coeff.denominator * K_LOC)
    Q0 = math.lcm(Q0, MU_FRAC.denominator)
    int_terms = []
    for coeff, kind, idxs in flat_terms:
        val = coeff * (Q0 // K_LOC)
        assert val.denominator == 1
        int_terms.append((int(val.numerator), kind, idxs))
    mu_int = int((MU_FRAC * Q0).numerator)
    assert (MU_FRAC * Q0).denominator == 1
    rank1_int = Q0 // 512
    assert rank1_int * 512 == Q0

    # Step 2: Local integer transition tables + D2 x Z2 symmetry blocks
    t2 = time.time()
    local_tables = build_local_tables()
    N = 18; D = 9
    st_list = []
    for bits in combinations(range(N), N // 2):
        m = 0
        for b in bits:
            m |= (1 << b)
        st_list.append(m)
    states = np.array(sorted(st_list), dtype=np.int64)
    assert len(states) == 48620
    blocks = build_g8_orbits(N, states, aut_perms)

    singlet_masks = np.empty(512, dtype=np.int64)
    singlet_sgns = np.empty(512, dtype=np.int64)
    for mask in range(512):
        b = 0; sgn = 1
        for i in range(D):
            if (mask >> i) & 1:
                b |= (1 << (2 * i + 1)); sgn = -sgn
            else:
                b |= (1 << (2 * i))
        singlet_masks[mask] = b
        singlet_sgns[mask] = sgn
    singlet_idx = np.searchsorted(states, singlet_masks)
    assert np.array_equal(states[singlet_idx], singlet_masks)
    print(f"[2/4] Built 8 D2xZ2 blocks (dims={[b['d_b'] for b in blocks]}, sum=48620) in {time.time()-t2:.2f}s", file=sys.stderr, flush=True)

    # Exact Ozaki fixed-point scaling (S = 2^s_exp, B = 2^b_exp)
    Q0_pow2 = Q0 & -Q0
    Q0_odd = Q0 // Q0_pow2
    s_exp = 23
    while 200 * Q0_odd * (1 << (2 * s_exp)) >= (1 << 62):
        s_exp -= 1
    S = 1 << s_exp
    B = 1 << 12  # 4096 -> |L_lo| <= 2048, |L_hi| <= 25000 (both fit in int16!)
    assert (S * S) % Q0_pow2 == 0
    scale_M = (S * S) // Q0_pow2
    scale_L = Q0_odd
    common_denom = Q0_odd * S * S
    print(f"[3/4] Exact Ozaki params: Q0={Q0} (odd={Q0_odd}), S=2^{s_exp}, B={B}, mu={MU_FRAC}", file=sys.stderr, flush=True)

    # Step 3: Build & certify each block one at a time (strip-wise Ozaki keeps peak RAM < 900 MB!)
    STRIP = 512
    singlet_blocks = 0
    worst_ratio = 0.0
    for b_idx, blk in enumerate(blocks):
        tb = time.time()
        d_b = blk["d_b"]
        reps = blk["reps"]
        s_r = blk["s_r"]
        st2row = blk["state_to_row"]
        st2sgn = blk["state_to_sgn"]

        M_int64 = np.zeros((d_b, d_b), dtype=np.int64)
        for coeff_int, kind, idxs in int_terms:
            _, trans = local_tables[kind]
            c_codes = np.zeros(d_b, dtype=np.int32)
            mask_clear = 0
            for k, bit_pos in enumerate(idxs):
                c_codes |= (((reps >> bit_pos) & 1).astype(np.int32) << k)
                mask_clear |= (1 << bit_pos)
            base_reps = reps & (~mask_clear)

            for c_code, r_list in trans.items():
                cols = np.nonzero(c_codes == c_code)[0]
                if len(cols) == 0:
                    continue
                b_cols = base_reps[cols]
                s_cols = s_r[cols]
                for r_code, val_int in r_list:
                    add_mask = 0
                    for k, bit_pos in enumerate(idxs):
                        if (r_code >> k) & 1:
                            add_mask |= (1 << bit_pos)
                    y_idx = np.searchsorted(states, b_cols | add_mask)
                    rows = st2row[y_idx]
                    valid = (rows >= 0)
                    if not np.any(valid):
                        continue
                    deltas = (coeff_int * val_int) * s_cols[valid] * st2sgn[y_idx[valid]].astype(np.int64)
                    M_int64[rows[valid], cols[valid]] += deltas

        assert np.array_equal(M_int64, M_int64.T), f"Block {blk['key']} not symmetric!"

        # Check exact dimer-singlet kernel on block b*
        proj_num = np.zeros(d_b, dtype=np.int64)
        s_rows = st2row[singlet_idx]
        s_sgns = st2sgn[singlet_idx].astype(np.int64) * singlet_sgns
        for rr, sg in zip(s_rows, s_sgns):
            if rr >= 0:
                proj_num[rr] += sg
        if np.any(proj_num != 0):
            singlet_blocks += 1
            assert np.all(proj_num % s_r == 0)
            v_tilde = proj_num // s_r
            assert int(np.sum(s_r * v_tilde * v_tilde)) == 512
            assert np.all(M_int64 @ v_tilde == 0), "Exact dimer-singlet kernel check failed!"
            nz = np.nonzero(proj_num != 0)[0]
            u_nz = proj_num[nz]
            M_int64[np.ix_(nz, nz)] += rank1_int * np.outer(u_nz, u_nz)

        # Shift by -mu * D_b^2 and safely compress M_int64 -> M_int (int32, 153 MB!)
        M_int64[np.arange(d_b), np.arange(d_b)] -= mu_int * s_r
        max_M = int(np.max(np.abs(M_int64)))
        assert max_M < (1 << 30) and max_M * scale_M < (1 << 62)
        M_int = M_int64.astype(np.int32)
        del M_int64

        # Untrusted float64 Cholesky (convert M_int -> M_f in-place scaled, compute L, free M_f)
        M_f = M_int.astype(np.float64)
        M_f *= (1.0 / float(Q0))
        L = np.linalg.cholesky(M_f)
        del M_f

        # Strip-wise in-place exact Ozaki quantization: L -> L_hi_f (in-place!) and L_lo_f
        L_lo_f = np.empty((d_b, d_b), dtype=np.float64)
        nh2 = 0.0
        nl2 = 0.0
        for i0 in range(0, d_b, STRIP):
            i1 = min(i0 + STRIP, d_b)
            Lq = np.round(L[i0:i1] * float(S)).astype(np.int64)
            Llo = ((Lq + (B // 2)) % B) - (B // 2)
            Lhi = (Lq - Llo) // B
            assert np.array_equal(Lhi * B + Llo, Lq)
            h_f = Lhi.astype(np.float64)
            l_f = Llo.astype(np.float64)
            L[i0:i1] = h_f
            L_lo_f[i0:i1] = l_f
            nh2 = max(nh2, float(np.max(np.sum(h_f * h_f, axis=1))))
            nl2 = max(nl2, float(np.max(np.sum(l_f * l_f, axis=1))))
        L_hi_f = L  # alias (zero extra allocation!)
        del L

        # Verify bit-exact IEEE-754 integer dot-product precondition (< 2^52)
        assert max(nh2, nl2, math.sqrt(nh2 * nl2)) < (1 << 52)

        # Strip-wise exact integer residual & exact weighted Gershgorin check (only 25 MB R_strip!)
        c_hh = scale_L * B * B
        c_hl = scale_L * B
        max_ratio_blk = 0.0
        for i0 in range(0, d_b, STRIP):
            i1 = min(i0 + STRIP, d_b)
            R_strip = M_int[i0:i1].astype(np.int64) * scale_M

            P = L_hi_f[i0:i1] @ L_hi_f.T
            assert np.all(P == np.floor(P))
            P_i = P.astype(np.int64)
            assert int(np.max(np.abs(P_i))) * c_hh < (1 << 62)
            R_strip -= P_i * c_hh

            P = L_hi_f[i0:i1] @ L_lo_f.T
            assert np.all(P == np.floor(P))
            P_i = P.astype(np.int64)
            assert int(np.max(np.abs(P_i))) * c_hl < (1 << 62)
            R_strip -= P_i * c_hl

            P = L_lo_f[i0:i1] @ L_hi_f.T
            assert np.all(P == np.floor(P))
            P_i = P.astype(np.int64)
            assert int(np.max(np.abs(P_i))) * c_hl < (1 << 62)
            R_strip -= P_i * c_hl

            P = L_lo_f[i0:i1] @ L_lo_f.T
            assert np.all(P == np.floor(P))
            P_i = P.astype(np.int64)
            assert int(np.max(np.abs(P_i))) * scale_L < (1 << 62)
            R_strip -= P_i * scale_L

            for local_i in range(i1 - i0):
                row_sum = int(np.sum(np.abs(R_strip[local_i]), dtype=np.uint64))
                lhs = row_sum * MU_FRAC.denominator
                rhs = MU_FRAC.numerator * int(s_r[i0 + local_i]) * common_denom
                assert lhs < rhs, f"Block {blk['key']} row {i0+local_i} Gershgorin failed!"
                ratio = lhs / rhs
                if ratio > max_ratio_blk:
                    max_ratio_blk = ratio
            del R_strip, P, P_i
        del M_int, L_hi_f, L_lo_f
        gc.collect()
        if max_ratio_blk > worst_ratio:
            worst_ratio = max_ratio_blk
        print(
            f"  Block {b_idx+1}/8 {blk['key']} (d={d_b:4d}): CERTIFIED "
            f"(worst Gershgorin ratio = {max_ratio_blk:.4f} < 1) [{time.time()-tb:.2f}s]",
            file=sys.stderr, flush=True,
        )

    assert singlet_blocks == 1
    print(
        f"[4/4] ALL 8 BLOCKS EXACTLY CERTIFIED in {time.time()-t0:.2f}s! "
        f"Worst ratio={worst_ratio:.4f} < 1 => g_d >= {G_FRAC} (0.635).",
        file=sys.stderr, flush=True,
    )
    print(json.dumps({"interval": [f"{G_FRAC.numerator}/{G_FRAC.denominator}", "1"]}))


if __name__ == "__main__":
    main()

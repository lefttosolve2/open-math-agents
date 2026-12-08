#!/usr/bin/env python3
"""Certified lower bound e_0 >= -113/250 = -0.452 for the spin-1/2 Heisenberg
antiferromagnet on the kagome lattice (J = 1, S_i = sigma_i / 2).

Method:
  1. D2-symmetric 16-site kagome cluster C16_D2 (8 complete triangles, 1 central
     hexagon, 24 nearest-neighbor bonds, |Aut(C16_D2)| = 4).
  2. SU(2)-invariant swap-word decomposition K_C (1-, 2-, 3-, and 4-swap words
     of pairwise disjoint site pairs) with exact rational weights (D_x = 262144).
  3. Exact fractions.Fraction wallpaper-averaging verification proving
       (1 / |G_L|) sum_{g in G_L} g . (K_C - (1/2) I) = H_L / (3 L^2)
     identically on every periodic L x L kagome torus for all L >= 5.
  4. Exact SU(2) reduction to S_z = 0 (dim = C(16, 8) = 12870) and exact
     G_8 = D2 x Z2 orthogonal blocking into 8 real symmetric blocks (1568..1667).
  5. Square-root-free congruent integer scaling M_tilde^(b) = Q0 * D_b (K_C^(b)
     - (e_lb + 1/2 + mu) I) D_b in Z^{d_b x d_b} with exact int64 symmetry
     assertion, followed by 3-part Ozaki error-free integer Cholesky (S = 2^25,
     B = 512) and exact integer weighted Gershgorin verification (zero reliance
     on floating-point rounding).

Output:
  Progress/diagnostics to stderr; final stdout line strictly JSON:
    {"interval": ["-113/250", "-3/8"]}
"""
import base64
import json
import math
import struct
import sys
import time
import zlib
from fractions import Fraction
from itertools import combinations, product

import numpy as np

# ---------------------------------------------------------------------------
# 1. Cluster definition (skew integer coordinates (u, v); forbidden: u,v odd)
# ---------------------------------------------------------------------------
# r(u, v) = (u + v/2, v * sqrt(3)/2); d^2((u1,v1), (u2,v2)) = du^2 + du*dv + dv^2.
# C16_D2 = 12-site Star of David around hexagon center (1, 1) plus 4 sites
# forming 2 opposite outer triangles -> 16 sites, 24 NN bonds, 8 triangles, |Aut|=4.
C16_D2 = (
    (-1, 0), (-1, 2), (0, -1), (0, 0),
    (0, 1), (0, 2), (0, 3), (1, 0),
    (1, 2), (2, -1), (2, 0), (2, 1),
    (2, 2), (2, 3), (3, 0), (3, 2),
)

D_X = 262144  # 2^18
E_LB = Fraction(-113, 250)  # -0.452
E_UB = Fraction(-3, 8)      # -0.375 (exact nearest-neighbor singlet covering bound)
MU_FRAC = Fraction(1, 32768)

# 2342 exact int32 weights (c_0..c_6 for NN bond orbits summing to D_X; c_7..c_2341
# for zero-sum 1-, 2-, 3-, and 4-swap orbit differences), zlib + base64 encoded.
WEIGHTS_B64 = (
    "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"
)


def is_kagome(p):
    return not (p[0] % 2 == 1 and p[1] % 2 == 1)


def dist2(p, q):
    du = p[0] - q[0]
    dv = p[1] - q[1]
    return du * du + du * dv + dv * dv


def point_op_p6m(op_id, p):
    """Apply element op_id in 0..11 of D6 around hexagon center (1, 1)."""
    x, y = p[0] - 1, p[1] - 1
    if op_id >= 6:
        x, y = y, x
    for _ in range(op_id % 6):
        x, y = -y, x + y
    return (x + 1, y + 1)


def find_automorphisms(sites):
    site_set = set(sites)
    site_to_idx = {p: i for i, p in enumerate(sites)}
    perms = set()
    for op_id in range(12):
        q0 = point_op_p6m(op_id, sites[0])
        for target in sites:
            du = target[0] - q0[0]
            dv = target[1] - q0[1]
            if du % 2 != 0 or dv % 2 != 0:
                continue
            mapped = [(point_op_p6m(op_id, p)[0] + du, point_op_p6m(op_id, p)[1] + dv) for p in sites]
            if all(m in site_set for m in mapped):
                perms.add(tuple(site_to_idx[m] for m in mapped))
    return sorted(perms)


def canon_swap_word_G(sites, word):
    """Canonical key of a swap word under the full infinite kagome wallpaper group p6m."""
    pts = [(sites[a], sites[b]) for a, b in word]
    best = None
    for op_id in range(12):
        q_pairs = [(point_op_p6m(op_id, p), point_op_p6m(op_id, q)) for p, q in pts]
        m_pt = min(x for pair in q_pairs for x in pair)
        tx, ty = -(m_pt[0] // 2), -(m_pt[1] // 2)
        cand = tuple(sorted(
            ((p[0] + 2 * tx, p[1] + 2 * ty), (q[0] + 2 * tx, q[1] + 2 * ty))
            if p < q else
            ((q[0] + 2 * tx, q[1] + 2 * ty), (p[0] + 2 * tx, p[1] + 2 * ty))
            for p, q in q_pairs
        ))
        if best is None or cand < best:
            best = cand
    return best


def canon_swap_word_Aut(aut_perms, word):
    """Canonical Aut(C)-orbit of a swap word (sorted tuple of words)."""
    orb = set()
    for perm in aut_perms:
        w2 = tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in word))
        orb.add(w2)
    return tuple(sorted(orb))


def build_operator_specs(sites):
    N = len(sites)
    assert all(is_kagome(p) for p in sites)
    aut_perms = find_automorphisms(sites)
    assert len(aut_perms) == 4, f"Expected |Aut|=4, got {len(aut_perms)}"

    nn_pairs = [(i, j) for i in range(N) for j in range(i + 1, N) if dist2(sites[i], sites[j]) == 1]
    assert len(nn_pairs) == 24
    all_pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    p2 = [(i, j) for (i, j) in all_pairs if dist2(sites[i], sites[j]) <= 16]
    p3 = [(i, j) for (i, j) in all_pairs if dist2(sites[i], sites[j]) <= 7]

    nn_aorbs = sorted({canon_swap_word_Aut(aut_perms, ((a, b),)) for (a, b) in nn_pairs})
    n_a = len(nn_aorbs)
    assert n_a == 7

    zero_groups = {}
    for (a, b) in all_pairs:
        if dist2(sites[a], sites[b]) == 1:
            continue
        w = ((a, b),)
        zero_groups.setdefault(canon_swap_word_G(sites, w), set()).add(canon_swap_word_Aut(aut_perms, w))

    for i1 in range(len(p2)):
        a, b = p2[i1]
        for i2 in range(i1 + 1, len(p2)):
            c, d = p2[i2]
            if a in (c, d) or b in (c, d):
                continue
            w = ((a, b), (c, d))
            zero_groups.setdefault(canon_swap_word_G(sites, w), set()).add(canon_swap_word_Aut(aut_perms, w))

    for i1 in range(len(p3)):
        a, b = p3[i1]
        for i2 in range(i1 + 1, len(p3)):
            c, d = p3[i2]
            if a in (c, d) or b in (c, d):
                continue
            if min(dist2(sites[a], sites[c]), dist2(sites[a], sites[d]),
                   dist2(sites[b], sites[c]), dist2(sites[b], sites[d])) > 12:
                continue
            for i3 in range(i2 + 1, len(p3)):
                e, f = p3[i3]
                if e in (a, b, c, d) or f in (a, b, c, d):
                    continue
                pts6 = (sites[a], sites[b], sites[c], sites[d], sites[e], sites[f])
                if max(dist2(pts6[p], pts6[q]) for p in range(6) for q in range(p + 1, 6)) > 12:
                    continue
                w = ((a, b), (c, d), (e, f))
                zero_groups.setdefault(canon_swap_word_G(sites, w), set()).add(canon_swap_word_Aut(aut_perms, w))

    for i1 in range(len(nn_pairs)):
        a, b = nn_pairs[i1]
        for i2 in range(i1 + 1, len(nn_pairs)):
            c, d = nn_pairs[i2]
            if a in (c, d) or b in (c, d):
                continue
            for i3 in range(i2 + 1, len(nn_pairs)):
                e, f = nn_pairs[i3]
                if e in (a, b, c, d) or f in (a, b, c, d):
                    continue
                for i4 in range(i3 + 1, len(nn_pairs)):
                    g, h = nn_pairs[i4]
                    if g in (a, b, c, d, e, f) or h in (a, b, c, d, e, f):
                        continue
                    w = ((a, b), (c, d), (e, f), (g, h))
                    zero_groups.setdefault(canon_swap_word_G(sites, w), set()).add(canon_swap_word_Aut(aut_perms, w))

    op_word_specs = [[(Fraction(1, len(orb)), w) for w in orb] for orb in nn_aorbs]
    for gk, aorbs in sorted(zero_groups.items()):
        aorbs = sorted(aorbs)
        if len(aorbs) < 2:
            continue
        r0 = aorbs[0]
        for k in range(1, len(aorbs)):
            rk = aorbs[k]
            op_word_specs.append([(Fraction(1, len(rk)), w) for w in rk] + [(Fraction(-1, len(r0)), w) for w in r0])
    return aut_perms, n_a, op_word_specs


def verify_exact_wallpaper_identity(sites, word_fracs):
    """Verify two exact structural facts in fractions.Fraction:
      1. C16_D2 embeds injectively into every periodic L x L kagome torus for L >= 5
         (span in u and v is 4 < 2*5 = 10), and every swap word in word_fracs consists
         of pairwise-disjoint distinct site pairs (so P_w is Hermitian, unitary, SU(2)-inv).
      2. Summing g . K_C over all 12 D6 point operations modulo even lattice translations
         (2a, 2b) leaves exact coefficient Fraction(2, 1) on each of the 6 nearest-neighbor
         bond translation-orbits and exact 0 on every other swap-word translation-orbit.
         Hence sum_{g in G_L} g . (K_C - (1/2) I) = 4 H_L = (12 L^2) * H_L / (3 L^2)
         identically for every L >= 5.
    """
    us = [p[0] for p in sites]
    vs = [p[1] for p in sites]
    assert max(us) - min(us) == 4 and max(vs) - min(vs) == 4
    # Explicit injective embedding check on L=5 (mod 10) and L=6 (mod 12)
    for L in (5, 6):
        mod = 2 * L
        mapped = {(u % mod, v % mod) for u, v in sites}
        assert len(mapped) == len(sites)

    # Check pairwise disjointness of every swap word
    for w in word_fracs:
        used = []
        for a, b in w:
            assert 0 <= a < b < len(sites)
            used.extend((a, b))
        assert len(set(used)) == 2 * len(w), f"Non-disjoint swap word: {w}"

    d6_imgs = [[point_op_p6m(op_id, p) for p in sites] for op_id in range(12)]
    orbit_sums = {}
    for w, coeff in word_fracs.items():
        if coeff == 0:
            continue
        for imgs in d6_imgs:
            coords = tuple(sorted(tuple(sorted((imgs[a], imgs[b]))) for a, b in w))
            best = None
            for p, q in coords:
                for au, av in (p, q):
                    su = au - (au % 2)
                    sv = av - (av % 2)
                    cand = tuple(sorted(
                        tuple(sorted(((x[0] - su, x[1] - sv), (y[0] - su, y[1] - sv))))
                        for x, y in coords
                    ))
                    if best is None or cand < best:
                        best = cand
            orbit_sums[best] = orbit_sums.get(best, Fraction(0)) + coeff

    nonzeros = {k: v for k, v in orbit_sums.items() if v != 0}
    assert len(nonzeros) == 6, f"Expected 6 NN bond orbits, got {len(nonzeros)}"
    for k, v in sorted(nonzeros.items()):
        assert len(k) == 1 and dist2(k[0][0], k[0][1]) == 1
        assert v == Fraction(2, 1), f"Unexpected weight {v} on NN orbit {k}"
    return len(orbit_sums)


def main():
    t0 = time.time()
    N = len(C16_D2)
    aut_perms, n_a, op_word_specs = build_operator_specs(C16_D2)

    raw = zlib.decompress(base64.b64decode(WEIGHTS_B64))
    c_int = struct.unpack(f"<{len(op_word_specs)}i", raw)
    assert len(c_int) == len(op_word_specs) == 2342
    assert sum(c_int[:n_a]) == D_X, f"sum(alpha)={sum(c_int[:n_a])} != {D_X}"

    word_fracs = {}
    for k, ck in enumerate(c_int):
        if ck == 0:
            continue
        fk = Fraction(ck, D_X)
        for coeff, w in op_word_specs[k]:
            word_fracs[w] = word_fracs.get(w, Fraction(0)) + fk * coeff
    word_fracs = {w: v for w, v in word_fracs.items() if v != 0}

    t_wp = time.time()
    n_orbits = verify_exact_wallpaper_identity(C16_D2, word_fracs)
    print(
        f"[kagome] Exact wallpaper identity verified in {time.time()-t_wp:.2f}s "
        f"(6 NN orbits == 2, {n_orbits - 6} other orbits == 0; {len(word_fracs)} active words).",
        file=sys.stderr, flush=True,
    )

    # Exact integer scaling for M_tilde^(b) = Q0 * D_b (K_C^(b) - (E_LB + 1/2 + MU) I) D_b
    shift_frac = E_LB + Fraction(1, 2) + MU_FRAC
    Q0 = shift_frac.denominator
    for v in word_fracs.values():
        Q0 = math.lcm(Q0, v.denominator)
    shift_Q = int(shift_frac * Q0)
    word_Q = [(w, int(v * Q0)) for w, v in word_fracs.items()]

    # 3-part Ozaki error-free integer Cholesky parameters: S = 2^25, B = 512
    S = 1 << 25
    B = 512
    S2 = S * S
    common_denom = math.lcm(Q0, S2)
    scale_M = common_denom // Q0
    scale_L = common_denom // S2
    powB = (1, B, B * B)
    print(
        f"[kagome] Q0={Q0}, S=2^25, B=512, scale_M={scale_M}, scale_L={scale_L}",
        file=sys.stderr, flush=True,
    )

    # Build S_z = 0 basis (dim = C(16, 8) = 12870) and G_8 = D2 x Z2 symmetry blocks
    states = np.array(
        sorted(sum(1 << b for b in bits) for bits in combinations(range(N), N // 2)),
        dtype=np.int64,
    )
    ns = len(states)
    assert ns == 12870

    id_p = tuple(range(N))
    invols = [p for p in aut_perms if p != id_p and all(p[p[i]] == i for i in range(N))]
    gens = []
    for p in invols:
        if all(tuple(p[g[i]] for i in range(N)) == tuple(g[p[i]] for i in range(N)) for g in gens):
            cur = {id_p}
            for g in gens:
                cur |= {tuple(g[x[i]] for i in range(N)) for x in cur}
            if p not in cur:
                gens.append(p)
                if len(gens) == 2:
                    break
    assert len(gens) == 2

    def perm_states(st, p):
        out = np.zeros_like(st)
        for src in range(N):
            out |= ((st >> src) & 1) << p[src]
        return out

    full_mask = (1 << N) - 1
    g_elems = [(np.arange(ns, dtype=np.int64), ())]
    for g in gens:
        pg = np.searchsorted(states, perm_states(states, g))
        g_elems = [(arr, bits + (0,)) for arr, bits in g_elems] + [(pg[arr], bits + (1,)) for arr, bits in g_elems]
    fl = np.searchsorted(states, states ^ full_mask)
    g_elems = [(arr, bits + (0,)) for arr, bits in g_elems] + [(fl[arr], bits + (1,)) for arr, bits in g_elems]
    assert len(g_elems) == 8

    img_idx = np.vstack([arr for arr, _ in g_elems])
    rep_indices = np.nonzero(np.min(img_idx, axis=0) == np.arange(ns))[0]
    orb_imgs = img_idx[:, rep_indices]
    orb_sizes = np.array([len(set(orb_imgs[:, k].tolist())) for k in range(len(rep_indices))], dtype=np.int64)
    assert int(np.sum(orb_sizes)) == ns

    STRIP = 512
    total_dim = 0
    worst_ratio = 0.0
    for b_idx, signs in enumerate(product((1, -1), repeat=3)):
        tb = time.time()
        chi = np.array(
            [int(math.prod(s if b else 1 for s, b in zip(signs, bits))) for _, bits in g_elems],
            dtype=np.int8,
        )
        stab_mask = (orb_imgs == rep_indices[None, :])
        kept = np.nonzero(np.sum(stab_mask * chi[:, None], axis=0) == np.sum(stab_mask, axis=0))[0]
        d_b = len(kept)
        total_dim += d_b
        reps = states[rep_indices[kept]]
        s_r = orb_sizes[kept]

        st2row = np.full(ns, -1, dtype=np.int32)
        st2sgn = np.zeros(ns, dtype=np.int8)
        for row_i, k_idx in enumerate(kept):
            imgs = orb_imgs[:, k_idx]
            st2row[imgs] = row_i
            st2sgn[imgs] = chi

        # Exact integer assembly of congruent matrix M_int64 = Q0 * D_b (K_C^(b) - shift I) D_b
        M_int64 = np.zeros((d_b, d_b), dtype=np.int64)
        for w, cw in word_Q:
            out = reps.copy()
            for a, b in w:
                diff = ((out >> a) ^ (out >> b)) & 1
                out ^= (diff << a) | (diff << b)
            y_idx = np.searchsorted(states, out)
            rows = st2row[y_idx]
            valid = (rows >= 0)
            cols = np.nonzero(valid)[0]
            rows = rows[valid]
            vals = (st2sgn[y_idx[valid]].astype(np.int64) * s_r[cols]) * cw
            np.add.at(M_int64, (rows, cols), vals)

        M_int64[np.arange(d_b), np.arange(d_b)] -= shift_Q * s_r
        assert np.array_equal(M_int64, M_int64.T), f"Block {b_idx} not exactly symmetric!"
        max_M = int(np.max(np.abs(M_int64)))
        assert max_M * scale_M < (1 << 62), f"int64 overflow risk on M: {max_M} * {scale_M}"

        # Untrusted float64 Cholesky witness
        M_f = M_int64.astype(np.float64) * (1.0 / float(Q0))
        L = np.linalg.cholesky(M_f)
        del M_f

        # 3-part balanced base-B exact integer split of Lq = round(L * S)
        Lq = np.round(L * float(S)).astype(np.int64)
        del L
        L0 = ((Lq + (B // 2)) % B) - (B // 2)
        q1 = (Lq - L0) // B
        L1 = ((q1 + (B // 2)) % B) - (B // 2)
        L2 = (q1 - L1) // B
        assert np.array_equal(L2 * (B * B) + L1 * B + L0, Lq)
        del Lq, q1
        parts = [L0.astype(np.float64), L1.astype(np.float64), L2.astype(np.float64)]
        del L0, L1, L2

        # Bit-exact IEEE-754 integer dot-product precondition (< 2^52)
        norms2 = [float(np.max(np.sum(P * P, axis=1))) for P in parts]
        for a in range(3):
            for b in range(3):
                assert math.sqrt(norms2[a] * norms2[b]) < (1 << 52)

        # Strip-wise exact integer residual & exact weighted Gershgorin check
        max_ratio_blk = 0.0
        for i0 in range(0, d_b, STRIP):
            i1 = min(i0 + STRIP, d_b)
            R_strip = M_int64[i0:i1] * scale_M
            for a in range(3):
                Pa = parts[a][i0:i1]
                for b in range(3):
                    coef = scale_L * powB[a] * powB[b]
                    P = Pa @ parts[b].T
                    assert np.all(P == np.floor(P))
                    P_i = P.astype(np.int64)
                    assert int(np.max(np.abs(P_i))) * coef < (1 << 62)
                    R_strip -= P_i * coef
            for li in range(i1 - i0):
                row_sum = int(np.sum(np.abs(R_strip[li]), dtype=np.uint64))
                lhs = row_sum * MU_FRAC.denominator
                rhs = MU_FRAC.numerator * int(s_r[i0 + li]) * common_denom
                assert lhs < rhs, f"Block {b_idx} row {i0 + li} Gershgorin failed!"
                ratio = lhs / rhs
                if ratio > max_ratio_blk:
                    max_ratio_blk = ratio
            del R_strip
        del M_int64, parts
        worst_ratio = max(worst_ratio, max_ratio_blk)
        print(
            f"[kagome] Block {b_idx} (signs={signs}, d={d_b}): CERTIFIED "
            f"max_gersh_ratio={max_ratio_blk:.6f} < 1 ({time.time()-tb:.2f}s)",
            file=sys.stderr, flush=True,
        )

    assert total_dim == ns, f"Block dimensions {total_dim} != {ns}"
    print(
        f"[kagome] ALL 8 BLOCKS CERTIFIED (total_dim={total_dim}, worst_ratio={worst_ratio:.6f} < 1, "
        f"elapsed={time.time()-t0:.2f}s): e_0 in [{E_LB}, {E_UB}].",
        file=sys.stderr, flush=True,
    )
    print(json.dumps({"interval": [f"{E_LB.numerator}/{E_LB.denominator}", f"{E_UB.numerator}/{E_UB.denominator}"]}))


if __name__ == "__main__":
    main()

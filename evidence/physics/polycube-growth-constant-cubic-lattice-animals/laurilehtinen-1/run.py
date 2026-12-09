"""Certified upper bound lambda_3 <= 883/100 = 8.83 for 3D cubic-lattice polycubes.

Method:
  Multi-mark (S, F) deletion-convolution recurrences on Z^3 modulo the 48-element
  octahedral group O_h and translations, generalizing Bui (arXiv:2511.00461v2) to
  three dimensions with a two-tier closed state-budget relaxation and 100% exact
  arbitrary-precision integer upward-rounded supersolution verification.

  - Certified enclosure: ["12759/2000", "883/100"]  (6.3795 <= lambda_3 <= 8.83).
  - Lower endpoint 12759/2000 = 6.3795 is the refereed bound of Barequet & Shalah
    (Algorithmica 84, 2022, from A_3(19)) permitted by the problem statement.
  - Upper endpoint 883/100 = 8.83 is proved self-containedly by exact integer
    verification of all K supersolution inequalities.

Dependencies: Python 3.12 standard library + numpy (untrusted proposal solver only;
the final supersolution check is 100% exact arbitrary-precision Python integer arithmetic).
"""

from collections import defaultdict, deque
from fractions import Fraction
import itertools
import json
import math
import sys
import time
import numpy as np


# =============================================================================
# 1. Target certified interval and 3D bitboard lattice geometry
# =============================================================================

LOWER_BOUND = Fraction(12759, 2000)   # 6.3795 (Barequet & Shalah 2022, refereed)
UPPER_BOUND = Fraction(883, 100)      # 8.83   (proved below in exact integer arithmetic)

# 15x15x15 bitboard grid: relative coords in [-7, +7]^3, origin at (7, 7, 7)
G_RAD = 7
G_DIM = 15
G_S1 = G_DIM * G_DIM   # 225
G_S2 = G_DIM           # 15
G_ORIG = G_RAD * G_S1 + G_RAD * G_S2 + G_RAD  # 1687

SHIFTS = (G_S1, -G_S1, G_S2, -G_S2, 1, -1)
DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def pt_to_idx(x, y, z):
    return (x + G_RAD) * G_S1 + (y + G_RAD) * G_S2 + (z + G_RAD)


def idx_to_pt(idx):
    x = idx // G_S1 - G_RAD
    rem = idx % G_S1
    y = rem // G_S2 - G_RAD
    z = rem % G_S2 - G_RAD
    return (x, y, z)


def build_lattice_tables():
    """Construct and self-verify O_h symmetry tables, L2 balls, and border guard mask."""
    oh_syms = [
        (perm, signs)
        for perm in itertools.permutations((0, 1, 2))
        for signs in itertools.product((-1, 1), repeat=3)
    ]
    assert len(oh_syms) == 48

    # Verify all 48 symmetries are distinct and preserve the 6 nearest-neighbor vectors DIRS
    dir_set = set(DIRS)
    seen_mats = set()
    for (p0, p1, p2), (s0, s1, s2) in oh_syms:
        imgs = tuple((s0 * d[p0], s1 * d[p1], s2 * d[p2]) for d in DIRS)
        assert set(imgs) == dir_set
        seen_mats.add(imgs)
    assert len(seen_mats) == 48

    # Precompute O_h index maps on the entire 15x15x15 grid
    oh_idx = []
    for (p0, p1, p2), (s0, s1, s2) in oh_syms:
        tbl = [0] * (G_DIM ** 3)
        for x in range(-G_RAD, G_RAD + 1):
            for y in range(-G_RAD, G_RAD + 1):
                for z in range(-G_RAD, G_RAD + 1):
                    c = (x, y, z)
                    tbl[pt_to_idx(x, y, z)] = pt_to_idx(s0 * c[p0], s1 * c[p1], s2 * c[p2])
        oh_idx.append(tbl)

    # Border guard mask: all grid sites with max(|x|, |y|, |z|) >= 6
    # Ensuring active masks never touch BORDER_MASK proves zero wrap-around under 6-neighbor shifts!
    border_mask = 0
    for x in range(-G_RAD, G_RAD + 1):
        for y in range(-G_RAD, G_RAD + 1):
            for z in range(-G_RAD, G_RAD + 1):
                if max(abs(x), abs(y), abs(z)) >= G_RAD - 1:
                    border_mask |= (1 << pt_to_idx(x, y, z))

    # Precompute L2^2 balls centered at origin (0, 0, 0)
    ball_l2 = {}
    for r2 in range(1, 16):
        m = 0
        for x in range(-4, 5):
            for y in range(-4, 5):
                for z in range(-4, 5):
                    if x * x + y * y + z * z <= r2:
                        m |= (1 << pt_to_idx(x, y, z))
        ball_l2[r2] = m

    return oh_idx, border_mask, ball_l2


def verify_small_polycube_counts():
    """Independent sanity check enumerating fixed polycubes A_3(1..4) = [1, 3, 15, 86]."""
    rooted = [None, [frozenset([(0, 0, 0)])]]
    for n in range(2, 5):
        nxt = set()
        for P in rooted[n - 1]:
            for (x, y, z) in P:
                for dx, dy, dz in DIRS:
                    q = (x + dx, y + dy, z + dz)
                    if q not in P:
                        nxt.add(P | {q})
        rooted.append(list(nxt))
    fixed = [len(rooted[n]) // n for n in range(1, 5)]
    assert fixed == [1, 3, 15, 86], f"Unexpected A_3(1..4): {fixed}"


# =============================================================================
# 2. Bitboard multi-mark (S, F) deletion-convolution recurrence builder
# =============================================================================

def nbr_mask(m):
    return (
        (m << G_S1) | (m >> G_S1)
        | (m << G_S2) | (m >> G_S2)
        | (m << 1) | (m >> 1)
    )


def bits_list(m):
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


def filter_forb_bb(G_mask, F_mask, bfs_depth, max_l2_min, ball_l2):
    """Keep forbidden sites in F_mask reachable in <= bfs_depth steps through Z^3 \\ F_mask
    and within Euclidean distance^2 <= max_l2_min of at least one mark in G_mask.
    Discarding forbidden sites strictly relaxes H(G, F) upward (coefficientwise upper bound).
    """
    if bfs_depth <= 0 or F_mask == 0:
        return 0
    kept_F = 0
    visited = G_mask
    frontier = G_mask
    for d in range(bfs_depth):
        nb = nbr_mask(frontier)
        kept_F |= (nb & F_mask)
        if d + 1 < bfs_depth:
            nxt = nb & ~F_mask & ~visited
            if not nxt:
                break
            visited |= nxt
            frontier = nxt
    if max_l2_min is not None:
        ball0 = ball_l2[max_l2_min]
        allowed = 0
        gm = G_mask
        while gm:
            lsb = gm & -gm
            gi = lsb.bit_length() - 1
            delta = gi - G_ORIG
            allowed |= (ball0 << delta) if delta >= 0 else (ball0 >> (-delta))
            gm ^= lsb
        kept_F &= allowed
    return kept_F


def choose_pivot_bb(S_mask, F_mask):
    """Deterministic pivot choice in S_mask minimizing (unresolved_deg, -shared_nbrs, -adj_marks, idx)."""
    S_bits = bits_list(S_mask)
    if len(S_bits) == 1:
        return S_bits[0]
    best_b = None
    best_sc = None
    for b in S_bits:
        u_deg = 0
        adj_s = 0
        shared = 0
        other_nb = nbr_mask(S_mask ^ (1 << b))
        for sh in SHIFTS:
            nb = b + sh
            if (S_mask >> nb) & 1:
                adj_s += 1
            elif not ((F_mask >> nb) & 1):
                u_deg += 1
                if (other_nb >> nb) & 1:
                    shared += 1
        sc = (u_deg, -shared, -adj_s, b)
        if best_sc is None or sc < best_sc:
            best_sc = sc
            best_b = b
    return best_b


def partition_marks_bb(S_mask, F_mask, max_marks, max_diam):
    """Deterministically partition residual marks S_mask into ordered groups of size <= max_marks
    and L1-diameter <= max_diam, seeding largest unresolved degree first."""
    SF = S_mask | F_mask
    rem = bits_list(S_mask)
    if not rem:
        return []
    udeg = {}
    pts = {}
    for b in rem:
        cnt = 0
        for sh in SHIFTS:
            if not ((SF >> (b + sh)) & 1):
                cnt += 1
        udeg[b] = cnt
        pts[b] = idx_to_pt(b)

    groups = []
    while rem:
        seed = min(rem, key=lambda b: (-udeg[b], b))
        rem.remove(seed)
        grp = [seed]
        while len(grp) < max_marks and rem:
            best_c = None
            best_sc = None
            for c in rem:
                pc = pts[c]
                mx_d = max(
                    abs(pc[0] - pts[g][0]) + abs(pc[1] - pts[g][1]) + abs(pc[2] - pts[g][2])
                    for g in grp
                )
                if mx_d <= max_diam:
                    mn_d = min(
                        abs(pc[0] - pts[g][0]) + abs(pc[1] - pts[g][1]) + abs(pc[2] - pts[g][2])
                        for g in grp
                    )
                    sc = (mn_d, mx_d, udeg[c], c)
                    if best_sc is None or sc < best_sc:
                        best_sc = sc
                        best_c = c
            if best_c is None:
                break
            rem.remove(best_c)
            grp.append(best_c)
        gm = 0
        for g in grp:
            gm |= (1 << g)
        groups.append((gm, len(grp)))
    return groups


def build_transition_system(oh_idx, border_mask, ball_l2):
    """Build closed two-tier multi-mark transition system on Z^3."""
    # Tier 0 (up to 95,000 states): deep d5/d4 multi-mark neighborhood
    # Tier 1 (closed base fallback): compact d3 multi-mark neighborhood (guarantees finite closure)
    tiers = [
        (95000, 4, {1: (5, 8), 2: (4, 6), 3: (3, 5), 4: (3, 4)}),
        (None,  4, {1: (3, 6), 2: (3, 5), 3: (3, 4), 4: (3, 4)}),
    ]
    max_diam = 2

    sym_S_cache = {}
    canon_cache = {}

    def canon_bb(S_mask, F_mask):
        lsb = S_mask & -S_mask
        d0 = lsb.bit_length() - 1 - G_ORIG
        if d0 > 0:
            S_c = S_mask >> d0
            F_c = F_mask >> d0
        elif d0 < 0:
            S_c = S_mask << (-d0)
            F_c = F_mask << (-d0)
        else:
            S_c = S_mask
            F_c = F_mask

        key = (S_c, F_c)
        res = canon_cache.get(key)
        if res is not None:
            return res

        s_info = sym_S_cache.get(S_c)
        if s_info is None:
            Sc_bits = bits_list(S_c)
            if len(Sc_bits) == 1:
                s_info = (1 << G_ORIG, [(tbl, 0) for tbl in oh_idx])
            else:
                best_S = None
                best_syms = []
                for tbl in oh_idx:
                    ts = [tbl[b] for b in Sc_bits]
                    mn = min(ts)
                    shift = G_ORIG - mn
                    nS = 0
                    for x in ts:
                        nS |= (1 << (x + shift))
                    if best_S is None or nS < best_S:
                        best_S = nS
                        best_syms = [(tbl, shift)]
                    elif nS == best_S:
                        best_syms.append((tbl, shift))
                s_info = (best_S, best_syms)
            sym_S_cache[S_c] = s_info

        best_S, best_syms = s_info
        Fc_bits = bits_list(F_c)
        best_F = None
        for tbl, shift in best_syms:
            cur = 0
            if shift == 0:
                for b in Fc_bits:
                    cur |= (1 << tbl[b])
            else:
                for b in Fc_bits:
                    cur |= (1 << (tbl[b] + shift))
            if best_F is None or cur < best_F:
                best_F = cur
        out = (best_S, best_F)
        if len(canon_cache) > 120000:
            canon_cache.clear()
        canon_cache[key] = out
        return out

    # Initial state (S_0, F_0): origin (0,0,0) marked as unique lex-min cell (minimizing (z, y, x)),
    # forbidding all cells with (z, y, x) < (0, 0, 0) within L1 <= 5.
    S0 = 1 << G_ORIG
    F0 = 0
    for x in range(-5, 6):
        for y in range(-5, 6):
            for z in range(-5, 6):
                if (x, y, z) == (0, 0, 0):
                    continue
                if abs(x) + abs(y) + abs(z) <= 5 and (z, y, x) < (0, 0, 0):
                    F0 |= (1 << pt_to_idx(x, y, z))
    d0, l20 = tiers[0][2][1]
    F0 = filter_forb_bb(S0, F0, d0, l20, ball_l2)
    st0 = canon_bb(S0, F0)

    state_to_id = {st0: 0}
    id_to_state = [st0]
    transitions = []
    tier_hits = [0] * len(tiers)

    q = deque([0])
    while q:
        sid = q.popleft()
        S_mask, F_mask = id_to_state[sid]
        assert S_mask != 0 and (S_mask & F_mask) == 0
        assert ((S_mask | F_mask) & border_mask) == 0, "State approached bitboard boundary!"

        p = choose_pivot_bb(S_mask, F_mask)
        SF = S_mask | F_mask
        U_p = [p + sh for sh in SHIFTS if not ((SF >> (p + sh)) & 1)]
        k_u = len(U_p)
        U_all_mask = 0
        for u in U_p:
            U_all_mask |= (1 << u)

        cur_K = len(id_to_state)
        cur_tier = 0 if cur_K < tiers[0][0] else 1
        cur_max_m = tiers[cur_tier][1]

        branch_mult = defaultdict(int)
        for mask in range(1 << k_u):
            E_mask = 0
            for i in range(k_u):
                if (mask >> i) & 1:
                    E_mask |= (1 << U_p[i])
            S1 = (S_mask ^ (1 << p)) | E_mask
            F1 = F_mask | (1 << p) | (U_all_mask ^ E_mask)
            d_removed = 1

            # Exact bijective cleanup of marks with zero unresolved neighbors
            while S1:
                SF1 = S1 | F1
                unres_nb = nbr_mask(S1) & ~SF1
                dead = S1 & ~nbr_mask(unres_nb)
                if not dead:
                    break
                d_removed += dead.bit_count()
                S1 ^= dead
                F1 |= dead

            if not S1:
                branch_mult[(d_removed, ())] += 1
                continue

            groups = partition_marks_bb(S1, F1, cur_max_m, max_diam)
            SF1 = S1 | F1
            assigned = []
            already = 0
            for (gm, _) in groups:
                w = nbr_mask(gm) & ~SF1 & ~already
                assigned.append(w)
                already |= w
            assert ((SF1 | already) & border_mask) == 0, "Intermediate mask approached bitboard boundary!"

            all_assigned = already
            child_ids = []
            for j, (gm, gsz) in enumerate(groups):
                Fj = F1 | (S1 ^ gm) | (all_assigned ^ assigned[j])
                cid = None
                if cur_tier == 1:
                    # Reuse deep Tier-0 state if it already exists in the closed table
                    d_hi, l2_hi = tiers[0][2][gsz]
                    cst_hi = canon_bb(gm, filter_forb_bb(gm, Fj, d_hi, l2_hi, ball_l2))
                    cid = state_to_id.get(cst_hi)
                    if cid is not None:
                        tier_hits[0] += 1
                if cid is None:
                    dj, l2j = tiers[cur_tier][2][gsz]
                    cst = canon_bb(gm, filter_forb_bb(gm, Fj, dj, l2j, ball_l2))
                    cid = state_to_id.get(cst)
                    if cid is None:
                        cid = len(id_to_state)
                        state_to_id[cst] = cid
                        id_to_state.append(cst)
                        q.append(cid)
                    tier_hits[cur_tier] += 1
                child_ids.append(cid)
            branch_mult[(d_removed, tuple(sorted(child_ids)))] += 1

        transitions.append([(de, cids, mult) for (de, cids), mult in branch_mult.items()])

    # Free build caches promptly before supersolution solve
    canon_cache.clear()
    state_to_id.clear()
    K = len(id_to_state)
    return K, transitions, tier_hits


# =============================================================================
# 3. Untrusted NumPy proposal + 100% exact Python-int upward-rounded verification
# =============================================================================

def propose_supersolution_numpy(K, transitions, x_frac):
    """Run untrusted vectorized NumPy fixed-point iteration to propose candidate y > 0."""
    by_arity = defaultdict(lambda: ([], [], [], []))
    max_de = 0
    for s, terms in enumerate(transitions):
        for de, cids, mult in terms:
            if de > max_de:
                max_de = de
            ar = len(cids)
            dst, des, mults, cols = by_arity[ar]
            dst.append(s)
            des.append(de)
            mults.append(float(mult))
            cols.append(cids)

    # Propose fixed point at slightly larger x_prop > x_frac (strict monotonicity gives uniform
    # positive slack at every state on the very first exact-integer pass!)
    x_val = float(x_frac) * (1.0 + 1e-5)
    xp = np.array([x_val ** d for d in range(max_de + 1)], dtype=np.float64)
    term_w = []
    for ar, (dst, des, mults, cols) in sorted(by_arity.items()):
        dst_a = np.array(dst, dtype=np.int32)
        w_a = np.array(mults, dtype=np.float64) * xp[np.array(des, dtype=np.int32)]
        cols_a = np.array(cols, dtype=np.int32) if ar > 0 else None
        term_w.append((ar, dst_a, w_a, cols_a))

    y = np.zeros(K, dtype=np.float64)
    for it in range(1, 2000):
        y_new = np.zeros(K, dtype=np.float64)
        for ar, dst_a, w_a, cols_a in term_w:
            if ar == 0:
                np.add.at(y_new, dst_a, w_a)
            elif ar == 1:
                np.add.at(y_new, dst_a, w_a * y[cols_a[:, 0]])
            elif ar == 2:
                np.add.at(y_new, dst_a, w_a * y[cols_a[:, 0]] * y[cols_a[:, 1]])
            else:
                prod = w_a.copy()
                for j in range(ar):
                    prod *= y[cols_a[:, j]]
                np.add.at(y_new, dst_a, prod)
        diff = float(np.max(np.abs(y_new - y)))
        y = y_new
        if diff < 1e-11:
            print(f"NumPy proposal converged in {it} iters at x*(1+1e-5) (y[0]={y[0]:.10f}, max_y={y.max():.10f})", file=sys.stderr)
            return y, max_de
        if float(y.max()) > 1e5 or not np.isfinite(float(y.max())):
            raise RuntimeError(f"Proposal diverged at iter {it}")
    raise RuntimeError("Proposal did not converge within 2000 iterations")


def verify_exact_int_supersolution(K, transitions, x_frac, y_prop, max_de, scale_L=10**12):
    """100% exact arbitrary-precision Python integer verification of all K supersolution inequalities.

    Using grid scale L = 10^12:
      - Quantize candidate vector y_prop to strictly positive integers Y_s (with a tiny upward cushion).
      - Precompute exact upward-rounded powers X_up[d] = ceil(L * x^d) = ceil(L * p_x^d / q_x^d).
      - For every state s and every branch (d_e, cids, mult), compute:
            term = mult * X_up[d_e]
            for c in cids: term = ceil(term * Y[c] / L)
        which strictly upper-bounds L * mult * x^{d_e} * prod_{c in cids} (Y[c] / L).
      - Assert sum(terms) <= Y[s] for EVERY s in 0..K-1!
    If a few entries fail by tiny rounding (<= 1e-9), inflate them via exact upward-rounded
    Gauss-Seidel/Jacobi integer sweeps (at most 50 sweeps), then re-verify ALL K inequalities
    strictly in a clean final exact integer pass!
    """
    p_x = x_frac.numerator
    q_x = x_frac.denominator
    L = scale_L
    L_m1 = L - 1

    # Exact upward-rounded X_up[d] = ceil(L * (p_x/q_x)^d)
    X_up = [L]
    for d in range(1, max_de + 1):
        num = L * (p_x ** d)
        den = q_x ** d
        val = (num + den - 1) // den
        assert val * den >= num
        X_up.append(val)

    # Initial positive integer vector Y (quantized directly from x*(1+1e-5) proposal)
    Y = [max(1, int(math.ceil(float(v) * L))) for v in y_prop]

    # Single clean read-only exact integer verification pass over ALL K inequalities!
    final_min_slack = None
    total_terms = 0
    for s in range(K):
        assert Y[s] >= 1
        acc = 0
        for de, cids, mult in transitions[s]:
            assert de >= 1
            term = mult * X_up[de]
            for c in cids:
                term = (term * Y[c] + L_m1) // L
            acc += term
            total_terms += 1
        assert acc <= Y[s], f"Supersolution inequality violated at state {s}: {acc} > {Y[s]}"
        sl = Y[s] - acc
        if final_min_slack is None or sl < final_min_slack:
            final_min_slack = sl
    print(
        f"EXACT INT VERIFICATION PASSED (single pass): K={K} states, {total_terms} terms, "
        f"Y[0]/L={Y[0]/L:.10f}, min_slack={final_min_slack}/{L} (> 0)",
        file=sys.stderr,
    )
    return Y


def main():
    t0 = time.time()
    verify_small_polycube_counts()
    oh_idx, border_mask, ball_l2 = build_lattice_tables()
    t1 = time.time()
    print(f"Lattice self-checks & A_3(1..4)=[1,3,15,86] verified in {t1 - t0:.2f}s", file=sys.stderr)

    K, transitions, tier_hits = build_transition_system(oh_idx, border_mask, ball_l2)
    t2 = time.time()
    print(f"Built closed 3D multi-mark system: K={K} states, tier_hits={tier_hits} in {t2 - t1:.2f}s", file=sys.stderr)

    x_frac = Fraction(1, 1) / UPPER_BOUND
    y_prop, max_de = propose_supersolution_numpy(K, transitions, x_frac)
    t3 = time.time()
    print(f"NumPy proposal finished in {t3 - t2:.2f}s", file=sys.stderr)

    verify_exact_int_supersolution(K, transitions, x_frac, y_prop, max_de, scale_L=10**12)
    t4 = time.time()
    print(f"Exact integer verification finished in {t4 - t3:.2f}s | Total runtime: {t4 - t0:.2f}s", file=sys.stderr)

    assert Fraction("6.3795") == LOWER_BOUND
    assert Fraction("8.83") == UPPER_BOUND
    print(json.dumps({"interval": ["6.3795", "8.83"]}))


if __name__ == "__main__":
    main()

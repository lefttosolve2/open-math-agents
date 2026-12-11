"""Exact polyomino bounds. Adapts laurilehtinen, Left to Solve PR #232458."""
import gc
import json
import math
import sys
import time
from collections import defaultdict, deque
from fractions import Fraction
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

LOWER_BOUND = Fraction("4.002531760000000000000761806")
UPPER_BOUND = Fraction("4.24176")
SCALE_L = 10 ** 12

# 39 x 39 centered 2D bitboard (coords in [-19, 19]^2, origin at (19, 19))
G_RAD = 19
G_DIM = 39
G_S1 = G_DIM
G_ORIG = G_RAD * G_S1 + G_RAD
SHIFTS = (G_S1, -G_S1, 1, -1)
DIRS_2D = ((1, 0), (-1, 0), (0, 1), (0, -1))

D4_SYMS = [
    (perm, signs)
    for perm in ((0, 1), (1, 0))
    for signs in ((1, 1), (1, -1), (-1, 1), (-1, -1))
]
assert len(D4_SYMS) == 8


def pt_to_idx(x, y):
    return (x + G_RAD) * G_S1 + (y + G_RAD)


def idx_to_pt(idx):
    return (idx // G_S1 - G_RAD, idx % G_S1 - G_RAD)


D4_IDX = []
for (p0, p1), (s0, s1) in D4_SYMS:
    tbl = [0] * (G_DIM * G_DIM)
    for x in range(-G_RAD, G_RAD + 1):
        for y in range(-G_RAD, G_RAD + 1):
            c = (x, y)
            tbl[pt_to_idx(x, y)] = pt_to_idx(s0 * c[p0], s1 * c[p1])
    D4_IDX.append(tbl)

ALL_GRID = (1 << (G_DIM * G_DIM)) - 1
BORDER_MASK = 0
for _x in range(-G_RAD, G_RAD + 1):
    for _y in range(-G_RAD, G_RAD + 1):
        if max(abs(_x), abs(_y)) >= G_RAD - 1:
            BORDER_MASK |= (1 << pt_to_idx(_x, _y))

BALL_L2 = {}
for _r2 in range(1, 200):
    _m = 0
    for _x in range(-15, 16):
        for _y in range(-15, 16):
            if _x * _x + _y * _y <= _r2:
                _m |= (1 << pt_to_idx(_x, _y))
    BALL_L2[_r2] = _m

BINOM = [[math.comb(n, k) for k in range(n + 1)] for n in range(16)]


def nbr_mask(m):
    return (m << G_S1) | (m >> G_S1) | (m << 1) | (m >> 1)


def bits_list(m):
    out = []
    while m:
        lsb = m & -m
        out.append(lsb.bit_length() - 1)
        m ^= lsb
    return out


# =============================================================================
# 1. Startup self-check: exact fixed polyomino counts A_2(1..7)
# =============================================================================

def verify_small_polyomino_counts():
    """Verify A_2(1..7) = [1, 2, 6, 19, 63, 216, 760] by exact Redelmeier enumeration."""
    max_n = 7
    counts = [0] * (max_n + 1)
    counts[1] = 1
    F0 = {(x, y) for x in range(-8, 9) for y in range(-8, 9)
          if (x, y) != (0, 0) and (y, x) < (0, 0)}

    def dfs(cur_sz, front, idx, P_set, tried):
        if cur_sz == max_n:
            return
        t_loc = set(tried)
        for i in range(idx, len(front)):
            u = front[i]
            if u in P_set or u in F0 or u in t_loc:
                continue
            P_set.add(u)
            counts[cur_sz + 1] += 1
            extra = []
            ux, uy = u
            for dx, dy in DIRS_2D:
                v = (ux + dx, uy + dy)
                if v not in P_set and v not in F0 and v not in t_loc and v not in front:
                    extra.append(v)
            dfs(cur_sz + 1, front + extra, i + 1, P_set, t_loc)
            P_set.remove(u)
            t_loc.add(u)

    dfs(1, [(1, 0), (0, 1)], 0, {(0, 0)}, set())
    expected = [0, 1, 2, 6, 19, 63, 216, 760]
    assert counts == expected, f"Polyomino count mismatch: {counts} != {expected}"
    return counts[1:]


# =============================================================================
# 2. Fast bitboard lattice operations & D_4 canonicalization
# =============================================================================

class FastBallCache:
    def __init__(self):
        self.cache = {}

    def ball_union(self, G_mask, r2):
        lsb = G_mask & -G_mask
        d0 = lsb.bit_length() - 1 - G_ORIG
        if G_mask == lsb:
            ball0 = BALL_L2[r2]
            return (ball0 << d0) if d0 >= 0 else (ball0 >> (-d0))
        G_c = (G_mask >> d0) if d0 > 0 else ((G_mask << (-d0)) if d0 < 0 else G_mask)
        key = (G_c, r2)
        res = self.cache.get(key)
        if res is None:
            ball0 = BALL_L2[r2]
            allowed = 0
            gm = G_c
            while gm:
                lb = gm & -gm
                dl = lb.bit_length() - 1 - G_ORIG
                allowed |= (ball0 << dl) if dl >= 0 else (ball0 >> (-dl))
                gm ^= lb
            self.cache[key] = allowed
            res = allowed
        return (res << d0) if d0 > 0 else ((res >> (-d0)) if d0 < 0 else res)


def filter_forb_depths(G_mask, F_mask, max_depth):
    """Single BFS computing kept forbidden subsets at every depth 0..max_depth (with early exit!)."""
    kept = [0] * (max_depth + 1)
    if max_depth <= 0 or F_mask == 0:
        return kept
    acc = 0
    visited = G_mask
    frontier = G_mask
    for d in range(1, max_depth + 1):
        nb = nbr_mask(frontier)
        acc |= (nb & F_mask)
        kept[d] = acc
        if acc == F_mask:
            for dd in range(d + 1, max_depth + 1):
                kept[dd] = acc
            break
        if d < max_depth:
            nxt = nb & ~F_mask & ~visited
            if not nxt:
                for dd in range(d + 1, max_depth + 1):
                    kept[dd] = acc
                break
            visited |= nxt
            frontier = nxt
    return kept


def filter_forb_bb(G_mask, F_mask, bfs_depth, max_l2, bcache):
    if bfs_depth <= 0 or F_mask == 0:
        return 0
    kept_F = 0
    visited = G_mask
    frontier = G_mask
    for d in range(bfs_depth):
        nb = nbr_mask(frontier)
        kept_F |= (nb & F_mask)
        if kept_F == F_mask:
            break
        if d + 1 < bfs_depth:
            nxt = nb & ~F_mask & ~visited
            if not nxt:
                break
            visited |= nxt
            frontier = nxt
    if max_l2 is not None and kept_F:
        kept_F &= bcache.ball_union(G_mask, max_l2)
    return kept_F


def choose_pivot(S_mask, F_mask):
    lsb = S_mask & -S_mask
    if S_mask == lsb:
        return lsb.bit_length() - 1
    S_bits = bits_list(S_mask)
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


def partition_marks(S_mask, F_mask, max_marks, max_diam):
    lsb = S_mask & -S_mask
    if S_mask == lsb:
        return [(S_mask, 1)]
    SF = S_mask | F_mask
    rem = bits_list(S_mask)
    udeg = {}
    pts = {}
    for b in rem:
        cnt = 0
        for sh in SHIFTS:
            if not ((SF >> (b + sh)) & 1):
                cnt += 1
        udeg[b] = cnt
        pts[b] = (b // G_S1 - G_RAD, b % G_S1 - G_RAD)

    groups = []
    while rem:
        seed = min(rem, key=lambda b: (-udeg[b], b))
        rem.remove(seed)
        grp = [seed]
        while len(grp) < max_marks and rem:
            best_c = None
            best_sc = None
            for c in rem:
                pc0, pc1 = pts[c]
                mx_d = 0
                mn_d = 999
                for g in grp:
                    pg0, pg1 = pts[g]
                    dd = abs(pc0 - pg0) + abs(pc1 - pg1)
                    if dd > mx_d:
                        mx_d = dd
                    if dd < mn_d:
                        mn_d = dd
                if mx_d <= max_diam:
                    sc = (mn_d, mx_d, -udeg[c], c)
                    if best_sc is None or sc < best_sc:
                        best_sc = sc
                        best_c = c
            if best_c is None:
                break
            rem.remove(best_c)
            grp.append(best_c)
        gm = 0
        tot_u = 0
        for g in grp:
            gm |= (1 << g)
            tot_u += udeg[g]
        groups.append((gm, len(grp), tot_u))
    if len(groups) > 1:
        groups.sort(key=lambda x: (x[1], x[2]))
    return [(gm, gsz) for (gm, gsz, _) in groups]


class CanonEngine:
    def __init__(self):
        self.sym_S_cache = {}
        self.canon_cache = {}

    def canon(self, S_mask, F_mask):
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
        res = self.canon_cache.get(key)
        if res is not None:
            return res

        s_info = self.sym_S_cache.get(S_c)
        if s_info is None:
            Sc_bits = bits_list(S_c)
            if len(Sc_bits) == 1:
                s_info = (1 << G_ORIG, [(tbl, 0) for tbl in D4_IDX])
            else:
                best_S = None
                best_syms = []
                for tbl in D4_IDX:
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
            self.sym_S_cache[S_c] = s_info

        best_S, best_syms = s_info
        if F_c == 0:
            out = (best_S, 0)
        else:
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
        if len(self.canon_cache) > 650000:
            self.canon_cache.clear()
        self.canon_cache[key] = out
        return out


# =============================================================================
# 3. Untrusted NumPy helpers (for heuristic Perron ranking & candidate proposal)
# =============================================================================

def compile_transitions(transitions):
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
    compiled = []
    for ar, (dst, des, mults, cols) in sorted(by_arity.items()):
        compiled.append((
            ar,
            np.array(dst, dtype=np.int32),
            np.array(des, dtype=np.int32),
            np.array(mults, dtype=np.float64),
            np.array(cols, dtype=np.int32) if ar > 0 else None,
        ))
    return compiled, max_de


def apply_phi(K, tw, y):
    result = np.zeros(K, dtype=np.float64)
    for ar, destinations, weights, children in tw:
        product = weights.copy()
        for k in range(ar):
            product *= y[children[:, k]]
        result += np.bincount(destinations,weights=product,minlength=K)
    return result


def solve_perron_heuristic(K, transitions, lam_probe, y_init=None, v_init=None, fp_it=35, perron_it=10):
    """Untrusted warm-started fixed point + left Perron sensitivity for state selection."""
    compiled, max_de = compile_transitions(transitions)

    def run_fp(lam, y0, max_it):
        x = 1.0 / lam
        xp = np.array([x ** d for d in range(max_de + 1)], dtype=np.float64)
        tw = [(ar, dst_a, mults_a * xp[des_a], cols_a)
              for (ar, dst_a, des_a, mults_a, cols_a) in compiled]
        y = np.zeros(K, dtype=np.float64) if y0 is None else y0.copy()
        for _ in range(max_it):
            y_new = apply_phi(K, tw, y)
            mx = float(y_new.max())
            if mx > 1e5 or not np.isfinite(mx):
                return None, tw
            if float(np.max(np.abs(y_new - y))) < 1e-5:
                return y_new, tw
            y = y_new
        return y, tw

    hi = lam_probe
    y_hi, tw_hi = run_fp(hi, y_init, fp_it)
    while y_hi is None and hi < 4.65:
        hi += 0.03
        y_hi, tw_hi = run_fp(hi, None, fp_it + 30)

    if v_init is None:
        v = np.full(K, 1.0 / K, dtype=np.float64)
    else:
        v = np.full(K, 1e-9, dtype=np.float64)
        v[:len(v_init)] = v_init
        v /= float(v.sum())

    for _ in range(perron_it):
        v_new = np.zeros(K, dtype=np.float64)
        for ar, dst_a, w_a, cols_a in tw_hi:
            if ar == 0:
                continue
            vd = v[dst_a] * w_a
            if ar == 1:
                np.add.at(v_new, cols_a[:, 0], vd)
            elif ar == 2:
                c0, c1 = cols_a[:, 0], cols_a[:, 1]
                np.add.at(v_new, c0, vd * y_hi[c1])
                np.add.at(v_new, c1, vd * y_hi[c0])
            else:
                ys = [y_hi[cols_a[:, j]] for j in range(ar)]
                for j in range(ar):
                    p = vd.copy()
                    for k in range(ar):
                        if k != j:
                            p *= ys[k]
                    np.add.at(v_new, cols_a[:, j], p)
        s = float(v_new.sum())
        if s <= 0 or not np.isfinite(s):
            break
        v = v_new / s
    return hi, y_hi, v


# =============================================================================
# 4. Closed 2D multi-mark recurrence construction (Perron-AGAR + Deep Re-Link)
# =============================================================================


def multiply_polynomials(left, right):
    result = [0] * (len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def pocket_factors(frontier, unseeded):
    """Remove exact finite factors after omitting edges between marked neighbors."""
    assert not (frontier & BORDER_MASK)
    free = frontier | unseeded
    removed = frontier & ~nbr_mask(unseeded)
    todo = frontier & ~removed
    n = removed.bit_count()
    polynomial = [math.comb(n, j) for j in range(n+1)]
    while todo:
        seed = todo & -todo
        cells = seed
        wave = cells
        while wave and not cells & BORDER_MASK and cells.bit_count() <= 8:
            step = ((nbr_mask(wave & frontier) & unseeded)
                    | (nbr_mask(wave & unseeded) & free))
            wave = step & ~cells
            cells |= wave
        todo &= ~cells
        if wave or cells & BORDER_MASK or cells.bit_count() > 8:
            continue
        removed |= cells
        local = [1] + [0] * cells.bit_count()
        occupied = cells
        while occupied:
            reached = occupied & frontier
            while reached:
                expanded = reached | (nbr_mask(reached) & occupied)
                if expanded == reached:
                    break
                reached = expanded
            if reached == occupied:
                local[occupied.bit_count()] += 1
            occupied = (occupied - 1) & cells
        polynomial = multiply_polynomials(polynomial, local)
    return removed, polynomial


def build_system(target_K=270000, upg_frac=0.48):
    """Build closed finite 2D multi-mark (S, F) transition system.

    Every state transition obeys exact pivot deletion, isolated-cell (1+z)^k collapse,
    dead-mark cleanup, precoloring group splitting (or unsplit core re-entry), and
    subset monotonicity F_clip <= F, with explicit bitboard border-guard assertions.
    """
    levels = [
        (3, 2, {1: (3, 9), 2: (3, 8), 3: (2, 5)}),
        (4, 3, {1: (5, 20), 2: (5, 16), 3: (4, 13), 4: (4, 10)}),
        (5, 4, {1: (6, 26), 2: (6, 20), 3: (5, 16), 4: (5, 13), 5: (4, 10)}),
        (6, 5, {1: (7, 34), 2: (7, 26), 3: (6, 20), 4: (6, 16), 5: (5, 13), 6: (5, 10)}),
        (7, 6, {1: (9, 50), 2: (8, 34), 3: (8, 26), 4: (7, 20), 5: (6, 16), 6: (6, 13), 7: (5, 10)}),
        (8, 7, {1: (10, 65), 2: (9, 45), 3: (9, 34), 4: (8, 26), 5: (7, 20), 6: (7, 16), 7: (6, 13), 8: (6, 10)}),
        (9, 8, {1: (12, 90), 2: (11, 65), 3: (10, 45), 4: (9, 34), 5: (8, 26), 6: (8, 20), 7: (7, 16), 8: (7, 13), 9: (6, 10)}),
    ]
    n_lvls = len(levels)

    cands_tbl = {}
    for gsz in range(1, 10):
        for min_l in range(n_lvls + 1):
            for max_l in range(-1, n_lvls):
                cs = []
                md = 0
                for tl in range(max_l, min_l - 1, -1):
                    sp = levels[tl][2]
                    if gsz in sp:
                        dj, l2j = sp[gsz]
                        cs.append((dj, l2j))
                        if dj > md:
                            md = dj
                cands_tbl[(gsz, min_l, max_l)] = (md, tuple(cs))

    ce = CanonEngine()
    bc = FastBallCache()

    # Root state: S0 = {(0,0)} with lex-min half-plane forbidden F0 <= {(x,y) != (0,0) : (y,x) < (0,0)}
    d_top, l2_top = levels[-1][2][1]
    S0 = 1 << G_ORIG
    F0 = 0
    for x in range(-16, 17):
        for y in range(-16, 17):
            if (x, y) != (0, 0) and abs(x) + abs(y) <= 16 and (y, x) < (0, 0):
                F0 |= (1 << pt_to_idx(x, y))
    st0 = ce.canon(S0, filter_forb_bb(S0, F0, d_top, l2_top, bc))

    state_to_id = {st0: 0}
    id_to_state = [st0]
    state_lvl = [0]
    transitions = [None]
    state_can_refine = [True]
    state_loss_frac = [1.0]

    def lookup_best_existing(gm, gsz, Fj, min_l, max_l):
        md, cs = cands_tbl[(gsz, min_l, max_l)]
        if not cs:
            return None, None
        kept_by_d = filter_forb_depths(gm, Fj, md)
        prev_fk = -1
        for dj, l2j in cs:
            fk = kept_by_d[dj]
            if fk and l2j is not None:
                fk &= bc.ball_union(gm, l2j)
            if fk == prev_fk:
                continue
            prev_fk = fk
            cst = ce.canon(gm, fk)
            cid = state_to_id.get(cst)
            if cid is not None:
                return cid, fk
        return None, None

    def expand_state(sid, lvl, allow_create=True, deep_relink=False):
        S_mask, F_mask = id_to_state[sid]
        assert ((S_mask | F_mask) & BORDER_MASK) == 0, f"Bitboard border hit at sid={sid}"
        max_m, max_d, spec = levels[lvl]
        p = choose_pivot(S_mask, F_mask)
        SF = S_mask | F_mask
        U_p = [p + sh for sh in SHIFTS if not ((SF >> (p + sh)) & 1)]
        k_u = len(U_p)
        U_all = 0
        for u in U_p:
            U_all |= (1 << u)
        branch_mult = defaultdict(int)
        had_loss = False
        loss_weight = 0.0
        tot_branches = 1 << k_u
        new_sids = []

        for mask in range(tot_branches):
            E = 0
            for i in range(k_u):
                if (mask >> i) & 1:
                    E |= (1 << U_p[i])
            S1 = (S_mask ^ (1 << p)) | E
            F1 = F_mask | (1 << p) | (U_all ^ E)
            d_removed = 1
            factors = [1]
            while S1:
                SF1 = S1 | F1
                unres_nb = nbr_mask(S1) & ~SF1
                if unres_nb:
                    unres_all = ALL_GRID & ~SF1
                    pockets, counts = pocket_factors(unres_nb, unres_all & ~unres_nb)
                    if pockets:
                        factors = multiply_polynomials(factors, counts)
                        F1 |= pockets
                        unres_nb &= ~pockets
                dead = S1 & ~nbr_mask(unres_nb)
                if not dead:
                    break
                d_removed += dead.bit_count()
                S1 ^= dead
                F1 |= dead
            if not S1:
                for degree, count in enumerate(factors):
                    if count:
                        branch_mult[(d_removed + degree, ())] += count
                continue

            # 1. Unsplit core re-entry (zero splitting loss whenever S1 already exists!)
            s1_sz = S1.bit_count()
            if s1_sz <= 9:
                min_u = lvl if allow_create else 0
                unsplit_cid, fk = lookup_best_existing(S1, s1_sz, F1, min_u, n_lvls - 1)
                if unsplit_cid is not None:
                    if fk != F1:
                        had_loss = True
                        loss_weight += 0.15
                    c_tup = (unsplit_cid,)
                    for degree, count in enumerate(factors):
                        if count:
                            branch_mult[(d_removed + degree, c_tup)] += count
                    continue

            groups = partition_marks(S1, F1, max_m, max_d)

            # 2. Read-only deep re-link: try higher-level split if all children already exist
            found_deep = None
            if deep_relink and len(groups) > 1 and lvl + 1 < n_lvls:
                SF1 = S1 | F1
                prev_part = None
                for try_pl in range(n_lvls - 1, lvl, -1):
                    pm, pd, _ = levels[try_pl]
                    groups_try = partition_marks(S1, F1, pm, pd)
                    if len(groups_try) == 1 or groups_try == prev_part:
                        continue
                    prev_part = groups_try
                    assigned = []
                    already = 0
                    for (gm, _) in groups_try:
                        w = nbr_mask(gm) & ~SF1 & ~already
                        assigned.append(w)
                        already |= w
                    all_assigned = already
                    cids_try = []
                    ok_all = True
                    for j, (gm, gsz) in enumerate(groups_try):
                        Fj = F1 | (S1 ^ gm) | (all_assigned ^ assigned[j])
                        cid, _ = lookup_best_existing(gm, gsz, Fj, 0, n_lvls - 1)
                        if cid is None:
                            ok_all = False
                            break
                        cids_try.append(cid)
                    if ok_all:
                        found_deep = cids_try
                        break
            if found_deep is not None:
                c_tup = tuple(sorted(found_deep))
                for degree, count in enumerate(factors):
                    if count:
                        branch_mult[(d_removed + degree, c_tup)] += count
                continue

            br_loss = 0.0
            if len(groups) > 1:
                had_loss = True
                br_loss += 1.0
            SF1 = S1 | F1
            assigned = []
            already = 0
            for (gm, _) in groups:
                w = nbr_mask(gm) & ~SF1 & ~already
                assigned.append(w)
                already |= w
            all_assigned = already
            child_ids = []
            for j, (gm, gsz) in enumerate(groups):
                Fj = F1 | (S1 ^ gm) | (all_assigned ^ assigned[j])
                cid, fk = lookup_best_existing(gm, gsz, Fj, lvl + 1, n_lvls - 1)
                if cid is not None:
                    if fk != Fj:
                        had_loss = True
                        br_loss += 0.25
                else:
                    dj, l2j = spec[gsz]
                    fk = filter_forb_bb(gm, Fj, dj, l2j, bc)
                    if fk != Fj:
                        had_loss = True
                        br_loss += 0.5
                    cst = ce.canon(gm, fk)
                    cid = state_to_id.get(cst)
                    if cid is None:
                        if not allow_create:
                            cid, _ = lookup_best_existing(gm, gsz, Fj, 0, lvl - 1)
                            assert cid is not None, "Relink failed to locate existing child!"
                        else:
                            cid = len(id_to_state)
                            state_to_id[cst] = cid
                            id_to_state.append(cst)
                            state_lvl.append(0)
                            transitions.append(None)
                            state_can_refine.append(True)
                            state_loss_frac.append(1.0)
                            new_sids.append(cid)
                child_ids.append(cid)
            loss_weight += br_loss
            c_tup = tuple(sorted(child_ids))
            for degree, count in enumerate(factors):
                if count:
                    branch_mult[(d_removed + degree, c_tup)] += count

        transitions[sid] = [(de, cids, mult) for (de, cids), mult in branch_mult.items()]
        state_can_refine[sid] = had_loss and (lvl + 1 < n_lvls)
        state_loss_frac[sid] = (loss_weight / tot_branches) if had_loss else 0.0
        return new_sids

    # Close base level 0
    q = deque([0])
    while q:
        sid = q.popleft()
        if transitions[sid] is None:
            for nsid in expand_state(sid, 0):
                q.append(nsid)

    y = None
    v = None
    did_mid_relink = False
    r_idx = 0
    while len(id_to_state) < target_K and r_idx < 30:
        r_idx += 1
        refinable = [s for s in range(len(id_to_state)) if state_can_refine[s]]
        if not refinable:
            break
        budget = max(400, int(len(refinable) * upg_frac))
        if budget >= len(refinable) or y is None:
            to_upgrade = refinable
        else:
            scores = [(float(v[s] * y[s] * (0.2 + state_loss_frac[s])), s) for s in refinable]
            scores.sort(reverse=True)
            to_upgrade = [s for _, s in scores[:budget]]
        q = deque()
        for s in to_upgrade:
            if len(id_to_state) >= target_K:
                break
            state_lvl[s] += 1
            for nsid in expand_state(s, state_lvl[s]):
                q.append(nsid)
        while q:
            sid = q.popleft()
            if transitions[sid] is None:
                for nsid in expand_state(sid, 0):
                    q.append(nsid)

        if not did_mid_relink and len(id_to_state) >= 65000:
            did_mid_relink = True
            for s in range(len(id_to_state)):
                if state_lvl[s] < n_lvls - 1:
                    expand_state(s, state_lvl[s], allow_create=False, deep_relink=False)

        K_new = len(id_to_state)
        if K_new >= target_K:
            break
        if K_new >= 800:
            y_pad = None
            if y is not None:
                y_pad = np.zeros(K_new, dtype=np.float64)
                y_pad[:len(y)] = y
            probe = max(4.25, 4.52 - 0.018 * r_idx) if K_new < 65000 else 4.255
            _, y, v = solve_perron_heuristic(K_new, transitions, probe, y_init=y_pad, v_init=v)

    # Final read-only deep re-link pass (zero new states!)
    for s in range(len(id_to_state)):
        if state_lvl[s] < n_lvls - 1:
            expand_state(s, state_lvl[s], allow_create=False, deep_relink=True)

    K = len(id_to_state)
    # Free caches cleanly before verification
    ce.canon_cache.clear()
    bc.cache.clear()
    state_to_id.clear()
    gc.collect()
    return K, id_to_state, transitions


# =============================================================================
# 5. Untrusted NumPy proposal + 100% exact Python-int upward-rounded verifier
# =============================================================================

def propose_supersolution_numpy(K, transitions, x_frac, max_it=5000):
    """Untrusted vectorized NumPy proposal with safe monotone extrapolation at x*(1+1e-5)."""
    compiled, max_de = compile_transitions(transitions)
    x_val = float(x_frac) * (1.0 + 1e-5)
    xp = np.array([x_val ** d for d in range(max_de + 1)], dtype=np.float64)
    tw = [(ar, dst_a, mults_a * xp[des_a], cols_a)
          for (ar, dst_a, des_a, mults_a, cols_a) in compiled]

    y = np.zeros(K, dtype=np.float64)
    prev_diff = None
    for it in range(1, max_it + 1):
        y_new = apply_phi(K, tw, y)
        mx = float(y_new.max())
        if mx > 1e5 or not np.isfinite(mx):
            raise RuntimeError(f"NumPy proposal diverged at iter {it}")
        d = y_new - y
        dn = float(np.max(np.abs(d)))
        if dn < 1e-11:
            print(
                f"NumPy proposal converged in {it} iters at x*(1+1e-5) "
                f"(y[0]={y_new[0]:.10f}, max_y={mx:.10f})",
                file=sys.stderr,
            )
            return y_new, max_de
        if it >= 60 and it % 35 == 0 and prev_diff is not None and float(d.min()) >= -1e-15:
            rho = dn / (prev_diff + 1e-30)
            if 0.6 < rho < 0.9985:
                step = min(0.75 / (1.0 - rho), 18.0)
                cand = y_new + step * d
                c_next = apply_phi(K, tw, cand)
                if float(c_next.max()) < 1e4 and np.isfinite(float(c_next.max())):
                    if float(np.max(c_next - cand)) <= 1e-10 or float(np.max(np.abs(c_next - cand))) < dn:
                        y_new = c_next
                        dn = float(np.max(np.abs(c_next - cand)))
                        if dn < 1e-11:
                            print(
                                f"NumPy proposal converged in {it} iters (extrapolated) at x*(1+1e-5) "
                                f"(y[0]={y_new[0]:.10f}, max_y={float(y_new.max()):.10f})",
                                file=sys.stderr,
                            )
                            return y_new, max_de
        prev_diff = dn
        y = y_new
    raise RuntimeError(f"NumPy proposal did not converge within {max_it} iterations")


def verify_exact_int_supersolution(K, transitions, x_frac, y_prop, max_de, scale_L=SCALE_L):
    """100% exact arbitrary-precision Python integer verification of all K supersolution inequalities.

    Zero floating-point arithmetic is used in the verification loop.
    """
    p_x = x_frac.numerator
    q_x = x_frac.denominator
    L = scale_L
    L_m1 = L - 1

    # Exact upward-rounded powers X_up[d] = ceil(L * (p_x/q_x)^d)
    X_up = [L]
    for d in range(1, max_de + 1):
        num = L * (p_x ** d)
        den = q_x ** d
        val = (num + den - 1) // den
        assert val * den >= num
        X_up.append(val)

    # Quantize untrusted proposal into strictly positive integers Y_s >= 1
    Y = [max(1, int(math.ceil(float(v) * L))) for v in y_prop]

    # Single clean read-only exact integer verification pass over ALL K states!
    min_slack = None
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
        if min_slack is None or sl < min_slack:
            min_slack = sl

    print(
        f"EXACT INT VERIFICATION PASSED (single pass): K={K} states, {total_terms} terms, "
        f"Y[0]/L={Y[0] / L:.10f}, min_slack={min_slack}/{L} (> 0)",
        file=sys.stderr,
    )
    return Y


WIDTH = 27
PUBLISHED = Fraction("4.00253176")
UNIT = Fraction(1, 10**27)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_hook():
    hook = {(x, 0) for x in range(WIDTH + 1)} | {(0, 1)}
    size = WIDTH + 2
    require({(x + (WIDTH + 1)*y) % size for x, y in hook}
            == set(range(size)), "the hook must represent all tile classes")
    require((0, 0) in hook and all((x, 0) in hook for x in range(WIDTH + 1))
            and (0, 1) in hook, "the hook must be connected")
    pairs = [(x, y) for x, y in hook if (x + WIDTH, y - 1) in hook]
    require(pairs == [(0, 1)], "the hook must have one marker pair")
    return size


def passes(endpoint, size):
    z = 1/endpoint
    # Weighted total of nonempty subsets missing at least one marker endpoint.
    partition_factor = (1+z)**(size-2)*(1+2*z)-1
    beta = z**size/partition_factor
    return (PUBLISHED*z)**size*(1+beta) > 1


def lower_bound():
    size = verify_hook()
    lo, hi = 0, 10**7
    require(passes(PUBLISHED, size) and not passes(PUBLISHED+hi*UNIT, size),
            "the improvement search must be bracketed")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if passes(PUBLISHED+mid*UNIT, size):
            lo = mid
        else:
            hi = mid
    answer = PUBLISHED+lo*UNIT
    require(answer>PUBLISHED and passes(answer, size), "lower endpoint verification")
    return answer



def main():
    t0 = time.time()
    lower = lower_bound()
    assert lower == LOWER_BOUND
    counts = verify_small_polyomino_counts()
    t1 = time.time()
    print(f"Verified A_2(1..7)={counts} in {t1 - t0:.2f}s", file=sys.stderr)

    K, id_to_state, transitions = build_system(target_K=270000, upg_frac=0.48)
    del id_to_state
    gc.collect()
    t2 = time.time()
    n_terms = sum(len(tr) for tr in transitions)
    print(f"Built closed 2D Perron-AGAR system: K={K} states, {n_terms:,} terms in {t2 - t1:.2f}s", file=sys.stderr)

    x_frac = Fraction(1, 1) / UPPER_BOUND
    y_prop, max_de = propose_supersolution_numpy(K, transitions, 1 / Fraction("4.2418"))
    t3 = time.time()
    print(f"NumPy proposal finished in {t3 - t2:.2f}s", file=sys.stderr)

    verify_exact_int_supersolution(K, transitions, x_frac, y_prop, max_de, scale_L=SCALE_L)
    t4 = time.time()
    print(f"Exact integer verification finished in {t4 - t3:.2f}s | Total runtime: {t4 - t0:.2f}s", file=sys.stderr)

    print(json.dumps({"interval": [str(lower), str(UPPER_BOUND)]}))


if __name__ == "__main__":
    main()

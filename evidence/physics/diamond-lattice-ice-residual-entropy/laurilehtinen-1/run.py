"""Rigorous two-sided certified enclosure for the diamond-lattice ice (cubic ice Ic)
residual entropy configuration constant w = lim_{n->infty} E(D_n)^{1/N_n}.

Lower bound (exact marked-pairing even-subgraph polymer gas + edge-removal telescoping):
  For every finite periodic diamond torus D_n,
      E(D_n) = (3/2)^{N_n} * sum_{F even} 3^{-n_2(F)}
             = (3/2)^{N_n} * Z_HC(M_all),
  where each degree-4 vertex of an even subgraph F expands as 9 = 1 + 1 + 1 + 6
  (3 unmarked pairings of weight 1 plus 1 marked glued state of weight 6), yielding an
  edge-disjoint hard-core polymer gas Z_HC(M_all) >= Z_HC(M) for any finite subset M
  of pairwise-distinct connected marked polymers. We enumerate exact integer counts of:
    - |M| = 0: all unmarked closed Eulerian circuits (edge-simple trails) of length L <= 28
               via meet-in-the-middle (MITM) with exact y <-> z reflection symmetry;
    - |M| = 1: exact 1-mark polymers (unordered edge-disjoint Eulerian circuit pairs {T1, T2}
               meeting at a unique marked vertex) via direct uint64 bitsets for L1, L2 <= 16
               and 4-way symmetry orbit-reduced MITM for (6,18..26), (8,18..24),
               (10,18..22), (12,18..20);
    - |M| = 2: Type 2A (3-chains T1 - u - T2 - v - T3 of Eulerian circuits, L <= 30) and
               Type 2B (4-bananas of simple polygons sharing >= 2 vertices, L <= 28);
    - |M| = 3: Type 3A (4-chains, L <= 28) and Type 3B (3-stars, L <= 28) of simple polygons.
  Applying the exact edge-removal telescoping bound with double-adjacent closing edges and
  strictly convex integrand g(t) (certified via midpoint Jensen's inequality in 50-digit
  outward-rounded mpmath.iv arithmetic from exact Fraction weights) yields w >= lo.

Upper bound (exact 2-lift theorem + W = 29 helical quotient + exact uint64 Collatz-Wielandt):
  For any finite 4-regular graph G and any 2-lift G_tilde, Fourier representation proves
  E(G_tilde) <= E(G)^2. The unimodular Z^3 basis v1=(5,-4,0), v2=(7,0,-1), v0=(-1,1,0)
  (det = +1) exhibits the standard cubic torus D_{2^{k+r}} as a (3k+2r)-fold iterated 2-lift
  of the 1D helical quotient H_{2^r}(0, 4, 5, 28) (cut-width W = 29, 2*2^r vertices).
  Therefore w <= max_{0 <= K <= 29} lambda_max(T_K)^{1/2} = max_{0 <= K <= 14} lambda_max(T_K)^{1/2}
  by arrow-reversal symmetry T_{29-K} ~ T_K. For every flux sector K in {0, ..., 14}, we
  compute a strictly positive uint32 witness v in [1, 2^28]^{n_K} and verify in exact uint64
  arithmetic (no overflow) that max_i (T_K v)_i / v_i <= num / den, certifying w <= sqrt(num/den).
"""
import os

for _env in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[_env] = "1"

from array import array
import gc
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction

import mpmath as mp
import numpy as np

mp.mp.dps = 50
mp.iv.dps = 50

DIRS = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
COMP_PAIR = {
    (0, 1): (2, 3),
    (2, 3): (0, 1),
    (0, 2): (1, 3),
    (1, 3): (0, 2),
    (0, 3): (1, 2),
    (1, 2): (0, 3),
}


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ==============================================================================
# PART 1: RIGOROUS LOWER BOUND (EXACT MARKED-PAIRING POLYMER GAS)
# ==============================================================================

def build_diamond_ball(max_radius=16):
    """Build exact finite ball of the diamond lattice around A(0,0,0) with flat integer tables."""
    v_coords = [(0, 0, 0, 0)]
    v_to_id = {(0, 0, 0, 0): 0}
    v_dist = [0]
    e_to_id = {}
    id_to_e = []

    def get_eid(e):
        eid = e_to_id.get(e)
        if eid is None:
            eid = len(id_to_e)
            e_to_id[e] = eid
            id_to_e.append(e)
        return eid

    qi = 0
    while qi < len(v_coords):
        sub, x, y, z = v_coords[qi]
        dist = v_dist[qi]
        qi += 1
        if dist >= max_radius:
            continue
        if sub == 0:
            for d in range(4):
                dx, dy, dz = DIRS[d]
                nv = (1, x + dx, y + dy, z + dz)
                get_eid(((x, y, z), d))
                if nv not in v_to_id:
                    v_to_id[nv] = len(v_coords)
                    v_coords.append(nv)
                    v_dist.append(dist + 1)
        else:
            for d in range(4):
                dx, dy, dz = DIRS[d]
                ax, ay, az = x - dx, y - dy, z - dz
                nv = (0, ax, ay, az)
                get_eid(((ax, ay, az), d))
                if nv not in v_to_id:
                    v_to_id[nv] = len(v_coords)
                    v_coords.append(nv)
                    v_dist.append(dist + 1)

    n_v = len(v_coords)
    nb_v = [-1] * (4 * n_v)
    nb_e = [-1] * (4 * n_v)
    for vid, (sub, x, y, z) in enumerate(v_coords):
        base = 4 * vid
        if sub == 0:
            for d in range(4):
                dx, dy, dz = DIRS[d]
                nid = v_to_id.get((1, x + dx, y + dy, z + dz), -1)
                if nid != -1:
                    nb_v[base + d] = nid
                    nb_e[base + d] = get_eid(((x, y, z), d))
        else:
            for d in range(4):
                dx, dy, dz = DIRS[d]
                ax, ay, az = x - dx, y - dy, z - dz
                nid = v_to_id.get((0, ax, ay, az), -1)
                if nid != -1:
                    nb_v[base + d] = nid
                    nb_e[base + d] = get_eid(((ax, ay, az), d))
    return v_coords, v_to_id, e_to_id, id_to_e, nb_v, nb_e, v_dist


def canonical_orbit_rep_split01(edges_raw):
    """Canonical representative under the exact 4-element stabilizer of split (0,1)|(2,3) at A(0,0,0):
       - swap23: (x, y, z) -> (x, z, y), dirs (0,1,3,2)
       - swap01: (x, y, z) -> (-x-y-z, y, z), dirs (1,0,2,3) (involution fixing A(0,0,0), B(0,1,0), B(0,0,1))
    """
    def tf23(es):
        mp23 = (0, 1, 3, 2)
        return tuple(sorted((((x, z, y), mp23[d]) for (x, y, z), d in es)))

    def tf01(es):
        mp01 = (1, 0, 2, 3)
        return tuple(sorted((((-x - y - z, y, z), mp01[d]) for (x, y, z), d in es)))

    e0 = tuple(sorted(edges_raw))
    e1 = tf23(e0)
    e2 = tf01(e0)
    e3 = tf23(e2)
    return min(e0, e1, e2, e3)


def count_disjoint_bitset_pairs(M1, M2):
    """Exact integer count of edge-disjoint row pairs (i, j) between uint64 bitset matrices M1, M2."""
    n1, nw = M1.shape
    n2 = M2.shape[0]
    chunk = max(1, (1 << 20) // max(1, n2))
    cnt = 0
    for lo in range(0, n1, chunk):
        hi = min(n1, lo + chunk)
        disj = (M1[lo:hi, 0:1] & M2[None, :, 0]) == 0
        for wi in range(1, nw):
            disj &= (M1[lo:hi, wi:wi + 1] & M2[None, :, wi]) == 0
        cnt += int(np.count_nonzero(disj))
    return cnt


def mitm_trails_rooted(L_target, v_coords, v_to_id, e_to_id, nb_v, nb_e, v_dist, n_edges):
    """Exact integer count of rooted closed edge-simple trails of length L_target starting with
    directed edge e0 = A(0,0,0) -> B(0,0,0), using 3-fold symmetry on step 2 and y <-> z mirror symmetry."""
    h = L_target // 2
    hL = h - 1
    hR = h - 1
    e0 = e_to_id[((0, 0, 0), 0)]
    e1 = e_to_id[((-1, 0, 0), 1)]
    v_start_L = v_to_id[(0, -1, 0, 0)]
    v_start_R = v_to_id[(0, 0, 0, 0)]

    used = bytearray(n_edges)
    used[e0] = 1
    used[e1] = 1

    v_le = bytearray(len(v_coords))
    v_eq = bytearray(len(v_coords))
    for vid, (_, _, y, z) in enumerate(v_coords):
        if y <= z:
            v_le[vid] = 1
        if y == z:
            v_eq[vid] = 1

    right_by = defaultdict(lambda: array("H"))
    pathR = [0] * hR

    def gen_r(v, depth, last_d):
        if depth == hR:
            if v_le[v]:
                right_by[v].extend(pathR)
            return
        base = 4 * v
        nd = depth + 1
        for d in range(4):
            if d == last_d:
                continue
            eid = nb_e[base + d]
            if not used[eid]:
                used[eid] = 1
                pathR[depth] = eid
                gen_r(nb_v[base + d], nd, d)
                used[eid] = 0

    gen_r(v_start_R, 0, 0)

    r_ends = set(right_by.keys())
    left_by = defaultdict(lambda: array("H"))
    pathL = [0] * hL

    def gen_l(v, depth, last_d):
        rem = hL - depth
        if rem == 0:
            if v in r_ends:
                left_by[v].extend(pathL)
            return
        if v_dist[v] > hR + rem:
            return
        base = 4 * v
        nd = depth + 1
        for d in range(4):
            if d == last_d:
                continue
            eid = nb_e[base + d]
            if not used[eid]:
                used[eid] = 1
                pathL[depth] = eid
                gen_l(nb_v[base + d], nd, d)
                used[eid] = 0

    gen_l(v_start_L, 0, 1)

    total = 0
    sh_idx = np.full(n_edges, -1, dtype=np.int32)
    for end, lbuf in left_by.items():
        rbuf = right_by[end]
        mult = 1 if v_eq[end] else 2
        la = np.frombuffer(lbuf, dtype=np.uint16).reshape(-1, hL)
        ra = np.frombuffer(rbuf, dtype=np.uint16).reshape(-1, hR)
        nL, nR = la.shape[0], ra.shape[0]
        # Find shared edge IDs via fast unique intersection
        sh = np.intersect1d(np.unique(la), np.unique(ra), assume_unique=True)
        n_sh = int(sh.size)
        if n_sh == 0:
            total += mult * nL * nR
            continue
        sh_idx[sh] = np.arange(n_sh, dtype=np.int32)
        nw = (n_sh + 63) // 64
        Lm = np.zeros((nL, nw), dtype=np.uint64)
        l_mapped = sh_idx[la]
        for col in range(hL):
            c_idx = l_mapped[:, col]
            ok = c_idx >= 0
            if np.any(ok):
                rows = np.nonzero(ok)[0]
                v_idx = c_idx[ok]
                Lm[rows, v_idx >> 6] |= (np.uint64(1) << (v_idx & 63).astype(np.uint64))
        Rm = np.zeros((nR, nw), dtype=np.uint64)
        r_mapped = sh_idx[ra]
        for col in range(hR):
            c_idx = r_mapped[:, col]
            ok = c_idx >= 0
            if np.any(ok):
                rows = np.nonzero(ok)[0]
                v_idx = c_idx[ok]
                Rm[rows, v_idx >> 6] |= (np.uint64(1) << (v_idx & 63).astype(np.uint64))
        sh_idx[sh] = -1
        total += mult * count_disjoint_bitset_pairs(Lm, Rm)
    return 3 * total


def compute_certified_lower_bound():
    """Compute exact Fraction polymer weights and 50-digit mpmath.iv certified lower bound on w."""
    t0 = time.time()
    v_coords, v_to_id, e_to_id, id_to_e, nb_v, nb_e, v_dist = build_diamond_ball(max_radius=16)
    n_v = len(v_coords)
    n_edges = len(id_to_e)

    # 1. Exact unmarked Eulerian circuits (|M| = 0) up to L = 28
    t1 = time.time()
    trails = {}
    for L in (6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28):
        trails[L] = mitm_trails_rooted(L, v_coords, v_to_id, e_to_id, nb_v, nb_e, v_dist, n_edges)
    log(f"[LB 1/5] Unmarked trails L<=28 ({time.time() - t1:.2f}s): L=6:{trails[6]}, L=28:{trails[28]}")

    # 2. Exact Eulerian circuits & simple polygons through A(0,0,0) for each incident edge-pair
    t2 = time.time()
    e_at_0 = [e_to_id[((0, 0, 0), d)] for d in range(4)]
    b_at_0 = [v_to_id[(1, DIRS[d][0], DIRS[d][1], DIRS[d][2])] for d in range(4)]

    dist_from_B = []
    for d in range(4):
        dist = [99] * n_v
        start = b_at_0[d]
        dist[start] = 0
        q = [start]
        qi = 0
        while qi < len(q):
            u = q[qi]
            qi += 1
            du = dist[u]
            if du >= 14:
                continue
            base = 4 * u
            for dd in range(4):
                w = nb_v[base + dd]
                if w != -1 and dist[w] > du + 1:
                    dist[w] = du + 1
                    q.append(w)
        dist_from_B.append(dist)

    def enum_pair_trails(d_start, d_end, max_len, simple_only=False):
        used_e = bytearray(n_edges)
        for d in range(4):
            used_e[e_at_0[d]] = 1
        used_v = bytearray(n_v) if simple_only else None
        if simple_only:
            used_v[0] = 1
            used_v[b_at_0[d_start]] = 1
        target_v = b_at_0[d_end]
        d_arr = dist_from_B[d_end]
        path = [e_at_0[d_start], e_at_0[d_end]]
        v_path = [0, b_at_0[d_start]] if simple_only else None
        by_L = defaultdict(list)

        def dfs(v, length, last_d):
            if v == target_v and length >= 6:
                if simple_only:
                    by_L[length].append((tuple(path), tuple(v_path)))
                else:
                    by_L[length].append(tuple(path))
                if simple_only:
                    return
            if length >= max_len or d_arr[v] > max_len - length:
                return
            base = 4 * v
            nl = length + 1
            for d in range(4):
                if d == last_d:
                    continue
                eid = nb_e[base + d]
                if not used_e[eid]:
                    nv = nb_v[base + d]
                    if simple_only and used_v[nv]:
                        continue
                    used_e[eid] = 1
                    path.append(eid)
                    if simple_only:
                        used_v[nv] = 1
                        v_path.append(nv)
                    dfs(nv, nl, d)
                    if simple_only:
                        v_path.pop()
                        used_v[nv] = 0
                    path.pop()
                    used_e[eid] = 0

        dfs(b_at_0[d_start], 2, d_start)
        return by_L

    all6_tr = {p: enum_pair_trails(p[0], p[1], 16, simple_only=False) for p in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))}
    p01 = all6_tr[(0, 1)]
    p23 = all6_tr[(2, 3)]

    active_e = set()
    for d_tr in (p01, p23):
        for lst in d_tr.values():
            for es in lst:
                active_e.update(es)
    ae_map = {eid: idx for idx, eid in enumerate(sorted(active_e))}
    n_words = (len(ae_map) + 63) // 64

    def to_bits(lst):
        M = np.zeros((len(lst), n_words), dtype=np.uint64)
        for i, es in enumerate(lst):
            for eid in es:
                idx = ae_map[eid]
                M[i, idx >> 6] |= np.uint64(1 << (idx & 63))
        return M

    B01 = {L: to_bits(lst) for L, lst in p01.items()}
    B23 = {L: to_bits(lst) for L, lst in p23.items()}

    # Direct uint64 bitset 1-mark pairs for ALL L1, L2 <= 16 (sum <= 32)
    cnt_1mark = defaultdict(int)
    for L1 in sorted(B01):
        for L2 in sorted(B23):
            if L1 > L2:
                continue
            c = count_disjoint_bitset_pairs(B01[L1], B23[L2])
            mult = 3 if L1 == L2 else 6
            cnt_1mark[L1 + L2] += mult * c

    # Orbit-reduced MITM 1-mark pairs for L1 in {6,8,10,12}, L2 >= 18
    def get_orbits(p_dict, L_key):
        orbs = defaultdict(list)
        for i, es in enumerate(p_dict[L_key]):
            rep = canonical_orbit_rep_split01([id_to_e[eid] for eid in es])
            orbs[rep].append((i, es))
        return [(lst[0][0], lst[0][1], len(lst)) for lst in orbs.values()]

    def count_T2_mitm(T1_eids, L2):
        used = bytearray(n_edges)
        for eid in T1_eids:
            used[eid] = 1
        for eid in e_at_0:
            used[eid] = 1
        hL = (L2 - 2) // 2
        hR = (L2 - 2) - hL
        r_by = defaultdict(list)
        pathR = [0] * hR

        def gen_r(v, depth, last_d):
            if depth == hR:
                r_by[v].append(tuple(pathR))
                return
            base = 4 * v
            nd = depth + 1
            for d in range(4):
                if d == last_d:
                    continue
                eid = nb_e[base + d]
                if not used[eid]:
                    used[eid] = 1
                    pathR[depth] = eid
                    gen_r(nb_v[base + d], nd, d)
                    used[eid] = 0

        gen_r(b_at_0[3], 0, 3)
        r_ends = set(r_by.keys())
        d_arr = dist_from_B[3]
        l_by = defaultdict(list)
        pathL = [0] * hL

        def gen_l(v, depth, last_d):
            rem = hL - depth
            if rem == 0:
                if v in r_ends:
                    l_by[v].append(tuple(pathL))
                return
            if d_arr[v] > hR + rem:
                return
            base = 4 * v
            nd = depth + 1
            for d in range(4):
                if d == last_d:
                    continue
                eid = nb_e[base + d]
                if not used[eid]:
                    used[eid] = 1
                    pathL[depth] = eid
                    gen_l(nb_v[base + d], nd, d)
                    used[eid] = 0

        gen_l(b_at_0[2], 0, 2)
        tot = 0
        for end, lw in l_by.items():
            rw = r_by[end]
            le = set()
            for w in lw:
                le.update(w)
            re = set()
            for w in rw:
                re.update(w)
            sh = le & re
            if not sh:
                tot += len(lw) * len(rw)
                continue
            sm = {eid: idx for idx, eid in enumerate(sh)}
            nw = (len(sm) + 63) // 64
            Lm = np.zeros((len(lw), nw), dtype=np.uint64)
            for i, w in enumerate(lw):
                for eid in w:
                    idx = sm.get(eid)
                    if idx is not None:
                        Lm[i, idx >> 6] |= np.uint64(1 << (idx & 63))
            Rm = np.zeros((len(rw), nw), dtype=np.uint64)
            for i, w in enumerate(rw):
                for eid in w:
                    idx = sm.get(eid)
                    if idx is not None:
                        Rm[i, idx >> 6] |= np.uint64(1 << (idx & 63))
            tot += count_disjoint_bitset_pairs(Lm, Rm)
        return tot

    for L1, L2s in ((6, (18, 20, 22, 24, 26)), (8, (18, 20, 22, 24)), (10, (18, 20, 22)), (12, (18, 20))):
        orbs = get_orbits(p01, L1)
        for L2 in L2s:
            tot_c = 6 * sum(mult * count_T2_mitm(rep, L2) for _, rep, mult in orbs)
            cnt_1mark[L1 + L2] += tot_c
    log(f"[LB 2/5] Exact 1-mark pairs ({time.time() - t2:.2f}s): total_classes={len(cnt_1mark)}")

    # 3. Exact 2-mark Type 2A (3-chains of ALL Eulerian circuits, L <= 30) via bitsets + 4-way orbits
    t3 = time.time()
    shift_cache = {}

    def get_shifted_bits(sub, px, py, pz, p, L3):
        key = (sub, px, py, pz, p, L3)
        res = shift_cache.get(key)
        if res is not None:
            return res
        lst = all6_tr[p].get(L3, [])
        if not lst:
            shift_cache[key] = None
            return None
        M = np.zeros((len(lst), n_words), dtype=np.uint64)
        if sub == 0:
            for i, es in enumerate(lst):
                for eid in es:
                    (ax, ay, az), d = id_to_e[eid]
                    neid = e_to_id.get(((ax + px, ay + py, az + pz), d))
                    if neid is not None:
                        idx = ae_map.get(neid)
                        if idx is not None:
                            M[i, idx >> 6] |= np.uint64(1 << (idx & 63))
        else:
            for i, es in enumerate(lst):
                for eid in es:
                    (ax, ay, az), d = id_to_e[eid]
                    dx, dy, dz = DIRS[d]
                    neid = e_to_id.get(((px - ax - dx, py - ay - dy, pz - az - dz), d))
                    if neid is not None:
                        idx = ae_map.get(neid)
                        if idx is not None:
                            M[i, idx >> 6] |= np.uint64(1 << (idx & 63))
        shift_cache[key] = M
        return M

    MAX_L_2A = 30
    cnt_2a = defaultdict(int)
    for L2 in sorted(p23):
        if L2 + 12 > MAX_L_2A:
            continue
        for i2, es2, mult2 in get_orbits(p23, L2):
            b2 = B23[L2][i2]
            v_inc = defaultdict(list)
            for eid in es2:
                (ax, ay, az), d = id_to_e[eid]
                v_inc[(0, ax, ay, az)].append(d)
                v_inc[(1, ax + DIRS[d][0], ay + DIRS[d][1], az + DIRS[d][2])].append(d)
            v2_list = [
                (vk, COMP_PAIR[(min(ds), max(ds))])
                for vk, ds in v_inc.items()
                if vk != (0, 0, 0, 0) and len(ds) == 2
            ]
            if not v2_list:
                continue
            valid_T1 = {}
            for L1 in sorted(B01):
                if L1 + L2 + 6 > MAX_L_2A:
                    continue
                M1 = B01[L1]
                ok = np.all((M1 & b2[None, :]) == 0, axis=1)
                if np.any(ok):
                    valid_T1[L1] = M1[ok]
            if not valid_T1:
                continue
            for (sub, px, py, pz), p3 in v2_list:
                for L3 in sorted(all6_tr[p3]):
                    if L2 + L3 + 6 > MAX_L_2A:
                        continue
                    M3_all = get_shifted_bits(sub, px, py, pz, p3, L3)
                    if M3_all is None:
                        continue
                    ok3 = np.all((M3_all & b2[None, :]) == 0, axis=1)
                    if not np.any(ok3):
                        continue
                    M3 = M3_all[ok3]
                    for L1, M1 in valid_T1.items():
                        Ltot = L1 + L2 + L3
                        if Ltot > MAX_L_2A:
                            continue
                        c = count_disjoint_bitset_pairs(M1, M3)
                        if c:
                            # 6 ordered choices of (pair for T2, comp pair for T1) at A(0) / 2 (u<->v) = 3
                            cnt_2a[Ltot] += 3 * mult2 * c
    shift_cache.clear()
    log(f"[LB 3/5] Exact 2-mark Type 2A 3-chains L<=30 ({time.time() - t3:.2f}s): sum={sum(cnt_2a.values())}")

    # 4. Exact 2-mark Type 2B (4-bananas, L <= 28) & 3-mark Type 3A (4-chains) + Type 3B (3-stars), L <= 28
    t4 = time.time()
    all6_sp = {p: enum_pair_trails(p[0], p[1], 14, simple_only=True) for p in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))}

    # Convert simple polygons to compact int bitmasks for 12x smaller RAM & fast disjoint checks!
    sp_fs = {
        p: [(L, frozenset(es), frozenset(vs)) for L, lst in d_sp.items() for es, vs in lst]
        for p, d_sp in all6_sp.items()
    }
    sp_masks = {}
    for p, lst in sp_fs.items():
        mlist = []
        for L, es, vs in lst:
            em = 0
            for eid in es:
                em |= (1 << eid)
            vm = 0
            for vid in vs:
                vm |= (1 << vid)
            mlist.append((L, em, vm))
        sp_masks[p] = mlist
    bananas = defaultdict(set)
    for p1, p2 in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for L1, em1, vm1 in sp_masks[p1]:
            for L2, em2, vm2 in sp_masks[p2]:
                if L1 + L2 > 28:
                    continue
                if (em1 & em2) == 0:
                    sv = (vm1 & vm2) & ~1  # exclude vid 0 = A(0,0,0)
                    if sv:
                        em12 = em1 | em2
                        bset = bananas[L1 + L2]
                        while sv:
                            lsb = sv & -sv
                            bset.add((em12, lsb.bit_length() - 1))
                            sv ^= lsb
    cnt_2b = {L: len(s) for L, s in bananas.items()}
    bananas.clear()
    sp_masks.clear()

    # Fast shift of integer-eid simple polygon (length <= 10) to vertex vid!
    sp10 = {p: [x for x in lst if x[0] <= 10] for p, lst in sp_fs.items()}
    sp_shift_cache = {}

    def shift_sp_eids(p, idx_poly, vid):
        key = (p, idx_poly, vid)
        res = sp_shift_cache.get(key)
        if res is not None:
            return res
        _, es, _ = sp10[p][idx_poly]
        sub, px, py, pz = v_coords[vid]
        if sub == 0:
            nes = frozenset(
                e_to_id[((id_to_e[eid][0][0] + px, id_to_e[eid][0][1] + py, id_to_e[eid][0][2] + pz), id_to_e[eid][1])]
                for eid in es
            )
        else:
            nes = frozenset(
                e_to_id[(
                    (
                        px - id_to_e[eid][0][0] - DIRS[id_to_e[eid][1]][0],
                        py - id_to_e[eid][0][1] - DIRS[id_to_e[eid][1]][1],
                        pz - id_to_e[eid][0][2] - DIRS[id_to_e[eid][1]][2],
                    ),
                    id_to_e[eid][1],
                )]
                for eid in es
            )
        sp_shift_cache[key] = nes
        return nes

    def inc_dirs_of_eids(e_set):
        v_inc = defaultdict(list)
        for eid in e_set:
            (ax, ay, az), d = id_to_e[eid]
            va = v_to_id[(0, ax, ay, az)]
            vb = v_to_id[(1, ax + DIRS[d][0], ay + DIRS[d][1], az + DIRS[d][2])]
            v_inc[va].append(d)
            v_inc[vb].append(d)
        return v_inc

    MAX_L_3 = 28
    cnt_3a = defaultdict(int)
    for L2, e2, v2_set in sp10[(0, 1)]:
        if L2 + 18 > MAX_L_3:
            continue
        v2_inc = inc_dirs_of_eids(e2)
        for L3, e3, v3_set in sp10[(2, 3)]:
            if L2 + L3 + 12 > MAX_L_3 or not e2.isdisjoint(e3):
                continue
            e23 = e2 | e3
            v3_inc = inc_dirs_of_eids(e3)
            att1 = []
            for u in v2_set:
                if u in v3_set:
                    continue
                ds = v2_inc[u]
                p1 = COMP_PAIR[(min(ds), max(ds))]
                for i1, (L1, _, _) in enumerate(sp10[p1]):
                    if L1 + L2 + L3 + 6 > MAX_L_3:
                        continue
                    e1 = shift_sp_eids(p1, i1, u)
                    if e1.isdisjoint(e23):
                        att1.append((L1, e1))
            if not att1:
                continue
            for w in v3_set:
                if w in v2_set:
                    continue
                ds = v3_inc[w]
                p4 = COMP_PAIR[(min(ds), max(ds))]
                for i4, (L4, _, _) in enumerate(sp10[p4]):
                    if L2 + L3 + L4 + 6 > MAX_L_3:
                        continue
                    e4 = shift_sp_eids(p4, i4, w)
                    if not e4.isdisjoint(e23):
                        continue
                    for L1, e1 in att1:
                        Ltot = L1 + L2 + L3 + L4
                        if Ltot <= MAX_L_3 and e4.isdisjoint(e1):
                            # 3 complementary splits at unique middle marked vertex v = A(0)
                            cnt_3a[Ltot] += 3

    cnt_3b = defaultdict(int)
    for L0, e0_sp, v0_set in sp10[(0, 1)]:
        if L0 + 18 > MAX_L_3:
            continue
        v0_inc = inc_dirs_of_eids(e0_sp)
        other_vs = sorted(v for v in v0_set if v != 0)
        att0 = [(L1, e1) for L1, e1, _ in sp10[(2, 3)] if L0 + L1 + 12 <= MAX_L_3 and e1.isdisjoint(e0_sp)]
        if not att0:
            continue
        att_v = []
        for vv in other_vs:
            ds = v0_inc[vv]
            pv = COMP_PAIR[(min(ds), max(ds))]
            lst_v = []
            for iv_p, (Lv, _, _) in enumerate(sp10[pv]):
                if L0 + Lv + 12 <= MAX_L_3:
                    ev = shift_sp_eids(pv, iv_p, vv)
                    if ev.isdisjoint(e0_sp):
                        lst_v.append((Lv, ev))
            att_v.append(lst_v)
        for i in range(len(other_vs)):
            for j in range(i + 1, len(other_vs)):
                for L2, e2 in att_v[i]:
                    for L3, e3 in att_v[j]:
                        if L0 + L2 + L3 + 6 > MAX_L_3 or not e2.isdisjoint(e3):
                            continue
                        e23 = e2 | e3
                        for L1, e1 in att0:
                            Ltot = L0 + L1 + L2 + L3
                            if Ltot <= MAX_L_3 and e1.isdisjoint(e23):
                                # 6 pairs for C0 at v1=A(0) / 3 marked vertices = 2
                                cnt_3b[Ltot] += 2
    sp_shift_cache.clear()
    log(
        f"[LB 4/5] 4-bananas(<=28)={sum(cnt_2b.values())}, "
        f"3-mark 4-ch={sum(cnt_3a.values())}, 3-st={sum(cnt_3b.values())} ({time.time() - t4:.2f}s)"
    )

    # 5. Exact closing-edge double-adjacency extra terms from unmarked trails L <= 16 in p01
    e_gauche = e_to_id[((0, -1, 0), 2)]
    e_trans = e_to_id[((-1, 0, 0), 1)]
    extra_g = Fraction(0)
    extra_t = Fraction(0)
    for L, lst in p01.items():
        n_ng = sum(1 for es in lst if e_gauche not in es)
        n_nt = sum(1 for es in lst if e_trans not in es)
        pow3 = 3 ** L
        extra_g += Fraction(n_ng, pow3)
        extra_t += Fraction(n_nt, pow3)
    extra_any = min(extra_g, extra_t)

    # Form 100% EXACT Fraction per-vertex activities and exact W_e, W_adj!
    all_Ls = sorted(set(trails) | set(cnt_1mark) | set(cnt_2a) | set(cnt_2b) | set(cnt_3a) | set(cnt_3b))
    W_e = Fraction(0)
    W_adj = Fraction(0)
    classes_by_L = {}
    for L in all_Ls:
        pow3 = 3 ** L
        zt = Fraction(2 * trails.get(L, 0), L * pow3) if L in trails else Fraction(0)
        z1 = Fraction(6 * cnt_1mark.get(L, 0), pow3)
        z2a = Fraction(36 * cnt_2a.get(L, 0), pow3)
        z2b = Fraction(18 * cnt_2b.get(L, 0), pow3)
        z3 = Fraction(216 * (cnt_3a.get(L, 0) + cnt_3b.get(L, 0)), pow3)
        z_tot = zt + z1 + z2a + z2b + z3
        W_e += Fraction(L, 2) * z_tot
        # Exact adjacent edge-pairs per polymer: >= L + 4 * n_4 (divided by 6 adjacent edge-pairs/vertex)
        W_adj += (L * zt + (L + 4) * z1 + (L + 8) * (z2a + z2b) + (L + 12) * z3) / 6
        classes_by_L[L] = (zt, z1, z2a, z2b, z3)

    assert W_e > W_adj + extra_g > 0 and W_e > W_adj + extra_any > 0

    # Certified 50-digit mpmath.iv midpoint quadrature (rigorous lower bound by strict convexity g''(t) > 0!)
    def frac_to_iv(fr):
        return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)

    # Use UPPER endpoints of W_e and (W_e - W_adj - extra) inside denominators for outward-rounded soundness!
    iv_a0 = frac_to_iv(W_e)
    iv_a1 = frac_to_iv(W_e - W_adj)
    iv_a2g = frac_to_iv(W_e - W_adj - extra_g)
    iv_a2a = frac_to_iv(W_e - W_adj - extra_any)
    iv_classes = {
        L: tuple(frac_to_iv(z) for z in tup) for L, tup in classes_by_L.items()
    }

    N_QUAD = 200
    iv_dt = mp.iv.mpf(1) / mp.iv.mpf(N_QUAD)
    p_iv = mp.iv.mpf(0)
    one_iv = mp.iv.mpf(1)
    for k in range(N_QUAD):
        t_mid = mp.iv.mpf(2 * k + 1) / mp.iv.mpf(2 * N_QUAD)
        d0 = one_iv + t_mid * iv_a0
        d1 = one_iv + t_mid * iv_a1
        d2g = one_iv + t_mid * iv_a2g
        d2a = one_iv + t_mid * iv_a2a
        s_t = mp.iv.mpf(0)
        for L, (zt, z1, z2a, z2b, z3) in iv_classes.items():
            if classes_by_L[L][0]:
                s_t += zt / (d0 * (d1 ** (L - 2)) * (d2g if L == 6 else d2a))
            if classes_by_L[L][1]:
                s_t += z1 / (d0 * (d1 ** (L - 3)) * (d2a ** 2))
            if classes_by_L[L][2]:
                s_t += z2a / (d0 * (d1 ** (L - 4)) * (d2a ** 3))
            if classes_by_L[L][3]:
                s_t += z2b / (d0 * (d1 ** (L - 1)))
            if classes_by_L[L][4]:
                s_t += z3 / (d0 * (d1 ** (L - 5)) * (d2a ** 4))
        p_iv += iv_dt * s_t

    w_lo_iv = (mp.iv.mpf(3) / mp.iv.mpf(2)) * mp.iv.exp(p_iv)
    # Exact floor to 9 decimal places strictly <= w_lo_iv.a (outward-rounded in mp.iv)
    iv_1e9 = mp.iv.mpf(10**9)
    lo_int = int(mp.floor(mp.mpf((w_lo_iv * iv_1e9).a)))
    while mp.mpf((mp.iv.mpf(lo_int) / iv_1e9).b) > mp.mpf(w_lo_iv.a):
        lo_int -= 1
    lo_str = f"{lo_int // 10**9}.{lo_int % 10**9:09d}"
    log(
        f"[LB 5/5] Certified lower bound in {time.time() - t0:.2f}s: "
        f"w_lo_iv.a={mp.nstr(mp.mpf(w_lo_iv.a), 14)}, lo_str={lo_str}"
    )
    return lo_str


# ==============================================================================
# PART 2: RIGOROUS UPPER BOUND (2-LIFT W=29 HELICAL QUOTIENT, ALL 15 SECTORS)
# ==============================================================================

def build_fast_tables(W, K, B_LO=14):
    """Build compact split-ranking tables for bit-width W and Hamming weight K."""
    B_HI = W - B_LO
    lo_size = 1 << B_LO
    hi_size = 1 << B_HI
    pc8 = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)
    lo_idx = np.arange(lo_size, dtype=np.uint32)
    pc_lo = (pc8[lo_idx & 0xFF] + pc8[(lo_idx >> 8) & 0xFF]).astype(np.int16)
    hi_idx = np.arange(hi_size, dtype=np.uint32)
    pc_hi = (pc8[hi_idx & 0xFF] + pc8[(hi_idx >> 8) & 0xFF]).astype(np.int16)

    lo_rank = np.zeros(lo_size, dtype=np.uint32)
    lo_cnt_by_p = np.zeros(B_LO + 1, dtype=np.uint32)
    lo_n0 = np.zeros(B_LO + 1, dtype=np.uint32)
    lo_lists0 = {}
    lo_lists1 = {}
    half_bit = np.uint32(1 << (B_LO - 1))
    for p in range(B_LO + 1):
        arr = lo_idx[pc_lo == p]
        lo_cnt_by_p[p] = len(arr)
        lo_rank[arr] = np.arange(len(arr), dtype=np.uint32)
        n0 = int(np.searchsorted(arr, half_bit))
        lo_n0[p] = n0
        lo_lists0[p] = arr[:n0]
        lo_lists1[p] = arr[n0:]

    need_arr = K - pc_hi
    valid_hi = (need_arr >= 0) & (need_arr <= B_LO)
    hi_cnt = np.zeros(hi_size, dtype=np.uint32)
    hi_cnt[valid_hi] = lo_cnt_by_p[need_arr[valid_hi]]
    ns = int(np.sum(hi_cnt, dtype=np.uint64))

    lo_mask = np.uint32(lo_size - 1)
    src_lo_rank = {}
    for p in range(B_LO + 1):
        for half, arr in ((0, lo_lists0[p]), (1, lo_lists1[p])):
            sh = (arr << np.uint32(1)) & lo_mask
            src_lo_rank[(p, half, 0)] = lo_rank[sh]
            src_lo_rank[(p, half, 1)] = lo_rank[sh | np.uint32(1)]

    return B_HI, lo_n0, pc_hi, src_lo_rank, ns


def build_helical_kernel(d1, d2, d3, K, B_LO=14):
    """Build zero-branch permuted Gather matvec and exact uint64 Collatz-Wielandt certifier
    for helical quotient (0, d1, d2, d3) at conserved flux sector K."""
    L1, L2, L3 = d1, d2 - d1, d3 - d1
    W = L1 + L2 + L3
    assert L3 > B_LO
    B_HI, lo_n0, pc_hi, src_lo_rank, ns = build_fast_tables(W, K, B_LO=B_LO)

    L3h = L3 - B_LO
    m3h = (1 << L3h) - 1
    m2 = (1 << L2) - 1
    m1 = (1 << L1) - 1
    sh2_h = L3h
    sh1_h = L3h + L2

    rules = {}
    for ef2 in (0, 1):
        for ef3 in (0, 1):
            for en1s in (0, 1):
                key = (ef2 << 2) | (ef3 << 1) | en1s
                preds = []
                for e_loc in (0, 1):
                    p1 = ef2 + ef3 + e_loc - 1
                    if p1 not in (0, 1):
                        continue
                    p23 = en1s + 1 - e_loc
                    for p2 in (0, 1):
                        for p3 in (0, 1):
                            if p2 + p3 == p23:
                                preds.append((p1, p2, p3))
                rules[key] = preds

    hi_buckets = {}
    for h in range(1 << B_HI):
        p = K - int(pc_hi[h])
        if p < 0 or p > B_LO:
            continue
        ef3 = (h >> (L3h - 1)) & 1
        ef2 = (h >> (sh2_h + L2 - 1)) & 1
        en1s = (h >> (sh1_h + L1 - 1)) & 1
        key = (ef2 << 2) | (ef3 << 1) | en1s
        hi_buckets.setdefault((p, key), []).append(h)

    hi_off_perm = np.zeros(1 << B_HI, dtype=np.uint32)
    cur = 0
    bucket_specs = []
    for (p, key), h_list in sorted(hi_buckets.items()):
        n_tot = int(lo_n0[p]) + len(src_lo_rank[(p, 1, 0)])
        h_arr = np.array(h_list, dtype=np.uint32)
        n_h = len(h_arr)
        hi_off_perm[h_arr] = cur + np.arange(n_h, dtype=np.uint32) * np.uint32(n_tot)
        bucket_specs.append((cur, n_h, n_tot, p, key, h_arr))
        cur += n_h * n_tot
    assert cur == ns

    compiled_ops = []
    for b_start, n_h, n_tot, p, key, h_arr in bucket_specs:
        n0 = int(lo_n0[p])
        q3h = h_arr & np.uint32(m3h)
        q2 = (h_arr >> np.uint32(sh2_h)) & np.uint32(m2)
        q1 = (h_arr >> np.uint32(sh1_h)) & np.uint32(m1)
        base_q3h = (q3h << np.uint32(1)) & np.uint32(m3h)
        base_q2 = (q2 << np.uint32(1)) & np.uint32(m2)
        base_q1 = (q1 << np.uint32(1)) & np.uint32(m1)
        preds = rules[key]
        for half, col0, col1 in ((0, 0, n0), (1, n0, n_tot)):
            if col1 <= col0:
                continue
            pred_ops = []
            for p1, p2, p3 in preds:
                src_h = (
                    (base_q3h | np.uint32(half))
                    | ((base_q2 | np.uint32(p2)) << np.uint32(sh2_h))
                    | ((base_q1 | np.uint32(p1)) << np.uint32(sh1_h))
                )
                pred_ops.append((hi_off_perm[src_h], src_lo_rank[(p, half, p3)]))
            compiled_ops.append((b_start, n_h, n_tot, col0, col1, pred_ops))

    def matvec_into(v, out):
        for b_start, n_h, n_tot, col0, col1, pred_ops in compiled_ops:
            width = col1 - col0
            out_2d = out[b_start:b_start + n_h * n_tot].reshape(n_h, n_tot)
            chunk = max(1, (1 << 19) // max(1, width))
            for r0 in range(0, n_h, chunk):
                r1 = min(n_h, r0 + chunk)
                s0, rl0 = pred_ops[0]
                acc = v[s0[r0:r1, None] + rl0[None, :]]
                for k_p in range(1, len(pred_ops)):
                    sk, rlk = pred_ops[k_p]
                    acc += v[sk[r0:r1, None] + rlk[None, :]]
                out_2d[r0:r1, col0:col1] = acc

    def certify_exact_int(v_u32):
        """100% exact uint64 Collatz-Wielandt ratio max_i (T v_u32)_i / v_u32[i].
        Every entry satisfies 1 <= v_u32[i] <= 2^28 and row sum <= 3, so acc <= 3*2^28
        and acc * best_den <= 3*2^56 < 2^58 < 2^64 (strictly overflow-free)."""
        best_num = 0
        best_den = 1
        for b_start, n_h, n_tot, col0, col1, pred_ops in compiled_ops:
            width = col1 - col0
            v_2d = v_u32[b_start:b_start + n_h * n_tot].reshape(n_h, n_tot)
            chunk = max(1, (1 << 19) // max(1, width))
            for r0 in range(0, n_h, chunk):
                r1 = min(n_h, r0 + chunk)
                s0, rl0 = pred_ops[0]
                acc = v_u32[s0[r0:r1, None] + rl0[None, :]].astype(np.uint64)
                for k_p in range(1, len(pred_ops)):
                    sk, rlk = pred_ops[k_p]
                    acc += v_u32[sk[r0:r1, None] + rlk[None, :]]
                den = v_2d[r0:r1, col0:col1].astype(np.uint64)
                mask = (acc * np.uint64(best_den)) > (np.uint64(best_num) * den)
                if np.any(mask):
                    idxs = np.nonzero(mask)
                    for a_val, d_val in zip(acc[idxs].tolist(), den[idxs].tolist()):
                        if a_val * best_den > best_num * d_val:
                            best_num, best_den = a_val, d_val
        return best_num, best_den

    return ns, matvec_into, certify_exact_int


def compute_certified_upper_bound():
    """Certify w <= sqrt(num / den) across ALL 15 flux sectors K = 14..0 of W=29 (0, 4, 5, 28)
    (and K = 15..29 identically by arrow reversal) using two pre-allocated reusable buffers (~650 MiB RSS)."""
    t0 = time.time()
    d1, d2, d3 = 4, 5, 28
    ns_max = math.comb(29, 14)  # 77,558,760
    buf_a = np.empty(ns_max, dtype=np.float32)
    buf_b = np.empty(ns_max, dtype=np.float32)

    global_num = 0
    global_den = 1
    w_dom = None

    for K in range(14, -1, -1):
        tk = time.time()
        ns, mv_into, cert = build_helical_kernel(d1, d2, d3, K, B_LO=14)
        v = buf_a[:ns]
        w = buf_b[:ns]

        if K == 0:
            v_u32 = v.view(np.uint32)
            v_u32[:] = 1
            num, den = cert(v_u32)
            assert num * global_den <= global_num * den
            log(f"[UB K= 0] ns={ns:8d} it=  0 ({time.time() - tk:5.2f}s) EXACT {num}/{den} => w <= {math.sqrt(num/den):.9f}")
            continue

        v[:] = np.float32(1.0 / math.sqrt(ns))
        if K == 14:
            max_it = 195
            check_every = 15
            stop_w = 1.510810
            min_chk = 120
        else:
            max_it = 120
            check_every = 5
            stop_w = w_dom - 2e-5
            min_chk = 25

        it_done = 0
        for it in range(1, max_it + 1):
            mv_into(v, w)
            it_done = it
            do_chk = (it >= min_chk and (it % check_every == 0)) or (it == max_it)
            nrm2 = 0.0
            max_r = 0.0
            for lo in range(0, ns, 1 << 21):
                hi = min(ns, lo + (1 << 21))
                wc = w[lo:hi]
                w64 = wc.astype(np.float64)
                nrm2 += float(np.dot(w64, w64))
                if do_chk:
                    vc = v[lo:hi]
                    max_r = max(max_r, float(np.max(wc / np.maximum(vc, np.float32(1e-30)))))
            if do_chk and math.sqrt(max_r) <= stop_w:
                # Keep pre-step positive witness v for exact integer certification!
                break
            w *= np.float32(1.0 / math.sqrt(nrm2))
            v, w = w, v

        # Convert positive witness v to uint32 in [1, 2^28] IN-PLACE (zero extra full-size allocation!)
        vmax = float(np.max(v))
        scale = float((1 << 28) - 16) / vmax
        v_u32 = v.view(np.uint32)
        for lo in range(0, ns, 1 << 21):
            hi = min(ns, lo + (1 << 21))
            v_u32[lo:hi] = np.clip(np.rint(v[lo:hi].astype(np.float64) * scale), 1, 1 << 28).astype(np.uint32)
        assert int(np.min(v_u32)) >= 1 and int(np.max(v_u32)) <= (1 << 28)

        num, den = cert(v_u32)
        w_cert = math.sqrt(num / den)
        if num * global_den > global_num * den:
            global_num, global_den = num, den
        if K == 14:
            w_dom = w_cert
        log(
            f"[UB K={K:2d}] ns={ns:8d} it={it_done:3d} ({time.time() - tk:5.2f}s) "
            f"EXACT {num}/{den} => w <= {w_cert:.9f}"
        )
        del mv_into, cert

    del buf_a, buf_b
    gc.collect()

    w_hi_iv = mp.iv.sqrt(mp.iv.mpf(global_num) / mp.iv.mpf(global_den))
    iv_1e9 = mp.iv.mpf(10**9)
    hi_int = int(mp.ceil(mp.mpf((w_hi_iv * iv_1e9).b)))
    while mp.mpf((mp.iv.mpf(hi_int) / iv_1e9).a) < mp.mpf(w_hi_iv.b):
        hi_int += 1
    hi_str = f"{hi_int // 10**9}.{hi_int % 10**9:09d}"
    log(
        f"[UB DONE] All 15 flux sectors K=0..14 certified in {time.time() - t0:.2f}s: "
        f"max={global_num}/{global_den}, w_hi_iv.b={mp.nstr(mp.mpf(w_hi_iv.b), 14)}, hi_str={hi_str}"
    )
    return hi_str


def main():
    t_start = time.time()
    lo_str = compute_certified_lower_bound()
    gc.collect()
    hi_str = compute_certified_upper_bound()
    assert Fraction(lo_str) < Fraction(hi_str)
    log(f"[TOTAL] Certified enclosure [{lo_str}, {hi_str}] in {time.time() - t_start:.2f}s")
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

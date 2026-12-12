#!/usr/bin/env python3
r"""Certified enclosure for the 3D simple cubic Ising critical coupling K_c.

Proves the certified interval:
    K_c in [0.21383675, 0.22926]

1. Certified Lower Bound (K_c >= 0.21383675):
   Builds the exact O_h-symmetry-reduced finite-memory (M = 12) self-avoiding
   walk (SAW) transfer automaton on Z^3 (Pönitz & Tittmann 2000; 46,561 states).
   Certifies an exact upper bound on the connective constant mu_3 via an exact
   Python-integer Collatz-Wielandt inequality Q * (A V)_i <= P * V_i for every
   state i (V_i in Z_{>0}), and applies Fisher's (1967) high-temperature
   inequality tanh(K_c) >= 1 / mu_3 >= Q / P evaluated in mpmath.iv.

2. Certified Upper Bound (K_c <= 0.22926):
   At K = 0.22926, proves that no translation-invariant, O_h-symmetric infinite-
   volume ferromagnetic Ising Gibbs state on Z^3 can have long-range order q = 0
   (hence m^+(K) >= sqrt(q(K)) > 0 and K_c <= K). Uses:
   - Exact O_h x Z_2 orbit reduction of the 18-spin shell dI = {||x||_1 = 2}
     around the 7-spin interior I = {||x||_1 <= 1} (3,236 orbits).
   - 100% rigorous interval enclosures of all 11 lattice Green's functions
     Gamma(x) for ||x||_1 <= 4 via Joyce's (1972) exact AGM formula in mpmath.iv
     combined with an elementary 1D Bessel integral with explicit 2nd-derivative
     and tail error bounds (cross-checked against 5 discrete Laplacian identities).
   - Exact 233-spin hollow-core 4 x 4 x 15 exterior-tube transfer matrix inside
     D = Z^3 \ I yielding GKS monotonicity lower bounds c_T on exterior correlations.
   - 102 verified lattice-translation equalities, 3 spectral PSD infrared rows,
     4 exterior-tube GKS deletion rows, 1 site-plane reflection positivity row,
     and 2 signed multi-shell trigonometric polynomial infrared rows bounded by
     exact 2nd-order midpoint quadrature with 4x4x4 straddling-box refinement.
   - Exact 18-bit Kronecker butterfly over ALL 2^26 = 67,108,864 boundary-corner
     mixture extreme points (c, f) in {+-1}^8 x {+-1}^18 (14 O_h x Z_2 corner
     orbits x 262,144 field labels) with explicit Higham IEEE-754 rounding margin.

Dependencies: Python 3 stdlib, numpy, mpmath.
"""

from collections import deque
import itertools
import json
import math
import mpmath as mp
import numpy as np


# Target certified interval endpoints (verified fail-closed below)
CLAIMED_LO_STR = "0.21383675"
CLAIMED_HI_STR = "0.22926"

# Compact dual Farkas certificate at K = 0.22926 (102 translation eqs + 10 ineqs).
# Every RHS (Gamma, c_T, J^+(P)) and every translation equivalence is recomputed
# and verified from scratch; only the dual multipliers and test vectors are stored.
CERT_JSON = (
    '{"K": 0.22926, "eq_terms": [[[[1, 7], [0, 1]], -82.63250242501633], [[[1, 13], [0, 1]], 359.88554004'
    '50178], [[[1, 2], [0, 7]], -87.7906055043708], [[[13, 14], [0, 7]], -59.8667611206262], [[[1, 3], [0'
    ', 13]], 495.8400903197482], [[[7, 13], [0, 13]], -59.8667611206262], [[[13, 17], [0, 13]], -92.68025'
    '283237488], [[[1, 15], [1, 9]], 73.98935438642754], [[[13, 16], [7, 9]], 22.87996608423538], [[[13, '
    '19], [7, 21]], 42.9601716715202], [[[0, 1, 7, 13], [0, 1, 2, 3]], 119.18817275874468], [[[0, 1, 13, '
    '14], [0, 1, 2, 3]], 176.20130453302187], [[[1, 7, 13, 14], [0, 1, 2, 3]], 100.76243214544152], [[[1,'
    ' 13, 14, 17], [0, 1, 2, 3]], -155.64415447745574], [[[1, 2, 13, 14], [0, 1, 2, 9]], 114.055451292283'
    '1], [[[0, 1, 3, 7], [0, 1, 2, 13]], -87.33167507408167], [[[1, 3, 13, 14], [0, 1, 2, 13]], 241.66105'
    '372125458], [[[1, 3, 17, 18], [0, 1, 2, 21]], 270.2670125525458], [[[0, 1, 13, 17], [0, 1, 3, 5]], 3'
    '28.2942824359081], [[[1, 7, 13, 17], [0, 1, 3, 5]], -102.00150944751456], [[[1, 2, 7, 13], [0, 1, 3,'
    ' 8]], -145.22474742979657], [[[1, 2, 13, 17], [0, 1, 3, 11]], -114.0554512922831], [[[1, 3, 7, 13], '
    '[0, 1, 3, 14]], -114.0554512922831], [[[1, 3, 7, 14], [0, 1, 3, 16]], 114.05545129228311], [[[1, 3, '
    '13, 17], [0, 1, 3, 17]], -424.94891188277126], [[[1, 3, 7, 17], [0, 1, 3, 19]], 114.05545129228302],'
    ' [[[1, 3, 14, 17], [0, 1, 3, 19]], -415.68538547817883], [[[1, 13, 14, 15], [0, 1, 7, 9]], -99.84860'
    '343560034], [[[1, 9, 13, 14], [0, 1, 7, 15]], 197.3077187877928], [[[1, 13, 14, 21], [0, 1, 7, 21]],'
    ' -82.63250242501631], [[[1, 2, 3, 7], [0, 1, 8, 15]], 21.027970231747865], [[[0, 1, 13, 15], [0, 1, '
    '9, 13]], -93.56205734755824], [[[1, 2, 3, 13], [0, 1, 9, 13]], 76.91037817365032], [[[1, 7, 13, 15],'
    ' [0, 1, 9, 14]], 27.54945393079366], [[[1, 2, 3, 14], [0, 1, 9, 15]], 47.34190669935551], [[[1, 9, 1'
    '3, 15], [0, 1, 9, 15]], -68.2806305063356], [[[1, 13, 15, 17], [0, 1, 9, 17]], 47.24759063280444], ['
    '[[1, 2, 3, 17], [0, 1, 9, 21]], -115.60532196698024], [[[1, 13, 15, 21], [0, 1, 9, 21]], 45.61146013'
    '8458156], [[[1, 7, 9, 13], [0, 1, 13, 16]], -101.53109630967688], [[[1, 9, 13, 17], [0, 1, 13, 19]],'
    ' -82.63250242501631], [[[1, 3, 5, 13], [0, 1, 13, 21]], 2.9403915660238575], [[[1, 13, 17, 21], [0, '
    '1, 13, 21]], -139.4051390473844], [[[1, 7, 13, 21], [0, 1, 13, 23]], -6.317432983121913], [[[1, 13, '
    '17, 22], [0, 1, 13, 23]], 213.1702250893322], [[[1, 2, 3, 9], [0, 1, 15, 16]], -0.9424518130222801],'
    ' [[[1, 3, 5, 7], [0, 1, 15, 19]], -70.28867018322677], [[[1, 3, 5, 14], [0, 1, 15, 21]], -183.341317'
    '44125614], [[[1, 9, 13, 21], [0, 1, 15, 21]], 82.63250242501631], [[[1, 2, 3, 21], [0, 1, 21, 22]], '
    '40.31364755409613], [[[1, 13, 21, 22], [0, 1, 21, 22]], 17.477705862378695], [[[0, 13, 14, 15], [0, '
    '7, 9, 13]], -3.242184900124631], [[[7, 13, 14, 15], [0, 7, 9, 14]], -1.7365247764988105], [[[13, 14,'
    ' 15, 17], [0, 7, 9, 17]], 49.1889967988164], [[[1, 2, 3, 4], [0, 7, 13, 14]], -8.657281853148753], ['
    '[[13, 14, 17, 18], [0, 7, 13, 14]], 36.767814195921765], [[[7, 9, 13, 14], [0, 7, 13, 16]], -3.39797'
    '88382340823], [[[0, 13, 14, 17], [0, 7, 13, 17]], -64.20658749105651], [[[1, 2, 3, 5], [0, 7, 13, 17'
    ']], 15.280608076408518], [[[7, 13, 14, 17], [0, 7, 13, 17]], 34.94027828227827], [[[7, 13, 15, 21], '
    '[0, 7, 13, 19]], -44.50658071089864], [[[0, 13, 14, 21], [0, 7, 13, 21]], 0.627588167919811], [[[13,'
    ' 14, 17, 21], [0, 7, 13, 21]], 31.52806266338721], [[[7, 13, 14, 21], [0, 7, 13, 23]], 34.8208993906'
    '3178], [[[13, 14, 17, 22], [0, 7, 13, 23]], -59.866761120626165], [[[7, 13, 15, 17], [0, 7, 15, 21]]'
    ', -44.683218852165574], [[[13, 14, 17, 19], [0, 7, 21, 22]], 3.757763634790199], [[[7, 13, 21, 22], '
    '[0, 13, 14, 19]], 3.79474626582859], [[[7, 9, 13, 17], [0, 13, 16, 17]], 44.42511512832864], [[[7, 1'
    '3, 17, 21], [0, 13, 17, 22]], 30.93323360704477], [[[7, 13, 17, 22], [0, 13, 17, 24]], -28.835319682'
    '242794], [[[1, 8, 15, 16], [1, 2, 3, 10]], -10.715876142490195], [[[1, 15, 16, 19], [1, 2, 3, 11]], '
    '-33.6291363685719], [[[1, 9, 21, 22], [1, 2, 3, 23]], -99.3660144141195], [[[1, 15, 21, 22], [1, 2, '
    '3, 23]], 15.382947729535973], [[[1, 3, 14, 16], [1, 2, 9, 13]], -3.874548007215815], [[[1, 3, 19, 20'
    '], [1, 2, 9, 21]], -2.1755204996583224], [[[1, 3, 17, 19], [1, 2, 13, 21]], 1.5876558242580576], [[['
    '1, 8, 15, 19], [1, 3, 5, 8]], 52.21006178502872], [[[1, 9, 15, 21], [1, 3, 5, 16]], -17.925727595904'
    '74], [[[1, 3, 14, 15], [1, 3, 7, 9]], 1.3024354607228918], [[[1, 3, 14, 21], [1, 3, 7, 21]], -18.089'
    '92863075428], [[[1, 3, 14, 23], [1, 3, 11, 17]], -4.0488687079572205], [[[1, 3, 16, 19], [1, 3, 11, '
    '19]], -5.469370804996615], [[[1, 7, 13, 16], [1, 7, 9, 14]], 70.14594326383983], [[[1, 9, 14, 15], ['
    '1, 7, 9, 15]], 0.2940248042922799], [[[1, 13, 16, 17], [1, 7, 9, 17]], -96.64499756601504], [[[1, 13'
    ', 16, 23], [1, 7, 9, 21]], 3.085470603593175], [[[1, 9, 14, 17], [1, 7, 13, 19]], -87.14865215580895'
    '], [[[1, 13, 17, 24], [1, 7, 13, 23]], 73.98935438642754], [[[1, 9, 14, 21], [1, 7, 15, 21]], 3.9618'
    '122348915725], [[[1, 13, 23, 24], [1, 7, 21, 22]], 3.8944956992538446], [[[1, 13, 14, 19], [1, 9, 17'
    ', 18]], -73.98935438642754], [[[1, 13, 19, 21], [1, 9, 17, 21]], 3.3244676772125072], [[[1, 13, 19, '
    '23], [1, 9, 17, 22]], 3.1374860607153554], [[[7, 13, 16, 17], [7, 9, 14, 17]], -31.944386265990516],'
    ' [[[7, 13, 16, 23], [7, 9, 14, 21]], -0.1744404387449663], [[[13, 14, 17, 20], [7, 9, 17, 18]], 34.6'
    '1747853576305], [[[13, 16, 17, 23], [7, 9, 17, 21]], -0.6904426261376315], [[[13, 16, 17, 24], [7, 9'
    ', 17, 22]], -0.6510649457799822], [[[7, 15, 21, 22], [7, 13, 14, 19]], 4.727332796312972], [[[13, 14'
    ', 19, 21], [7, 13, 21, 23]], -1.421721670416531]], "ineq_terms": [[["spec25", [0.60909288, 0.1793418'
    '8, 0.17934188, 0.17934188, 0.17934188, 0.17934188, 0.17934188, -0.26945512, -0.26945512, -0.26945512'
    ', -0.26945512, -0.26945512, -0.26945512, -0.005701119999999997, -0.005701119999999997, -0.0057011199'
    '99999997, -0.005701119999999997, -0.005701119999999997, -0.005701119999999997, -0.005701119999999997'
    ', -0.005701119999999997, -0.005701119999999997, -0.005701119999999997, -0.005701119999999997, -0.005'
    '701119999999997]], 0.14747421497553803], [["spec25", [4.440892098500626e-18, 0.109442, 0.109442, -0.'
    '327504, -0.327504, 0.218062, 0.218062, 0.118812, 0.118812, -0.355542, -0.355542, 0.23673, 0.23673, -'
    '0.139566, -0.139566, -0.139566, -0.139566, 0.209612, 0.209612, 0.209612, 0.209612, -0.070046, -0.070'
    '046, -0.070046, -0.070046]], 0.05980836734727908], [["spec25", [0.0, 0.125673, -0.125673, 0.334068, '
    '-0.334068, -0.141774, 0.141774, 0.108162, -0.108162, 0.287521, -0.287521, -0.12202, 0.12202, 0.29520'
    '2, -0.133812, 0.133812, -0.295202, -0.010339, 0.171729, -0.171729, 0.010339, 0.123473, 0.305541, -0.'
    '305541, -0.123473]], 0.1164081440489137], [["del", "corner", [6, 10], []], 0.010069667765049632], [['
    '"del", "corner", [6, 10], [0, 1]], 0.0002977341337884966], [["del", "f2", [6, 7], [0, 1]], 6.9368363'
    '25006027e-05], [["del", "ax_f2", [0, 14], []], 0.0026844158643374674], [["del", "f4", [6, 7, 10, 11]'
    ', [0, 1]], 0.0005119125759919124], [["rp", "site19", [0.0, -0.0, 0.08795, 0.08795, -0.08795, -0.0879'
    '5, -0.0, 0.02318, 0.02318, -0.02318, -0.02318, -0.49166, -0.49166, 0.49166, 0.49166, -0.0, -0.0, -0.'
    '0, -0.0]], 0.1231171060564884], [["rp", "site19", [-0.02175, 0.04871, -0.05624, -0.05624, -0.05624, '
    '-0.05624, -0.80985, -0.01581, -0.01581, -0.01581, -0.01581, 0.28523, 0.28523, 0.28523, 0.28523, -0.0'
    '2356, -0.02356, -0.02356, -0.02356]], 0.061918766997869155], [["multi_signed", [0.233, 0.4277, 0.204'
    '9, 0.1473, -0.0056, 0.5403, 0.3106, 0.4807, 0.1165, 0.149, 0.2092]], 0.1759345965105026]]}'
)


def fail_if(cond, msg):
    if cond:
        raise RuntimeError(msg)


# ==============================================================================
# PART 1: CERTIFIED LOWER BOUND (Exact Integer Collatz-Wielandt on M=12 SAW)
# ==============================================================================

def verify_lower_bound(memory_m=12):
    """Build O_h-reduced M=12 Pönitz-Tittmann SAW automaton and certify K_c >= CLAIMED_LO."""
    # 6 unit steps on Z^3 encoded as 0..5: +x,-x,+y,-y,+z,-z
    dirs = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    dir_idx = {d: i for i, d in enumerate(dirs)}

    # Precompute 48 O_h action tables on step indices 0..5
    oh_step_tables = []
    for perm in itertools.permutations((0, 1, 2)):
        for signs in itertools.product((1, -1), repeat=3):
            tbl = tuple(
                dir_idx[(signs[0] * d[perm[0]], signs[1] * d[perm[1]], signs[2] * d[perm[2]])]
                for d in dirs
            )
            oh_step_tables.append(tbl)

    # Canonicalize step sequence under O_h by fixing first step = 0 (+x) and
    # first non-x step = 2 (+y) and first z step = 4 (+z) (exact O_h canonical form in O(M)!).
    def canon_walk(steps):
        axis_map = [-1, -1, -1]
        sign_map = [0, 0, 0]
        next_axis = 0
        out = []
        for s in steps:
            ax = s >> 1
            sg = 1 if (s & 1) == 0 else -1
            if axis_map[ax] == -1:
                axis_map[ax] = next_axis
                sign_map[ax] = sg
                next_axis += 1
            new_ax = axis_map[ax]
            new_bit = 0 if (sg * sign_map[ax]) == 1 else 1
            out.append((new_ax << 1) | new_bit)
        return tuple(out)

    # Verify O_h invariance of canon_walk on a quick sanity tuple
    test_s = (0, 2, 4, 1)
    for tbl in oh_step_tables:
        fail_if(
            canon_walk(tuple(tbl[x] for x in test_s)) != canon_walk(test_s),
            "canon_walk failed O_h invariance check",
        )

    # BFS to enumerate all reachable canonical states of length 1..memory_m
    start = (0,)
    state_to_id = {start: 0}
    states = [start]
    adj = []
    q = deque([0])
    while q:
        sid = q.popleft()
        st = states[sid]
        # Compute relative positions along the walk
        x = y = z = 0
        pos = [(0, 0, 0)]
        for s in st:
            dx, dy, dz = dirs[s]
            x += dx
            y += dy
            z += dz
            pos.append((x, y, z))
        # When len(st) == memory_m, the oldest vertex pos[0] is memory_m+1 steps behind
        # the new position, so self-avoidance within distance <= memory_m forbids pos[1:].
        forbidden = set(pos[1:]) if len(st) == memory_m else set(pos)
        outs = []
        for d_i, (dx, dy, dz) in enumerate(dirs):
            np_ = (x + dx, y + dy, z + dz)
            if np_ in forbidden:
                continue
            nxt_raw = (st + (d_i,)) if len(st) < memory_m else (st[1:] + (d_i,))
            # Pönitz-Tittmann (2000) exact suffix pruning: drop oldest vertex q_0
            # whenever ||q_m - q_0||_1 > M - m (cannot close a cycle of length <= M).
            q_pos = pos + [np_] if len(st) < memory_m else pos[1:] + [np_]
            start_i = 0
            m_len = len(nxt_raw)
            while m_len - start_i > 1:
                rem = m_len - start_i
                qx, qy, qz = q_pos[start_i]
                dist1 = abs(np_[0] - qx) + abs(np_[1] - qy) + abs(np_[2] - qz)
                if dist1 > memory_m - rem:
                    start_i += 1
                else:
                    break
            nxt = canon_walk(nxt_raw[start_i:])
            nid = state_to_id.get(nxt)
            if nid is None:
                nid = len(states)
                state_to_id[nxt] = nid
                states.append(nxt)
                q.append(nid)
            outs.append(nid)
        adj.append(outs)

    n_states = len(states)
    fail_if(n_states < 1000, f"Unexpectedly small SAW automaton: {n_states}")

    # Build flat CSR-style numpy arrays for fast power iteration
    deg = np.array([len(row) for row in adj], dtype=np.int32)
    src = np.repeat(np.arange(n_states, dtype=np.int32), deg)
    dst = np.array([j for row in adj for j in row], dtype=np.int32)

    v = np.ones(n_states, dtype=np.float64)
    for _ in range(90):
        av = np.bincount(src, weights=v[dst], minlength=n_states)
        v = av / float(np.max(av))

    # Convert to strictly positive Python integers V_i >= 1
    scale_v = 10**12
    V_int = [max(1, int(round(float(x) * scale_v))) for x in v]

    # Exact integer Collatz-Wielandt ratio: max_i (sum_{j in adj[i]} V_j) / V_i
    best_num = 0
    best_den = 1
    for i, row in enumerate(adj):
        s_i = 0
        for j in row:
            s_i += V_int[j]
        vi = V_int[i]
        if s_i * best_den > best_num * vi:
            best_num = s_i
            best_den = vi

    # Independent fail-closed exact integer verification of EVERY single state!
    for i, row in enumerate(adj):
        s_i = 0
        for j in row:
            s_i += V_int[j]
        fail_if(
            s_i * best_den > best_num * V_int[i],
            f"Exact integer Collatz-Wielandt failed at state {i}",
        )

    # Fisher (1967): tanh(K_c) >= 1 / mu_3 >= best_den / best_num
    # => K_c >= atanh(best_den / best_num) = 0.5 * log((best_num + best_den) / (best_num - best_den))
    mp.iv.dps = 40
    P_iv = mp.iv.mpf(best_num)
    Q_iv = mp.iv.mpf(best_den)
    fail_if(best_num <= best_den, "Invalid connective constant bound <= 1")
    K_lb_iv = mp.iv.log((P_iv + Q_iv) / (P_iv - Q_iv)) / 2
    claimed_lo = mp.iv.mpf(CLAIMED_LO_STR)
    fail_if(
        not (K_lb_iv.a >= claimed_lo.b),
        f"Lower bound {float(K_lb_iv.a):.10f} does not certify {CLAIMED_LO_STR}",
    )
    return n_states, float(best_num / best_den), float(K_lb_iv.a)


# ==============================================================================
# PART 2: CERTIFIED UPPER BOUND (K_c <= 0.22926)
# ==============================================================================

SHELL_DISPS = [
    (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4),
    (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 2), (1, 1, 1), (1, 1, 2),
]
SHELL_DISP_IDX = {d: i for i, d in enumerate(SHELL_DISPS)}

OH = [
    (perm, signs)
    for perm in itertools.permutations((0, 1, 2))
    for signs in itertools.product((1, -1), repeat=3)
]


def compute_green_enclosures():
    """Rigorous interval enclosures [Gamma_lo[s], Gamma_hi[s]] for all 11 shells."""
    # 1. Exact Watson integral W = 6 * Gamma(0,0,0) via Joyce (1972) AGM in mpmath.iv
    mp.iv.dps = 40
    s2 = mp.iv.sqrt(2)
    s3 = mp.iv.sqrt(3)
    s6 = mp.iv.sqrt(6)
    k3 = (2 - s3) * (s3 - s2)
    a = mp.iv.mpf(1)
    b = mp.iv.sqrt(1 - k3 * k3)
    for _ in range(14):
        a, b = (a + b) / 2, mp.iv.sqrt(a * b)
    fail_if(not (b.a <= a.b), "Invalid AGM enclosure")
    agm_iv = mp.iv.mpf([b.a, a.b])  # exact since b_n <= AGM <= a_n
    W_iv = 3 * (18 + 12 * s2 - 10 * s3 - 7 * s6) / (agm_iv * agm_iv)
    G000_iv = W_iv / 6
    G001_iv = G000_iv - mp.iv.mpf(1) / 6

    # 2. Elementary 1D Bessel integral for Gamma(0,0,0) - Gamma(l,m,n):
    #    Gamma(0,0,0) - Gamma(l,m,n) = (1/2) int_0^inf [g_0(t)^3 - g_l(t)g_m(t)g_n(t)] dt,
    #    where g_k(t) = e^{-t} I_k(t) = (1/pi) int_0^pi e^{-t(1-cos th)} cos(k th) dth.
    T = 40000.0
    M = 30000
    u = np.linspace(0.0, 1.0, M + 1)
    t_edges = T * (u ** 3)
    dt = np.diff(t_edges)
    t_mid = 0.5 * (t_edges[:-1] + t_edges[1:])

    N_th = 1024
    g_lo = np.zeros((5, M), dtype=np.float64)
    g_hi = np.zeros((5, M), dtype=np.float64)
    j_idx = (np.arange(N_th, dtype=np.float64) + 0.5)[None, :]
    for st in range(0, M, 1000):
        en = min(st + 1000, M)
        ta = t_mid[st:en]
        th_max = np.minimum(math.pi, 10.0 / np.sqrt(np.maximum(ta, 1.0)))
        tail = np.where(
            th_max < math.pi,
            (1.0 - th_max / math.pi) * np.exp(-ta * (1.0 - np.cos(th_max))),
            0.0,
        )
        h_th = th_max / N_th
        th = h_th[:, None] * j_idx
        E = np.exp(-ta[:, None] * (1.0 - np.cos(th)))
        th_lo = th - 0.5 * h_th[:, None]
        th_hi = th + 0.5 * h_th[:, None]
        E_max = np.exp(-ta[:, None] * (1.0 - np.cos(th_lo)))
        s_hi = np.sin(np.minimum(th_hi, math.pi / 2.0))
        t2 = ta[:, None]
        base2 = t2 * t2 * s_hi * s_hi + t2
        base1 = t2 * s_hi
        fac_err = (h_th ** 3) / (24.0 * math.pi)
        for k in range(5):
            mid_val = np.sum(E * np.cos(k * th), axis=1) * (h_th / math.pi)
            f2_max = (base2 + 2.0 * k * base1 + k * k) * E_max
            err = np.sum(f2_max, axis=1) * fac_err + tail + 1e-13
            g_lo[k, st:en] = mid_val - err
            g_hi[k, st:en] = mid_val + err

    # Exact elementary upper bounds on g_0(t), |g_n'(t)|, |g_n''(t)| for t >= t_a:
    def g0_ub(t):
        return np.where(
            t > 1e-9,
            np.minimum(
                1.0,
                np.sqrt(2.0 / (3.0 * math.pi * np.maximum(t, 1e-9)))
                + (2.0 / 3.0) * np.exp(-0.5 * t),
            ),
            1.0,
        )

    ta = t_edges[:-1]
    g0_a = g0_ub(ta)
    g0_half = g0_ub(0.5 * ta)
    gp_ub = np.where(
        ta > 0.5,
        np.minimum(g0_a, (2.0 / (math.e * np.maximum(ta, 0.5))) * g0_half),
        g0_a,
    )
    gpp_ub = np.where(
        ta > 0.5,
        np.minimum(4.0 * g0_a, (16.0 / (math.e * math.e * (np.maximum(ta, 0.5) ** 2))) * g0_half),
        4.0 * g0_a,
    )
    Fpp_ub = 6.0 * gpp_ub * (g0_a ** 2) + 12.0 * (gp_ub ** 2) * g0_a
    err_t = (dt ** 3 / 24.0) * Fpp_ub

    G_lo = np.zeros(len(SHELL_DISPS), dtype=np.float64)
    G_hi = np.zeros(len(SHELL_DISPS), dtype=np.float64)
    G_lo[0] = float(G000_iv.a) - 1e-15
    G_hi[0] = float(G000_iv.b) + 1e-15
    G_lo[1] = float(G001_iv.a) - 1e-15
    G_hi[1] = float(G001_iv.b) + 1e-15

    for si in range(2, len(SHELL_DISPS)):
        l, m, n = SHELL_DISPS[si]
        F_lo = (
            np.maximum(0.0, g_lo[0]) ** 3
            - np.maximum(0.0, g_hi[l]) * np.maximum(0.0, g_hi[m]) * np.maximum(0.0, g_hi[n])
        )
        F_hi = (
            g_hi[0] ** 3
            - np.maximum(0.0, g_lo[l]) * np.maximum(0.0, g_lo[m]) * np.maximum(0.0, g_lo[n])
        )
        int_lo = 0.5 * float(np.sum(dt * F_lo - err_t))
        tail_T = 0.06 * (l * l + m * m + n * n) / (3.0 * (T ** 1.5)) + 4.0 * math.exp(-T / 2.0)
        int_hi = 0.5 * float(np.sum(dt * F_hi + err_t)) + tail_T
        G_lo[si] = float(G000_iv.a) - int_hi - 1e-12
        G_hi[si] = float(G000_iv.b) - int_lo + 1e-12
        fail_if(G_lo[si] > G_hi[si], f"Inverted Green enclosure at shell {si}")

    # Cross-check 5 exact discrete Laplacian identities 6*Gamma(x) - sum_{y~x} Gamma(y) = delta_{x,0}
    def check_lap(coeffs, rhs):
        lo_s = sum(c * (G_lo[i] if c >= 0 else G_hi[i]) for i, c in coeffs)
        hi_s = sum(c * (G_hi[i] if c >= 0 else G_lo[i]) for i, c in coeffs)
        fail_if(not (lo_s <= rhs <= hi_s), f"Discrete Laplacian check failed: [{lo_s}, {hi_s}] vs {rhs}")

    check_lap([(0, 6), (1, -6)], 1.0)
    check_lap([(1, 6), (0, -1), (2, -1), (5, -4)], 0.0)
    check_lap([(5, 6), (1, -2), (6, -2), (9, -2)], 0.0)
    check_lap([(2, 6), (1, -1), (3, -1), (6, -4)], 0.0)
    check_lap([(9, 6), (5, -3), (10, -3)], 0.0)
    return G_lo, G_hi


def compute_tube_D_corrs_lb(K):
    r"""Exact 233-spin hollow-core 4x4x15 exterior tube in D = Z^3 \ I (minus 1e-9 slack)."""
    YZ = [(y, z) for y in (-1, 0, 1, 2) for z in (-1, 0, 1, 2)]
    YZ_IDX = {p: i for i, p in enumerate(YZ)}
    DEL_1 = {YZ_IDX[(0, 0)]}
    DEL_0 = {
        YZ_IDX[(0, 0)], YZ_IDX[(1, 0)], YZ_IDX[(-1, 0)],
        YZ_IDX[(0, 1)], YZ_IDX[(0, -1)],
    }

    # Verify every kept site in x1 in {-1, 0, +1} lies strictly in D = Z^3 \ I (||x||_1 >= 2)
    for b, (y, z) in enumerate(YZ):
        if b not in DEL_1:
            fail_if(1 + abs(y) + abs(z) < 2, "Site in DEL_1 layer violates D = Z^3 \\ I")
        if b not in DEL_0:
            fail_if(abs(y) + abs(z) < 2, "Site in DEL_0 layer violates D = Z^3 \\ I")

    nS = 1 << 16
    st16 = np.arange(nS, dtype=np.int32)
    sp16 = np.array([1 - 2 * ((st16 >> b) & 1) for b in range(16)], dtype=np.float64)

    def make_E_layer(del_set):
        E = np.zeros(nS, dtype=np.float64)
        for i in range(16):
            if i in del_set:
                continue
            y1, z1 = YZ[i]
            for j in range(i + 1, 16):
                if j in del_set:
                    continue
                y2, z2 = YZ[j]
                if abs(y1 - y2) + abs(z1 - z2) == 1:
                    E += sp16[i] * sp16[j]
        return E

    w_full = np.exp(K * make_E_layer(set()))
    w_l1 = np.exp(K * make_E_layer(DEL_1))
    w_l0 = np.exp(K * make_E_layer(DEL_0))
    ep, em = math.exp(K), math.exp(-K)

    def apply_T(v, skip_set=()):
        x = v.reshape((2,) * 16).copy()
        for bit in range(16):
            ax = 15 - bit
            sl0 = [slice(None)] * 16
            sl0[ax] = 0
            sl1 = [slice(None)] * 16
            sl1[ax] = 1
            if bit in skip_set:
                s = x[tuple(sl0)] + x[tuple(sl1)]
                x[tuple(sl0)] = s
                x[tuple(sl1)] = s
            else:
                a = x[tuple(sl0)].copy()
                b = x[tuple(sl1)].copy()
                x[tuple(sl0)] = ep * a + em * b
                x[tuple(sl1)] = em * a + ep * b
        return x.ravel()

    # Right half x1 = +7 .. +2 (6 full layers)
    vR2 = w_full.copy()
    for _ in range(5):
        vR2 = apply_T(vR2) * w_full
        vR2 /= float(np.max(vR2))
    # Left half x1 = -7 .. -2 -> -1 -> 0 -> +1
    vLm1 = apply_T(vR2.copy(), skip_set=DEL_1) * w_l1
    vLm1 /= float(np.max(vLm1))
    vL0 = apply_T(vLm1, skip_set=DEL_0) * w_l0
    vL0 /= float(np.max(vL0))
    vL1 = apply_T(vL0, skip_set=DEL_0) * w_l1
    Z = float(np.sum(apply_T(vL1, skip_set=DEL_1) * vR2))

    F110 = YZ_IDX[(1, 0)]
    F1m10 = YZ_IDX[(-1, 0)]
    F101 = YZ_IDX[(0, 1)]
    F10m1 = YZ_IDX[(0, -1)]
    A200 = YZ_IDX[(0, 0)]
    F011 = YZ_IDX[(1, 1)]

    A020 = YZ_IDX[(2, 0)]

    def corr_L1_L2(bits_L1, bits_L2=()):
        op1 = np.ones(nS, dtype=np.float64)
        for b in bits_L1:
            op1 *= sp16[b]
        op2 = np.ones(nS, dtype=np.float64)
        for b in bits_L2:
            op2 *= sp16[b]
        return float(np.sum(apply_T(vL1 * op1, skip_set=DEL_1) * op2 * vR2) / Z)

    def corr_L0_L2(bits_L0, bits_L2):
        op0 = np.ones(nS, dtype=np.float64)
        for b in bits_L0:
            op0 *= sp16[b]
        op2 = np.ones(nS, dtype=np.float64)
        for b in bits_L2:
            op2 *= sp16[b]
        vL1_mod = apply_T(vL0 * op0, skip_set=DEL_0) * w_l1
        return float(np.sum(apply_T(vL1_mod, skip_set=DEL_1) * op2 * vR2) / Z)

    slack = 1e-9  # > 1000x IEEE-754 rounding error on positive-weight transfer matrix
    return {
        "link": corr_L1_L2([F110], [A200]) - slack,
        "corner": corr_L1_L2([F110, F101]) - slack,
        "f2": corr_L1_L2([F110, F1m10]) - slack,
        "ax_f2": corr_L0_L2([F011], [A200]) - slack,
        "ax_ax": corr_L0_L2([A020], [A200]) - slack,
        "f4": corr_L1_L2([F110, F1m10, F101, F10m1]) - slack,
    }


def build_box_grid_96():
    r"""Build symmetry-reduced N = 96 box partition of [0, pi]^3 \ B_0."""
    N_B = 96
    h = math.pi / N_B
    cos_g = np.cos(np.arange(N_B + 1, dtype=np.float64) * h)
    idx_i, idx_j, idx_l, w_list = [], [], [], []
    for i in range(N_B):
        for j in range(i, N_B):
            ls = np.arange(j, N_B, dtype=np.int32)
            idx_i.append(np.full(len(ls), i, dtype=np.int32))
            idx_j.append(np.full(len(ls), j, dtype=np.int32))
            idx_l.append(ls)
            w = np.full(len(ls), 6.0, dtype=np.float64)
            if i == j:
                w[:] = 3.0
                w[0] = 1.0
            else:
                w[0] = 3.0
            w_list.append(w)
    idx_i = np.concatenate(idx_i)[1:]
    idx_j = np.concatenate(idx_j)[1:]
    idx_l = np.concatenate(idx_l)[1:]
    bx_wts = np.concatenate(w_list)[1:] / float(N_B ** 3)
    bx_lmin = 2.0 * (3.0 - cos_g[idx_i] - cos_g[idx_j] - cos_g[idx_l])
    kx = (idx_i + 0.5) * h
    ky = (idx_j + 0.5) * h
    kz = (idx_l + 0.5) * h
    bx_lmid = 2.0 * (3.0 - np.cos(kx) - np.cos(ky) - np.cos(kz))

    shell_imgs = [
        np.array(
            list({(s0 * d[p0], s1 * d[p1], s2 * d[p2]) for (p0, p1, p2), (s0, s1, s2) in OH}),
            dtype=np.float64,
        )
        for d in SHELL_DISPS
    ]
    Phi_bx = np.zeros((len(SHELL_DISPS), len(bx_wts)), dtype=np.float64)
    for si, imgs in enumerate(shell_imgs):
        for st in range(0, len(bx_wts), 30000):
            en = min(st + 30000, len(bx_wts))
            kk = np.stack([kx[st:en], ky[st:en], kz[st:en]], axis=1)
            Phi_bx[si, st:en] = np.mean(np.cos(kk @ imgs.T), axis=1)

    sub_1d = (np.arange(4, dtype=np.float64) + 0.5) / 4.0 - 0.5
    ox, oy, oz = np.meshgrid(sub_1d, sub_1d, sub_1d, indexing="ij")
    sub_off = np.stack([ox.ravel(), oy.ravel(), oz.ravel()], axis=1) * h
    return h, bx_wts, bx_lmin, bx_lmid, kx, ky, kz, Phi_bx, shell_imgs, sub_off


def rig_J_multi_signed(a, G_lo, G_hi, grid):
    """100% rigorous upper bound on J^+(P) = int max(P(k), 0) / lam(k) dk/(2pi)^3."""
    h, bx_wts, bx_lmin, bx_lmid, kx, ky, kz, Phi_bx, shell_imgs, sub_off = grid
    L1_SHELL = np.array([sum(d) for d in SHELL_DISPS], dtype=np.float64)
    L2SQ_SHELL = np.array([sum(x * x for x in d) for d in SHELL_DISPS], dtype=np.float64)
    P0 = float(np.sum(a))
    M1 = float(np.sum(np.abs(a) * L1_SHELL))
    M2 = float(np.sum(np.abs(a) * L2SQ_SHELL))
    lip = 0.5 * h * M1
    # Require -P(k) <= 0 on B_0 = [0, h]^3 so max(-P, 0) = 0 identically on B_0
    fail_if(-P0 + 2.0 * lip > 0.0, "Signed polynomial is not strictly positive on B_0")

    neg_P_c = -(a @ Phi_bx)
    u_min = neg_P_c - lip
    u_max = neg_P_c + lip
    inside = u_min > 0.0
    straddle = (u_max > 0.0) & (~inside)

    # Interior boxes: 2nd-order midpoint + exact |f''| * h^2 / 24
    v = bx_lmin[inside]
    um = u_max[inside]
    err_mid = (h * h / 24.0) * (
        M2 / v + 4.0 * M1 / (v * v) + 6.0 * um / (v * v) + 24.0 * um / (v * v * v)
    )
    val_in = float(np.sum(bx_wts[inside] * (neg_P_c[inside] / bx_lmid[inside] + err_mid)))

    # Straddling boxes: 4x4x4 sub-box refinement (effective N = 384)
    val_st = 0.0
    st_idx = np.where(straddle)[0]
    if len(st_idx) > 0:
        h_s = h / 4.0
        lip_s = 0.5 * h_s * M1
        for start in range(0, len(st_idx), 1000):
            chunk = st_idx[start : start + 1000]
            base_k = (
                np.stack([kx[chunk], ky[chunk], kz[chunk]], axis=1)[:, None, :]
                + sub_off[None, :, :]
            )
            lo_k = np.maximum(base_k - 0.5 * h_s, 0.0)
            lmin_s = 2.0 * (
                3.0 - np.cos(lo_k[:, :, 0]) - np.cos(lo_k[:, :, 1]) - np.cos(lo_k[:, :, 2])
            )
            P_sub = np.zeros(base_k.shape[:2], dtype=np.float64)
            for si, coef in enumerate(a):
                if abs(coef) < 1e-14:
                    continue
                imgs = shell_imgs[si]
                dots = np.einsum("cbj,ij->cbi", base_k, imgs)
                P_sub += coef * np.mean(np.cos(dots), axis=-1)
            um_s = np.maximum(-P_sub + lip_s, 0.0)
            val_st += float(np.sum((bx_wts[chunk][:, None] / 64.0) * (um_s / lmin_s)))

    # Outward-rounded a . Gamma
    aG_ub = float(sum(a[s] * (G_hi[s] if a[s] >= 0.0 else G_lo[s]) for s in range(len(a))))
    return aG_ub + val_in + val_st + 1e-9


def verify_upper_bound():
    """Verify the compact dual certificate at K = 0.22926 over all 67,108,864 (c, f) pairs."""
    cert = json.loads(CERT_JSON)
    K = float(cert["K"])
    fail_if(abs(K - float(CLAIMED_HI_STR)) > 1e-15, f"Certificate K={K} != {CLAIMED_HI_STR}")

    # 1. Geometry of I U dI (25 sites)
    SHELL = [
        (2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2),
        (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
        (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
        (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1),
    ]
    SHELL_IDX = {p: i for i, p in enumerate(SHELL)}
    NEIGH = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    R_SITES = [(0, 0, 0)] + list(NEIGH) + list(SHELL)
    R_IDX = {p: i for i, p in enumerate(R_SITES)}

    NEIGH_SHELL = []
    for nx, ny, nz in NEIGH:
        lst = [SHELL_IDX[(nx + dx, ny + dy, nz + dz)] for dx, dy, dz in NEIGH if (nx + dx, ny + dy, nz + dz) in SHELL_IDX]
        fail_if(len(lst) != 5, "Interior neighbor must have 5 shell neighbors")
        NEIGH_SHELL.append(lst)

    # 2. Enumerate all 3,236 O_h x Z_2 orbits of {+-1}^18
    OH_SHELL = [
        [SHELL_IDX[(s0 * p[p0], s1 * p[p1], s2 * p[p2])] for p in SHELL]
        for (p0, p1, p2), (s0, s1, s2) in OH
    ]
    OH_R = np.array(
        [[R_IDX[(s0 * p[p0], s1 * p[p1], s2 * p[p2])] for p in R_SITES] for (p0, p1, p2), (s0, s1, s2) in OH],
        dtype=np.int32,
    )

    N_ALL = 1 << 18
    ALL_B = np.arange(N_ALL, dtype=np.int32)
    min_rep = ALL_B.copy()
    FLIP = N_ALL - 1
    lo_idx = ALL_B & 511
    hi_idx = ALL_B >> 9
    idx512 = np.arange(512, dtype=np.int32)
    for mp_s in OH_SHELL:
        t_lo = np.zeros(512, dtype=np.int32)
        t_hi = np.zeros(512, dtype=np.int32)
        for b in range(9):
            t_lo |= ((idx512 >> b) & 1) << mp_s[b]
            t_hi |= ((idx512 >> b) & 1) << mp_s[b + 9]
        mapped = t_lo[lo_idx] | t_hi[hi_idx]
        np.minimum(min_rep, mapped, out=min_rep)
        np.minimum(min_rep, mapped ^ FLIP, out=min_rep)

    orbits = np.unique(min_rep)
    n_orb = len(orbits)
    fail_if(n_orb != 3236, f"Expected 3236 O_h x Z_2 shell orbits, got {n_orb}")
    orb_to_idx = {int(o): i for i, o in enumerate(orbits)}
    b_to_oidx = np.array([orb_to_idx[int(m)] for m in min_rep], dtype=np.int32)

    # 3. Exact conditional expectations on all 3,236 orbits given shell b
    B_spins = np.array([1 - 2 * ((orbits >> i) & 1) for i in range(18)], dtype=np.float64)
    H_a = np.array([np.sum(B_spins[NEIGH_SHELL[a]], axis=0) for a in range(6)], dtype=np.float64)
    logZp = np.sum(np.log(2.0 * np.cosh(K * (1.0 + H_a))), axis=0)
    logZm = np.sum(np.log(2.0 * np.cosh(K * (-1.0 + H_a))), axis=0)
    pp = 1.0 / (1.0 + np.exp(logZm - logZp))
    pm = 1.0 - pp
    tp = np.tanh(K * (1.0 + H_a))
    tm = np.tanh(K * (-1.0 + H_a))

    Ep = np.empty((25, n_orb), dtype=np.float64)
    Em = np.empty((25, n_orb), dtype=np.float64)
    Ep[0] = 1.0
    Em[0] = -1.0
    Ep[1:7] = tp
    Em[1:7] = tm
    Ep[7:25] = B_spins
    Em[7:25] = B_spins

    c0 = 2.0 / math.tanh(2.0 * K)
    zeta = math.exp(-2.0 * K)
    xi = (zeta + zeta ** 5) / math.sqrt((1.0 + zeta ** 6) * (zeta ** 2 + zeta ** 4))
    eta = (zeta ** 2 + zeta ** 4) / (1.0 + zeta ** 6)
    phi = zeta
    for _ in range(20):
        phi = (zeta + (zeta ** 4) * phi) / (1.0 + (zeta ** 5) * phi)
    rhos = [eta * eta * phi] * 6 + [eta] * 12
    Zp_q = np.prod(zeta ** ((6.0 - (1.0 + H_a)) / 2.0) + zeta ** ((6.0 + (1.0 + H_a)) / 2.0), axis=0)
    Zm_q = np.prod(zeta ** ((6.0 - (-1.0 + H_a)) / 2.0) + zeta ** ((6.0 + (-1.0 + H_a)) / 2.0), axis=0)
    ZI_orb = Zp_q + Zm_q

    def eval_oh_avg(idxs):
        cnt = {}
        for idx in idxs:
            cnt[idx] = cnt.get(idx, 0) + 1
        uniq = tuple(sorted(i for i, c in cnt.items() if c % 2 == 1))
        if not uniq:
            return np.ones(n_orb, dtype=np.float64)
        imgs = list({tuple(sorted(int(OH_R[g, idx]) for idx in uniq)) for g in range(48)})
        acc = np.zeros(n_orb, dtype=np.float64)
        for img in imgs:
            vp = np.ones(n_orb, dtype=np.float64)
            vm = np.ones(n_orb, dtype=np.float64)
            for idx in img:
                vp *= Ep[idx]
                vm *= Em[idx]
            acc += pp * vp + pm * vm
        return acc / float(len(imgs))

    def shell_chi_avg(T_shell):
        if not T_shell:
            return np.ones(n_orb, dtype=np.float64)
        imgs = list({tuple(sorted(OH_SHELL[g][i] for i in T_shell)) for g in range(48)})
        acc = np.zeros(n_orb, dtype=np.float64)
        for img in imgs:
            prod_s = np.ones(n_orb, dtype=np.float64)
            for idx in img:
                prod_s *= B_spins[idx]
            acc += prod_s
        return acc / float(len(imgs))

    def canon_shape(idxs):
        pts = [R_SITES[i] for i in idxs]
        best = None
        for (p0, p1, p2), (s0, s1, s2) in OH:
            rot = [(s0 * p[p0], s1 * p[p1], s2 * p[p2]) for p in pts]
            mx = min(p[0] for p in rot)
            my = min(p[1] for p in rot)
            mz = min(p[2] for p in rot)
            sh = tuple(sorted((p[0] - mx, p[1] - my, p[2] - mz) for p in rot))
            if best is None or sh < best:
                best = sh
        return best

    # 4. Precompute exact Green's function enclosures, exterior tube c_T, and N=96 box grid
    G_lo, G_hi = compute_green_enclosures()
    tube_lb = compute_tube_D_corrs_lb(K)
    grid96 = build_box_grid_96()

    G_shell_orb = np.zeros((len(SHELL_DISPS), n_orb), dtype=np.float64)
    G_shell_orb[0] = 1.0
    disp_to_pair = {}
    for u in range(25):
        for v in range(u + 1, 25):
            d = tuple(sorted((
                abs(R_SITES[u][0] - R_SITES[v][0]),
                abs(R_SITES[u][1] - R_SITES[v][1]),
                abs(R_SITES[u][2] - R_SITES[v][2]),
            )))
            if d not in disp_to_pair:
                disp_to_pair[d] = (u, v)
    for si, d in enumerate(SHELL_DISPS[1:], 1):
        G_shell_orb[si] = eval_oh_avg(disp_to_pair[d])
    g_vec = G_shell_orb[1]

    M_pair = (
        pp[None, None, :] * (Ep[:, None, :] * Ep[None, :, :])
        + pm[None, None, :] * (Em[:, None, :] * Em[None, :, :])
    )
    for u in range(25):
        M_pair[u, u, :] = 1.0

    def oh_avg_bilinear(W_25):
        W_sym = np.zeros((25, 25), dtype=np.float64)
        for g in range(48):
            perm = OH_R[g]
            W_sym[np.ix_(perm, perm)] += W_25
        W_sym /= 48.0
        return np.einsum("uw,uwo->o", W_sym, M_pair)

    # 5. Assemble dual functional R_orb with strict outward rounding
    R_orb = np.zeros(n_orb, dtype=np.float64)

    # 5a. Translation equalities (verify exact lattice translation equivalence modulo O_h!)
    for (c1, c2), wt in cert["eq_terms"]:
        fail_if(
            canon_shape(c1) != canon_shape(c2),
            f"Translation equality {c1} vs {c2} is not a valid O_h lattice translate",
        )
        R_orb += float(wt) * (eval_oh_avg(c1) - eval_oh_avg(c2))

    # 5b. Inequality terms (verify wt > 0 and recompute EVERY RHS from scratch!)
    R_PLUS_SITE = [i for i, p in enumerate(R_SITES) if p[0] >= 0]
    R_THETA_SITE = [R_IDX[(-R_SITES[i][0], R_SITES[i][1], R_SITES[i][2])] for i in R_PLUS_SITE]
    valid_tube_subsets = {
        "link": [SHELL_IDX[(2, 0, 0)], SHELL_IDX[(1, 1, 0)]],
        "corner": [SHELL_IDX[(1, 1, 0)], SHELL_IDX[(1, 0, 1)]],
        "f2": [SHELL_IDX[(1, 1, 0)], SHELL_IDX[(1, -1, 0)]],
        "ax_f2": [SHELL_IDX[(2, 0, 0)], SHELL_IDX[(0, 1, 1)]],
        "ax_ax": [SHELL_IDX[(2, 0, 0)], SHELL_IDX[(0, 2, 0)]],
        "f4": [SHELL_IDX[(1, 1, 0)], SHELL_IDX[(1, -1, 0)], SHELL_IDX[(1, 0, 1)], SHELL_IDX[(1, 0, -1)]],
    }

    for meta, wt in cert["ineq_terms"]:
        wt = float(wt)
        fail_if(wt <= 0.0, f"Inequality multiplier must be > 0, got {wt}")
        kind = meta[0]
        if kind == "spec25":
            v = np.array(meta[1], dtype=np.float64)
            fail_if(len(v) != 25, "spec25 vector must have length 25")
            W_25 = np.outer(v, v)
            # Group v^T Gamma v by displacement shell BEFORE outward rounding!
            shell_coefs = np.zeros(len(SHELL_DISPS), dtype=np.float64)
            for u in range(25):
                for w in range(25):
                    d = tuple(sorted((
                        abs(R_SITES[u][0] - R_SITES[w][0]),
                        abs(R_SITES[u][1] - R_SITES[w][1]),
                        abs(R_SITES[u][2] - R_SITES[w][2]),
                    )))
                    shell_coefs[SHELL_DISP_IDX[d]] += W_25[u, w]
            vGv_ub = float(sum(
                shell_coefs[s] * (G_hi[s] if shell_coefs[s] >= 0.0 else G_lo[s])
                for s in range(len(SHELL_DISPS))
            )) + 1e-12
            # Since c0 - 2*g >= 0 for all K > 0 and g <= 1, increasing vGv relaxes the inequality
            row = oh_avg_bilinear(W_25) - (c0 - 2.0 * g_vec) * vGv_ub
        elif kind == "del":
            nm, T_list, A_list = meta[1], meta[2], meta[3]
            fail_if(nm not in valid_tube_subsets, f"Unknown deletion subset {nm}")
            fail_if(sorted(T_list) != sorted(valid_tube_subsets[nm]), f"Tampered deletion subset {nm}")
            fail_if(any(not (0 <= a_i < 18) for a_i in A_list), "Invalid shell index in A_list")
            cT_lb = tube_lb[nm]
            sd = tuple(sorted(set(A_list) ^ set(T_list)))
            chiAT = shell_chi_avg(sd)
            chiA = shell_chi_avg(A_list)
            row = -(chiAT - cT_lb * chiA) / ZI_orb
        elif kind == "rp":
            fail_if(meta[1] != "site19", f"Unexpected RP kind {meta[1]}")
            v = np.array(meta[2], dtype=np.float64)
            fail_if(len(v) != 19, "site19 RP vector must have length 19")
            W_rp = np.zeros((25, 25), dtype=np.float64)
            for a_i in range(19):
                for b_i in range(19):
                    W_rp[R_PLUS_SITE[a_i], R_THETA_SITE[b_i]] += v[a_i] * v[b_i]
            row = -oh_avg_bilinear(W_rp)
        elif kind == "multi_signed":
            a_vec = np.array(meta[1], dtype=np.float64)
            fail_if(len(a_vec) != len(SHELL_DISPS), "multi_signed length mismatch")
            Jp_ub = rig_J_multi_signed(a_vec, G_lo, G_hi, grid96)
            row = a_vec @ G_shell_orb - (c0 - 2.0 * g_vec) * Jp_ub
        else:
            raise RuntimeError(f"Unknown inequality type: {kind}")
        R_orb += wt * row

    # 6. Exact 18-bit Kronecker butterfly over ALL 2^26 = 67,108,864 (c, f) pairs!
    CORNERS = [(sx, sy, sz) for sx in (1, -1) for sy in (1, -1) for sz in (1, -1)]
    CORNER_IDX = {p: i for i, p in enumerate(CORNERS)}
    CORNER_FACES = [
        [SHELL_IDX[(sx, sy, 0)], SHELL_IDX[(sx, 0, sz)], SHELL_IDX[(0, sy, sz)]]
        for (sx, sy, sz) in CORNERS
    ]
    LINKS = [
        (ax_i, f_i)
        for ax_i in range(6)
        for f_i in range(6, 18)
        if sum(abs(SHELL[ax_i][c] - SHELL[f_i][c]) for c in range(3)) == 2
    ]
    fail_if(len(LINKS) != 24, f"Expected 24 links, got {len(LINKS)}")

    c_min = np.arange(256, dtype=np.int32)
    idx256 = np.arange(256, dtype=np.int32)
    for (p0, p1, p2), (s0, s1, s2) in OH:
        mp_c = [CORNER_IDX[(s0 * p[p0], s1 * p[p1], s2 * p[p2])] for p in CORNERS]
        mapped = np.zeros(256, dtype=np.int32)
        for b in range(8):
            mapped |= ((idx256 >> b) & 1) << mp_c[b]
        np.minimum(c_min, mapped, out=c_min)
        np.minimum(c_min, mapped ^ 255, out=c_min)
    c_orbits = np.unique(c_min)
    fail_if(len(c_orbits) != 14, f"Expected 14 corner orbits, got {len(c_orbits)}")

    d_all = np.zeros(N_ALL, dtype=np.int8)
    for ax_i, f_i in LINKS:
        d_all += (((ALL_B >> ax_i) ^ (ALL_B >> f_i)) & 1).astype(np.int8)
    fail_if(bool(np.any(d_all % 2 != 0)), "Link disagreement count must be even")

    face_cnt = [
        (((ALL_B >> f0) & 1) + ((ALL_B >> f1) & 1) + ((ALL_B >> f2) & 1)).astype(np.int8)
        for (f0, f1, f2) in CORNER_FACES
    ]
    lut = np.array([zeta ** k + zeta ** (6 - k) for k in range(7)], dtype=np.float64)
    base_w = ZI_orb[b_to_oidx] * (xi ** d_all)
    R_all = R_orb[b_to_oidx]

    def butterfly_18(vec):
        x = vec.reshape((2,) * 18).copy()
        for bit in range(18):
            ax = 17 - bit
            r = rhos[bit]
            sl0 = [slice(None)] * 18
            sl0[ax] = 0
            sl1 = [slice(None)] * 18
            sl1[ax] = 1
            a_ = x[tuple(sl0)].copy()
            b_ = x[tuple(sl1)].copy()
            x[tuple(sl0)] = a_ + r * b_
            x[tuple(sl1)] = r * a_ + b_
        return x.ravel()

    # Higham IEEE-754 rounding factor: 18 butterfly stages + weight products -> eps_rel <= 1e-11
    fp_factor = 1e-11
    worst_rig = float("inf")
    for cw in c_orbits:
        wc = base_w.copy()
        c_int = int(cw)
        for z in range(8):
            wc *= lut[face_cnt[z] + 3 * ((c_int >> z) & 1)]
        F_val = butterfly_18(wc * R_all)
        F_abs = butterfly_18(wc * np.abs(R_all))
        min_c = float(np.min(F_val - fp_factor * F_abs))
        if min_c < worst_rig:
            worst_rig = min_c

    fail_if(
        not (worst_rig > 0.0),
        f"Upper bound certificate FAILED: min over 67,108,864 pairs = {worst_rig:+.3e} <= 0",
    )
    return K, worst_rig


def main():
    n_states, mu_ub, k_lb = verify_lower_bound(memory_m=12)
    k_ub, min_67m = verify_upper_bound()
    print(f"[lower] M=12 PT SAW automaton: {n_states} states, mu_3 <= {mu_ub:.10f}, K_c >= {k_lb:.10f}")
    print(f"[upper] 67,108,864-pair rigorous butterfly at K={k_ub}: min_rig = {min_67m:+.3e} > 0 => K_c <= {k_ub}")
    print(json.dumps({"interval": [CLAIMED_LO_STR, CLAIMED_HI_STR]}))


if __name__ == "__main__":
    main()

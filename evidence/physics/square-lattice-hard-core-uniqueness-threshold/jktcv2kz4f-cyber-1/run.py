#!/usr/bin/env python3
"""Certified lower bound for the hard-core uniqueness threshold lambda_u on Z^2.

Problem:
  https://lefttosolve.com/physics/p/square-lattice-hard-core-uniqueness-threshold

Result certified by this script:
  lambda_u(Z^2) in [2.772, 5.3506]  (exact rationals [693/250, 26753/5000]).

Lower end (2.772):
  Proved from scratch by certifying strong spatial mixing (SSM) — and hence a
  unique infinite-volume Gibbs measure |G(lambda')| = 1 — for EVERY activity
  lambda' in (0, 2.772] via four contiguous certified stages covering (0, 2.68],
  [2.68, 2.715], [2.715, 2.745], and [2.745, 2.772] on Weitz self-avoiding walk
  (SAW) finite-memory branching matrices M_12, M_14, M_16 under the path-dependent
  relative ordering (straight > right > left).

  Crucial rigor property: floating-point arithmetic (math/float) is used ONLY in
  an untrusted heuristic oracle to propose candidate integer concave potentials F.
  All graph construction, equitable partition verification, transient DAG checks,
  transcendental bounds (exp, ln via exact Fraction Taylor series with explicit
  remainder bounds), integer concavity checks, exact Minkowski sup-convolutions,
  and continuous tangent-secant contraction checks use 100% exact Python int and
  fractions.Fraction arithmetic.

Upper end (5.3506):
  Published rigorous upper bound of Blanca, Chen, Galvin, Randall, and Tetali
  (Comb. Probab. Comput. 28(1):1-32, 2019, arXiv:1611.01115), explicitly permitted
  for one-sided certified enclosures in the problem specification.

Prints one JSON object on its last line of stdout:
  {"interval": ["2.772", "5.3506"]}
"""
import bisect
import json
import math
import sys
import time
from collections import deque
from fractions import Fraction

# Cardinal directions on Z^2: 0=N(0,1), 1=E(1,0), 2=S(0,-1), 3=W(-1,0)
DX = (0, 1, 0, -1)
DY = (1, 0, -1, 0)
OPP = (2, 3, 0, 1)
# Relative ordering at every non-root vertex: straight (2) > right (1) > left (0).
# Indexed by (out_dir - in_dir) & 3: 0=straight, 1=right, 2=backtrack(unused), 3=left.
TURN_RANK = (2, 1, -1, 0)

# Certified endpoints (exact rationals)
LOWER_STR = "2.772"
UPPER_STR = "5.3506"  # Blanca et al. (2019), arXiv:1611.01115


# ============================================================================
# 1. Exact rational interval arithmetic for exp(q) and ln(q) (ZERO floats)
# ============================================================================

_P_ROUND = 10 ** 30


def _round_down(q: Fraction, P: int = _P_ROUND) -> Fraction:
    return Fraction((q.numerator * P) // q.denominator, P)


def _round_up(q: Fraction, P: int = _P_ROUND) -> Fraction:
    return Fraction(-((-q.numerator * P) // q.denominator), P)


def exp_bounds(q: Fraction):
    """Return exact Fractions (lo, hi) satisfying 0 < lo <= exp(q) <= hi."""
    if q == 0:
        return Fraction(1), Fraction(1)
    # Range reduction: |q / 2^k| <= 1/8
    k = 0
    x = q
    limit = Fraction(1, 8)
    while x > limit or x < -limit:
        x /= 2
        k += 1
    # Taylor sum of degree N=24; since |x|/(N+1) <= 1/200 <= 1/2,
    # |R_N(x)| <= (|x|^N / N!) / (1 - |x|/(N+1)) <= 2 * |x|^N / N!.
    N = 24
    s = Fraction(1)
    term = Fraction(1)
    for n in range(1, N):
        term = term * x / n
        s += term
    err = 2 * abs(term * x) / N
    lo = _round_down(s - err)
    hi = _round_up(s + err)
    assert lo > 0
    for _ in range(k):
        lo = _round_down(lo * lo)
        hi = _round_up(hi * hi)
    return lo, hi


def _artanh2_bounds(w: Fraction, M: int):
    """Return exact Fractions (lo, hi) enclosing 2*artanh(w) = ln((1+w)/(1-w)), |w| <= 1/3."""
    w2 = w * w
    assert w2 <= Fraction(1, 9)
    p = w
    s = Fraction(0)
    for n in range(M):
        s += p / (2 * n + 1)
        p *= w2
    s *= 2
    # After loop, p == w^(2M+1). Tail bounded by 2*|w|^(2M+1) / ((2M+1)*(1 - w^2)).
    err = (2 * abs(p)) / ((2 * M + 1) * (1 - w2))
    return _round_down(s - err), _round_up(s + err)


_LN2_LO, _LN2_HI = _artanh2_bounds(Fraction(1, 3), 34)


def ln_bounds(q: Fraction):
    """Return exact Fractions (lo, hi) satisfying lo <= ln(q) <= hi for q > 0."""
    assert q > 0
    k = 0
    y = q
    lo_r = Fraction(3, 4)
    hi_r = Fraction(3, 2)
    while y < lo_r:
        y *= 2
        k -= 1
    while y > hi_r:
        y /= 2
        k += 1
    w = (y - 1) / (y + 1)
    ylo, yhi = _artanh2_bounds(w, 24)
    if k >= 0:
        return ylo + k * _LN2_LO, yhi + k * _LN2_HI
    return ylo + k * _LN2_HI, yhi + k * _LN2_LO


# ============================================================================
# 2. Exact Weitz SAW finite-memory branching matrix & equitable reduction
# ============================================================================

def _trim_state_key(st, nL, vx, vy, ell, rooted):
    """Canonicalize walk suffix st[0..nL-1] (vertices vx[0..nL], vy[0..nL]) to ell-memory key.

    A past vertex v[k] can still participate in a cycle of length <= ell (either direct
    closure or 1-step-ahead occupied-leaf closure) only if steps_ago <= ell-1 and
    dist_L1(v[nL], v[k]) <= ell - steps_ago. We retain one extra incoming step before the
    oldest active vertex so the relative ordering at every active vertex is determined.
    When !new_rooted, all ranks are rotation-invariant, so we rotate the final step to N(0).
    """
    nx, ny = vx[nL], vy[nL]
    ell_m1 = ell - 1
    first_active = nL
    for k in range(nL):
        steps_ago = nL - k
        if steps_ago <= ell_m1 and abs(nx - vx[k]) + abs(ny - vy[k]) <= ell - steps_ago:
            first_active = k
            break
    start = first_active - 1
    if start < 0:
        start = 0
    if start > nL - 1:
        start = nL - 1
    keep_len = nL - start
    new_rooted = 1 if (rooted and start == 0) else 0
    rot = 0 if new_rooted else ((4 - st[nL - 1]) & 3)
    ncode = 0
    if rot == 0:
        for j in range(keep_len - 1, -1, -1):
            ncode = (ncode << 2) | st[start + j]
    else:
        for j in range(keep_len - 1, -1, -1):
            ncode = (ncode << 2) | ((st[start + j] + rot) & 3)
    return ncode, keep_len, new_rooted


def build_M_srl(ell: int):
    """Build exact Weitz SAW finite-memory branching matrix M_ell for S > R > L."""
    id_map = {}
    states = []
    adj = []
    q = deque()

    def get_id(code, length, rooted):
        key = (code << 7) | (length << 1) | rooted
        idx = id_map.get(key)
        if idx is not None:
            return idx
        idx = len(states)
        id_map[key] = idx
        states.append((code, length, rooted))
        adj.append([])
        q.append(idx)
        return idx

    get_id(0, 0, 1)
    vx = [0] * (ell + 2)
    vy = [0] * (ell + 2)
    st = [0] * (ell + 2)
    dx, dy, opp, tr = DX, DY, OPP, TURN_RANK
    ell_m1 = ell - 1

    while q:
        u = q.popleft()
        code, L, rooted = states[u]
        vx[0] = 0
        vy[0] = 0
        c = code
        for i in range(L):
            d = c & 3
            c >>= 2
            st[i] = d
            vx[i + 1] = vx[i] + dx[d]
            vy[i + 1] = vy[i] + dy[d]
        last_dir = st[L - 1] if L > 0 else -1
        cur_x, cur_y = vx[L], vy[L]
        min_i_direct = max(0, L + 1 - ell)
        min_i_occ = max(0, L + 2 - ell)
        if not rooted and min_i_occ < 1:
            min_i_occ = 1
        max_i_occ = L - 2
        nL = L + 1
        adj_u = adj[u]

        for d in range(4):
            if last_dir != -1 and d == opp[last_dir]:
                continue
            nx = cur_x + dx[d]
            ny = cur_y + dy[d]

            # Case 1: direct closure of a cycle of length <= ell (leaf always removed)
            hits = False
            for i in range(min_i_direct, L + 1):
                if vx[i] == nx and vy[i] == ny:
                    hits = True
                    break
            if hits:
                continue

            # Case 2: 1-step-ahead occupied leaf closing a cycle of length <= ell,
            # which pins the candidate vertex (nx, ny) unoccupied and removes its subtree.
            killed = False
            for i in range(min_i_occ, max_i_occ + 1):
                ddx = nx - vx[i]
                ddy = ny - vy[i]
                if (ddx == 0 and (ddy == 1 or ddy == -1)) or (ddy == 0 and (ddx == 1 or ddx == -1)):
                    dir_in = (0 if ddy == 1 else 2) if ddx == 0 else (1 if ddx == 1 else 3)
                    dir_out = st[i]
                    if i == 0:
                        if dir_out < dir_in:
                            killed = True
                            break
                    else:
                        in_s = st[i - 1]
                        if tr[(dir_out - in_s) & 3] < tr[(dir_in - in_s) & 3]:
                            killed = True
                            break
            if killed:
                continue

            st[L] = d
            vx[nL] = nx
            vy[nL] = ny
            first_active = nL
            for k in range(nL):
                steps_ago = nL - k
                if steps_ago <= ell_m1 and abs(nx - vx[k]) + abs(ny - vy[k]) <= ell - steps_ago:
                    first_active = k
                    break
            start = first_active - 1
            if start < 0:
                start = 0
            if start > L:
                start = L
            keep_len = nL - start
            new_rooted = 1 if (rooted and start == 0) else 0
            rot = 0 if new_rooted else ((4 - d) & 3)
            ncode = 0
            if rot == 0:
                for j in range(keep_len - 1, -1, -1):
                    ncode = (ncode << 2) | st[start + j]
            else:
                for j in range(keep_len - 1, -1, -1):
                    ncode = (ncode << 2) | ((st[start + j] + rot) & 3)
            adj_u.append(get_id(ncode, keep_len, new_rooted))

    return adj, states, id_map


def reduce_equitable(adj):
    """Compute coarsest equitable partition, verify consistency (VVY Lemma 4), and peel transient DAG."""
    n = len(adj)
    col = [len(a) for a in adj]
    num_c = 0
    while True:
        sig_map = {}
        new_col = [0] * n
        nxt = 0
        for i in range(n):
            a = adj[i]
            d = len(a)
            if d == 0:
                sig = ()
            elif d == 1:
                sig = (col[a[0]],)
            elif d == 2:
                x, y = col[a[0]], col[a[1]]
                sig = (x, y) if x <= y else (y, x)
            elif d == 3:
                x, y, z = col[a[0]], col[a[1]], col[a[2]]
                if x > y:
                    x, y = y, x
                if y > z:
                    y, z = z, y
                if x > y:
                    x, y = y, x
                sig = (x, y, z)
            else:
                sig = tuple(sorted(col[v] for v in a))
            cid = sig_map.get(sig)
            if cid is None:
                cid = nxt
                sig_map[sig] = cid
                nxt += 1
            new_col[i] = cid
        if nxt == num_c:
            col = new_col
            break
        num_c = nxt
        col = new_col

    # Explicit exact verification of partition consistency (VVY Lemma 4):
    # every state in class c has the exact same child-class multiset radj[c].
    radj = [None] * num_c
    for i in range(n):
        c = col[i]
        row = tuple(sorted(col[v] for v in adj[i]))
        if radj[c] is None:
            radj[c] = row
        else:
            assert radj[c] == row, "Partition consistency check failed"

    # Peel in-degree-0 transient classes (finite DAG of bounded depth max_dag).
    indeg = [0] * num_c
    for row in radj:
        for j in row:
            indeg[j] += 1
    alive = [True] * num_c
    q = deque([i for i in range(num_c) if indeg[i] == 0])
    depth = [0] * num_c
    max_dag = 0
    while q:
        u = q.popleft()
        alive[u] = False
        du = depth[u] + 1
        if du > max_dag:
            max_dag = du
        for j in radj[u]:
            indeg[j] -= 1
            if du > depth[j]:
                depth[j] = du
            if indeg[j] == 0:
                q.append(j)

    remap = [-1] * num_c
    nk = 0
    for i in range(num_c):
        if alive[i]:
            remap[i] = nk
            nk += 1
    assert nk > 0
    cadj = [None] * nk
    rep_raw = [-1] * nk
    for i in range(n):
        c = remap[col[i]]
        if c >= 0 and rep_raw[c] == -1:
            rep_raw[c] = i
    for i in range(num_c):
        if alive[i]:
            row = tuple(sorted(remap[j] for j in radj[i]))
            assert all(x >= 0 for x in row), "Recurrent component not closed"
            assert len(row) <= 3, "Recurrent state has out-degree > 3"
            cadj[remap[i]] = row
    raw_to_rec = [remap[col[i]] for i in range(n)]
    return cadj, max_dag, rep_raw, raw_to_rec


def build_warm_map(states_new, rep_raw_new, id_map_old, raw_to_rec_old, ell_old):
    """Heuristic cross-ell warm-start map from B_{ell-2} to B_{ell} (untrusted oracle only)."""
    k = len(rep_raw_new)
    wmap = [-1] * k
    vx = [0] * 40
    vy = [0] * 40
    st = [0] * 40
    dx, dy = DX, DY
    for c in range(k):
        code, L, rooted = states_new[rep_raw_new[c]]
        vx[0] = 0
        vy[0] = 0
        cc = code
        for i in range(L):
            d = cc & 3
            cc >>= 2
            st[i] = d
            vx[i + 1] = vx[i] + dx[d]
            vy[i + 1] = vy[i] + dy[d]
        ncode, klen, nroot = _trim_state_key(st, L, vx, vy, ell_old, rooted)
        old_u = id_map_old.get((ncode << 7) | (klen << 1) | nroot)
        if old_u is not None:
            wmap[c] = raw_to_rec_old[old_u]
    return wmap


def lift_warm(f_old, wmap, cadj_new):
    by_deg = [f_old[0]] * 4
    for i, c_old in enumerate(wmap):
        if c_old >= 0:
            by_deg[len(cadj_new[i])] = f_old[c_old]
    return [list(f_old[c_old] if c_old >= 0 else by_deg[len(cadj_new[i])]) for i, c_old in enumerate(wmap)]


# ============================================================================
# 3. Untrusted floating-point oracle to propose candidate concave potentials
#    (NEVER trusted: every candidate is quantized and independently verified
#     in Section 4 using 100% exact integer / Fraction arithmetic.)
# ============================================================================

def _concave_hull_float(y, start_m, nondec=False):
    R = len(y) - 1
    if nondec:
        for i in range(start_m + 1, R + 1):
            if y[i] < y[i - 1]:
                y[i] = y[i - 1]
    h = []
    for i in range(start_m, R + 1):
        yi = y[i]
        while len(h) >= 2:
            a, b = h[-2], h[-1]
            if (y[b] - y[a]) * (i - b) <= (yi - y[b]) * (b - a):
                h.pop()
            else:
                break
        h.append(i)
    for idx in range(len(h) - 1):
        a, b = h[idx], h[idx + 1]
        if b > a + 1:
            slope = (y[b] - y[a]) / (b - a)
            ya = y[a]
            for i in range(a + 1, b):
                y[i] = ya + slope * (i - a)


def _solve_witness_level(cadj, lam_lo_f, lam_hi_f, U_grid_f, R, mb_deg,
                         f_init=None, all_subsets=True, max_iters=60, tol=1e-4, stop_gamma=0.99992):
    k = len(cadj)
    tight = (lam_lo_f > 0.0)
    h = U_grid_f / R
    inv_h = 1.0 / h

    u_grid = [m * h for m in range(R + 1)]
    e_grid = [math.exp(-u) for u in u_grid]
    Shi_grid = [1e18] + [math.log(lam_hi_f / (math.exp(u_grid[m]) - 1.0)) for m in range(1, R + 1)]
    Slo_grid = ([1e18] + [math.log(lam_lo_f / (math.exp(u_grid[m]) - 1.0)) for m in range(1, R + 1)]) if tight else None

    u_mid = [(m + 0.5) * h for m in range(R)]
    e_mid = [math.exp(-u) for u in u_mid]
    Shi_mid = [math.log(lam_hi_f / (math.exp(u) - 1.0)) for u in u_mid]
    Slo_mid = [math.log(lam_lo_f / (math.exp(u) - 1.0)) for u in u_mid] if tight else None

    neg_Shi_grid = [-x for x in Shi_grid]
    neg_Slo_grid = [-x for x in Slo_grid] if tight else None
    mb = [mb_deg[len(row)] if (tight and len(row) >= 1) else 0 for row in cadj]

    subsets = []
    for row in cadj:
        d = len(row)
        if d == 0:
            subsets.append(())
        elif (not tight) or (not all_subsets):
            subsets.append((row,))
        else:
            seen = set()
            subs = []
            for mask in range(1, 1 << d):
                sub = tuple(row[r] for r in range(d) if mask & (1 << r))
                if sub not in seen:
                    seen.add(sub)
                    subs.append(sub)
            subsets.append(tuple(subs))

    if f_init is None:
        f = []
        for i in range(k):
            mbi = mb[i]
            row_f = [0.0] * (R + 1)
            for m in range(mbi, R + 1):
                u = u_grid[m]
                row_f[m] = math.sqrt(0.02 + u) * (1.0 if not tight else (1.0 - 0.3 * u / U_grid_f))
            _concave_hull_float(row_f, mbi, nondec=(not tight))
            f.append(row_f)
    else:
        R0 = len(f_init[0]) - 1
        f = []
        for i in range(k):
            mbi = mb[i]
            src = f_init[i]
            if R0 == R:
                row_f = list(src)
                s0 = 0
                while s0 < R and row_f[s0] <= 0.0:
                    s0 += 1
                for m in range(mbi, s0):
                    row_f[m] = row_f[s0]
                for m in range(0, mbi):
                    row_f[m] = 0.0
            else:
                s0 = 0
                while s0 < R0 and src[s0] <= 0.0:
                    s0 += 1
                row_f = [0.0] * (R + 1)
                for m in range(mbi, R + 1):
                    pos = m * R0 / R
                    idx = int(pos)
                    if idx < s0:
                        row_f[m] = src[s0]
                    elif idx >= R0:
                        row_f[m] = src[R0]
                    else:
                        fr = pos - idx
                        row_f[m] = src[idx] + fr * (src[idx + 1] - src[idx])
            _concave_hull_float(row_f, mbi, nondec=(not tight))
            f.append(row_f)

    c_mid_L = [1.0 - e_mid[m] * (1.0 + 0.5 * h) for m in range(R)]
    c_mid_R = [1.0 - e_mid[m] * (1.0 - 0.5 * h) for m in range(R)]
    c_grd_L = [1.0 - e_grid[m] for m in range(R)]
    c_grd_R = [1.0 - e_grid[m] * (1.0 - h) for m in range(R)]
    p_slo = [(1.0 - e_grid[m]) * Slo_grid[m] if (tight and m >= 1) else 0.0 for m in range(R + 1)]

    rmax = 1e9
    for it in range(max_iters):
        if not tight:
            sl = [[max(0.0, f[i][m + 1] - f[i][m]) for m in range(mb[i], R)] for i in range(k)]
        else:
            sl = [[f[i][m + 1] - f[i][m] for m in range(mb[i], R)] for i in range(k)]

        nf = [[0.0] * (R + 1) for _ in range(k)]
        norm = 0.0

        for i in range(k):
            mbi = mb[i]
            nfi = nf[i]
            subs = subsets[i]
            if not subs:
                fi = f[i]
                for m in range(mbi, R + 1):
                    nfi[m] = 0.98 * fi[m]
                mx_i = max(nfi[mbi:])
                if mx_i > norm:
                    norm = mx_i
                continue

            for sub in subs:
                card = len(sub)
                if card == 1:
                    c0 = sub[0]
                    s_min = mb[c0]
                    acc = f[c0][s_min]
                    s0 = sl[c0]
                    total_segs = len(s0)
                    Q = [acc]
                    Q_app = Q.append
                    for v in s0:
                        acc += v
                        Q_app(acc)
                elif card == 2:
                    c0, c1 = sub
                    s_min = mb[c0] + mb[c1]
                    acc = f[c0][mb[c0]] + f[c1][mb[c1]]
                    s0, s1 = sl[c0], sl[c1]
                    l0, l1 = len(s0), len(s1)
                    total_segs = l0 + l1
                    Q = [0.0] * (total_segs + 1)
                    Q[0] = acc
                    p0 = p1 = out = 0
                    while p0 < l0 and p1 < l1:
                        if s0[p0] >= s1[p1]:
                            acc += s0[p0]
                            p0 += 1
                        else:
                            acc += s1[p1]
                            p1 += 1
                        out += 1
                        Q[out] = acc
                    while p0 < l0:
                        acc += s0[p0]
                        p0 += 1
                        out += 1
                        Q[out] = acc
                    while p1 < l1:
                        acc += s1[p1]
                        p1 += 1
                        out += 1
                        Q[out] = acc
                else:
                    c0, c1, c2 = sub
                    s_min = mb[c0] + mb[c1] + mb[c2]
                    acc = f[c0][mb[c0]] + f[c1][mb[c1]] + f[c2][mb[c2]]
                    s0, s1, s2 = sl[c0], sl[c1], sl[c2]
                    l0, l1, l2 = len(s0), len(s1), len(s2)
                    total_segs = l0 + l1 + l2
                    Q = [0.0] * (total_segs + 1)
                    Q[0] = acc
                    p0 = p1 = p2 = out = 0
                    NEG = -1e30
                    while out < total_segs:
                        v0 = s0[p0] if p0 < l0 else NEG
                        v1 = s1[p1] if p1 < l1 else NEG
                        v2 = s2[p2] if p2 < l2 else NEG
                        if v0 >= v1 and v0 >= v2:
                            acc += v0
                            p0 += 1
                        elif v1 >= v2:
                            acc += v1
                            p1 += 1
                        else:
                            acc += v2
                            p2 += 1
                        out += 1
                        Q[out] = acc

                S_lo_v = s_min * h
                S_hi_v = (s_min + total_segs) * h
                m_hi = bisect.bisect_right(neg_Shi_grid, -(S_lo_v - 1e-12), mbi, R)
                if tight:
                    m_lo = bisect.bisect_left(neg_Slo_grid, -(S_hi_v + 1e-12), mbi + 1, R + 1) - 1
                    if m_lo < mbi:
                        m_lo = mbi
                else:
                    m_lo = mbi
                if m_lo >= m_hi:
                    continue

                if not tight:
                    Q_end = Q[total_segs]
                    for m in range(m_lo, m_hi):
                        if Shi_mid[m] >= S_lo_v:
                            S_st = Shi_mid[m]
                            if S_st >= S_hi_v:
                                TL = c_mid_L[m] * Q_end
                                TR = c_mid_R[m] * Q_end
                            else:
                                r = int((S_st - S_lo_v) * inv_h)
                                r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                                dQ = Q[r + 1] - Q[r]
                                mr = dQ * inv_h
                                v_st = Q[r] + mr * (S_st - (S_lo_v + r * h))
                                TL = c_mid_L[m] * v_st + 0.5 * dQ
                                TR = c_mid_R[m] * v_st - 0.5 * dQ
                        else:
                            S_st = Shi_grid[m]
                            r = int((S_st - S_lo_v) * inv_h)
                            r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                            dQ = Q[r + 1] - Q[r]
                            mr = dQ * inv_h
                            v_st = Q[r] + mr * (S_st - (S_lo_v + r * h))
                            TL = c_grd_L[m] * v_st
                            TR = c_grd_R[m] * v_st - dQ
                        if TL > nfi[m]:
                            nfi[m] = TL
                        if TR > nfi[m + 1]:
                            nfi[m + 1] = TR
                else:
                    r_peak = 0
                    q_peak = Q[0]
                    for r in range(1, total_segs + 1):
                        qr = Q[r]
                        if qr > q_peak:
                            q_peak = qr
                            r_peak = r
                        else:
                            break
                    S_peak = S_lo_v + r_peak * h

                    for m in range(m_lo, m_hi):
                        S_hi_ref = Shi_mid[m] if Shi_mid[m] >= S_lo_v else Shi_grid[m]
                        S_lo_ref = Slo_mid[m] if Slo_mid[m] <= S_hi_v else Slo_grid[m + 1]

                        if S_hi_ref <= S_peak:
                            r = int((S_hi_ref - S_lo_v) * inv_h)
                            if r >= r_peak and r_peak > 0:
                                r = r_peak - 1
                            r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                            dQ = Q[r + 1] - Q[r]
                            if dQ <= 0.0:
                                TL = c_mid_L[m] * q_peak
                                TR = c_mid_R[m] * q_peak
                            else:
                                mr = dQ * inv_h
                                Sr = S_lo_v + r * h
                                if Shi_mid[m] >= S_lo_v:
                                    v_st = Q[r] + mr * (Shi_mid[m] - Sr)
                                    TL = c_mid_L[m] * v_st + 0.5 * dQ
                                    TR = c_mid_R[m] * v_st - 0.5 * dQ
                                else:
                                    v_st = Q[r] + mr * (Shi_grid[m] - Sr)
                                    TL = c_grd_L[m] * v_st
                                    TR = c_grd_R[m] * v_st - dQ
                        elif S_lo_ref >= S_peak:
                            r = int((S_lo_ref - S_lo_v) * inv_h)
                            if r < r_peak and r_peak < total_segs:
                                r = r_peak
                            r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                            dQ = Q[r + 1] - Q[r]
                            if dQ >= 0.0:
                                TL = c_mid_L[m] * q_peak
                                TR = c_mid_R[m] * q_peak
                            else:
                                mr = dQ * inv_h
                                cr = Q[r] - mr * (S_lo_v + r * h)
                                TL = cr * c_mid_L[m] + mr * p_slo[m]
                                TR = cr * c_mid_R[m] + mr * p_slo[m + 1]
                        else:
                            TL = c_mid_L[m] * q_peak
                            TR = c_mid_R[m] * q_peak

                        if TL > nfi[m]:
                            nfi[m] = TL
                        if TR > nfi[m + 1]:
                            nfi[m + 1] = TR

            _concave_hull_float(nfi, mbi, nondec=(not tight))
            mx_i = max(nfi[mbi:])
            if mx_i > norm:
                norm = mx_i

        rmax = 0.0
        rmin = 1e9
        for i in range(k):
            fi = f[i]
            nfi = nf[i]
            mbi = mb[i]
            for m in range(mbi, R + 1):
                v = nfi[m]
                if v > 1e-12 and fi[m] > 1e-12:
                    r = v / fi[m]
                    if r > rmax:
                        rmax = r
                    if r < rmin:
                        rmin = r
        if all_subsets and rmax < stop_gamma and it >= 2:
            break
        if it >= 12 and (rmax - rmin) < tol * rmax:
            break
        inv_norm = 1.0 / norm
        for i in range(k):
            fi = f[i]
            nfi = nf[i]
            mbi = mb[i]
            for m in range(mbi, R + 1):
                fi[m] = max(1e-12, nfi[m] * inv_norm)
    return f, rmax


# ============================================================================
# 4. Exact integer quantization & 100% exact integer continuous verifier
# ============================================================================

def _integer_upper_concave_hull(vals, start_m, nondec=False):
    """Project integer sequence onto an exact positive integer concave sequence."""
    R = len(vals) - 1
    y = [max(1, v) for v in vals]
    if nondec:
        for m in range(start_m + 1, R + 1):
            if y[m] < y[m - 1]:
                y[m] = y[m - 1]
    h = []
    for i in range(start_m, R + 1):
        yi = y[i]
        while len(h) >= 2:
            a, b = h[-2], h[-1]
            if (y[b] - y[a]) * (i - b) <= (yi - y[b]) * (b - a):
                h.pop()
            else:
                break
        h.append(i)
    out = [0] * (R + 1)
    for idx in range(len(h) - 1):
        a, b = h[idx], h[idx + 1]
        ya, yb = y[a], y[b]
        dx = b - a
        q_sl, rem = divmod(yb - ya, dx)
        out[a] = ya
        cur = ya
        for step in range(dx):
            cur += q_sl + (1 if step < rem else 0)
            out[a + step + 1] = cur

    # Exact integer Pool-Adjacent-Violators on slopes so slopes are non-increasing everywhere.
    slopes = [out[m + 1] - out[m] for m in range(start_m, R)]
    blocks = [[s, 1] for s in slopes]
    idx = 0
    while idx < len(blocks) - 1:
        s1, c1 = blocks[idx]
        s2, c2 = blocks[idx + 1]
        if s1 * c2 < s2 * c1 or (s1 // c1) < (-((-s2) // c2)):
            blocks[idx] = [s1 + s2, c1 + c2]
            blocks.pop(idx + 1)
            if idx > 0:
                idx -= 1
        else:
            idx += 1
    new_slopes = []
    for s_sum, cnt in blocks:
        q_sl, rem = divmod(s_sum, cnt)
        for j in range(cnt):
            new_slopes.append(q_sl + (1 if j < rem else 0))
    if nondec:
        new_slopes = [max(0, s) for s in new_slopes]
    res = [0] * (R + 1)
    cur = out[start_m]
    res[start_m] = cur
    for j, s in enumerate(new_slopes):
        cur += s
        res[start_m + j + 1] = cur
    mn = min(res[start_m:])
    if mn <= 0:
        shift = 1 - mn
        for m in range(start_m, R + 1):
            res[m] += shift
    return res


def certify_interval(cadj, lam_lo: Fraction, lam_hi: Fraction, R: int,
                     f_warm=None, coarse_schedule=None, scale_F=10**11):
    """Certify SSM for ALL lambda' in [lam_lo, lam_hi] (or (0, lam_hi] when lam_lo == 0).

    Every inequality checked in Section 4b below uses exclusively exact Python integers
    and Fraction bounds with conservative outward rounding (zero float trust).
    """
    t0 = time.time()
    D = 10 ** 18
    tight = (lam_lo > 0)

    # 4a. Precompute exact rational/integer grid and transcendental bounds
    _, U_hi_f = ln_bounds(1 + lam_hi)
    H_int = -((-U_hi_f.numerator * D) // (U_hi_f.denominator * R))
    h_frac = Fraction(H_int, D)
    assert R * h_frac >= U_hi_f
    assert h_frac < Fraction(1, 2)

    mb_deg = [0, 0, 0, 0]
    if tight:
        for d in (1, 2, 3):
            g1 = lam_lo / ((1 + lam_lo) ** d)
            g2 = lam_hi / ((1 + lam_hi) ** d)
            gmin = g1 if g1 <= g2 else g2
            umin_lo, _ = ln_bounds(1 + gmin)
            mb_d = (umin_lo.numerator * D) // (umin_lo.denominator * H_int)
            assert mb_d >= 1
            assert Fraction(mb_d * H_int, D) <= umin_lo
            mb_deg[d] = mb_d

    def fl_D(q: Fraction) -> int:
        return (q.numerator * D) // q.denominator

    def ce_D(q: Fraction) -> int:
        return -((-q.numerator * D) // q.denominator)

    e_grid_lo = [0] * (R + 1)
    e_grid_hi = [0] * (R + 1)
    Shi_grid_lo = [0] * (R + 1)
    Shi_grid_hi = [0] * (R + 1)
    Slo_grid_lo = [0] * (R + 1)
    Slo_grid_hi = [0] * (R + 1)

    e_grid_lo[0] = D
    e_grid_hi[0] = D
    for m in range(1, R + 1):
        um = Fraction(m * H_int, D)
        elo, ehi = exp_bounds(-um)
        e_grid_lo[m] = fl_D(elo)
        e_grid_hi[m] = ce_D(ehi)
        assert 0 < e_grid_lo[m] <= e_grid_hi[m] < D
        denom_lo = (1 / ehi) - 1
        denom_hi = (1 / elo) - 1
        assert denom_lo > 0
        s_lo, _ = ln_bounds(lam_hi / denom_hi)
        _, s_hi = ln_bounds(lam_hi / denom_lo)
        Shi_grid_lo[m] = fl_D(s_lo)
        Shi_grid_hi[m] = ce_D(s_hi)
        if m >= 2:
            assert Shi_grid_hi[m] < Shi_grid_hi[m - 1]
        if tight:
            sl_lo, _ = ln_bounds(lam_lo / denom_hi)
            _, sl_hi = ln_bounds(lam_lo / denom_lo)
            Slo_grid_lo[m] = fl_D(sl_lo)
            Slo_grid_hi[m] = ce_D(sl_hi)
            # Certify strict concavity of (1 - exp(-u)) * S_lo(u) on [u_1, U_grid]:
            assert Slo_grid_lo[m] * (D - e_grid_hi[m]) + D * D > 0

    e_mid_lo = [0] * R
    e_mid_hi = [0] * R
    Shi_mid_lo = [0] * R
    Shi_mid_hi = [0] * R
    Slo_mid_lo = [0] * R
    Slo_mid_hi = [0] * R
    for m in range(R):
        umid = Fraction((2 * m + 1) * H_int, 2 * D)
        elo, ehi = exp_bounds(-umid)
        e_mid_lo[m] = fl_D(elo)
        e_mid_hi[m] = ce_D(ehi)
        assert 0 < e_mid_lo[m] <= e_mid_hi[m] < D
        denom_lo = (1 / ehi) - 1
        denom_hi = (1 / elo) - 1
        assert denom_lo > 0
        s_lo, _ = ln_bounds(lam_hi / denom_hi)
        _, s_hi = ln_bounds(lam_hi / denom_lo)
        Shi_mid_lo[m] = fl_D(s_lo)
        Shi_mid_hi[m] = ce_D(s_hi)
        if tight:
            sl_lo, _ = ln_bounds(lam_lo / denom_hi)
            _, sl_hi = ln_bounds(lam_lo / denom_lo)
            Slo_mid_lo[m] = fl_D(sl_lo)
            Slo_mid_hi[m] = ce_D(sl_hi)

    t_prep = time.time()

    # Propose candidate witness via untrusted float oracle
    U_grid_f = float(R * h_frac)
    f_cur = f_warm
    if coarse_schedule:
        for R_cur, iters_cur, all_sub in coarse_schedule:
            mb_cur = ([0] + [max(1, int(mb_deg[d] * R_cur // R)) for d in (1, 2, 3)]) if tight else [0, 0, 0, 0]
            f_cur, _ = _solve_witness_level(
                cadj, float(lam_lo), float(lam_hi), U_grid_f, R_cur, mb_cur,
                f_init=f_cur, all_subsets=all_sub, max_iters=iters_cur, tol=2e-4, stop_gamma=0.99985
            )
    f_cur, _ = _solve_witness_level(
        cadj, float(lam_lo), float(lam_hi), U_grid_f, R, mb_deg,
        f_init=f_cur, all_subsets=True, max_iters=80, tol=5e-5, stop_gamma=0.99992
    )
    t_oracle = time.time()

    # Quantize oracle output to positive integers and enforce exact integer concavity
    k = len(cadj)
    mb = [mb_deg[len(row)] if (tight and len(row) >= 1) else 0 for row in cadj]
    F = []
    for i in range(k):
        mbi = mb[i]
        raw_int = [0] * (R + 1)
        fi = f_cur[i]
        for m in range(mbi, R + 1):
            raw_int[m] = max(1, int(round(fi[m] * scale_F)))
        F.append(_integer_upper_concave_hull(raw_int, mbi, nondec=(not tight)))

    # 4b. 100% EXACT INTEGER CONTINUOUS VERIFICATION (zero floats from here on!)
    sl = []
    for i in range(k):
        Fi = F[i]
        mbi = mb[i]
        for m in range(mbi, R + 1):
            assert Fi[m] > 0, "Potential not strictly positive"
        s_row = [Fi[m + 1] - Fi[m] for m in range(mbi, R)]
        for j in range(len(s_row) - 1):
            assert s_row[j] >= s_row[j + 1], "Potential not concave"
        if not tight:
            assert all(x >= 0 for x in s_row), "Monotone potential not non-decreasing"
        sl.append(s_row)

    D2_2 = 2 * D * D
    DEN = D2_2 * H_int
    A_mid_L = [D2_2 - e_mid_lo[m] * (2 * D + H_int) for m in range(R)]
    A_mid_R = [D2_2 - e_mid_lo[m] * (2 * D - H_int) for m in range(R)]
    A_grd_L = [D2_2 - e_grid_lo[m] * (2 * D) for m in range(R)]
    A_grd_R = [D2_2 - e_grid_lo[m] * (2 * D - 2 * H_int) for m in range(R)]
    D2_H = D * D * H_int
    p_slo_lo = [0] * (R + 1)
    if tight:
        for m in range(1, R + 1):
            s_l = Slo_grid_lo[m]
            p_slo_lo[m] = ((D - e_grid_hi[m]) * s_l) if s_l >= 0 else ((D - e_grid_lo[m]) * s_l)

    worst_num = 0
    worst_den = 1
    checked_bins = 0

    for i in range(k):
        row = cadj[i]
        d = len(row)
        if d == 0:
            continue
        mbi = mb[i]
        Fi = F[i]
        if not tight:
            subs = (row,)
        else:
            seen = set()
            subs = []
            for mask in range(1, 1 << d):
                sub = tuple(row[r] for r in range(d) if mask & (1 << r))
                if sub not in seen:
                    seen.add(sub)
                    subs.append(sub)

        for sub in subs:
            card = len(sub)
            # Exact integer Minkowski sum Q[0..total_segs] of the concave PL child potentials
            if card == 1:
                c0 = sub[0]
                s_min = mb[c0]
                acc = F[c0][s_min]
                s0 = sl[c0]
                total_segs = len(s0)
                Q = [acc]
                Q_app = Q.append
                for v in s0:
                    acc += v
                    Q_app(acc)
            elif card == 2:
                c0, c1 = sub
                s_min = mb[c0] + mb[c1]
                acc = F[c0][mb[c0]] + F[c1][mb[c1]]
                s0, s1 = sl[c0], sl[c1]
                l0, l1 = len(s0), len(s1)
                total_segs = l0 + l1
                Q = [0] * (total_segs + 1)
                Q[0] = acc
                p0 = p1 = out = 0
                while p0 < l0 and p1 < l1:
                    if s0[p0] >= s1[p1]:
                        acc += s0[p0]
                        p0 += 1
                    else:
                        acc += s1[p1]
                        p1 += 1
                    out += 1
                    Q[out] = acc
                while p0 < l0:
                    acc += s0[p0]
                    p0 += 1
                    out += 1
                    Q[out] = acc
                while p1 < l1:
                    acc += s1[p1]
                    p1 += 1
                    out += 1
                    Q[out] = acc
            else:
                c0, c1, c2 = sub
                s_min = mb[c0] + mb[c1] + mb[c2]
                acc = F[c0][mb[c0]] + F[c1][mb[c1]] + F[c2][mb[c2]]
                s0, s1, s2 = sl[c0], sl[c1], sl[c2]
                l0, l1, l2 = len(s0), len(s1), len(s2)
                total_segs = l0 + l1 + l2
                Q = [0] * (total_segs + 1)
                Q[0] = acc
                p0 = p1 = p2 = out = 0
                NEG = -(1 << 120)
                while out < total_segs:
                    v0 = s0[p0] if p0 < l0 else NEG
                    v1 = s1[p1] if p1 < l1 else NEG
                    v2 = s2[p2] if p2 < l2 else NEG
                    if v0 >= v1 and v0 >= v2:
                        acc += v0
                        p0 += 1
                    elif v1 >= v2:
                        acc += v1
                        p1 += 1
                    else:
                        acc += v2
                        p2 += 1
                    out += 1
                    Q[out] = acc

            S_lo_v = s_min * H_int
            S_hi_v = (s_min + total_segs) * H_int

            r_peak = 0
            q_peak = Q[0]
            for r in range(1, total_segs + 1):
                qr = Q[r]
                if qr > q_peak:
                    q_peak = qr
                    r_peak = r
                else:
                    break
            S_peak = S_lo_v + r_peak * H_int

            for m in range(mbi, R):
                # Skip provably unreachable bins
                if m > 0 and Shi_grid_hi[m] < S_lo_v:
                    break
                if tight and Slo_grid_lo[m + 1] > S_hi_v:
                    continue
                checked_bins += 1

                if not tight:
                    # Monotone mode covering all lambda' in (0, lam_hi]
                    if Shi_mid_lo[m] >= S_lo_v:
                        if Shi_mid_lo[m] >= S_hi_v:
                            c_val = Q[total_segs]
                            TL_num = c_val * H_int * A_mid_L[m]
                            TR_num = c_val * H_int * A_mid_R[m]
                        else:
                            r = (Shi_mid_hi[m] - S_lo_v) // H_int
                            r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                            dQ = Q[r + 1] - Q[r]
                            if dQ == 0:
                                TL_num = Q[r] * H_int * A_mid_L[m]
                                TR_num = Q[r] * H_int * A_mid_R[m]
                            else:
                                Sr = S_lo_v + r * H_int
                                assert Q[r] * H_int + dQ * (S_lo_v - Sr) > 0
                                v_lo = Q[r] * H_int + dQ * (Shi_mid_lo[m] - Sr)
                                v_hi = Q[r] * H_int + dQ * (Shi_mid_hi[m] - Sr)
                                assert v_lo > 0
                                aL = A_mid_L[m]
                                aR = A_mid_R[m]
                                TL_num = aL * (v_hi if aL >= 0 else v_lo) + dQ * D2_H
                                TR_num = aR * (v_hi if aR >= 0 else v_lo) - dQ * D2_H
                    else:
                        assert m > 0
                        r = (Shi_grid_hi[m] - S_lo_v) // H_int
                        r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                        dQ = Q[r + 1] - Q[r]
                        Sr = S_lo_v + r * H_int
                        assert Q[r] * H_int + dQ * (S_lo_v - Sr) > 0
                        v_lo = Q[r] * H_int + dQ * (Shi_grid_lo[m] - Sr)
                        v_hi = Q[r] * H_int + dQ * (Shi_grid_hi[m] - Sr)
                        assert v_lo > 0
                        aL = A_grd_L[m]
                        aR = A_grd_R[m]
                        TL_num = aL * (v_hi if aL >= 0 else v_lo)
                        TR_num = aR * (v_hi if aR >= 0 else v_lo) - 2 * dQ * D2_H
                else:
                    # Concave-hump mode covering all lambda' in [lam_lo, lam_hi]
                    S_hi_ref = Shi_mid_hi[m] if Shi_mid_lo[m] >= S_lo_v else Shi_grid_hi[m]
                    S_lo_ref = Slo_mid_lo[m] if Slo_mid_hi[m] <= S_hi_v else Slo_grid_lo[m + 1]

                    if S_hi_ref <= S_peak:
                        # Case B: increasing supporting line (dQ > 0)
                        r = (S_hi_ref - S_lo_v) // H_int
                        if r >= r_peak and r_peak > 0:
                            r = r_peak - 1
                        r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                        dQ = Q[r + 1] - Q[r]
                        if dQ <= 0:
                            TL_num = q_peak * H_int * A_mid_L[m]
                            TR_num = q_peak * H_int * A_mid_R[m]
                        else:
                            Sr = S_lo_v + r * H_int
                            assert Q[r] * H_int + dQ * (S_lo_v - Sr) > 0
                            if Shi_mid_lo[m] >= S_lo_v:
                                v_lo = Q[r] * H_int + dQ * (Shi_mid_lo[m] - Sr)
                                v_hi = Q[r] * H_int + dQ * (Shi_mid_hi[m] - Sr)
                                assert v_lo > 0
                                aL = A_mid_L[m]
                                aR = A_mid_R[m]
                                TL_num = aL * (v_hi if aL >= 0 else v_lo) + dQ * D2_H
                                TR_num = aR * (v_hi if aR >= 0 else v_lo) - dQ * D2_H
                            else:
                                v_lo = Q[r] * H_int + dQ * (Shi_grid_lo[m] - Sr)
                                v_hi = Q[r] * H_int + dQ * (Shi_grid_hi[m] - Sr)
                                assert v_lo > 0
                                aL = A_grd_L[m]
                                aR = A_grd_R[m]
                                TL_num = aL * (v_hi if aL >= 0 else v_lo)
                                TR_num = aR * (v_hi if aR >= 0 else v_lo) - 2 * dQ * D2_H
                    elif S_lo_ref >= S_peak:
                        # Case C: decreasing supporting line (dQ < 0), concave + convex split
                        r = (S_lo_ref - S_lo_v) // H_int
                        if r < r_peak and r_peak < total_segs:
                            r = r_peak
                        r = 0 if r < 0 else (total_segs - 1 if r >= total_segs else r)
                        dQ = Q[r + 1] - Q[r]
                        if dQ >= 0:
                            TL_num = q_peak * H_int * A_mid_L[m]
                            TR_num = q_peak * H_int * A_mid_R[m]
                        else:
                            Sr = S_lo_v + r * H_int
                            c_num = Q[r] * H_int - dQ * Sr
                            assert c_num > 0
                            TL_num = c_num * A_mid_L[m] + 2 * D * dQ * p_slo_lo[m]
                            TR_num = c_num * A_mid_R[m] + 2 * D * dQ * p_slo_lo[m + 1]
                    else:
                        # Case A: horizontal peak supporting line (dQ == 0)
                        TL_num = q_peak * H_int * A_mid_L[m]
                        TR_num = q_peak * H_int * A_mid_R[m]

                rhs_L = Fi[m] * DEN
                rhs_R = Fi[m + 1] * DEN
                assert TL_num < rhs_L, f"Left endpoint failed at i={i}, m={m}"
                assert TR_num < rhs_R, f"Right endpoint failed at i={i}, m={m}"
                if TL_num * worst_den > worst_num * rhs_L:
                    worst_num, worst_den = TL_num, rhs_L
                if TR_num * worst_den > worst_num * rhs_R:
                    worst_num, worst_den = TR_num, rhs_R

    assert worst_num < worst_den, "Contraction factor not strictly < 1"
    t_end = time.time()
    print(
        f"CERTIFIED [{lam_lo}, {lam_hi}] | k={k} R={R} | bins={checked_bins} "
        f"| gamma_exact={worst_num / worst_den:.6f} "
        f"| prep={t_prep - t0:.2f}s oracle={t_oracle - t_prep:.2f}s verify={t_end - t_oracle:.2f}s",
        file=sys.stderr,
        flush=True,
    )
    return f_cur, Fraction(worst_num, worst_den)


def enclosure():
    """Run all four contiguous exact-integer stages covering (0, 2.772] and return (lo, hi)."""
    t_all = time.time()
    lo_target = Fraction(LOWER_STR)
    hi_published = Fraction(UPPER_STR)

    # Contiguous partition of (0, 2.772]
    b0 = Fraction(0)
    b1 = Fraction(268, 100)
    b2 = Fraction(2715, 1000)
    b3 = Fraction(2745, 1000)
    b4 = lo_target
    assert b0 == 0 and b0 < b1 < b2 < b3 < b4 == lo_target

    # Stages 1 & 2 on M_12 -> B_12 (579 recurrent classes)
    adj12, st12, id12 = build_M_srl(12)
    B12, d12, rep12, r2r12 = reduce_equitable(adj12)
    print(f"M_12: raw={len(adj12)} -> B_12={len(B12)} (transient DAG depth={d12})", file=sys.stderr, flush=True)
    _, g1 = certify_interval(B12, b0, b1, 48, coarse_schedule=[(16, 60, False)])
    f12, g2 = certify_interval(B12, b1, b2, 64, coarse_schedule=[(16, 60, False), (32, 25, False)])

    # Stage 3 on M_14 -> B_14 (2,232 recurrent classes), warm-started from B_12
    adj14, st14, id14 = build_M_srl(14)
    B14, d14, rep14, r2r14 = reduce_equitable(adj14)
    wmap14 = build_warm_map(st14, rep14, id12, r2r12, 12)
    f14_init = lift_warm(f12, wmap14, B14)
    del adj12, st12, id12, r2r12, f12
    print(f"M_14: raw={len(adj14)} -> B_14={len(B14)} (transient DAG depth={d14})", file=sys.stderr, flush=True)
    f14, g3 = certify_interval(B14, b2, b3, 64, f_warm=f14_init, coarse_schedule=[(32, 30, False), (64, 15, False)])

    # Stage 4 on M_16 -> B_16 (9,100 recurrent classes), warm-started from B_14
    adj16, st16, id16 = build_M_srl(16)
    B16, d16, rep16, r2r16 = reduce_equitable(adj16)
    wmap16 = build_warm_map(st16, rep16, id14, r2r14, 14)
    f16_init = lift_warm(f14, wmap16, B16)
    del adj14, st14, id14, r2r14, f14
    print(f"M_16: raw={len(adj16)} -> B_16={len(B16)} (transient DAG depth={d16})", file=sys.stderr, flush=True)
    _, g4 = certify_interval(
        B16, b3, b4, 96,
        f_warm=f16_init,
        coarse_schedule=[(24, 30, False), (48, 12, False), (48, 12, True)],
    )
    assert g1 < 1 and g2 < 1 and g3 < 1 and g4 < 1
    print(f"All 4 stages certified (0, {LOWER_STR}] in {time.time() - t_all:.2f}s.", file=sys.stderr, flush=True)
    return LOWER_STR, UPPER_STR


if __name__ == "__main__":
    lo_s, hi_s = enclosure()
    assert Fraction(lo_s) <= Fraction(hi_s)
    print(json.dumps({"interval": [lo_s, hi_s]}))

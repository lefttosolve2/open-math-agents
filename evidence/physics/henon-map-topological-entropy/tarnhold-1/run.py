"""Certified enclosure for henon-map-topological-entropy
(https://lefttosolve.com/physics/p/henon-map-topological-entropy).

Proves a rigorous upper bound on h_top(H|_K) < log(2) for the classical Henon map
H(x, y) = (1 + y - (7/5) x^2, (3/10) x) on its set K of bounded full orbits,
using:
  1. Elementary escape bound K subset [-2, 2]^2 (proved in README.md).
  2. Exact integer box subdivision and forward/backward pruning with Tarjan SCC
     decomposition: every ergodic H-invariant probability measure on K is
     supported in a single nontrivial SCC.
  3. Elementary cone/hyperbolicity check: every nontrivial SCC outside the main
     attractor component satisfies x <= -1 everywhere, so its maximal invariant
     set has at most one point (the outer saddle fixed point p_-) and carries
     zero metric entropy.
  4. Projective bundle lift (SCC_0 x RP^1) using two exact rational slope charts
     covering RP^1, exact integer rational-arithmetic bounds on the projective
     action of DH(x) and on (1/2) log(||DH(x) u||_2^2 / ||u||_2^2).
  5. Exact integer verification of the coboundary inequality
         w_int(i_x, b) + phi_int(j, b') - phi_int(i, b) <= U_int
     on every edge of the lifted graph (where phi_int is obtained via Howard's
     policy iteration as an untrusted oracle and verified in exact integers).
  6. Telescoping sum => lambda_1(z) <= U_int / LOG_SCALE on Inv(SCC_0); since
     det(DH) = -3/10, lambda_2 < 0 a.e., so Ruelle's inequality (1978) and the
     Variational Principle give h_top(H|_K) <= U_int / LOG_SCALE.

Lower bound: 46469/100000 (Newhouse, Berz, Grote, Makino, Contemp. Math. 469,
2008, as explicitly permitted by the problem brief).

Pure Python 3 standard library; no external packages, no floats trusted in
certification.
"""
import json
import sys
import time
from fractions import Fraction

# Fixed-point scale for exact integer log bounds and potentials
LOG_SCALE = 10**12
# Subdivision level: S = 2^LEVEL (grid cell size 1/S on [-2, 2]^2)
LEVEL = 10


def floor_div(num, den):
    return num // den


def ceil_div(num, den):
    return -((-num) // den)


def square_range(a, b):
    """Exact [min, max] of x^2 for integer x in [a, b] (with a <= b)."""
    if a >= 0:
        return a * a, b * b
    if b <= 0:
        return b * b, a * a
    m = -a if -a > b else b
    return 0, m * m


# ---------------------------------------------------------------------------
# 1. Exact integer upper bound on log(p/q)
# ---------------------------------------------------------------------------

def _atanh_bounds(num, den, scale, terms=12):
    """Return integers (lo, hi) with lo/scale <= 2*atanh(num/den) <= hi/scale.
    Requires den > 0 and |num/den| <= 1/2.
    Uses 2*atanh(t) = 2 * sum_{k=0}^{terms-1} t^(2k+1)/(2k+1) + R,
    with |R| <= (8/3) * |t|^(2*terms+1) / (2*terms+1) since 1 - t^2 >= 3/4.
    """
    assert den > 0
    neg = num < 0
    a = -num if neg else num
    assert 2 * a <= den
    guard = 10**6
    G = scale * guard
    s_lo = 0
    s_hi = 0
    p_a = a
    p_b = den
    a2 = a * a
    b2 = den * den
    for k in range(terms):
        d = (2 * k + 1) * p_b
        val_num = 2 * G * p_a
        s_lo += val_num // d
        s_hi += (val_num + d - 1) // d
        p_a *= a2
        p_b *= b2
    rem_d = 3 * (2 * terms + 1) * p_b
    rem_hi = (8 * G * p_a + rem_d - 1) // rem_d
    s_hi += rem_hi
    if neg:
        lo = -((s_hi + guard - 1) // guard)
        hi = -(s_lo // guard)
    else:
        lo = s_lo // guard
        hi = (s_hi + guard - 1) // guard
    return lo, hi


# 2 = (1 + 1/3)/(1 - 1/3) => log(2) = 2*atanh(1/3)
LN2_LO, LN2_HI = _atanh_bounds(1, 3, LOG_SCALE, terms=22)


def log_upper_int(p, q):
    """Exact integer W such that log(p/q) <= W / LOG_SCALE (for integers p, q > 0)."""
    assert p > 0 and q > 0
    e = p.bit_length() - q.bit_length()
    if e >= 0:
        pp, qq = p, q << e
    else:
        pp, qq = p << (-e), q
    while 10 * pp < 7 * qq:
        pp <<= 1
        e -= 1
    while 5 * pp > 7 * qq:
        qq <<= 1
        e += 1
    # Now pp/qq in [7/10, 7/5], so |(pp - qq)/(pp + qq)| <= 3/17 < 1/2
    _, ln_y_hi = _atanh_bounds(pp - qq, pp + qq, LOG_SCALE, terms=12)
    return (e * LN2_HI if e >= 0 else e * LN2_LO) + ln_y_hi


def half_log_upper_int(p, q):
    """Exact integer W such that (1/2)*log(p/q) <= W / LOG_SCALE."""
    return ceil_div(log_upper_int(p, q), 2)


# ---------------------------------------------------------------------------
# 2. Certified box cover of K and Tarjan SCC decomposition
# ---------------------------------------------------------------------------

def box_image_bbox(ix, iy, S):
    """Outward-rounded integer grid bounding box of H([ix/S, (ix+1)/S] x [iy/S, (iy+1)/S])."""
    x2_lo, x2_hi = square_range(ix, ix + 1)
    nx_lo = S + iy - ceil_div(7 * x2_hi, 5 * S)
    nx_hi = S + iy + 1 - floor_div(7 * x2_lo, 5 * S)
    ny_lo = floor_div(3 * ix, 10)
    ny_hi = ceil_div(3 * (ix + 1), 10)
    return nx_lo, nx_hi, ny_lo, ny_hi


def exact_intersects(ix, iy, jx, jy, S):
    """Exact necessary condition for H(B(ix, iy)) intersect B(jx, jy) != empty.
    For (x, y) in B(ix, iy) and (x', y') = H(x, y) in B(jx, jy):
      u = 3*S*x must lie in [max(3*ix, 10*jy), min(3*(ix+1), 10*(jy+1))],
      and 45*S*(S*y) = 45*S*(S*x' - S) + 7*u^2 must intersect 45*S*[iy, iy+1].
    """
    u_lo = 3 * ix if 3 * ix >= 10 * jy else 10 * jy
    u_hi = 3 * (ix + 1) if 3 * (ix + 1) <= 10 * (jy + 1) else 10 * (jy + 1)
    if u_lo > u_hi:
        return False
    u2_lo, u2_hi = square_range(u_lo, u_hi)
    den = 45 * S
    if den * (jx - S - iy - 1) + 7 * u2_lo > 0:
        return False
    if den * (jx + 1 - S - iy) + 7 * u2_hi < 0:
        return False
    return True


def tarjan_scc(nodes, adj):
    """Iterative Tarjan's strongly connected components algorithm."""
    index_counter = 0
    stack = []
    lowlink = {}
    index = {}
    on_stack = set()
    sccs = []

    for v in nodes:
        if v in index:
            continue
        call_stack = [(v, iter(adj[v]))]
        index[v] = lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack.add(v)
        while call_stack:
            u, it = call_stack[-1]
            try:
                w = next(it)
                if w not in index:
                    index[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, iter(adj[w])))
                elif w in on_stack:
                    if index[w] < lowlink[u]:
                        lowlink[u] = index[w]
            except StopIteration:
                call_stack.pop()
                if lowlink[u] == index[u]:
                    scc = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        scc.append(w)
                        if w == u:
                            break
                    sccs.append(scc)
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
    return sccs


def build_box_sccs(max_level):
    """Subdivide [-2, 2]^2 up to S = 2^max_level, pruning to nontrivial SCCs at each level."""
    S = 2
    boxes = {(ix, iy) for ix in range(-2 * S, 2 * S) for iy in range(-2 * S, 2 * S)}
    for level in range(1, max_level + 1):
        if level > 1:
            S *= 2
            new_boxes = set()
            for ix, iy in boxes:
                ix2 = ix * 2
                iy2 = iy * 2
                new_boxes.add((ix2, iy2))
                new_boxes.add((ix2 + 1, iy2))
                new_boxes.add((ix2, iy2 + 1))
                new_boxes.add((ix2 + 1, iy2 + 1))
            boxes = new_boxes

        while True:
            adj = {}
            has_in = set()
            for b in boxes:
                ix, iy = b
                nx_lo, nx_hi, ny_lo, ny_hi = box_image_bbox(ix, iy, S)
                out = []
                for jx in range(nx_lo - 1, nx_hi + 1):
                    for jy in range(ny_lo - 1, ny_hi + 1):
                        nb = (jx, jy)
                        if nb in boxes and exact_intersects(ix, iy, jx, jy, S):
                            out.append(nb)
                            has_in.add(nb)
                adj[b] = out
            keep = {b for b in boxes if adj[b] and b in has_in}
            if len(keep) == len(boxes):
                break
            boxes = keep

        sccs = tarjan_scc(boxes, adj)
        nontrivial = [c for c in sccs if len(c) > 1 or c[0] in adj[c[0]]]
        boxes = {b for c in nontrivial for b in c}
        adj = {b: [nb for nb in adj[b] if nb in boxes] for b in boxes}

    nontrivial.sort(key=len, reverse=True)
    return S, adj, nontrivial


# ---------------------------------------------------------------------------
# 3. Exact rational projective partition of RP^1 and action of DH(x)
# ---------------------------------------------------------------------------

def make_slope_partition():
    """Return a list of (chart, lo_n, lo_d, hi_n, hi_d) intervals covering RP^1.
    Chart 0: u = (1, m), m in [-1, 1].
    Chart 1: u = (s, 1), s in [-1, 1].
    Refined around the unstable slope m ~ -0.15595 of the positive fixed point p_+.
    """
    pts0 = sorted({
        Fraction(-1, 1), Fraction(-1, 2), Fraction(-1, 3), Fraction(-1, 4),
        Fraction(-7, 32), Fraction(-3, 16), Fraction(-11, 64),
        Fraction(-42, 256), Fraction(-41, 256), Fraction(-81, 512),
        Fraction(-321, 2048), Fraction(-320, 2048), Fraction(-319, 2048),
        Fraction(-318, 2048), Fraction(-317, 2048),
        Fraction(-79, 512), Fraction(-78, 512), Fraction(-39, 256), Fraction(-38, 256),
        Fraction(-9, 64), Fraction(-1, 8), Fraction(-1, 16),
        Fraction(0, 1), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1),
    })
    pts1 = [
        Fraction(-1, 1), Fraction(-1, 2), Fraction(-1, 4), Fraction(-1, 16),
        Fraction(0, 1), Fraction(1, 16), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1),
    ]
    # Verify exact tiling of [-1, 1] in both charts
    assert pts0[0] == Fraction(-1, 1) and pts0[-1] == Fraction(1, 1)
    assert pts1[0] == Fraction(-1, 1) and pts1[-1] == Fraction(1, 1)
    assert all(a < b for a, b in zip(pts0, pts0[1:]))
    assert all(a < b for a, b in zip(pts1, pts1[1:]))

    bins = []
    for a, b in zip(pts0, pts0[1:]):
        bins.append((0, a.numerator, a.denominator, b.numerator, b.denominator))
    for a, b in zip(pts1, pts1[1:]):
        bins.append((1, a.numerator, a.denominator, b.numerator, b.denominator))
    return bins


def _intervals_intersect(a_n, a_d, b_n, b_d, c_n, c_d, d_n, d_d):
    """True iff [a_n/a_d, b_n/b_d] intersects [c_n/c_d, d_n/d_d] (all denominators > 0)."""
    return a_n * d_d <= d_n * a_d and c_n * b_d <= b_n * c_d


def proj_step_exact(ix, S, bin_spec, all_bins):
    """Exact rational over-approximation of DH(x)(bin_spec) for x in [ix/S, (ix+1)/S].
    Returns (tuple of target bin indices, integer w_int >= (1/2)*LOG_SCALE*log(||DH(x)u||_2^2/||u||_2^2)).
    """
    chart, lo_n, lo_d, hi_n, hi_d = bin_spec
    targets = []
    if chart == 0:
        # u = (1, m), DH(x)u = (3/10)*(t, 1) with t = (10/3)*m - (28/3)*x
        tl_n = 10 * S * lo_n - 28 * lo_d * (ix + 1)
        tl_d = 3 * S * lo_d
        th_n = 10 * S * hi_n - 28 * hi_d * ix
        th_d = 3 * S * hi_d
        targets.append((1, tl_n, tl_d, th_n, th_d))
        if th_n >= th_d:
            if tl_n >= tl_d:
                targets.append((0, th_d, th_n, tl_d, tl_n))
            else:
                targets.append((0, th_d, th_n, 1, 1))
        if tl_n <= -tl_d:
            if th_n <= -th_d:
                targets.append((0, -th_d, -th_n, -tl_d, -tl_n))
            else:
                targets.append((0, -1, 1, -tl_d, -tl_n))
        # Norm squared ratio: (9/100) * (t^2 + 1) / (1 + m^2)
        if tl_n * tl_n * th_d * th_d >= th_n * th_n * tl_d * tl_d:
            t2_n, t2_d = tl_n * tl_n, tl_d * tl_d
        else:
            t2_n, t2_d = th_n * th_n, th_d * th_d
        if lo_n >= 0:
            m2_n, m2_d = lo_n * lo_n, lo_d * lo_d
        elif hi_n <= 0:
            m2_n, m2_d = hi_n * hi_n, hi_d * hi_d
        else:
            m2_n, m2_d = 0, 1
        p = 9 * (t2_n + t2_d) * m2_d
        q = 100 * t2_d * (m2_d + m2_n)
        w_int = half_log_upper_int(p, q)
    else:
        # u = (s, 1), DH(x)u = (1/(10*S*L))*(A1, A2)
        L = lo_d if lo_d >= hi_d else hi_d
        assert L % lo_d == 0 and L % hi_d == 0
        sl = lo_n * (L // lo_d)
        sh = hi_n * (L // hi_d)
        C = 10 * S * L
        prods = (ix * sl, ix * sh, (ix + 1) * sl, (ix + 1) * sh)
        a1_lo = C - 28 * max(prods)
        a1_hi = C - 28 * min(prods)
        a2_lo = 3 * S * sl
        a2_hi = 3 * S * sh
        if a1_lo > 0 or a1_hi < 0:
            if a1_hi < 0:
                a1_lo, a1_hi = -a1_hi, -a1_lo
                a2_lo, a2_hi = -a2_hi, -a2_lo
            m_lo_n, m_lo_d = (a2_lo, a1_lo) if a2_lo < 0 else (a2_lo, a1_hi)
            m_hi_n, m_hi_d = (a2_hi, a1_hi) if a2_hi < 0 else (a2_hi, a1_lo)
            targets.append((0, m_lo_n, m_lo_d, m_hi_n, m_hi_d))
            if a2_hi >= a1_lo:
                b2 = a1_lo if a2_lo < a1_lo else a2_lo
                targets.append((1, a1_lo, a2_hi, a1_hi, b2))
            if a2_lo <= -a1_lo:
                b2 = a1_lo if -a2_hi < a1_lo else -a2_hi
                targets.append((1, -a1_hi, b2, -a1_lo, -a2_lo))
        else:
            assert a2_lo > 0 or a2_hi < 0
            if a2_hi < 0:
                a2_lo, a2_hi = -a2_hi, -a2_lo
                a1_lo, a1_hi = -a1_hi, -a1_lo
            targets.append((1, a1_lo, a2_lo, a1_hi, a2_lo))
            if a1_hi >= a2_lo:
                targets.append((0, a2_lo, a1_hi, a2_hi, a2_lo))
            if a1_lo <= -a2_lo:
                targets.append((0, -a2_hi, a2_lo, -a2_lo, -a1_lo))
        a1_2_max = max(a1_lo * a1_lo, a1_hi * a1_hi)
        a2_2_max = max(a2_lo * a2_lo, a2_hi * a2_hi)
        s2_lo, _ = square_range(sl, sh)
        p = (a1_2_max + a2_2_max) * L * L
        q = C * C * (L * L + s2_lo)
        w_int = half_log_upper_int(p, q)

    out_ids = []
    for bid, (tc, b_ln, b_ld, b_hn, b_hd) in enumerate(all_bins):
        for (rc, a_n, a_d, b_n, b_d) in targets:
            if tc == rc and _intervals_intersect(a_n, a_d, b_n, b_d, b_ln, b_ld, b_hn, b_hd):
                out_ids.append(bid)
                break
    assert out_ids, f"Empty projective image for ix={ix}, bin={bin_spec}"
    return tuple(out_ids), w_int


# ---------------------------------------------------------------------------
# 4. Untrusted oracle: Howard's policy iteration on implicit lifted graph
# ---------------------------------------------------------------------------

def howard_implicit(N, B, box_ix, box_adj, proj_out, proj_w_f):
    """Find candidate potential phi_f[0..N*B-1] via Howard's policy iteration
    without materializing the lifted edge list.
    """
    n_nodes = N * B
    policy_v = [0] * n_nodes
    policy_w = [0.0] * n_nodes

    # Initial policy: arbitrary valid outgoing edge (all outgoing edges from u share weight w)
    for i in range(N):
        j0_base = box_adj[i][0] * B
        ix = box_ix[i]
        u_base = i * B
        for bid in range(B):
            u = u_base + bid
            policy_v[u] = j0_base + proj_out[(ix, bid)][0]
            policy_w[u] = proj_w_f[(ix, bid)]

    phi = [0.0] * n_nodes
    for _ in range(100):
        state = [0] * n_nodes
        eta = [0.0] * n_nodes
        for start in range(n_nodes):
            if state[start] != 0:
                continue
            path = []
            u = start
            while state[u] == 0:
                state[u] = 1
                path.append(u)
                u = policy_v[u]
            if state[u] == 1:
                idx = path.index(u)
                cyc = path[idx:]
                mean = sum(policy_w[x] for x in cyc) / len(cyc)
                for x in cyc:
                    eta[x] = mean
                    state[x] = 2
                phi[cyc[0]] = 0.0
                for m in range(len(cyc) - 1):
                    x = cyc[m]
                    phi[cyc[m + 1]] = phi[x] - (policy_w[x] - mean)
                for m in range(idx - 1, -1, -1):
                    x = path[m]
                    nx = policy_v[x]
                    eta[x] = eta[nx]
                    phi[x] = policy_w[x] - eta[x] + phi[nx]
                    state[x] = 2
            else:
                for m in range(len(path) - 1, -1, -1):
                    x = path[m]
                    nx = policy_v[x]
                    eta[x] = eta[nx]
                    phi[x] = policy_w[x] - eta[x] + phi[nx]
                    state[x] = 2

        improved = False
        eps = 1e-12
        for i in range(N):
            ix = box_ix[i]
            nbs = box_adj[i]
            u_base = i * B
            for bid in range(B):
                u = u_base + bid
                best_v = policy_v[u]
                best_eta = eta[best_v]
                best_phi = phi[best_v]
                out_bids = proj_out[(ix, bid)]
                for j in nbs:
                    j_base = j * B
                    for b2 in out_bids:
                        v = j_base + b2
                        ev = eta[v]
                        if ev > best_eta + eps:
                            best_eta = ev
                            best_phi = phi[v]
                            best_v = v
                            improved = True
                        elif abs(ev - best_eta) <= eps and phi[v] > best_phi + eps:
                            best_phi = phi[v]
                            best_v = v
                            improved = True
                if best_v != policy_v[u]:
                    policy_v[u] = best_v
        if not improved:
            break
    return phi


# ---------------------------------------------------------------------------
# 5. Main certification
# ---------------------------------------------------------------------------

def enclosure():
    t0 = time.time()
    S, adj, sccs = build_box_sccs(LEVEL)
    print(f"Level {LEVEL} (S={S}): {len(sccs)} nontrivial SCCs ({time.time() - t0:.2f}s)", file=sys.stderr)

    # Verify every SCC other than sccs[0] lies strictly in x <= -1 (hence hyperbolic, Inv <= 1 point, h = 0)
    for k, comp in enumerate(sccs[1:], start=1):
        max_ix_plus_1 = max(ix + 1 for ix, _ in comp)
        assert max_ix_plus_1 <= -S, (
            f"SCC {k} has box with x_max = {max_ix_plus_1}/{S} > -1; cannot certify Inv <= 1 point"
        )
        print(
            f"  SCC {k}: {len(comp)} boxes, x_max = {max_ix_plus_1}/{S} <= -1 (certified zero entropy)",
            file=sys.stderr,
        )

    # Main SCC (attractor component)
    scc0 = sorted(sccs[0])
    scc0_set = set(scc0)
    box_idx = {b: i for i, b in enumerate(scc0)}
    N = len(scc0)
    box_adj = [tuple(box_idx[nb] for nb in adj[b] if nb in scc0_set) for b in scc0]
    box_ix = [b[0] for b in scc0]
    assert all(box_adj), "Every box in SCC 0 must have at least one successor in SCC 0"

    bins = make_slope_partition()
    B = len(bins)
    unique_ix = sorted(set(box_ix))
    proj_out = {}
    proj_w_int = {}
    proj_w_f = {}
    for ix in unique_ix:
        for bid, bspec in enumerate(bins):
            out_ids, w_int = proj_step_exact(ix, S, bspec, bins)
            proj_out[(ix, bid)] = out_ids
            proj_w_int[(ix, bid)] = w_int
            proj_w_f[(ix, bid)] = w_int / LOG_SCALE

    print(
        f"  SCC 0: {N} boxes, {B} slope bins ({N * B} lifted states), computing potential...",
        file=sys.stderr,
    )
    t1 = time.time()
    phi_f = howard_implicit(N, B, box_ix, box_adj, proj_out, proj_w_f)
    phi_int = [round(p * LOG_SCALE) for p in phi_f]
    print(f"  Howard finished in {time.time() - t1:.2f}s; running exact integer verification...", file=sys.stderr)

    # Exact integer verification over ALL edges of the lifted graph on SCC 0
    t2 = time.time()
    max_res_int = None
    for i in range(N):
        ix = box_ix[i]
        nbs = box_adj[i]
        u_base = i * B
        for bid in range(B):
            pu = phi_int[u_base + bid]
            w_int = proj_w_int[(ix, bid)]
            out_bids = proj_out[(ix, bid)]
            for j in nbs:
                j_base = j * B
                for b2 in out_bids:
                    val = w_int + phi_int[j_base + b2] - pu
                    if max_res_int is None or val > max_res_int:
                        max_res_int = val

    assert max_res_int is not None and max_res_int > 0
    hi = Fraction(max_res_int, LOG_SCALE)
    lo = Fraction(46469, 100000)  # Newhouse, Berz, Grote, Makino (2008)
    print(
        f"  Verified in {time.time() - t2:.2f}s (total {time.time() - t0:.2f}s): "
        f"h <= {max_res_int}/{LOG_SCALE} = {float(hi):.10f}",
        file=sys.stderr,
    )
    return lo, hi


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))

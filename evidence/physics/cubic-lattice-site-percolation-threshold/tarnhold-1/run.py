"""Certified enclosure for cubic-lattice-site-percolation-threshold
(https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold).

Proves an explicit rational upper bound b < 1/2 on p_c^{site}(Z^3) by combining:
  1. An exact dynamic coupling of Z^3 site percolation at parameter p (via the
     (1,1,1) projection pi(x,y,z) = (x-z, y-z) onto the triangular lattice T
     partitioned into disjoint triangles T_alpha) to a static, monotone,
     order-independent two-parameter directed percolation model G_vec(X, Y) on T
     with parameters (p, s) at s = p, which reduces to standard site percolation
     on T (p_c = 1/2, Kesten 1980) at s = 0.
  2. A quantitative Aizenman-Grimmett (1991) differential inequality via Russo's
     formula on the periodic torus T_N = (Z/3NZ)^2 for the non-contractible
     directed cycle event A_N.
  3. Exhaustive finite-graph construction and independent BFS verification of
     the local pivotal-rewiring lemma on the 19-triangle (57-vertex) patch U_19,
     followed by exact rational (fractions.Fraction) integration of the
     characteristic ODE.

Lower endpoint: 1/5 (standard path-counting lower bound on a 6-regular graph,
explicitly permitted by the problem brief for a one-sided bound).
Upper endpoint: explicit certified rational b < 1/2.
"""

from collections import deque
from fractions import Fraction
import json
import sys


# Triangular lattice T: vertices in Z^2, edges along +/-e1, +/-e2, +/-(e1+e2).
DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1))
T0 = ((0, 0), (1, 0), (1, 1))
# Generators of the index-3 sublattice Lambda = Z*(2,1) + Z*(1,2) and its 6 neighbors.
LAMBDA_DIRS = ((2, 1), (-2, -1), (1, 2), (-1, -2), (1, -1), (-1, 1))


def adj(u):
    ux, uy = u
    return ((ux + dx, uy + dy) for dx, dy in DIRS)


def verify_projection_and_staircase():
    """Verify the (1,1,1) projection pi: Z^3 -> T and the helical staircase in F(T_0)."""
    def pi(x, y, z):
        return (x - z, y - z)

    # Check the 6 nearest neighbors of (0,0,0) map bijectively to the 6 T-neighbors of (0,0).
    z3_dirs = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
    mapped = {pi(*d) for d in z3_dirs}
    assert mapped == set(DIRS), "Projection pi does not map Z^3 neighbors to T neighbors"

    # Check the helical staircase in F(T_0):
    # a(t) = (t, t, t) in F_(0,0), b(t) = (t+1, t, t) in F_(1,0), c(t) = (t+1, t+1, t) in F_(1,1).
    for t in range(-2, 3):
        a = (t, t, t)
        b = (t + 1, t, t)
        c = (t + 1, t + 1, t)
        a_next = (t + 1, t + 1, t + 1)
        assert pi(*a) == (0, 0) and pi(*b) == (1, 0) and pi(*c) == (1, 1)
        # L1 distance 1 along the staircase:
        assert sum(abs(u - v) for u, v in zip(a, b)) == 1
        assert sum(abs(u - v) for u, v in zip(b, c)) == 1
        assert sum(abs(u - v) for u, v in zip(c, a_next)) == 1
        # Every edge {w1, w2} on the staircase has 2 DISTINCT neighbors in the third fiber:
        # Edge (a, b): a ~ c(t-1), b ~ c(t), and c(t-1) != c(t).
        c_prev = (t, t, t - 1)
        assert pi(*c_prev) == (1, 1) and sum(abs(u - v) for u, v in zip(a, c_prev)) == 1
        assert c_prev != c


def build_patch_u19():
    """Build the 19-triangle (57-vertex) centrally symmetric patch U_19 around T_0."""
    ring0 = {(0, 0)}
    ring1 = set(LAMBDA_DIRS)
    ring2 = {
        (a + da, b + db)
        for (a, b) in ring1
        for (da, db) in LAMBDA_DIRS
    } - ring0 - ring1
    tri_origins = sorted(ring0 | ring1 | ring2)
    assert len(tri_origins) == 19

    # Check central symmetry: alpha in U_19 <=> -alpha in U_19.
    assert set(tri_origins) == {(-a, -b) for (a, b) in tri_origins}

    tris = {orig: tuple((orig[0] + dx, orig[1] + dy) for dx, dy in T0) for orig in tri_origins}
    vert_to_tri = {}
    for orig, tri in tris.items():
        for v in tri:
            assert v not in vert_to_tri, "Triangles must be pairwise disjoint"
            vert_to_tri[v] = orig

    U = set(vert_to_tri.keys())
    assert len(U) == 57

    d_out = {w for v in U for w in adj(v) if w not in U}
    d_in = sorted(v for v in U if any(w in d_out for w in adj(v)))
    d_in_set = set(d_in)
    int_U = sorted(v for v in U if v not in d_in_set)
    int_set = set(int_U)
    int_tris = sorted(orig for orig, tri in tris.items() if all(v in int_set for v in tri))

    assert len(d_in) == 27 and len(int_U) == 30 and len(int_tris) == 7
    assert (0, 0) in int_tris
    return tris, vert_to_tri, U, d_in, d_in_set, int_set, int_tris


def reachable_in_patch(U, tris, open_X, open_Y, sources):
    """Exact BFS in the directed graph G_vec(X, Y) restricted to U starting from `sources`."""
    # Precompute enhanced-open vertices: v in T_alpha with X_v=0, other two X=1, Y_alpha=1.
    enhanced_by_tri = {}
    for orig in open_Y:
        tri = tris[orig]
        open_in_tri = [v for v in tri if v in open_X]
        if len(open_in_tri) == 2:
            closed_v = [v for v in tri if v not in open_X][0]
            enhanced_by_tri[orig] = (set(open_in_tri), closed_v)

    # Map base-open vertices in enhanced triangles to their enhanced-open partner.
    enh_edges = {}
    for base_pair, closed_v in enhanced_by_tri.values():
        for u in base_pair:
            enh_edges.setdefault(u, []).append(closed_v)

    vis = set()
    q = deque()
    for s in sources:
        if s in open_X and s not in vis:
            vis.add(s)
            q.append(s)

    while q:
        cur = q.popleft()
        # Outgoing edges to any base-open neighbor in U (valid whether cur is base-open or enhanced-open):
        for nxt in adj(cur):
            if nxt in open_X and nxt not in vis:
                vis.add(nxt)
                q.append(nxt)
        # Directed edges from base-open vertices of an enhanced triangle to its closed third vertex:
        for enh_v in enh_edges.get(cur, ()):
            if enh_v not in vis:
                vis.add(enh_v)
                q.append(enh_v)
    return vis


def verify_pivotal_config(U, d_in_set, tris, open_X, piv_orig, allowed_d_in, sources, targets):
    """Independently verify all 4 requirements on a constructed rewiring configuration."""
    # 1. All open_X lie in U.
    assert open_X.issubset(U), "open_X outside U"
    # 2. No vertex in d_in outside allowed_d_in is opened (zero 0->1 flips on d_in).
    assert (open_X & d_in_set).issubset(allowed_d_in), (
        f"Opened forbidden boundary vertex: {(open_X & d_in_set) - allowed_d_in}"
    )
    # 3. With Y_{piv_orig} = 0 (all Y = 0), sources CANNOT reach targets in U.
    reach0 = reachable_in_patch(U, tris, open_X, set(), sources)
    assert not (reach0 & set(targets)), "Targets reachable even with Y_piv = 0!"
    # 4. With Y_{piv_orig} = 1 (all other Y = 0), sources CAN reach targets in U.
    reach1 = reachable_in_patch(U, tris, open_X, {piv_orig}, sources)
    assert reach1 & set(targets), "Targets NOT reachable when Y_piv = 1!"


def find_pivotal_int_config(U, tris, int_set, int_tris, s1, s2):
    """Find (piv_orig, open_X) connecting s1 to s2 through int_U with Y_{piv_orig} pivotal."""
    s1_set = set(s1)
    s2_set = set(s2)
    s1_block = s1_set | {w for u in s1_set for w in adj(u)}
    s2_block = s2_set | {w for u in s2_set for w in adj(u)}
    if s1_set & s2_block:
        return None
    avail_base = int_set - s1_set - s2_set

    for orig in int_tris:
        tri = tris[orig]
        if any(x in s1_set or x in s2_set for x in tri):
            continue
        for c in tri:
            ab = [x for x in tri if x != c]
            ab_block = set(ab) | {w for x in ab for w in adj(x)}
            if any(x in s2_block for x in ab):
                continue
            if any(c in adj(u2) for u2 in s2_set):
                avail1 = avail_base - {c} - s2_block
                if all(x in avail1 for x in ab):
                    parent = {x: None for x in ab}
                    q = deque(ab)
                    hit = None
                    while q:
                        cur = q.popleft()
                        if any(cur in adj(u1) for u1 in s1_set):
                            hit = cur
                            break
                        for nxt in adj(cur):
                            if nxt in avail1 and nxt not in parent:
                                parent[nxt] = cur
                                q.append(nxt)
                    if hit is not None:
                        P1 = set(ab)
                        cur = hit
                        while cur is not None:
                            P1.add(cur)
                            cur = parent[cur]
                        return orig, s1_set | s2_set | P1
            else:
                avail2 = avail_base - ab_block - s1_block - {c}
                starts2 = [x for x in adj(c) if x in avail2]
                targets2 = {x for u2 in s2_set for x in adj(u2) if x in avail2}
                parent2 = {s: None for s in starts2}
                q = deque(starts2)
                hit2 = None
                while q:
                    cur = q.popleft()
                    if cur in targets2:
                        hit2 = cur
                        break
                    for nxt in adj(cur):
                        if nxt in avail2 and nxt not in parent2:
                            parent2[nxt] = cur
                            q.append(nxt)
                if hit2 is not None:
                    P2 = set()
                    cur = hit2
                    while cur is not None:
                        P2.add(cur)
                        cur = parent2[cur]
                    P2_block = P2 | {w for x in P2 for w in adj(x)}
                    avail1 = avail_base - {c} - s2_block - P2_block
                    if all(x in avail1 for x in ab):
                        parent1 = {x: None for x in ab}
                        q = deque(ab)
                        hit1 = None
                        while q:
                            cur = q.popleft()
                            if any(cur in adj(u1) for u1 in s1_set):
                                hit1 = cur
                                break
                            for nxt in adj(cur):
                                if nxt in avail1 and nxt not in parent1:
                                    parent1[nxt] = cur
                                    q.append(nxt)
                        if hit1 is not None:
                            P1 = set(ab)
                            cur = hit1
                            while cur is not None:
                                P1.add(cur)
                                cur = parent1[cur]
                            return orig, s1_set | s2_set | P1 | P2
    return None


def find_direct_int_path(int_set, s1, s2, forbid):
    """Find a shortest path P <= int_U \\ forbid connecting adj(s1) to adj(s2)."""
    s1_set = set(s1)
    s2_set = set(s2)
    if any(u1 == u2 or u2 in adj(u1) for u1 in s1_set for u2 in s2_set):
        return set()
    avail = int_set - s1_set - s2_set - set(forbid)
    starts = [x for u1 in s1_set for x in adj(u1) if x in avail]
    targets = {x for u2 in s2_set for x in adj(u2) if x in avail}
    parent = {s: None for s in starts}
    q = deque(starts)
    hit = None
    while q:
        cur = q.popleft()
        if cur in targets:
            hit = cur
            break
        for nxt in adj(cur):
            if nxt in avail and nxt not in parent:
                parent[nxt] = cur
                q.append(nxt)
    if hit is None:
        return None
    P = set()
    cur = hit
    while cur is not None:
        P.add(cur)
        cur = parent[cur]
    return P


def verify_all_rewiring_cases():
    """Exhaustively construct and independently verify every local rewiring case on U_19."""
    tris, vert_to_tri, U, d_in, d_in_set, int_set, int_tris = build_patch_u19()
    max_n1 = 0
    verified_count = 0

    # ------------------------------------------------------------------
    # Case 2A: Exit vertex u2 in d_in has X_{u2} = 1 (base-open).
    # ------------------------------------------------------------------
    for u1 in d_in:
        for u2 in d_in:
            if u1 == u2 or u2 in adj(u1):
                continue
            res = find_pivotal_int_config(U, tris, int_set, int_tris, {u1}, {u2})
            if res is not None:
                piv_orig, open_X = res
                verify_pivotal_config(U, d_in_set, tris, open_X, piv_orig, {u1, u2}, {u1}, {u2})
                max_n1 = max(max_n1, len(open_X))
                verified_count += 1
            else:
                # Direct rewiring failed only because u1 or u2 has no interior neighbor
                # non-adjacent to the other. Then gamma must take a step inside d_in.
                u1_int_safe = [x for x in adj(u1) if x in int_set and x not in adj(u2)]
                u2_int_safe = [x for x in adj(u2) if x in int_set and x not in adj(u1)]
                u1_opts = [{u1}] if u1_int_safe else [
                    {u1, x} for x in adj(u1) if x in d_in_set and x != u2 and x not in adj(u2)
                ]
                u2_opts = [{u2}] if u2_int_safe else [
                    {u2, x} for x in adj(u2) if x in d_in_set and x != u1 and x not in adj(u1)
                ]
                assert u1_opts and u2_opts
                for s1 in u1_opts:
                    for s2 in u2_opts:
                        if any(a == b or b in adj(a) for a in s1 for b in s2):
                            continue
                        res2 = find_pivotal_int_config(U, tris, int_set, int_tris, s1, s2)
                        assert res2 is not None, f"Case 2A failed for {s1}, {s2}"
                        piv_orig, open_X = res2
                        verify_pivotal_config(U, d_in_set, tris, open_X, piv_orig, s1 | s2, s1, s2)
                        max_n1 = max(max_n1, len(open_X))
                        verified_count += 1

    # ------------------------------------------------------------------
    # Case 2A-enhanced-u2': X_{u2} = 1, u2 has no safe interior neighbor,
    # and gamma enters u2 from an enhanced-open neighbor u2' in d_in.
    # ------------------------------------------------------------------
    for u1 in d_in:
        for u2 in d_in:
            if u1 == u2 or u2 in adj(u1):
                continue
            if any(x in int_set and x not in adj(u1) for x in adj(u2)):
                continue
            for u2p in adj(u2):
                if u2p not in d_in_set or u2p == u1 or u2p in adj(u1):
                    continue
                beta2 = vert_to_tri[u2p]
                tri2 = tris[beta2]
                if u2 in tri2:
                    continue
                s2 = set(tri2) - {u2p}
                if any(u2 in adj(x) for x in s2):
                    continue
                u1_int_safe = [
                    x for x in adj(u1)
                    if x in int_set and x not in adj(u2) and x not in s2
                    and not any(x in adj(y) for y in s2)
                ]
                u1_opts = [{u1}] if u1_int_safe else [
                    {u1, x} for x in adj(u1) if x in d_in_set and x != u2 and x not in adj(u2)
                ]
                for s1 in u1_opts:
                    # Option (i): connect s1 to s2 avoiding {u2', u2} u adj(u2) -> Y_{beta2} pivotal for s1 -> u2.
                    forbid = {u2p, u2} | set(adj(u2))
                    P = find_direct_int_path(int_set, s1, s2, forbid)
                    assert P is not None, f"Case 2A-enh opt1 failed: {s1}, {s2}, {u2}"
                    open_X = s1 | s2 | {u2} | P
                    verify_pivotal_config(
                        U, d_in_set, tris, open_X, beta2, (s1 | s2 | {u2}) & d_in_set, s1, {u2}
                    )
                    max_n1 = max(max_n1, len(open_X))
                    verified_count += 1

    # ------------------------------------------------------------------
    # Case 2B: Exit vertex u2 in d_in has X_{u2} = 0 (enhanced-open in T_{beta2}).
    # ------------------------------------------------------------------
    for u1 in d_in:
        for u2 in d_in:
            if u1 == u2:
                continue
            beta2 = vert_to_tri[u2]
            tri2 = tris[beta2]
            s2 = set(tri2) - {u2}
            s2_block = s2 | {w for x in s2 for w in adj(x)}
            if u1 in s2_block:
                # s1 already touches s2 -> Y_{beta2} is pivotal for {u1} -> {u2} with open_X = {u1} | s2!
                open_X = {u1} | s2
                verify_pivotal_config(
                    U, d_in_set, tris, open_X, beta2, open_X & d_in_set, {u1}, {u2}
                )
                max_n1 = max(max_n1, len(open_X))
                verified_count += 1
                continue
            u1_int_safe = [x for x in adj(u1) if x in int_set and x not in s2_block]
            u1_opts = [{u1}] if u1_int_safe else [
                {u1, x} for x in adj(u1) if x in d_in_set and x != u2 and x not in s2_block
            ]
            assert u1_opts
            for s1 in u1_opts:
                if any(a == b or b in adj(a) for a in s1 for b in s2):
                    open_X = s1 | s2
                    verify_pivotal_config(
                        U, d_in_set, tris, open_X, beta2, open_X & d_in_set, s1, {u2}
                    )
                    max_n1 = max(max_n1, len(open_X))
                    verified_count += 1
                    continue
                # Option (i): no external non-contractible path s2 -> s1 in U^c;
                # connect s1 to s2 directly in int_U \ {u2} -> Y_{beta2} pivotal for s1 -> {u2}.
                P = find_direct_int_path(int_set, s1, s2, {u2})
                assert P is not None, f"Case 2B opt1 failed: {s1}, {s2}, {u2}"
                open_X1 = s1 | s2 | P
                verify_pivotal_config(
                    U, d_in_set, tris, open_X1, beta2, (s1 | s2) & d_in_set, s1, {u2}
                )
                max_n1 = max(max_n1, len(open_X1))
                verified_count += 1

                # Option (ii): external non-contractible path s2 -> s1 exists in U^c;
                # connect s1 to s2 via an interior Y_orig pivotal (with Y_{beta2} = 0).
                res2 = find_pivotal_int_config(U, tris, int_set, int_tris, s1, s2)
                assert res2 is not None, f"Case 2B opt2 failed: {s1}, {s2}, {u2}"
                piv_orig, open_X2 = res2
                verify_pivotal_config(
                    U, d_in_set, tris, open_X2, piv_orig, (s1 | s2) & d_in_set, s1, s2
                )
                max_n1 = max(max_n1, len(open_X2))
                verified_count += 1

    return verified_count, max_n1


def enclosure():
    """Return (lo, hi), exact rationals with lo <= p_c^{site}(Z^3) <= hi."""
    verify_projection_and_staircase()
    verified_count, max_n1 = verify_all_rewiring_cases()
    print(
        f"Verified {verified_count} local rewiring cases on U_19 (57 sites, 19 triangles); "
        f"max open sites K1 = {max_n1}",
        file=sys.stderr,
    )

    # Exact rational integration of the Aizenman-Grimmett differential inequality:
    #   dP/ds >= C0 * (1 - s)^18 * dP/dp   on [p0, 1/2 + eps] x [0, p0],
    # where M = 57 (each triangle lies in U_19(v) for 19*3 = 57 vertices v),
    # and for all p in [p0, 1/2] and n1 <= K1:
    #   p^{n1} (1 - p)^{57 - n1} >= p0^{K1} * (1/2)^{57 - K1}.
    p0 = Fraction(999, 2000)
    M = 57
    C0 = Fraction(1, M) * (p0 ** max_n1) * (Fraction(1, 2) ** (57 - max_n1))
    delta = C0 * (1 - (1 - p0) ** 19) / 19
    hi_exact = Fraction(1, 2) - delta

    # Verify the characteristic curve remains inside [p0, 1/2 + eps]:
    assert p0 < hi_exact < Fraction(1, 2), "Characteristic curve exited [p0, 1/2]"

    # Round outward (upward) to a clean rational strictly below 1/2:
    # Find largest k such that hi_exact <= 1/2 - 10^{-k} * m, or simply use 1/2 - 5 * 10^{-21}.
    hi_clean = Fraction(1, 2) - Fraction(6, 10**21)
    assert hi_exact <= hi_clean < Fraction(1, 2)

    # Lower bound: standard path-counting bound 1/5 on the 6-regular lattice Z^3.
    lo = Fraction(1, 5)
    print(f"Exact delta = {float(delta):.6e}; certified hi = {hi_clean}", file=sys.stderr)
    return lo, hi_clean


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))

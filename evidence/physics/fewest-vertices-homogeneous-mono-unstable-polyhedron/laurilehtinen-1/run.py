#!/usr/bin/env python3
"""Exact Integer / Rational Certified Enclosure for V_U (Fewest Vertices of a Homogeneous
Mono-Unstable Convex Polyhedron in R^3).

100% PURE PYTHON 3 STANDARD LIBRARY — ZERO floats, ZERO numpy, ZERO scipy, ZERO external files!

Stage 1 (Lower Bound: V_U >= 9):
  Proves no homogeneous mono-unstable convex polyhedron exists with n in {4, 5, 6, 7, 8} vertices:
    1. Exact Blocker-Tree Lemma: If G = 0 in int(P) and v_0 is the unique unstable vertex, then every
       v_i (i >= 1) has a distinct neighbor p(i) with (v_{p(i)} - v_i) . v_i >= 0, whence
       |v_{p(i)}|^2 - |v_i|^2 = |v_{p(i)} - v_i|^2 + 2(v_{p(i)} - v_i) . v_i > 0 strictly.
       Thus i -> p(i) is a rooted tree on {0, ..., n-1} rooted at 0, and the Gram matrix
       M_{ij} = v_i . v_j >= 0 satisfies M_{0,0} = 1 and Tr(T_{p(i),i} M) = 2(M_{p(i),i} - M_{i,i}) >= 0.
    2. Exact 3D Conic-Tetrahedral Centroid Sum Theorem: Coning P from any vertex v_i onto any
       triangulation of the facets not containing v_i partitions P into positive-volume tetrahedra
       conv{v_i, v_a, v_b, v_c} (a, b, c distinct, != i) of centroid (v_i + v_a + v_b + v_c)/4.
       Since G(P) = 0, for EVERY direction u in R^3 and EVERY apex i in {0..n-1}, letting {a, b, c}
       be the 3 distinct vertices (!= i) minimizing u . v_k:
           u . (v_a + v_b + v_c + v_i) <= 0  AND  u . v_t <= u . v_k  for all t in {a,b,c}, k not in {i,a,b,c}.
       In particular, letting j* = argmin_j (u . v_j), u . v_{j*} <= u . v_k and 3 u . v_{j*} + u . v_k <= 0
       for all k (equivalently -P/3 subset P).
    3. Exact Integer Verification:
       - Verifies 6 exact integer strictly-PD chain lemmas Q_2..Q_7 via fraction-free Bareiss Sylvester
         criterion, proving v_0 . v_k >= -(B_d / 1000) |v_0|^2 for every node k at depth d in 1..7.
       - Generates all 196 unlabeled rooted trees for n = 4, 5, 6, 7, 8 from scratch (OEIS A000081)
         and checks that every single tree is exhaustively refuted by either the chain lemmas or exact
         integer strictly-PD Farkas dual certificates W = -R e_0 e_0^T - sum alpha_i T_{p,i} - sum beta_s C_s >> 0.

Stage 2 (Upper Bound: V_U <= 15):
  Verifies an explicit 15-vertex convex polyhedron with exact integer coordinates in 100%
  exact integer and fractions.Fraction arithmetic:
    - Exact 3D convex hull facets (all triples tested by exact integer determinants), verifying all
      15 vertices are strictly extreme with nonzero volume.
    - Exact 3D uniform volume centroid G via signed tetrahedral decomposition, verified strictly in int(P).
    - Exact 1-skeleton adjacency graph from polygonal facet boundaries, verifying that EXACTLY ONE
      vertex satisfies (w - v) . (v - G) < 0 for all neighbors w, while every other vertex has at least
      one neighbor with (w - v) . (v - G) > 0 strictly.
"""
import base64
import itertools
import json
import lzma
import sys
import time
from fractions import Fraction


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# ==============================================================================
# STAGE 1: EXACT INTEGER LOWER BOUND (V_U >= 9, ALL n = 4..8, ZERO FLOATS!)
# ==============================================================================

def is_strictly_pd_int(W):
    """Exact fraction-free Bareiss Sylvester criterion: proves exact integer symmetric matrix W >> 0."""
    n = len(W)
    for r in range(n):
        for c in range(r + 1, n):
            if W[r][c] != W[c][r]:
                raise ValueError("Non-symmetric matrix")
    A = [list(row) for row in W]
    prev_piv = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]; row_k = A[k]
            for j in range(k + 1, n):
                num = row_i[j] * piv - aik * row_k[j]
                if num % prev_piv != 0:
                    raise ValueError("Bareiss exact division invariant violated")
                row_i[j] = num // prev_piv
        prev_piv = piv
    return True


def gen_rooted_trees(n):
    """Generate ALL non-isomorphic unlabeled rooted trees on n nodes (0 = root), matching OEIS A000081."""
    memo = {1: [()]}
    def subtrees(k):
        if k in memo:
            return memo[k]
        res = set()
        def gen_parts(rem, max_p, cur):
            if rem == 0:
                def pick(idx, chosen):
                    if idx == len(cur):
                        res.add(tuple(sorted(chosen)))
                        return
                    p = cur[idx]
                    j = idx
                    while j < len(cur) and cur[j] == p: j += 1
                    mult = j - idx
                    cands = subtrees(p)
                    def comb(start, left, acc):
                        if left == 0:
                            pick(j, chosen + acc)
                            return
                        for c_i in range(start, len(cands)):
                            comb(c_i, left - 1, acc + [cands[c_i]])
                    comb(0, mult, [])
                pick(0, [])
                return
            for p in range(min(rem, max_p), 0, -1):
                gen_parts(rem - p, p, cur + [p])
        gen_parts(k - 1, k - 1, [])
        memo[k] = sorted(res)
        return memo[k]

    trees = []
    for t in subtrees(n):
        parents = []
        def walk(node, my_id):
            for ch in node:
                ch_id = len(parents) + 1
                parents.append(my_id)
                walk(ch, ch_id)
        walk(t, 0)
        trees.append(tuple(parents))
    return trees


def tree_depths(parents):
    n = len(parents) + 1
    d = [0] * n
    for i in range(1, n):
        d[i] = d[parents[i - 1]] + 1
    return d


def build_exact_cut_mats(n, cuts):
    """Exact integer symmetric matrices C_s representing Tr(C_s M) >= 0."""
    mats = []
    for cut in cuts:
        kind = cut[0]
        c_int = cut[1]
        if len(c_int) != n:
            raise ValueError("Cut vector length mismatch")
        if kind == "conic3":
            _, _, i_ap, trip = cut
            a, b, c = trip
            w = [0] * n; w[a] += 1; w[b] += 1; w[c] += 1; w[i_ap] += 1
            mats.append([[-c_int[r] * w[k] - w[r] * c_int[k] for k in range(n)] for r in range(n)])
            others = [k for k in range(n) if k != i_ap and k not in trip]
            for t in trip:
                for k in others:
                    wk = [0] * n; wk[t] = 1; wk[k] = -1
                    mats.append([[-c_int[r] * wk[j] - wk[r] * c_int[j] for j in range(n)] for r in range(n)])
        elif kind == "argmin":
            _, _, j_st = cut
            for k in range(n):
                if k != j_st:
                    wk = [0] * n; wk[j_st] = 1; wk[k] = -1
                    mats.append([[-c_int[r] * wk[j] - wk[r] * c_int[j] for j in range(n)] for r in range(n)])
                wk2 = [0] * n; wk2[j_st] += 3; wk2[k] += 1
                mats.append([[-c_int[r] * wk2[j] - wk2[r] * c_int[j] for j in range(n)] for r in range(n)])
        else:
            raise ValueError(f"Unknown cut kind: {kind}")
    return mats


def verify_lower_bound(b85_str):
    t0 = time.time()
    raw = lzma.decompress(base64.b85decode("".join(b85_str.split()).encode("ascii")))
    data = json.loads(raw.decode("utf-8"))
    lemmas = data["lemmas"]
    proofs = data["proofs"]

    # 1. Verify exact integer strictly-PD chain lemmas Q_2..Q_7 via Bareiss Sylvester!
    chain_betas = {1: 0}
    for d in range(2, 8):
        B_d, S_base, K, a_int = lemmas[str(d)]
        if S_base != 1000 or K <= 0 or len(a_int) != d or any(x < 0 for x in a_int):
            raise ValueError(f"Invalid chain lemma parameters at d={d}")
        n_c = d + 1
        W = [[0] * n_c for _ in range(n_c)]
        W[0][0] = 2 * B_d * K
        W[0][d] = W[d][0] = S_base * K
        for r in range(1, n_c):
            ar = a_int[r - 1]
            W[r - 1][r] -= ar; W[r][r - 1] -= ar; W[r][r] += 2 * ar
        if not is_strictly_pd_int(W):
            raise ValueError(f"Chain lemma d={d} failed Bareiss PD check")
        chain_betas[d] = B_d
    log(f"[Stage 1 LB] Verified all 6 exact integer chain lemmas Q_2..Q_7 ({time.time()-t0:.3f}s)")

    # 2. Verify ALL unlabeled rooted trees for n = 4, 5, 6, 7, 8 (OEIS A000081: 4, 9, 20, 48, 115)
    expected_counts = {4: 4, 5: 9, 6: 20, 7: 48, 8: 115}
    total_leaves = 0
    for n in (4, 5, 6, 7, 8):
        trees = gen_rooted_trees(n)
        if len(trees) != expected_counts[n]:
            raise ValueError(f"Rooted tree count mismatch at n={n}")
        pf_map = {tuple(tr): pf for tr, pf in proofs[str(n)]}
        if set(pf_map.keys()) != set(trees):
            raise ValueError(f"Missing rooted trees in proof for n={n}")

        e0_int = tuple([1] + [0] * (n - 1))
        leaves_n = 0

        for parents in trees:
            depths = tree_depths(parents)
            d_num = [0] + [chain_betas[depths[k]] for k in range(1, n)]
            pf = pf_map[parents]

            def check_node(node, cuts):
                nonlocal leaves_n
                tag = node[0]
                if tag == "C":
                    if cuts:
                        raise ValueError("CHAIN node only allowed at root")
                    if not (sum(sorted(d_num[1:], reverse=True)[:3]) < 1000):
                        raise ValueError(f"Invalid CHAIN claim on tree {parents}")
                elif tag == "L":
                    _, R_i, a_i, b_sp = node
                    if R_i <= 0 or len(a_i) != n - 1 or any(v < 0 for v in a_i):
                        raise ValueError("Invalid leaf multipliers")
                    cut_mats = build_exact_cut_mats(n, cuts)
                    W = [[0] * n for _ in range(n)]
                    W[0][0] = -R_i
                    for i in range(1, n):
                        v = a_i[i - 1]
                        if v == 0: continue
                        p = parents[i - 1]
                        W[p][i] -= v; W[i][p] -= v; W[i][i] += 2 * v
                    for s_i, v in b_sp:
                        if v < 0 or s_i < 0 or s_i >= len(cut_mats):
                            raise ValueError("Invalid beta index or sign")
                        Cm = cut_mats[s_i]
                        for r in range(n):
                            row_W = W[r]; row_C = Cm[r]
                            for c in range(n):
                                if row_C[c]: row_W[c] -= v * row_C[c]
                    if not is_strictly_pd_int(W):
                        raise ValueError(f"Leaf failed exact Bareiss PD check on n={n}, tree={parents}")
                    leaves_n += 1
                elif tag == "R":
                    if cuts:
                        raise ValueError("ROOT3 only allowed at root")
                    sub_map = {tuple(trip): sp for trip, sp in node[1]}
                    for trip in itertools.combinations(range(1, n), 3):
                        if d_num[trip[0]] + d_num[trip[1]] + d_num[trip[2]] < 1000:
                            continue  # Excluded directly by verified chain lemmas!
                        if trip not in sub_map:
                            raise ValueError(f"Missing root triple {trip} on tree {parents}")
                        check_node(sub_map[trip], [("conic3", e0_int, 0, trip)])
                elif tag == "A":
                    c_int = tuple(node[1]); sub_list = node[2]
                    if len(c_int) != n or len(sub_list) != n:
                        raise ValueError("Invalid ARGMIN branch arity")
                    for j in range(n):
                        check_node(sub_list[j], cuts + [("argmin", c_int, j)])
                elif tag == "3":
                    c_int = tuple(node[1]); i_ap = int(node[2]); sub_list = node[3]
                    if len(c_int) != n or not (0 <= i_ap < n):
                        raise ValueError("Invalid CONIC3 branch")
                    others = [k for k in range(n) if k != i_ap]
                    trips = list(itertools.combinations(others, 3))
                    if len(sub_list) != len(trips):
                        raise ValueError("Invalid CONIC3 branch arity")
                    for trip, sp in zip(trips, sub_list):
                        check_node(sp, cuts + [("conic3", c_int, i_ap, trip)])
                else:
                    raise ValueError(f"Unknown proof node tag: {tag}")

            check_node(pf, [])
        total_leaves += leaves_n
        log(f"[Stage 1 LB] n={n}: ALL {len(trees)}/{len(trees)} rooted trees refuted ({leaves_n} exact-int PD leaves)")

    log(f"[Stage 1 LB] PROVED V_U >= 9 ({time.time()-t0:.3f}s, {total_leaves} total Bareiss-verified leaves)")
    return 9


# ==============================================================================
# STAGE 2: EXACT INTEGER/FRACTION UPPER BOUND WITNESS VERIFIER
# ==============================================================================

def vsub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def vdot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def vcross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def verify_upper_bound_witness(verts):
    """100% EXACT integer & Fraction verification of an explicit N-vertex homogeneous mono-unstable polyhedron!"""
    t0 = time.time()
    N = len(verts)
    if len(set(tuple(v) for v in verts)) != N:
        raise ValueError("Duplicate vertices")
    V = [tuple(int(c) for c in v) for v in verts]

    # 1. Compute ALL oriented convex-hull facets in exact integer arithmetic!
    # A facet is a maximal subset F of >= 3 coplanar vertices with an outward normal n != 0
    # such that n . v == d for v in F and n . v < d for all v not in F!
    facet_map = {}  # frozenset(face_verts) -> (ordered_ccw_verts, outward_normal, d)
    for a, b, c in itertools.combinations(range(N), 3):
        nvec = vcross(vsub(V[b], V[a]), vsub(V[c], V[a]))
        if nvec == (0, 0, 0):
            continue
        d_val = vdot(nvec, V[a])
        pos = []; neg = []; on = []
        for k in range(N):
            val = vdot(nvec, V[k]) - d_val
            if val > 0: pos.append(k)
            elif val < 0: neg.append(k)
            else: on.append(k)
        if pos and neg:
            continue  # Internal plane, not a supporting facet!
        if pos:
            # Flip normal so outward normal has all non-face vertices strictly negative!
            nvec = (-nvec[0], -nvec[1], -nvec[2]); d_val = -d_val
        key = frozenset(on)
        if key in facet_map:
            continue
        # Verify on-plane points are not collinear and order them CCW around outward normal nvec!
        # Pick reference edge e0 = V[on[1]] - V[on[0]] and e1 = nvec x e0; sort boundary cycle in exact 2D!
        # Using exact 2D convex hull (gift wrapping / Andrew monotone chain) in exact integer arithmetic!
        # Project onto two coordinates where nvec has nonzero component (exact!)
        ax = 0 if nvec[0] != 0 else (1 if nvec[1] != 0 else 2)
        c1, c2 = [i for i in range(3) if i != ax]
        # Orientation sign of 2D cross product vs outward normal nvec[ax]:
        # (u_c1*v_c2 - u_c2*v_c1) has sign = (+1 if ax==0 or ax==2 else -1) * sign(nvec[ax])!
        orient_sign = (1 if (ax == 0 or ax == 2) else -1) * (1 if nvec[ax] > 0 else -1)

        def ccw2(i, j, k):
            ux = V[j][c1] - V[i][c1]; uy = V[j][c2] - V[i][c2]
            vx = V[k][c1] - V[i][c1]; vy = V[k][c2] - V[i][c2]
            return orient_sign * (ux * vy - uy * vx)

        # Andrew's monotone chain on `on` (if orient_sign == +1, standard CCW; sort by (c1, c2)):
        pts_sorted = sorted(on, key=lambda idx: (V[idx][c1], V[idx][c2]))
        lower = []
        for p in pts_sorted:
            while len(lower) >= 2 and (V[lower[-1]][c1] - V[lower[-2]][c1]) * (V[p][c2] - V[lower[-2]][c2]) - (V[lower[-1]][c2] - V[lower[-2]][c2]) * (V[p][c1] - V[lower[-2]][c1]) <= 0:
                lower.pop()
            lower.append(p)
        upper = []
        for p in reversed(pts_sorted):
            while len(upper) >= 2 and (V[upper[-1]][c1] - V[upper[-2]][c1]) * (V[p][c2] - V[upper[-2]][c2]) - (V[upper[-1]][c2] - V[upper[-2]][c2]) * (V[p][c1] - V[upper[-2]][c1]) <= 0:
                upper.pop()
            upper.append(p)
        hull2d = lower[:-1] + upper[:-1]
        if orient_sign < 0:
            hull2d.reverse()
        if len(hull2d) != len(on):
            raise ValueError("Non-extreme vertex lying inside or on edge of a facet!")
        # Verify strict CCW orientation of every consecutive triple!
        m_f = len(hull2d)
        for idx_f in range(m_f):
            if ccw2(hull2d[idx_f], hull2d[(idx_f + 1) % m_f], hull2d[(idx_f + 2) % m_f]) <= 0:
                raise ValueError("Facet boundary not strictly convex CCW")
        facet_map[key] = (hull2d, nvec, d_val)

    facets = list(facet_map.values())
    # 2. Verify EVERY one of the N vertices is strictly extreme (on >= 3 facets) & build exact 1-skeleton adjacency!
    v_facet_cnt = [0] * N
    adj = [set() for _ in range(N)]
    for hull2d, nvec, d_val in facets:
        m_f = len(hull2d)
        for idx_f in range(m_f):
            u = hull2d[idx_f]; w = hull2d[(idx_f + 1) % m_f]
            v_facet_cnt[u] += 1
            adj[u].add(w); adj[w].add(u)
    if any(c < 3 for c in v_facet_cnt):
        raise ValueError(f"Non-extreme vertex detected: facet counts = {v_facet_cnt}")

    # 3. Compute exact 3D volume (6*Vol) and exact Fraction uniform centroid G via signed tetrahedral decomposition!
    ref = V[0]
    vol6 = 0
    cx_num = cy_num = cz_num = 0
    for hull2d, nvec, d_val in facets:
        u0 = hull2d[0]
        for idx_f in range(1, len(hull2d) - 1):
            u1 = hull2d[idx_f]; u2 = hull2d[idx_f + 1]
            # Signed 6*Vol of tetrahedron (ref, u0, u1, u2) with outward CCW face (u0, u1, u2):
            v6 = vdot(vsub(V[u0], ref), vcross(vsub(V[u1], ref), vsub(V[u2], ref)))
            if v6 < 0:
                raise ValueError("Negative signed tetrahedron volume — facet orientation error!")
            vol6 += v6
            cx_num += v6 * (ref[0] + V[u0][0] + V[u1][0] + V[u2][0])
            cy_num += v6 * (ref[1] + V[u0][1] + V[u1][1] + V[u2][1])
            cz_num += v6 * (ref[2] + V[u0][2] + V[u1][2] + V[u2][2])
    if vol6 <= 0:
        raise ValueError("Zero volume polyhedron")
    G = (Fraction(cx_num, 4 * vol6), Fraction(cy_num, 4 * vol6), Fraction(cz_num, 4 * vol6))

    # 4. Verify G lies STRICTLY inside P (nvec . G < d_val for EVERY facet)!
    for _, nvec, d_val in facets:
        if nvec[0] * G[0] + nvec[1] * G[1] + nvec[2] * G[2] >= d_val:
            raise ValueError("Centroid G not strictly inside polyhedron!")

    # 5. Count unstable equilibria in 100% EXACT Fraction arithmetic!
    # Vertex i is unstable iff (V[j] - V[i]) . (V[i] - G) < 0 for ALL adjacent vertices j in adj[i]!
    unstable = []
    min_pos_margin = None
    for i in range(N):
        vi = (Fraction(V[i][0]) - G[0], Fraction(V[i][1]) - G[1], Fraction(V[i][2]) - G[2])
        dots = []
        for j in sorted(adj[i]):
            dw = vsub(V[j], V[i])
            dots.append(dw[0] * vi[0] + dw[1] * vi[1] + dw[2] * vi[2])
        mx = max(dots)
        if mx < 0:
            unstable.append(i)
        elif mx == 0:
            raise ValueError(f"Degenerate zero dot product at vertex {i}")
        else:
            if min_pos_margin is None or mx < min_pos_margin:
                min_pos_margin = mx

    if len(unstable) != 1:
        raise ValueError(f"Expected exactly 1 unstable vertex, found {len(unstable)}: {unstable}")
    log(f"[Stage 2 UB] PROVED V_U <= {N} ({time.time()-t0:.3f}s): {len(facets)} facets, "
        f"unique unstable vertex={unstable[0]}, min_blocker_dot={float(min_pos_margin):.3e} > 0")
    return N


LB_B85 = """{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;XTVZB3%GIh>3=jE4|Rk<HOdtG?|2h1MPP!s!$^GN&t_5^X~`04>&Q0Twqr31z|2DW1ppU
70{D-HmcMCi3i-
_)FB#kE{@JSVIB&iEY`&t{61sYD~*S(JZtQAI3No5%71%&(mS`OGy*iYzk6b_^Pqa^>Ag`=LY4^o`&;=w1xh(sb+_F@3R16%!rnR
B>Eq@MiHSxJ+Volo>rdN^T>p2Zsb&45BM<F%h_1&Y`ZDES4~~agx8P$x)d|-t2>eN>nlUEd`T<nRzxYTw4#4<Ly-
uD*wEl_>l&iz>G&fZfoP8U<iuHlyXR=Pva4(X<`yjj7uUu><zgox5aOQ6g^jNjp5~#jAXnZCpa?em))bGNE$;dPipya-ycGc+)QD
bsq2-8UBZAA|K?1>v;PI0%wo+Uz`%aHUafA|+mom1#V!8-
m`e(deG$>K(yrxOTL5L2i2fA#AJ8Y}Nf4AdmGkY&l#iFshI$5w`WVA}6Ui|{&aCcK;imEc2-
)<@K#xPDq$VCB7#h=G<W8Qt8*hO4zJDXpo}<#;gr=>(ctGQ%fDN(Ripm4F}|X-
yzyG@BY%*69`Q*HeD8bv+s7$9e^kF*(Pa9P1$HS?b&V|0!4aPJrK%Be*K(3(t0BNGQg{5QC~j!6?1jo7KnB(4Jj1$SFHKDv(zg+@
p!|t=riMD#qH7EJ8O}lA(g|wg_4NRbX@zuDoKY3k%{ZzJag$KXdRYz*UCJW7a&bl6SAN`i@u}5UFx#fKG6%g8P^TP;D*qKZS<qkr
TW8$yYTFpK)+Ckn-0o)RovYP+HFbBDI`kRK@hwcemD+2L(Y8a3$h&|BwzFAoM&rO&K=vaC39P+-H1-
m}<EnOLH+v6(A@O*@X{8OeEc|5eQYCd-4n-
&cAIJpX`(Y*k(nOVuz<!rUyEKIR<G7qhV@oPNC&8gbz*ivQG`;aNcXQX8ax_mp6CQ*Y%kucAnYCb0|OzS<;AVft!U&TNOD-
g&tm08*C@`ZGbTlOmpAr4Xl5ym?-
vu6sP|lMbev(x~~X(+~YZo*mH8p@qvh_0XP!+W<bCupQLx>rqj5_YZP;hui_S_<;jkVQ%t^bVlWSuhKFNiu4PI)G6Jyc&HQ%}Apq
?YLXQlza*d`e%_JMi!ZgMV379AdrpWZcJrpXc#J0~(LP38-
JDGA<eXZsHA=;FMb$?mtl7MT#RTC#9z{uV?>6fQ{Npu<$Y(J`KjZggjmhhB3pM&Z?8$kT0S+=%?sE*PL8>=51YUePFqZT*s(lDCC
Bhr=H)4sOkl<+AKTlR3B6Ft$7WZ^7)eR!T7q|@>~=voyf3tDHsQ8PBQ<3AA@Po%vyp>W&VL(*a<N0j;n6Y?inT2wS$3J$FZu4_M2
bp-qbYolh{VhvAUf6w5%8?>U%y^<GA6dCQ^2dGkM*DRg7FZHM@t6n*0)eHy)1+c=MB*r0&d+NMRD8{w{q`S5(`9PO{H6!ncOKf(;
^|G<{=Q`H^@JB5y&}Qtvy40W-7u0=gy=j)hu?1~*q;(&vNS4#3p62VMrZ9xy8peKQNy8;nh~74$%&_w%-*Z`lv}-
$*G=L3AxP10}A76s=En9;l$&SrJ)ermsC*MLZO}ar{G@_aF(}G7pxTDNJJq=$Cuw2z8KsQWwM>^zF9*h=AZ_06B{r)DW>k)m}bti
lZZGbdrE%)q0S!1Sm2LfOaF!3Igp7Sn06oQZF8*F<v6IX4#auNfMenBhVK6FUf9^XM&b`qCBEz(ofH7AY5+weJD%-
4|h*6#szrcIMY!z*aET)Rh${`Q_X!nkqA<^0opS{dkmx>`1m@EgRnv-z>hmC-ci>K2FSc!<)*iQNlSzF`7hCV%ghZ-
tn{MgNxYD7P4@o_-#S|C`%2N&b%GT8WslwM4zunCaa|Z`WhBts&B!i|`-q7W-A-JEU4X3)-
__<*1vMD3n(>Z}c0y4km<%#Y9EpYg#g(k#ZT4rY}EAfin$t-X1*U0I(pWMkThwc=YVk<P-t8@?(JlJj-+|ED`=V-
nAfW|D%tDE+{Cp6u}9g=qfnx`B5s?E*1~A7JB-HGntOae=eH!_~RvUS?vS2%F%xXRuIvqjEiz=JaY#?s2G(*Js4X=luL@It7~lVJ
BA#pPoshQO9LkFrZC;G4aT2uVuR~NKnJ7*O;C<1w>pJ}s2+Jp+iYEIR@_G@&({v6ZTRs>l{?bejuVGLL_9)dpU3Y;EYWwQy~H8K8
X^8Aw<hrfV5)45wC!7DHtlf5>;&eP@7!*az`@;Cw|oS6tE)ymRnmEfv5m~CA6c2(rBNTwUuR20XHYn1^K=F|7AqJ6m=Y&`*c!B^|
A|>~C@o#F1jsmZu#btKlkYbIk727WcAVG)Zg`GA=^=6IMFf}{7k!JQDGKFZ_DCDRNS=SrE2z)^8<ei@g;%Gx*F?Yk1+MSEM+pyF$
XxM#BRE_S(N55Q!=Gl>dt`9d=R7N343S<lHI8w#g=hN<g7Lez`3qNT4tgnI+Iu+r!@oBd7-
0F_Eq8a|S+P84Fn!_9%{1@iPhjRbvZvEQg<uY-
9Bh8i2+zs_)wPyx6!3&83!_K5Jbn={b!?SUoGPYHEQ|t>xySV78$G(`1hkQCz>j4msJit}dAU5{N&3TK2rH_WA^LZearI+YA+a%I
65i@6N*R+fI``2!_-K-Exi^;t1t-u~QpKQIJ#-
`jO`cmvzHH9}RfCJZT8|>pg_0Vrq=^zCL=swH)y6NOLiuSa=~JsamU_%G+@_}{E@-&f;4!~~h0XK2dsQrTi0mO>$6ozgcwN{A-
1hdlhY?s~v{I;7!R-?B-
8K%b^+#c?pf1NeL7q+1L#YJ~ct3|rgi?nVBD3Lgu+|dU!+Jl+yt*Zbj+jZM^w2mAUD55^!0VsJoPL<LKW4sD&@?W1J`w%a7Op^v*
Uyq$dEM{X|8X+~B^*BuXr{Q($Mrhjmo`XBLt3JNbmsD(Stnx3$OH<*ye?c0!jpa)l#C+?eS{f2^uD8}>HMl16V7kfA1J$<zTbmOT
O-~i-aTpTSFF2aMppexLm_6E;AxUa`MDqiI5HM4=I{anBXEYSUA~$mu|L#ZNEv%J;lmjsblm$ohu@-
1>1##eVR4^M_L?&NM#tQ~Ea{P?gkNV;M9F(L^1X9EZEqj;Ha0XFC@crPeMgCr80F?T;yB*$`3_WWHnPSOGOeBC{c&0yjt1q58ECu
}S-
jq`NWnQoJ!CP=kZb5=g<4w@z#pJSY%Qtl^_v89ARL{^*wdN?dAT%D9=L)oG$%;jGmtJc+>bjyV1|Mb8*Xxyl&~k{l!Hfy?tzN+!y
Fu?43Kdau^inOJ=aN{+U#Cj%$*b)6-
qE&pLcbm_%*AP(82twd0?t<ck5qI@03Tn&@cVDx?eKyfLIhke(?<OQqL}TLV|g#p1BTlGH%_Sd6z2F3jwR0B0mR{WTsp;0l^Ua!0
Tnjmrf|)M>%%{+uRI%_}~D+RxI%hVSh<K>IB+46r9jQiRKUb+VoD@#cjK>q19OKyytMEdc9H{Pz~Bs8T4)<6|yqFWwJPK28~CO5D
b}sF&!8XgFA0SCjH<D*JlcH-
}1l{riq+a9V~)wEczwHzZQOUhyc(3Dl!)#XMNXx+kx$%2pwhlR}cEtN5@DAHZ4Yo<8Mf!$>$^|bFm{IIlt0pMEfJ#;4HdNeP;fSE
1~X|6RDY{UDiV!m2>^<{?rhiEcj@Ca1bS<2u3I`U*`4HT^m$tqDd8i2A{BsKQb+zVb~PpL#)xWSQWt_@=NDnG(&iFZucWr{yWBNN
9>udKd;MIVBy4aEf;>61cdMiq0@@@8}xZMpl$(LxPGLa4Ikg51tYMo3-
}x_zK)`DFj7~dtlZuh+{{B!zB#j(V9~E{M+G<>7kZ{Fd8|Fq8DCmqt3<lEmG(!SAWnV0X>WAxd}DHl5GO<R!OnqM*y&>rSe9hU16
&2WGBsUy3J1oi`qlW%$Zq20Np<SsK*t9w#+uYFRqC7*geLgy#6{ZERdYZIVW&V@A<B|v8ynAt9cSYDRU|5A|L;UgfCH;g0pB{4p4
i*J@RE7;9orWV?f20Q6t}WV29^0}h!*tLFoPL>U8vs^Y|NEs9JP&PHt4TUUOkr*Bs+m}9$Q6+!t>6;nd3Egi^W8yoF;@fp`f5VDI
e^xT@qS1>l?gd7$10TfeUd4(D|}KwabjfZEoI?Bkw_1CTI&Y{wP&iCe=WiHV`yjK?g#0PB&kp^=)MPCz=@3JXQ3HlKk>5q>0*7;v
qI|35Nqs$;NAQV^y|P0b(q6f$%}Ua!oTD@^OR>&|^N?EEQX}mnNnsczi~`EK-
+)wx&PK?%`cVx()Qv+DyPV8oMN!ax&bHxIofqRS^BY2OJ8sr1721!H)T%xyf5lEsMvRw~g@x2_n8Zb?SL#C??zhH5jC0Bd5T}-
av^UxbcOl^4#KNT@PpTmJZT@Ll^!gcA?1LY58%>i_K=><aLw^(|t+jyS;lGcBhu-eVdY7<UxV~Q*!(FXSq&F*NK&ZlL`zPmk=U?j
PQ;(zh_gu$Zd*E@B3G>G2cUA&?f$cni<Q0Hq1D)gz1Ho50ED!32ysTduv{<SBFBA(>}Pfh0)c}E8R*4TQSeq3c{Xs6pKl^mj|<HG
&5>L63Y;o*@jcc`P8J$NR<Tx%&7zZb_|4r<S#{R2#8m#>hSk!5X2cn%Hwvil)Y`}w^}Gk>9F!HoLL-
T{%%|RaM<8~G(A$Oi}jd;LC6nuQI^8##ib1FDk-h=n&R5^tDBCK9{wx}oDNf(DeD!5b5q61i~UhJ`UZr13Q{8(-
$iN|Gw2Uaw!`h4jb$$|;IOF#7e$w071_>MlG{|1?A$b4wz_-
2QfKx*`B!e#h@~X55;%L)@6rB8ID5K(PF$_D$@lqpvGChB`sjO#8r3Q-
`eQVnb`W@qBsauosDbMKlad7ZZrD<_vj$nZJw5kyKYC1s8XD-88^<3qQ5e=Vy%Ff-rS=5&wa3a{tc_ckmjiMg;<dR${9$H#M@mr&
;pSZ|c>*_A&JF9f*`;_Ha{Z0NIF?fVBf%?OKf0)i3lb$#N^RZ^0#Q8k-
qBtW_sxuEkCyabB?%Ft!(*EIr3RYh5v@^@vB*CbzS6pYjI_u0i=m*%LTM(f>ouH*4?irV!Ma@fy0=QNv|>IiS4Wa-
YLo(>djZ6LU-6%%`i3KMd-MWO@V1Yje^e9lA89cS*Qt7V%7GxZR`@f;Sig(mgh&23y4k_5STz<JD@X`qktpsb)-
b^%NNl|TQNH>ljjRU((9MKSa9wt5?JRl+{E*TX;>_7+2v>ute>?7XqV^IuJ`=fqMg+<5<EL^7_I1ULwCi)YE<g1`E-
5UjjmG|;mJhJSdLsAP^s8NAxeVGD)->sxC>FaD&x&`Or>=MTk#itNZ&8V6G**UD?|nkQwS_CJX=h-
bS$j`DNMnrR0a1{^$Lh`$AFSK^K98CDtAipMek}SXPc)4|5@~TRkNSHCRR2bwfpZ2IQG5ZMxR?laZ+ZD_l#pJnJiP4E2&rD1feYk
k6T!e(XA%=1z_^Us*sg4lbC5%R7>@H5=5_rgk+f4E2C%g({(R<)K7cKhv`TVrc^SWA#H`jcf6D>1`n#r#iF&dwT;>-
Cc;FU$1pJR-{Z~vGGTN+tKh9M>P(%1)#%=|5@Gn~yAJICwTdA*vR&ZjD=$a##UVN)0>-
l6Q``3U{Ww=)Jm*A2di(|04s)db$03LnV^VK}=e*JQOqc0Z;#uzRUrCAxmfAvkr?0#GiZF$SWRD5*K@?&rG?wn6xbgk#jkf4HZ1K
dJy=X!Cdqbj}-s}WR-Uok~nbviw4Gd)-
;v5!twYShsz%Ph%m+!^K$o&s{HM$BlNmM9&PNg6M_R{7!Ua7pJx<s0nOwUKFv+x$y^l(YI&C%*5jWkH;up?<-
DL~81sO)>7I3Z#@wQl{c+xnb9WT4t<tz`0_laDs~U2&5P4R0;~78o7_SR3zg0;mXd0+r-
c^R27*nf~4mS(lax>pyOzSgA{0z74FgxpZdVvEW2rwiE6nliU38;P3<VMVVmN<S#do9%yGB%G)bVx@raJY+A~hh#sj#9x#g}3&{Z
=I;sYF9pB$i+R#VAFC!Dkm+*+F(?;LO?=2?DPFx35jX4K}NzGYwkSms*qEA(JB(pT`O6xoss61+BSus<Y+>7|vvD|2Ll_+Sd$k!r
2KuXxWJAqQH{ak8S@<$!Zd2BZdxDN=h3t2ZKv5ihoYlDCW>BrS8LP%%Wh5gG0eb^!P?3A<C5-
N0Y(zIx%g5QY9~ymIWHtA5pQ3DMUGGO3VwdmTPP@v#U47OH}?wY^MZHnc~r3o4s$e_r@=>!&4&P;o@*DxL!81xV$K?^a(Xt5q(G`
||AmuQ;mID|^x7$qdZc(d?gNZ?sxYCFs9qoL{R&&}QvcR65+3{pu}+SUu!Llf+I*4g(6iPkwNs0|s1DVhq^lff1PXl#F{a2M?Ia&
OGb5bB9;uGKhVxV5Dk7N1=Oo%+`ENkFjw2(;`_1aWIhi*BjeyZO9wyjTXaw35RvS&zOjZjSxc(01O0uY{i%>v~%}4N`_m^{ItwAB
^9_94<pVNGH8l|*q&GPhC`HOeW8@-
10O>Tcix)ix#w#Hje{&ulSeI9))+HOkyTuB3rpHd_n7EcKn+4E)FI*9ayOxHi9R*;pF_AUK1G)RNdL1c%Wp`^)Vb+DhY|)`D>cIs
b;=<J5%H^288~Q`3=|c5nc?}Py{~Te^WZi&!JOOi*32raMT~HX8_Fn)dNoUj32^to>Z+Bz2_+c^n^4~32MGUOc^AZ1<e@v2M;b0A
IO$Te@3VVNHxOB{i3Bg`OZ<*9F>*x3HX*T8SZARg_Mhppst&}tBp!?_1Gzp~ECYA;F?LLK_z6#MkZN67VG$31p?PNiYmfszjMLAZ
XrHXmGx*#t9xfKh7H3>2a`=>76~8Dd;l$)V%?T`9=9Hvf{tak-
%8~X!wVYE=x8nNqtY|Ua@CghOH<e_fea2hTv+{IZb>lKs5Cu<nV<3kw`HMI%(L#aax!adOXAZa4ofBLphvfvgd)g?rFk#1*Fk7*+
NSLJTg*t%u#W((mCtn0V#l?}p@?-N{)}xEbVXXHcXHGdJ7gz<32`Ff{{-
+yenjruCwoFIit1csN%04@*#VGI!a}q!IZr+?5fz~p)b2*Wrh;MRxUn%%&L2;|BItZcs^Co)*!fAQ$<4QM_OXh@Mi{eC%)Gsd04A
s=$1P-
;i96)&;BKl%h20V#<UMS(N43s|Ge8)VBq7>B!k9tJX@3`9*IIaOLn_~I;LgRUyq$s2GU@J()3<diM<IfIAbDY)Z4lSAe()m#S(u$
ut8ln%?N=W+EQgWx8EO>1Tn9Mei{}(iv+iE-0wWLhB!98<Qt&aL74W8QmfNMOxYu&g?FfBsp1Zp+5l(-*-
ZKjUQ+9k9H>O=4WB{&#WqeI{y__k2_$bF|GJ8*F{Ar_rx^hfuStbIvf?g)+P0%LQcX~195To}e?S?jR`_4euTbS~hv0pCOLZ(^T)
-iqpdy_J&7W#pVn5PeU>XQf6Pq_)P<I_9T5YIVs=6O6<xQfHtP$*{{WYv!S%dHphc$sR#XDa6dx>O2wcb3Bp+(8zsHNZ-jF%ljeS
wwmT>_DMDJ(yOR}X)w*<bL{z`txH`XG=h()7;gbnFUDA7fAjZK!S{Z6aeZAd=Xipv_RtO(K4bIRRO!*4gjvQB_3<5-
Ikd;cpQ8JY^^t0sIa%rh!>dn;AT{TD3u|p%#g6kTC``r9`8-
)o(Y9ubfgVAkJGzp!2w6;vxqrHcXxE}0G+8ThE}9D`%A6~nc7q=F;zLfNI40wyEzqiBd3WR2$Siq=;Vpo3C+$9u+(|x;i7lRe;68
^u?KxkJ!)vTt3-Miv`=xZxG;~VJ-<NP+=*Qpaq-DkyXOQ%uq;Dhf(xCw9R}tpa{FCTupo^XqfDGbEezyUxk@rwK20{{XXlUaL5&%
k4C)Ij^)|FP3gz8{MH3xL<h<002a&hG$qShlVOcCc98&bG3^G*s9nJrn6uU&HrmVrYn(08<6kx>MBHqq?zk2@4bFJ}&IfJhkin=H
X=8@{cRALGR4-taN<-Vo-
}^fGI2JC2?;0vnWHDp<>S31EL48K0BpYl}T~MzmDzyN?CW_cqe;e2_Y^AL3?Re?R(r3q6e~xc6p9wVm4VL+og9FD68k;ONzmD>*<
R$bf2mJ<)Y>n3BaZ3fOX?U}y1<Du_=g^i`?RrV2n{w-
d~2Em=$X{O*mT^ogoDHJt0h7jjoy?q)=woQT@X@IGbiuNj{H7=r;si<<1VpdCjHj+3yN%83TlnMK09YAP^6=(Ap=&ppOBQ@g>yEm
GKhx%fUWNeC7ThN2o7xDEKsBf`x&r8}4!l)rjdAY9{lN1*Q$;D_y77DYznT1i8%2%1LNMrbo8qY(C%y!>CES-_`8t<x^uAQlfn)-
Izto>#=$F7pxqBWVf9SHA;DE2-
GJ%JvdXxzJT>USZS$PkGGRqv7HDE7tf@tfdSdqb$CBxbeKiy#}Q0SKwUYiE_2V4vW|>4~MtRwXOvjxw7I08L+O13583n8-
O+8gHXpw%cI<EJ;hYbk+FuFj`X5+sO@(_MPT%j^wYsh4HJq%fj-
*$m{V<iSK&!A2>5|7<dPJL7(60s^@p$RC*F+LKLZt8lqcW$5Q?*jeu|96t`<-PxH)!KcAJ9NUhB-mH=<@qh&f8p`TJCQ9n#ou7U!
jSp}VEg8*gniLsiqaho62U^ghDUbMOw$d^#5P%;NoIvzGJ1uW5CFgxX3TgeDlcWuPQ~Sx384Z7O<4Uk#v|wU$CKiJ6d|_o?r`6u`
Q{9};fRez^I;^`^+%KyqnVbV*bC=w+1f=9alAJa$*<3py1oTTH(n!x;NEQlNw&Jv9XhY$H3e%vQn2qjtWC{AoB`+-
8Lkh}+9QW+vIP#guk?|4wdox@ub>oz~a9uIt`Mmrr}S|9CLk$Z$i&_`J!c835834|`)Xd3-
@`{Ao{zMEY%xTw^*o3U)H&OicKe=S1$?uP}eSxVdxAzL?o)5(?)&gT9{DGZzScV21G?=Z|VrdYDR){qeoQrz3RL)24w`dvZAzlvZ
>!-ZpFf7X(`~{}0asW*DCs-rZ@(&(RBjRtE(9X_0w?Pcw>G^)Z5xU%}-M=pUXRQ^1Y->$LoW(hR&QFJr;U6qJ!t{b_si-kD|M&P|
5eV+=&0&F@`O98}Tqqavaj-1u@0r61M{zn{D2^X^jQP2bwyM&a;-
+!IL~*J=nF`bo5d?n37(H)5{XiK`wPT*|^$yE2JXV7g+BKbF*Wh8@+23P0$a57(Aj+JqLF!?aA>0+RLD6#X)TdzQQZ(4327<J=-
^Da6I}VA{8PdBUdGzvHaNye8Ug#LQ>qtVAgc(~5!^rdb_zmd2{=GK}dvI1{S+Mic!Ke#3@?dr0K?0n7+Z#sS55RhtscgQgzj#Ut|
V+`GV6;mCV&8*Lr&pU0Z>?v_dog2tGGX_*r-9-
b`~UW*?ZUE3I&c)Wx?rJCmmQ1r+xK6dP2I_hM%b?5=S;&LzOr^Jyk^u)gpf_Ri}3sjfa%sTCSr|h!{X~%?JmScaf&evQ4STDzyv;
w1F9vi0BAPHTJfRs3r7V}Kb4>?4n_SE)PQ&!4Swe4ujk8^bZC^#4txd)boTR&UbF&Q`#TX8Cyk`rd8i@J>9KNf+63OE(~G~!>Drs
LH!{iT$=p#1Kz1v};XxO_5Z&9*BFa3afrLQ=}OtVMcI*XL~a+QM1mYAIDVZ-
J8?gjCn8!2rUQHHL{wP*e7wc2TF*aEjG5v?2)*9Qp1Xp;D%l;J&$=Hw!%}n5-}XdLn0tj+o{jwWEYDn?3W}kq-
)R2|~R6zB~;=^5sh+1Iwo)&54+apyAl;a5x?GCX3(DQ-w0C^BPo?e5ueIdAD8~o0_&bX1&*ToN44dDcWNkyD+xosX-
j#c82B%5u;W?15J=Jdo~_f(LyE%O7M90!!=<Q9I5grJbSuntC<8xy0(FTTE0;lW2;Y$vOYAu1J#q1J;96YM#S&ksKvEwifGQN+)*
L_BgskCU@9>ibav!VKJqS@q<SRSwG}+as_@|?g+%{$o$(dv^#*@&k6MM2@B6!`_4vg<=>=u0&Zm$eFwE+B1HtkLRzD`iX(}^>w_c
01!G;kI@Q%s?eBdxh0hX+wNjFbQ(K;V(JdSGFY=xQDBvV|db%P3tHQOGplyv0LXhr$(oN1vOL|$tkCi;rFAPpyoULACi`&Ut(;ky
?31h335D~lZJqHw6v0|D=%UQJ&O2)cSjGHb_}Rt#AybOI6Cv+BHUaVe!7UW7TJFdSXn1>!lMmFEe(L~77^2ll5Q*>|;$(#x`4n6Q
QMq-;4_6YB&ZBu^VrBGuecc?5u;kOJM&O*L<5F!O+Jak7?s-
28e%5A+8tT}O%rLvqp*cahi}s4t_*wB_d#&TpXmw0zNP!)+p9NnLolh9?U+o-
r~n7?kYL>|Ma8f_1a;b%=QKKQmCjHzjcT?s!anogN}hD06lxK(#c4jxbM;b}&mT)iyyQTjBH*R$eoigN6pFk$Kj6jVHc*;?V5>W4
QDVFYKeCKQ9#^q|3Rv6ysR*M*5b%NDY((zkr*#^u8O4CZDV7!8xaYdl1T$uca4sp~q%!XaIs7smsucSp+iUwD%`i9W2HR4>>{7i-
=(en<ad*t{SN`1ZAeE_hn_;CUr#1OezmCP0MXK{0uCn-)w|VoE>lxNa`La;Mzl3TuX1bR!0N-
II3&<Bbfn#Io1<+ynSsDLwu<nZF`|y4-
nx~=>B`?ixciw<UBh7s`!bz;)^+fnJSJA%+MXV{*a&~5;tVMUDA*nwpc$P#Dz2(BD^LUy|WT>FSx!OEn%Xl#?dnwNh8+&X4rZs!_
($Ox6+qkOg}8lvjF|uk$BvDFk2fvL`-
fK?g~$it3S~QOUh|U|0o3_xE?Bo6;ObZZAe9#9e7K_Sq_DKD%>qnWQ1UVkzS_=6fI%d+ySp1R>;Y7>(L=Byr89((6(>4Q0Wn^o2s
zyx7W5nb<kWWA)wxMO<s$sZ`|xS^+HZ)lM7;Qg1q&DN!(I|LVJolf@ii0C{jzT^+l8}o<M8Xhqk=0VP)gjZ^v0s&=XLBml9$Di7=
J|a+HiLN}81nr9%+PS)e`AoQH2fa1+n%PQg9Sw_)#FNaPJS%Y%Xv|5Qyd3{8gOg%@S~>weFrZ&y<U=*Dg_Nphmds14X2<X(`?-
HJAAwC}nve54pXSJ6f?ztjRmZ0Gbfc{)e)e;uoV$jAO^z>+Q1v@g$yg?=T-
y2w>?@~d)M$LbO4DtR8fF6rpLQy9Gd4d@5XW$%5;ClH8+gyL#pv7W257OTCWW@rJxI(QC~G)YgJEm;QQVZd6nx1?!%sVGRzXOQvL
>w>r;kqy3Lh@6$z_SIZE0GbTrTu;2Et$1`XjQc@cO?s-
`X1*RzK>dVkNBzY}j~&7vZob+>|9ARpg+<v$dEFG7=BMA~V`IbK6qtz1PmhZ*WpMPpys92nD#vLVsjsY@{g%@4e4=3pbY8M3U|7v
H={AP&N)XO+Of<*jA)K#B51mvnhH^XObv+1j1=AF@&g6Bc`ldyaKx1G-
64K1e*5GAe^Iq5U7YhE5QYN%99se(X5%77ZDVKy9xjCxmT!RwoVQA#5DQhVeGN3%Qw~5+8q>#ZN3aEPmp)mJ!4m{^eZZ7l73}Ln#
hXv4pn{VSWBwWz$ucy9Ho+<`+zbMpgIHMQP1lSH+J-QQvq=Ad}yvukYWwm6vXEX<)oo_f_-li(|3fa-
1Hi79k&ITR$m($<Bsxx~KS+JDpAZI3wE$62M%9%HFi6pY*kqWa9e=-
~Wyo*^cVz5GrjwW?#7cd%Y9v0)GpU%)mRb$+d<L@*1fI6InCsiq(l>5YpCkC?PGaE0<2k&=HNJO@F@ge3Y7*t$$Y#}u&P2p13Q#J
_5tcdKj1V<5oTi$)Ws}%lk2lhA6Teb!ZyGQw{4~D(ZpEW99#Q>Kf_GXwDD_jYwr@49)N2Z?Po5}|&x<KuJxDA(1c)_~Uxz^r=rr&
wT`ouJYF~Y9-
%QC_A#2?Rs`ftEmYUP|?ET?lF_gHofITZ>}CCGs*rgbwG6D2U%it+FLHk(V5=M04=R`q<2$*rsiz=RE*RbgzblLtUjuscz|FQouf
wyjrG<rW8Y^X-8*ANLOKa96_k4SOM#*YNy-8AKr-Bs)9iddPiqX7C-
x%XxFv#(B^4?;Y^iT;6PYbZDSNT}VZfCv!gbfO$=hXEN)9+~nc2VK$QNUn<4aHQIpnPTr5Ke7tMRm1E1xB>|J0hqnC2c=bB72Ly6
3Tnsk)-N6!U6g?B`)wHi`Suw?4sxz(<wuu5ifiP26Q(re)FQ&T?BsQV8FwWh-nqCeyiR$?k#%dDgDV9-
7Qzi+)Irfczz5znqR8(vm>6|aI4U98I+X6AMH&YnRA{PNZimtfJ&^mnV#akj1ZgIxC{0t>;>JNRJq5eiNN(Z-
x%tp;zu9fptLhK>h&k8=seMB{ib3F49ngqzJv0>`(^*`g49?1|4I!|@Bt$H~MG|x(1Gg|?OjTv<5VgIM-BLdgwB{Y8WlJV%B*+dE
SJ2IJ?1RFyVFoggRGIKxEHkGI2EpG^YJA2!b;=^#l>2rIzAW35v`oj81QN((^Nb@0yeVcu?wR9ZAYLsv^{raWlYZzFKpcOwcl=G2
1;(j02#lW^%{Y8MD34HOWY22@{KW$hen7WXFD_}M=ca}eBd@9%#am$&0;Sf%eTR5#hRHrF?1u}cvZ@$WK$N=R;*q0s;t<TAroEk?
My=z>%Kr5wh2v6E>$n;x3W>AvvsYtEGq|?1D<>|n8e$3!cQul8z*^3Fd&iL|PWnM~UPEElfa@yL5LbcZkrrvz~M@>ds8(wv*C_yE
}@f3a`?5E_TY;cjQg;C{?W1r`<4Dv$LuAv^zpy#VtzGH8fFN)j6!N7y520w-Y<8MD*X%kKJpLE~{YNZGZXTJV`i#V(+i`-
Eu+#3&F(-A-
g6E6L$rAi^pwEXM+S)%;2J++}2@De^46wFO}w%<|;K38~*)xa(U)~wvXg4a0f9{zxJeUf6}7oLYjYR3wknkVWIu&GQyl5SKUFj8Y
E9T)aZTLSPcS(Zw|K=WJnzdQNI0#43G`3`xF37e?ZF)w|j2rY()pz|8V*+a~TY$%E38D>WoK7RvF>4^1|Ql>XZI{Zv8*fSJBb$Si
!5Gdyh95x9dupib7JuGGFNPVceRw4Y{w8vG1@4Mo`eiK@mhz;cY!B8CDP(MT5uJs?UT0EVQDseSo?&~Xn;W@?S%m}0J;S$DA65mG
@5AUO|BEbUoSi^N#!h~fxiI)n7agr}t?ZIW!;@X#UL0OVcWF1qTo${J-pS8CO-eWiul$#~wA~IG3C+3@EphQ!=OJftKZ{kA^XaUr
c03`O}aciodU=yfJP(TZB=+OO=DLjdi^{chbqJqU7W5^^G)cA&0_{S|IdgPd8j+0>@mw9YnzqTH4J)Ax@#51jk2VsqVbQI-rKPVl
wJV=`%IC=_<G!C_?j2wDlv4PNLktGNmGlrctAXs1K-
?p=LI<1`7=uBqra?!eLvn!>Xx`O=bfM8U<9Hf#;F0oHPqp$PB`w9cK?X0+?{#t~+d0Z$0y@P~$=`(SNPV~|bnqN^Iwn@_5<VbXB-
%d2lw-
;fXrSzVyfrEYG*gaD_O*;R2?Mf7u0HIUBT1)x{b$JaGK`~}pdjfEs+JYSya*aRr#I|@kZ%UDeW8{c#I`t}^iW?BO0H|>J(3J^-
f>{>!&OwgN)nC85z&Jkr-kjZ2WnpeBEOMH%u1(}xk7j99j4@Sd6LWV-MQ4NLZ!Y3ZbevM4@{Ia582Vm`<=*7z_M)ZNX-
PjKr$Zu9Gg^$Cdd)eZV%R--_6$+c#Q892g{DI%Q=u?9Ufg6$ENkowDEJaI%6H(xJ;1cxU-4BaH;$oeY^7CQC8uHPB-
R})3Rc2)kGpBT9<A7S`h-FwYc|!a$I)0U(B0OO#zD)hX}78UGtYgPv@tzBwaYGg;*&;8la7-
?eg*Als?f(u@*r|NV;@QC9Hv2fCFZ>=0r!XBd5^Jmb`U#9x9Blhu7C{_T0`Pzr*4x3aUDg1c!*2;n!Ns{&RB)y3^l~_)d&RN9klb
)<oXWxVp_eFJCAE=v@A;(Z6td}gw8`iz3zk~_8cBq$%eXp&GF2}me!tGqEf?|*$C(du{BEjMZo^t!VQrUT6O|NiJ3j;*8sZQIVAI
2MVA6{RHx%yBV@!%;g{K1+8Q98LpvjLFnb796To`B9WhA#dMK-__2hJI_^ac1lk0|?G9WQCBmRhTEsSJYj2AcfR5W~9nqMlPa!5e
YD!jxrObAi28Z-x$F-$1PgcoE4JJ|oO+)=}%YERJKNQz^CrHUQm{CK~;`JC(Kd{(eHFON0bUlCLrCE+#_zc1bT&$-
srBtB2JXIqv;WU~Q9HVv<;sYDE^ta#;W-
WY09%;S`t3g~zJaRCYdb=C|xT|VGFk=DgUhnD9yrauSO<rr`!u8Jy}nY6}@UU87_sBNi3<nMIZD>lZ|LF?ksr_hi&sp*iw6i>vzV
7k`cZdxzK6#*{^D2Hi|tOeU5<CvJ_kEsFOe~;*yz0^L*V27i$2^}kt5X6CmWUpUE{#&NIvE4t(Sd1fAJEC4y+nq@n7VCzBY;1mkl
Kqaym$U~kkr?2k_|7(CmPwM8OUnQPfuvgB>Uj)Cx*~d$N6E5nU{(41l9LAYV_I38jur$((~7lboy#un95eLipk`=!!@MMhIUz)Eb
=iH40~uW}SOAoS1;CATD^;hEfWn`k@U>S3&g~rR0jQ(0p76`QpH{5L`*YYg{wVEyQqtfmFvzIrK62>SJ9I8ygaSJ@&SC8p;VS;nB
Lp3l=zCSqs%T8&4sCi--|)Pb8=2dAM((sc9Z)jO@2=FesAC{qDea+xvqvUXVs^PLVL};ZtfS36HvdXw$aETF+Gk3ZG-
@5;HTr))DjmrfFcZXnWfatDxZQ2$*lXt^i;UU!ga6JrNslU(mr?w_C;@*x*xK&fTdl0bmmp6T#U#yM1QPCSMf!c~h`Z>kqs!nqb&
kkxKO{wQB?*<;TrcmO47y81`83ioqjhJVVrvr7@z^NX{`L77Mk-;%wn!4hSag&yBHq>y>f`=Jbnv-lub?&FdVble?xZiVPegVo#D
fl%0==bobi386Y&L8uhTvkqcz$$A(P@;550TTWM{_66Kwc1*$#{E?o@&+<i9aGS*vW@zw*Ut8lvAo&g^?{SO0I51euZX+RVK)KfI
>BUX!m^bM^o{ub~!u{ILa1%7O=kMCb{>9hQa&k9x+kBw62c>Zf7fHXT*)Un-w2ee{S2d&_28ekx7#JW*~a!_s!khx4Vo--
|B6(Dld|*0D03KRy>yb&2=$nsHBum*<K4&FgQw6k6l4Y5o6SuB`)M9j{2aZK`E3E-
k&W<klKAJ{e3+X<QFZ}A(l=lr3jsDFKde?OLoyo*m@1Z&#v;lo+S9p^1C?4k>s8@5cL1c^tRXQ>~yjkG#itL0}D!rj90_IFSez|E
mGGa9X#J9!PHx$+sz}PI?I6TL?&>_Qh@3*M=TjN%Ux~aQsFgX&7hS>ikx)0?l4h5apb}qsU@F?V)hYS5IRxJaC4@FjZmGGi3p~E{
WvZRWpk|aM>fu|yA(Z5?h|hRGNQ0lK6tBD+3$P(Ku-lbDGl2KWgxlf32%;}`)0a6ki7}KtQcafH|{BtNtpePhiI+6`=1!kb=thfh
{nnP^Voce9f?UhX)4BxS^K`j&S@f;8&C+#Ov1vvJWO&eIj#8EC|}(uQ2U?`!EkW20acgFGT$&Xci>vgxDW@x@?zUs-_e4bKQLe5W
Btlh|M!O~KiCX$8NV4tp6A76!?b-*7=DdZf)!^G>4V3X?Gl$wtY@jWi*gH<$29JDqU=Uou+TRPVbdsbq_tgb)qqn&n>eHP=-
6W1_&mdrOsE5SF(M8ZWED-^R*>FoReuFzX&e43UL33XP=gz5nn;qXNW8&+Jh*h^z3JYq+woVw-
5=F#>1x~w7D`W91mXU2Z~U3L3k|?2f!}qx(JO$P_gf9mp9~$+(U(9osB=0tCpK7n*aDb+<Sv7g%j=a?F*A=2kFjH7991b%VwTl7R
4#DzMDX@b#m9ySPESeY$@o4>TY2Z{@JIG}Vfn6BIx>a~B?eye3+YJ)i;n`%zy@yK_jbG|dq!-
KG!hXNXZP^Nf#pxzPPYOG@(vMIg212-ORW1uNhI?zs>$qKcjef-rZ&__{30jwA|2mj(#0x2nt+=SD5bOCn1;sfgO5bK1WqZDPq#6
uW(w4SD+ENQO@oskfF>_7`GdEl7+pleiQezgyxD`$EXIjPcxv;5U)zMB1bg23ILjQWflV2zxg$HM8!5E}q6?Ca(-%G5=Gr-
;Vz6+;Lr~rZ(HWz@!e21)kq%G8<n=lK4~&4Q$g!#i`(Gu<{DE65pKdD9>@sMJF(m@k9kGBkp-ZQ~4&rKK`Uo!mfsmT_EkZQZY-
8>GrwZ3r{Nc;DVyeIcA7Nw(2{Cx_*9TPL;WB#flI$1G2E)&UVy?uY8r_{@8GbJ6n(gC?%KibOVnyE5D_IUe#dzOV%~ia_lG?xE%c
p)@xY3D0iBdA#T)F)N*k7L^z;v%7(r_73jB#0Cm4fV7v=%)W1KgezeEmxk;)Kr(2uO9>VL5FAnI;(E?LRto_w%ALro*$;Kr!&TA$
SZzgmK$5BQPC!-t=XH0Kb&QTn%}9&9S{-
)f|OHl`|JI`lpnUrDO$br)3IoI{LhD2@Y5m`wj&6nh)B}hmds)!bTsDQ(|GzI_GK4JrX6q>qAeca44Wl%x&z@&**)xqcGu%syUDL
LscUN*nfI4vshif>???R9jyxdBZmwWixK7Fp<II-J*$A*3uFDJf|Cg5!9=50Gtga5nJ~?^1<%cUV@i->-
Z;eqxYH4I+i2BTmmwR?>~xMPLJ?4)ULttH;C090?b}?vuNhB6d4ELbI60=W8WGeBLujW>G>>wTiDU3sz7t#H61@E;sNGoja&l+LW
U?aI(9^pFOC3Mou~pq*#ivmN1hd)R;7X3mO_<RG5;TBd_0@htr-_N6^d9#nC)+w=w;OITY7}$eqC^s8|6q%ugbtyda2%jn`H@H(L
TG@eE+#1=40vE%&bC{{y6>YBM2G@{c?mw*gMUg;yVLlcY}&=4X4at`7Z~1LHHd0?)4Ljt8!2fyWT<f%|0PbqG!S{a(YU;4^WaH0V
rhm`i-2;Zrb@OXC#%8Md%<>hg@E-wx9!sON9~ML35{ObWMh6>QE$Jqx6%w$jbN93c7F6u{C8Do$A?r|Jrk+gLx#CXdncxw;YdKl-
Op#s`a=>v@Lh(Q&cq!PfGK3R!b#vUVJ8=?x5@16H&oPjpZ2iu_L=8+pCFR}wQ|3us39xXO(6`Ww7AadJqKBjRGOD{C{GgsqB`BOG
fLkS8_4R??1k=-
?7JKWUxh;0D*t8uPGp2b@{Vg7t?k*oFhM*LyOUNV*y};zXG%pV@C;p*VPnv9UPsW|p=Xv2z&ejiaiK6M$QDr>wQq2_hD!nf!SbL$
OC$jV1PW_$l<SFi6m0=bqoVVprQkLR%?4($N?LA6o~ATCp{VXMUl+jFhSE(x%P;+3FtV<Fb>0hhOvBOz7&$CvBSvv|r<z7kH{v;%
&Gm+nveii2w%aLAe(RyPl%VuA&y7{dEz-$qM~CnhhYXP!<zcEkU`UlAN5qX-?yDgG8_8Q$4y?S|#Z-
@lmnD^BSNN0Bh7ngGQNm3adjv(_gK@rXo1?q4v1uYraLSZ5K*0gZYNIt0yvGS!gBWj0wjK>8A$rSlE&L10G$h2VX_QH(E}@BATz$
;gMM5$(0QD!<s_qTO0SHY-#<TS_|EJF?O(WZtvjs1>6mNsZ0e=mGYea}a@?J+C?Cr|laf=ZA6FfU76E@xs-LKX5$uDd~z-
PYowKp@+`zkR}^H;Ca?UKeFhxK8?TWri6mFG|Jrg;|s56X7PhRfYEC@0<^43yd%Qo&^L>!7wl^6nKmIkrOdBin3l9qllzEEHf$*m
R9>;<im*=-
`_UZ^{!(nGra81n3^nBGT%;ZL*QaMt1O#U3Av5O>eNjd%S=Pm^O|H1L(ewK9<3bpABq4QEI*^(%_SwZF{)V#%);E#R5KDR&thv=N
JOONNROPg3Z6hvjMeCEO9I6nhgUkf7(@jzM=D-?5ewG;CZ7%?H%;~x>leYbK-OTW|Ccjq69CYhC<EY(Gr59&ewrc$#`RQ9l7yd!Q
f1h(~Tc@SGm(#Ew8<d;(MS2=@Q{;^$EL*HMSUhP((Pr&vy*bf?F_vD?d8*TBn~^hgo`Oq}bC_0>%@5GZ{i8oQ(*YN;18b*?!@9@$
9yBRJ6TxK@;chGfHWsp6Mxq-Yz#(j;El%{%*A<(f;?1G-
KEKasL&$&)Q484v84AXdE86<0FkCBb{wMK|`=E#0#3utp2Ln2MY_<`+e7_tf(0Ngru3%#-
qgLQ6wL^SdVCm)07wlXbsALF8}}l4B@&ZCB`x300F*m%=-iYoK7M8vBYQl0ssI200dcD"""

WITNESS_VERTS = [
    [10000000, 0, 0],
    [8121620, 3764211, -91],
    [5288906, 6165821, -169],
    [1925406, 7051947, -87],
    [-1068584, 6523968, 274],
    [-3336761, 4954530, -959],
    [-4608832, 2812925, 1000],
    [-4867933, 2229982, -1117],
    [-4834483, -2200380, 1233],
    [-4679914, -2542337, -958],
    [-3486101, -4757610, 1000],
    [-1242213, -6427668, -214],
    [1779296, -7042977, 0],
    [5138140, -6232791, 109],
    [8114150, -3829478, 2]
]


def main():
    t_all = time.time()
    lo = verify_lower_bound(LB_B85)
    hi = verify_upper_bound_witness(WITNESS_VERTS)
    if not (lo <= hi):
        raise ValueError(f"Invalid interval [{lo}, {hi}]")
    log(f"[DONE ({time.time()-t_all:.3f}s)] Certified exact integer enclosure: [{lo}, {hi}]")
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()

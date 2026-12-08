"""Certified upper bound for the topological entropy of the Henon map at a = 7/5, b = 3/10.

    H(x, y) = (1 + y - (7/5) x^2, (3/10) x),   K = {z : the full orbit of z is bounded},
    h = h_top(H|K)   (natural logarithm, per iteration).

Prints {"interval": ["0.46469", "0.6542706144210581"]} on its last line. The upper end is certified here; the
lower end 0.46469 is the rigorous lower bound of Newhouse, Berz, Grote and Makino (2008) and is not recomputed.
Proof outline (details in README.md):

  1. Escape lemma: K is contained in S = [-10/7, 10/7] x [-3/7, 3/7].
  2. Trapping quadrilateral T with H(T) inside int(T); Lambda = intersection of H^n(T), n >= 0.
  3. An ergodic invariant measure on K either lives on Lambda, or on Inv(S minus int T), which is shown to have at
     most one point (exact box pruning plus an exact cone condition), so it has entropy 0.
  4. Ruelle's inequality (for a smooth extension of H to the 2-torus) and lambda1 + lambda2 = ln(3/10) < 0 give
     h_mu <= max(lambda1(mu), 0) for every ergodic mu on Lambda.
  5. An exact integer certificate gives ||DH^n(z)|| <= C c^(n/2) on Lambda, c = 37007711943693748 / 10^16, so
     lambda1(mu) <= (1/2) ln c; an exact Taylor bound gives (1/2) ln c <= u = 0.6542706144210581.

Every check that the bound depends on is done in exact arithmetic (Python int / fractions.Fraction). Floating point
(numpy, math) and decimal are used only to PROPOSE certificate data (metrics and potentials); a bad proposal can only
make an exact check fail, and then the program exits with status 1 without printing an interval.

Usage:  python run.py              the certificate (about 10 s on one core, under 200 MB)
        python run.py --control    negative control: c = 37007711943693746/10^16 < mu_u^2; must FAIL (exit 1)
        python run.py --control-u  negative control: u = 0.65427061442105 < lambda1(p+); must FAIL (exit 1)
        python run.py --coarse     negative control: no refinement around p+ (uniform 2^-10 boxes); must FAIL
"""
import json
import math
import os
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction
from math import isqrt

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")        # one core; numpy is only used for elementwise proposal arithmetic
import numpy as np  # noqa: E402

T_START = time.time()
ARGS = set(sys.argv[1:])


def log(*msg):
    print("[%7.2fs]" % (time.time() - T_START), *msg, file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        log("CHECK FAILED:", msg)
        sys.exit(1)


# ----------------------------------------------------------------------------------------------------------------
# constants
A = Fraction(7, 5)                      # H(x, y) = (1 + y - A x^2, B x)
B = Fraction(3, 10)
LOWER = "0.46469"                       # Newhouse-Berz-Grote-Makino 2008 (literature, not recomputed)
U_STR = "0.6542706144210581"            # certified upper bound u
C_NUM, C_DEN = 37007711943693748, 10 ** 16   # c = 3.7007711943693748; h <= (1/2) ln c <= u
K0 = 10                                 # level of the base cover (boxes of side 2^-10)
KMAX = 62                               # finest level of the refinement around p+
RWIN = 3                                # window half-width (in boxes) of the refinement at each level
NSTEP = 18                              # horizon of the proposed (float) Lyapunov metrics
MARGIN = 1e-6                           # margin per edge used when proposing potentials (non-core edges)
SC = 160                                # integer matrices are about 2^SC * (proposed metric)
TAYLOR_N = 60                           # Taylor terms for exp(2u)
if "--control" in ARGS:
    C_NUM = 37007711943693746           # below mu_u^2 = 3.70077119436937464696...: must fail
if "--control-u" in ARGS:
    U_STR = "0.65427061442105"          # below lambda1(p+) = 0.65427061442105807424...: must fail
if "--coarse" in ARGS:
    KMAX = K0                           # no refinement: must fail
U = Fraction(U_STR)

QUAD = [(Fraction(-133, 100), Fraction(42, 100)), (Fraction(132, 100), Fraction(133, 1000)),
        (Fraction(1245, 1000), Fraction(-14, 100)), (Fraction(-106, 100), Fraction(-50, 100))]


# ----------------------------------------------------------------------------------------------------------------
# Step 1. Escape lemma: K is contained in S = [-10/7, 10/7] x [-3/7, 3/7].
def step1_escape():
    # For a bounded orbit, M = sup |x_n| satisfies A M^2 <= 1 + (1 + B) M, and
    # A M^2 - (1 + B) M - 1 = (7M - 10)(2M + 1)/10 identically (checked at 5 > 3 points), so M <= 10/7.
    for M in (Fraction(0), Fraction(1), Fraction(-3), Fraction(10, 7), Fraction(5, 3)):
        require(A * M * M - (1 + B) * M - 1 == (7 * M - 10) * (2 * M + 1) / 10, "escape identity")
    require(B * Fraction(10, 7) == Fraction(3, 7), "y bound of S")
    log("step 1: escape lemma constants verified: K is contained in S = [-10/7,10/7] x [-3/7,3/7]")


# ----------------------------------------------------------------------------------------------------------------
# Step 2. Trapping quadrilateral.
def edge_lines():
    """(nx, ny, r) with T = {n.z <= r for the 4 edges}; outward normals (the centroid is on the inner side)."""
    cen = (sum(q[0] for q in QUAD) / 4, sum(q[1] for q in QUAD) / 4)
    lines = []
    for e in range(4):
        p0, p1 = QUAD[e], QUAD[(e + 1) % 4]
        nx, ny = p1[1] - p0[1], -(p1[0] - p0[0])
        if (cen[0] - p0[0]) * nx + (cen[1] - p0[1]) * ny > 0:
            nx, ny = -nx, -ny
        lines.append((nx, ny, nx * p0[0] + ny * p0[1]))
    return lines


def step2_trap():
    lines = edge_lines()
    # T lies in (-3, 3)^2, where the smooth extension of H used for Ruelle's inequality equals H (README, step 4)
    require(all(abs(v) < 3 for q in QUAD for v in q), "T inside (-3,3)^2")
    for e, (nx, ny, r) in enumerate(lines):
        require(nx != 0, "edge normal with nx = 0")
        for v in range(4):
            val = nx * QUAD[v][0] + ny * QUAD[v][1]
            if v in (e, (e + 1) % 4):
                require(val == r, "vertex not on its edge line")
            else:
                require(val < r, "quadrilateral not strictly convex")
    worst = None
    for e in range(4):
        p0, p1 = QUAD[e], QUAD[(e + 1) % 4]
        dx, dy = p1[0] - p0[0], p1[1] - p0[1]
        for (nx, ny, r) in lines:
            # g(t) = n . H(p0 + t (p1 - p0)) - r = c2 t^2 + c1 t + c0 on [0, 1]
            c2 = -nx * A * dx * dx
            c1 = nx * (dy - 2 * A * p0[0] * dx) + ny * B * dx
            c0 = nx * (1 + p0[1] - A * p0[0] ** 2) + ny * B * p0[0] - r
            cands = [Fraction(0), Fraction(1)]
            if c2 != 0:
                tv = -c1 / (2 * c2)
                if 0 < tv < 1:
                    cands.append(tv)
            m = max(c2 * t * t + c1 * t + c0 for t in cands)
            require(m < 0, "H(boundary of T) not inside int(T)")
            g = m * m / (nx * nx + ny * ny)          # squared distance to the line (m < 0)
            worst = g if worst is None or g < worst else worst
    log("step 2: T convex, H(boundary T) inside int T (min distance %.3e), nx != 0 on all edges => H(T) in int T"
        % math.sqrt(worst))


# ----------------------------------------------------------------------------------------------------------------
# exact box geometry: box (k, i, j) is the closed square [i/2^k, (i+1)/2^k] x [j/2^k, (j+1)/2^k]
def hull(k, i, j):
    """Exact interval hull of H(box): x' in [XL, XH] / (5*4^k), y' in [YL, YH] / (10*2^k)."""
    S = 1 << k
    sq0, sq1 = i * i, (i + 1) * (i + 1)
    smax, smin = (sq0, sq1) if sq0 > sq1 else (sq1, sq0)   # [i, i+1] never has 0 in its interior
    return (5 * S * (S + j) - 7 * smax, 5 * S * (S + j + 1) - 7 * smin, 5 * S * S, 3 * i, 3 * (i + 1), 10 * S)


def hull_range(hl, kk):
    """Index ranges [m0, m1] x [n0, n1] of the closed level-kk boxes meeting the hull hl."""
    XL, XH, DX, YL, YH, DY = hl
    T = 1 << kk
    return (-((-XL * T) // DX) - 1, (XH * T) // DX, -((-YL * T) // DY) - 1, (YH * T) // DY)


def hit_cells(k, i, j, cells):
    """Boxes of the same level k in `cells` meeting hull(H(box))."""
    m0, m1, n0, n1 = hull_range(hull(k, i, j), k)
    return [(m, n) for m in range(m0, m1 + 1) for n in range(n0, n1 + 1) if (m, n) in cells]


# ----------------------------------------------------------------------------------------------------------------
# Step 3. Inv(S minus int T) has at most one point.
def strictly_inside_T(k, i, j, lines_int):
    S = 1 << k
    for (a, b, r) in lines_int:
        if not (a * i + b * j + max(0, a) + max(0, b) < r * S):    # max over the 4 corners
            return False
    return True


def lines_integer():
    out = []
    for (nx, ny, r) in edge_lines():
        den = nx.denominator * ny.denominator * r.denominator
        rr = r * den
        require(rr.denominator == 1, "line scaling")
        out.append((int(nx * den), int(ny * den), int(rr)))
    return out


def step3_saddle():
    lines_int = lines_integer()

    def s_range(k):
        S = 1 << k
        return -(10 * S) // 7, (10 * S) // 7, -(3 * S) // 7, (3 * S) // 7

    def prune(cells, k):
        while True:
            pred, succ = set(), set()
            for (i, j) in cells:
                hits = hit_cells(k, i, j, cells)
                if hits:
                    succ.add((i, j))
                    pred.update(hits)
            keep = pred & succ
            if len(keep) == len(cells):
                return cells
            cells = keep

    k = 5
    i0, i1, j0, j1 = s_range(k)
    cells = {(i, j) for i in range(i0, i1 + 1) for j in range(j0, j1 + 1)
             if not strictly_inside_T(k, i, j, lines_int)}
    n_init = len(cells)
    cells = prune(cells, k)
    for k in range(6, K0 + 1):
        i0, i1, j0, j1 = s_range(k)
        cells = {(2 * i + a, 2 * j + b) for (i, j) in cells for a in (0, 1) for b in (0, 1)}
        cells = {(i, j) for (i, j) in cells if i0 <= i <= i1 and j0 <= j <= j1
                 and not strictly_inside_T(k, i, j, lines_int)}
        cells = prune(cells, k)
    require(len(cells) > 0, "pruning left nothing (p- itself must survive)")
    S = 1 << K0
    XM, HW = Fraction(-113135, 100000), Fraction(1, 100)
    x0, x1 = XM - HW, XM + HW
    for (i, j) in cells:
        require(x0 <= Fraction(i, S) and Fraction(i + 1, S) <= x1, "surviving box outside the cone region")
    # exact cone condition on N = {x0 <= x <= x1}: H(z) - H(w) = M(xi)(z - w), xi = (x_z + x_w)/2 in [x0, x1]
    E = [[Fraction(32598, 10000), Fraction(-920, 10000)], [B, B]]
    dE = E[0][0] * E[1][1] - E[0][1] * E[1][0]
    Ei = [[E[1][1] / dE, -E[0][1] / dE], [-E[1][0] / dE, E[0][0] / dE]]

    def mul(X, Y):
        return [[sum(X[r][t] * Y[t][s] for t in range(2)) for s in range(2)] for r in range(2)]

    def fwd(xi):      # E^-1 M(xi) E
        return mul(Ei, mul([[-2 * A * xi, 1], [B, 0]], E))

    def bwd(xi):      # E^-1 M(xi)^-1 E ; M(xi)^-1 = [[0, 1/B], [1, 2 A xi / B]] is affine in xi (det M = -B)
        return mul(Ei, mul([[0, 1 / B], [1, 2 * A * xi / B]], E))

    gains = []
    for fam, ex in ((fwd, 0), (bwd, 1)):          # ex = index of the expanded coordinate
        ot = 1 - ex
        mats = [fam(x0), fam(x1)]
        p = [m[ex][ex] for m in mats]
        q = [m[ex][ot] for m in mats]
        r = [m[ot][ex] for m in mats]
        t = [m[ot][ot] for m in mats]
        require(p[0] != 0 and (p[0] > 0) == (p[1] > 0), "cone: diagonal entry changes sign")
        gain = min(abs(v) for v in p) - max(abs(v) for v in q)
        require(gain > 1, "cone: no expansion")
        require(max(abs(v) for v in r) + max(abs(v) for v in t) <= gain, "cone: not invariant")
        gains.append(gain)
    log("step 3: S minus int T (%d boxes at level 5) pruned to %d boxes at level %d inside |x + 1.13135| <= 0.01;"
        % (n_init, len(cells), K0),
        "cone gains fwd %.4f bwd %.4f => Inv(S minus int T) has at most one point" % tuple(float(g) for g in gains))


# ----------------------------------------------------------------------------------------------------------------
# Step 5a. Exact cover of Lambda by boxes of side 2^-K0.
def cells_meeting_T(k):
    """Boxes at level k not separated from T by one of its edge lines (a superset of the boxes meeting T)."""
    S = 1 << k
    xs = [q[0] for q in QUAD]
    ys = [q[1] for q in QUAD]
    fl = lambda q: q.numerator // q.denominator
    i0, i1 = fl(min(xs) * S) - 1, fl(max(xs) * S) + 1
    j0, j1 = fl(min(ys) * S) - 1, fl(max(ys) * S) + 1
    lines_int = lines_integer()
    out = set()
    for i in range(i0, i1 + 1):
        for j in range(j0, j1 + 1):
            if all(a * i + b * j + min(0, a) + min(0, b) <= r * S for (a, b, r) in lines_int):
                out.add((i, j))
    return out


def select(cells, k):
    """C <- {B in C : B meets hull(H(B'')) for some B'' in C}, until stable."""
    while True:
        hits = set()
        for (i, j) in cells:
            hits.update(hit_cells(k, i, j, cells))
        if len(hits) == len(cells):
            return cells
        cells = hits


def build_cover():
    k = 6
    cells = select(cells_meeting_T(k), k)
    for k in range(7, K0 + 1):
        cells = {(2 * i + a, 2 * j + b) for (i, j) in cells for a in (0, 1) for b in (0, 1)}
        cells = select(cells, k)
    return cells


# ----------------------------------------------------------------------------------------------------------------
# Step 5b. Refinement around p+ by pure quadtree subdivision (no box is ever deleted), and the box graph.
def pplus_cell(k):
    """(floor(x+ 2^k), floor(y+ 2^k)) exactly, x+ = (sqrt(609) - 7)/28, y+ = 3 x+ / 10 (irrational)."""
    S = 1 << k
    return (isqrt(609 * S * S) - 7 * S) // 28, (isqrt(9 * 609 * S * S) - 21 * S) // 280


def refine(cover):
    leaves = {(K0, i, j) for (i, j) in cover}
    internal = set()
    for k in range(K0, KMAX):
        ic, jc = pplus_cell(k)
        todo = [(kk, i, j) for (kk, i, j) in leaves if kk == k and abs(i - ic) <= RWIN and abs(j - jc) <= RWIN]
        for c in todo:
            leaves.remove(c)
            internal.add(c)
            _, i, j = c
            for a in (0, 1):
                for b in (0, 1):
                    leaves.add((k + 1, 2 * i + a, 2 * j + b))
    return sorted(leaves), internal


def enumerate_edges(leaf_list, index, internal, cover):
    """For every leaf B, ALL leaves meeting hull(H(B)): descend the quadtree from the level-K0 boxes in range."""
    src, dst = [], []
    for n, (k, i, j) in enumerate(leaf_list):
        hl = hull(k, i, j)
        rng = {}

        def ranges(kk):
            r = rng.get(kk)
            if r is None:
                r = rng[kk] = hull_range(hl, kk)
            return r

        stack = []
        m0, m1, n0, n1 = ranges(K0)
        for m in range(m0, m1 + 1):
            for q in range(n0, n1 + 1):
                if (m, q) in cover:
                    stack.append((K0, m, q))
        while stack:
            c = stack.pop()
            t = index.get(c)
            if t is not None:
                src.append(n)
                dst.append(t)
            else:
                require(c in internal, "quadtree inconsistency")
                kk, m, q = c
                m0, m1, n0, n1 = ranges(kk + 1)
                for a in (0, 1):
                    for b in (0, 1):
                        if m0 <= 2 * m + a <= m1 and n0 <= 2 * q + b <= n1:
                            stack.append((kk + 1, 2 * m + a, 2 * q + b))
    return src, dst


def cross_check_edges(leaf_list, src, dst):
    """Independent recount: every leaf against every hull, at the common resolution 2^-KMAX (numpy int64,
    exact; magnitudes asserted below 2^63)."""
    KC = KMAX
    lim = 3 << (KC - 1)                       # 1.5 * 2^KC; every leaf lies in |x|, |y| <= 10/7 < 1.5
    Lx = np.array([i << (KC - k) for (k, i, j) in leaf_list], dtype=np.int64)
    Ux = np.array([(i + 1) << (KC - k) for (k, i, j) in leaf_list], dtype=np.int64)
    Ly = np.array([j << (KC - k) for (k, i, j) in leaf_list], dtype=np.int64)
    Uy = np.array([(j + 1) << (KC - k) for (k, i, j) in leaf_list], dtype=np.int64)
    require(int(np.abs(Lx).max()) < lim and int(np.abs(Ux).max()) < lim and int(np.abs(Ly).max()) < lim
            and int(np.abs(Uy).max()) < lim, "cross-check range")
    order = np.argsort(Lx, kind="stable")
    Lxs = Lx[order]
    wmax = int((Ux - Lx).max())
    clamp = lambda v: max(-lim, min(lim, v))
    pos = 0
    E = len(src)
    for n, (k, i, j) in enumerate(leaf_list):
        XL, XH, DX, YL, YH, DY = hull(k, i, j)
        T = 1 << KC
        fx0 = clamp(-((-XL * T) // DX)); fx1 = clamp((XH * T) // DX)      # ceil / floor in units 2^-KC
        fy0 = clamp(-((-YL * T) // DY)); fy1 = clamp((YH * T) // DY)
        a = int(np.searchsorted(Lxs, fx0 - wmax, "left"))
        b = int(np.searchsorted(Lxs, fx1, "right"))
        cand = order[a:b]
        ok = (Ux[cand] >= fx0) & (Ly[cand] <= fy1) & (Uy[cand] >= fy0)
        brute = set(cand[ok].tolist())
        start = pos
        while pos < E and src[pos] == n:
            pos += 1
        require(brute == set(dst[start:pos]), "edge enumeration disagrees with the brute-force recount")
    require(pos == E, "cross-check bookkeeping")


# ----------------------------------------------------------------------------------------------------------------
# Strongly connected components (iterative Tarjan) of the subgraph induced by `mask`.
def sccs(nnodes, adj, mask):
    index, low, onstack, stack, comps = {}, {}, set(), [], []
    counter = 0
    for v0 in range(nnodes):
        if not mask[v0] or v0 in index:
            continue
        work = [(v0, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0 and v not in index:
                index[v] = low[v] = counter
                counter += 1
                stack.append(v)
                onstack.add(v)
            succ = adj[v]
            descended = False
            while pi < len(succ):
                w = succ[pi]
                pi += 1
                if not mask[w]:
                    continue
                if w not in index:
                    work[-1] = (v, pi)
                    work.append((w, 0))
                    descended = True
                    break
                if w in onstack:
                    low[v] = min(low[v], index[w])
            if descended:
                continue
            work.pop()
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    x = stack.pop()
                    onstack.discard(x)
                    comp.append(x)
                    if x == v:
                        break
                comps.append(comp)
    return comps


# ----------------------------------------------------------------------------------------------------------------
# Step 5c. PROPOSAL of the certificate data (floats / decimal; nothing here is trusted).
def propose(leaf_list, src, dst, c_num, c_den):
    N = len(leaf_list)
    lev = np.array([c[0] for c in leaf_list])
    xlo = np.array([math.ldexp(c[1], -c[0]) for c in leaf_list])
    xhi = np.array([math.ldexp(c[1] + 1, -c[0]) for c in leaf_list])
    cx = 0.5 * (xlo + xhi)
    cy = np.array([math.ldexp(2 * c[2] + 1, -c[0] - 1) for c in leaf_list])
    # p+ and the eigen-data of DH(p+) in 80-digit decimal
    getcontext().prec = 80
    D = Decimal
    xp = (D(609).sqrt() - 7) / 28
    sq = (D(49) / 25 * xp * xp + D(3) / 10).sqrt()
    mu_u, mu_s = -D(7) / 5 * xp - sq, -D(7) / 5 * xp + sq
    lam1 = (-mu_u).ln()
    rho = (D(c_num).ln() - D(c_den).ln()) / 2
    bD = D(3) / 10
    rho0 = D(float(lam1))
    detV = (mu_u - mu_s) * bD                     # V = [[mu_u, mu_s], [b, b]] (eigenvectors of DH(p+))
    Vi = [[bD / detV, -mu_s / detV], [-bD / detV, mu_u / detV]]
    du = sum((mu_u * mu_u * (-2 * rho0).exp()) ** m for m in range(NSTEP))
    ds = sum((mu_s * mu_s * (-2 * rho0).exp()) ** m for m in range(NSTEP))
    pp = [Vi[0][0] ** 2 * du + Vi[1][0] ** 2 * ds,
          Vi[0][0] * Vi[0][1] * du + Vi[1][0] * Vi[1][1] * ds,
          Vi[0][1] ** 2 * du + Vi[1][1] ** 2 * ds]
    trp = pp[0] + pp[2]
    pp = [v / trp for v in pp]                    # metric of p+ (diagonal in the eigenbasis), trace 1
    # float Lyapunov metrics P(z) = sum_{m<NSTEP} e^{-2 m rho0} (DH^m z)^T Q (DH^m z), Q = metric of p+ (m = 0 part)
    Vin = np.array([[float(v) for v in Vi[0]], [float(v) for v in Vi[1]]])   # inverse of V (from the decimals)
    Q = Vin.T @ Vin
    Q /= np.trace(Q)
    r0 = float(rho0)
    a_, b_, c_, d_ = np.ones(N), np.zeros(N), np.zeros(N), np.ones(N)
    p00, p01, p11 = np.zeros(N), np.zeros(N), np.zeros(N)
    x, y = cx.copy(), cy.copy()
    for m in range(NSTEP):
        wgt = math.exp(-2 * m * r0)
        p00 += wgt * (a_ * a_ * Q[0, 0] + 2 * a_ * c_ * Q[0, 1] + c_ * c_ * Q[1, 1])
        p01 += wgt * (a_ * b_ * Q[0, 0] + (a_ * d_ + b_ * c_) * Q[0, 1] + c_ * d_ * Q[1, 1])
        p11 += wgt * (b_ * b_ * Q[0, 0] + 2 * b_ * d_ * Q[0, 1] + d_ * d_ * Q[1, 1])
        a_, b_, c_, d_ = -2.8 * x * a_ + c_, -2.8 * x * b_ + d_, 0.3 * a_, 0.3 * b_
        x, y = np.clip(1 + y - 1.4 * x * x, -2, 2), 0.3 * x
    tr = p00 + p11
    P = [p00 / tr, p01 / tr, p11 / tr]
    # core = boxes on cycles of the graph restricted to the refined region (all of them turn out to be tiny boxes
    # next to p+); they get the decimal metric of p+, and the potentials are forced to be monotone along core edges.
    adj = [[] for _ in range(N)]
    for s_, d_n in zip(src, dst):
        adj[s_].append(d_n)
    loc = (lev > K0).tolist()
    comps = sccs(N, adj, loc)
    selfloop = {s_ for s_, d_n in zip(src, dst) if s_ == d_n}
    core = sorted(v for comp in comps if len(comp) > 1 or comp[0] in selfloop for v in comp)
    iscore = np.zeros(N, bool)
    iscore[core] = True
    for v in core:
        P[0][v], P[1][v], P[2][v] = float(pp[0]), float(pp[1]), float(pp[2])
    S_ = np.array(src, dtype=np.int64)
    D_ = np.array(dst, dtype=np.int64)

    def gen_norm2(xv, P0, P1):        # largest generalized eigenvalue of (A(x)^T P1 A(x), P0)
        q00, q01, q11 = P1
        al = -2.8 * xv
        m00 = al * al * q00 + 0.6 * al * q01 + 0.09 * q11
        m01 = al * q00 + 0.3 * q01
        m11 = q00
        detP = P0[0] * P0[2] - P0[1] * P0[1]
        detM = m00 * m11 - m01 * m01
        t = m00 * P0[2] + m11 * P0[0] - 2 * m01 * P0[1]
        return (t + np.sqrt(np.maximum(t * t - 4 * detP * detM, 0))) / (2 * detP)

    P0 = [p[S_] for p in P]
    P1 = [p[D_] for p in P]
    w = 0.5 * np.log(np.maximum(gen_norm2(xlo[S_], P0, P1), gen_norm2(xhi[S_], P0, P1)))
    cc = iscore[S_] & iscore[D_]
    # decimal weights of the core edges (diagnostic only)
    def wdec(xv):
        al = -D(14) / 5 * xv
        m00 = al * al * pp[0] + 2 * al * bD * pp[1] + bD * bD * pp[2]
        m01 = al * pp[0] + bD * pp[1]
        m11 = pp[0]
        detP = pp[0] * pp[2] - pp[1] * pp[1]
        t = m00 * pp[2] + m11 * pp[0] - 2 * m01 * pp[1]
        return ((t + (t * t - 4 * detP * (m00 * m11 - m01 * m01)).sqrt()) / (2 * detP)).ln() / 2
    core_excess = None
    for e in np.flatnonzero(cc).tolist():
        k, i, j = leaf_list[src[e]]
        S2 = D(2) ** k
        ex = max(wdec(D(i) / S2), wdec(D(i + 1) / S2)) - lam1
        core_excess = ex if core_excess is None or ex > core_excess else core_excess
    # potentials: longest paths for weights w - rho + MARGIN (0 on core edges), Bellman-Ford in floats
    W = w - float(rho) + MARGIN
    W[cc] = 0.0
    o = np.argsort(D_, kind="stable")
    So, Do, Wo = S_[o], D_[o], W[o]
    starts = np.flatnonzero(np.r_[True, Do[1:] != Do[:-1]])
    heads = Do[starts]
    phi = np.zeros(N)
    converged = False
    for it in range(2000):
        cand = np.maximum.reduceat(phi[So] + Wo, starts)
        new = phi.copy()
        np.maximum.at(new, heads, cand)
        if np.array_equal(new, phi):
            converged = True
            break
        phi = new
        if phi.max() > 50:
            break
    info = dict(lam1=lam1, rho=rho, core=len(core), core_levels=sorted({int(lev[v]) for v in core}),
                core_edges=int(cc.sum()), core_excess=core_excess, bf_iters=it, converged=converged,
                phi_max=float(phi.max()))
    if not converged:
        log("proposal: Bellman-Ford did not converge (the exact checks below will fail)")
        phi = np.minimum(phi, 50.0)
    # integer matrices Pt[B] ~ 2^SC e^{-2 phi_B} P_B ; core boxes from the decimal metric of p+
    Pt = [None] * N
    two = D(2) ** SC
    for v in range(N):
        if iscore[v]:
            s = (-2 * D(float(phi[v]))).exp() * two
            Pt[v] = tuple(int((s * pv).to_integral_value()) for pv in pp)
        else:
            s = math.exp(-2.0 * float(phi[v]))
            Pt[v] = (int(math.ldexp(s * P[0][v], SC)), int(math.ldexp(s * P[1][v], SC)),
                     int(math.ldexp(s * P[2][v], SC)))
    return Pt, info


# ----------------------------------------------------------------------------------------------------------------
# Step 5d. EXACT checks of the certificate (Python integers only).
def exact_checks(leaf_list, src, dst, Pt, c_num, c_den):
    """Every Pt[B] positive definite, and for every edge B -> B' and both x-endpoints x of B:
       c Pt[B] - A(x)^T Pt[B'] A(x) is positive semidefinite, A(x) = DH = [[-2 a x, 1], [b, 0]].
       With x = ii / 2^k and At = 10 * 2^k * A(x) = [[-28 ii, 10 * 2^k], [3 * 2^k, 0]] (integers) this is
       c_num * 100 * 4^k * Pt[B] - c_den * At^T Pt[B'] At  PSD."""
    npd = sum(1 for (p00, p01, p11) in Pt if not (p00 > 0 and p00 * p11 - p01 * p01 > 0))
    fails = 0
    nchk = 0
    first = []
    prev = -1
    coef = None
    for e in range(len(src)):
        s_ = src[e]
        if s_ != prev:
            k, i, j = leaf_list[s_]
            Sk = 1 << k
            L = c_num * 100 * Sk * Sk
            p00, p01, p11 = Pt[s_]
            L00, L01, L11 = L * p00, L * p01, L * p11
            be, ga = 10 * Sk, 3 * Sk
            coef = []
            for ii in (i, i + 1):
                al = -28 * ii
                coef.append((c_den * al * al, c_den * 2 * al * ga, c_den * ga * ga,
                             c_den * al * be, c_den * be * ga, c_den * be * be))
            prev = s_
        q00, q01, q11 = Pt[dst[e]]
        for (c1, c2, c3, c4, c5, c6) in coef:
            r00 = L00 - (c1 * q00 + c2 * q01 + c3 * q11)
            r01 = L01 - (c4 * q00 + c5 * q01)
            r11 = L11 - c6 * q00
            nchk += 1
            if not (r00 >= 0 and r11 >= 0 and r00 * r11 >= r01 * r01):
                fails += 1
                if len(first) < 5:
                    first.append((leaf_list[s_], leaf_list[dst[e]]))
    return npd, nchk, fails, first


# ----------------------------------------------------------------------------------------------------------------
# Step 6. Exact Taylor bound: c <= sum_{m <= N} (2u)^m / m! <= exp(2u), i.e. (1/2) ln c <= u.
def taylor_ok(c_num, c_den, u):
    x = 2 * u
    term = Fraction(1)
    total = Fraction(1)
    for m in range(1, TAYLOR_N + 1):
        term = term * x / m
        total += term
    return Fraction(c_num, c_den) <= total


def main():
    mode = [a for a in ("--control", "--control-u", "--coarse") if a in ARGS]
    if mode:
        log("NEGATIVE CONTROL", mode, "- this run is expected to FAIL")
    log("c = %d / %d, target u = %s" % (C_NUM, C_DEN, U_STR))
    step1_escape()
    step2_trap()
    step3_saddle()
    cover = build_cover()
    log("step 5a: exact cover of Lambda at level %d: %d boxes" % (K0, len(cover)))
    leaf_list, internal = refine(cover)
    index = {c: n for n, c in enumerate(leaf_list)}
    levels = {}
    for c in leaf_list:
        levels[c[0]] = levels.get(c[0], 0) + 1
    log("step 5b: quadtree refinement around p+ down to level %d (window %dx%d per level): %d leaves "
        "(%d at level %d, %d finer), %d subdivided boxes"
        % (KMAX, 2 * RWIN + 1, 2 * RWIN + 1, len(leaf_list), levels.get(K0, 0), K0,
           len(leaf_list) - levels.get(K0, 0), len(internal)))
    src, dst = enumerate_edges(leaf_list, index, internal, cover)
    log("step 5b: box graph: %d edges (all leaves meeting each exact image hull)" % len(src))
    cross_check_edges(leaf_list, src, dst)
    log("step 5b: edge lists confirmed by an independent brute-force recount")
    Pt, info = propose(leaf_list, src, dst, C_NUM, C_DEN)
    log("step 5c: proposal: core = %d boxes (levels %s) with %d edges; max core edge weight - lambda1 = %.3e, "
        "(1/2)ln c - lambda1 = %.3e; Bellman-Ford %s after %d sweeps, potentials in [0, %.4f]"
        % (info["core"], info["core_levels"], info["core_edges"], float(info["core_excess"] or 0),
           float(info["rho"] - info["lam1"]), "converged" if info["converged"] else "FAILED",
           info["bf_iters"], info["phi_max"]))
    npd, nchk, fails, first = exact_checks(leaf_list, src, dst, Pt, C_NUM, C_DEN)
    log("step 5d: exact integer checks: %d matrices, %d not positive definite; %d edge checks "
        "(2 per edge), %d failed" % (len(Pt), npd, nchk, fails))
    for (b1, b2) in first:
        log("   failed edge", b1, "->", b2)
    require(npd == 0 and fails == 0, "integer certificate")
    require(taylor_ok(C_NUM, C_DEN, U), "c <= exp(2u)")
    log("step 6: exact Taylor bound c <= sum_{m<=%d} (2u)^m/m! <= exp(2u) holds, so (1/2) ln c <= u" % TAYLOR_N)
    log("CERTIFIED: h_top(H|K) <= (1/2) ln(%d/%d) <= %s" % (C_NUM, C_DEN, U_STR))
    if mode:
        log("NEGATIVE CONTROL DID NOT FAIL: something is wrong")
        sys.exit(1)
    print(json.dumps({"interval": [LOWER, U_STR]}))


if __name__ == "__main__":
    main()

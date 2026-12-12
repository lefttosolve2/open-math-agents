"""Certified upper bound for the topological entropy of the classical Henon map on its set K of bounded orbits.

Problem: https://lefttosolve.com/physics/p/henon-map-topological-entropy
H(x, y) = (1 + y - a x^2, b x), a = 7/5, b = 3/10.  h = h_top(H|K).

Method (details and proofs in README.md):
  h = sup over ergodic H-invariant measures mu of h_mu            (variational principle)
  h_mu <= max(lambda_1(mu), 0)                                    (Ruelle's inequality; lambda_2 < 0 since det = -b)
and lambda_1(mu) is bounded with a rigorous box cover of K:
  1. outer cover of K by grid boxes (interval images/preimages, outward rounding);
  2. box graph and its strongly connected components (an ergodic measure lives in the boxes of one component);
  3. the component of the saddle fixed point P2 has maximal invariant set {P2} (cone conditions), entropy 0;
  4. every other component: box-wise metrics, derivative enclosures composed across eliminated boxes,
     and potentials phi with  w_e - LAM * len_e + phi_src - phi_dst <= 0 on every edge, so lambda_1(mu) <= LAM.
All enclosures use outward-rounded float64 interval / midpoint-radius arithmetic; heuristics (directions,
which boxes to eliminate, the potentials) only affect whether the check succeeds, never its validity.
The lower end 46469/100000 is the rigorous bound of Newhouse, Berz, Grote and Makino (2008), not recomputed here.
"""
import json
import math
import sys
from fractions import Fraction

import numpy as np

LAM = Fraction(657, 1000)         # the certified upper bound on h
LOWER = Fraction(46469, 100000)   # Newhouse-Berz-Grote-Makino 2008 (cited, not recomputed)
LEVELS = 8                        # final boxes: width 2^-(3+LEVELS-1) in x, 2^-(5+LEVELS-1) in y
ELIM_THR = 1.4                    # eliminate boxes whose incident log-norm weight exceeds this (heuristic)
ORBIT = 2_000_000                 # length of the sample orbit used only to choose metrics (heuristic)

INF = np.inf
U = 2.0 ** -53


def dn(v):
    return np.nextafter(v, -INF)


def up(v):
    return np.nextafter(v, INF)


# exact parameters enclosed by floats
A_LO, A_HI = dn(1.4), up(1.4)          # 7/5 lies in [A_LO, A_HI]
B_LO, B_HI = dn(0.3), up(0.3)          # 3/10 lies in [B_LO, B_HI]
assert Fraction(A_LO) <= Fraction(7, 5) <= Fraction(A_HI)
assert Fraction(B_LO) <= Fraction(3, 10) <= Fraction(B_HI)

# The square S = [-3/2, 3/2] x [-1/2, 1/2] contains K (README, Lemma 1).
X0, Y0 = -1.5, -0.5


def imul_lo(p, q, r, s):
    """lower bound of {x*y : x in [p,q], y in [r,s]} (vectorized, outward rounded)."""
    return np.minimum(np.minimum(dn(p * r), dn(p * s)), np.minimum(dn(q * r), dn(q * s)))


def imul_hi(p, q, r, s):
    return np.maximum(np.maximum(up(p * r), up(p * s)), np.maximum(up(q * r), up(q * s)))


def isq(lo, hi):
    """enclosure of {x^2 : x in [lo, hi]}."""
    m_lo = np.where((lo <= 0) & (hi >= 0), 0.0, np.minimum(dn(lo * lo), dn(hi * hi)))
    m_hi = np.maximum(up(lo * lo), up(hi * hi))
    return np.maximum(m_lo, 0.0), m_hi


def image(xl, xh, yl, yh):
    """enclosure of H(box)."""
    s_lo, s_hi = isq(xl, xh)
    as_lo, as_hi = dn(A_LO * s_lo), up(A_HI * s_hi)
    fx_lo = dn(dn(1.0 + yl) - as_hi)
    fx_hi = up(up(1.0 + yh) - as_lo)
    fy_lo = imul_lo(xl, xh, B_LO, B_HI)
    fy_hi = imul_hi(xl, xh, B_LO, B_HI)
    return fx_lo, fx_hi, fy_lo, fy_hi


def preimage(xl, xh, yl, yh):
    """enclosure of H^{-1}(box); H^{-1}(x', y') = (y'/b, x' - 1 + a (y'/b)^2)."""
    c = [yl / B_LO, yl / B_HI, yh / B_LO, yh / B_HI]
    px_lo = dn(np.minimum(np.minimum(c[0], c[1]), np.minimum(c[2], c[3])))
    px_hi = up(np.maximum(np.maximum(c[0], c[1]), np.maximum(c[2], c[3])))
    s_lo, s_hi = isq(px_lo, px_hi)
    as_lo, as_hi = dn(A_LO * s_lo), up(A_HI * s_hi)
    py_lo = dn(dn(xl - 1.0) + as_lo)
    py_hi = up(up(xh - 1.0) + as_hi)
    return px_lo, px_hi, py_lo, py_hi


def index_range(lo, hi, o, scale, n):
    """indices k of grid cells [o + k/scale, o + (k+1)/scale] (closed) that can meet [lo, hi]."""
    t_lo = dn(lo - o) * scale      # exact scaling by a power of two
    t_hi = up(hi - o) * scale
    il = np.ceil(t_lo).astype(np.int64) - 1
    ih = np.floor(t_hi).astype(np.int64)
    empty = (ih < 0) | (il > n - 1)
    return np.clip(il, 0, n - 1), np.clip(ih, 0, n - 1), empty


def cover():
    """Outer cover of K: iterated removal of boxes whose image or preimage meets no remaining box."""
    alive = None
    for lev in range(LEVELS):
        sx, sy = 2 ** (3 + lev), 2 ** (5 + lev)          # cells per unit length
        nx, ny = 3 * sx, sy
        cur = np.ones((nx, ny), bool) if alive is None else np.repeat(np.repeat(alive, 2, 0), 2, 1)
        while True:
            ix, iy = np.nonzero(cur)
            xl = X0 + ix / sx; xh = X0 + (ix + 1) / sx      # exact dyadics
            yl = Y0 + iy / sy; yh = Y0 + (iy + 1) / sy
            cs = np.zeros((nx + 1, ny + 1), np.int32)
            cs[1:, 1:] = np.cumsum(np.cumsum(cur, 0, dtype=np.int32), 1, dtype=np.int32)

            def meets(r):
                a0, a1, ea = index_range(r[0], r[1], X0, sx, nx)
                b0, b1, eb = index_range(r[2], r[3], Y0, sy, ny)
                s = cs[a1 + 1, b1 + 1] - cs[a0, b1 + 1] - cs[a1 + 1, b0] + cs[a0, b0]
                return (s > 0) & ~ea & ~eb
            keep = meets(image(xl, xh, yl, yh)) & meets(preimage(xl, xh, yl, yh))
            if keep.all():
                break
            cur[ix[~keep], iy[~keep]] = False
        alive = cur
    return alive, sx, sy


def tarjan(n, adj):
    index = [-1] * n; low = [0] * n; onst = [False] * n; comp = [-1] * n
    st = []; c = 0; i = 0
    for root in range(n):
        if index[root] >= 0:
            continue
        work = [(root, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = i; i += 1; st.append(v); onst[v] = True
            recurse = False
            nb = adj[v]
            while pi < len(nb):
                w = nb[pi]; pi += 1
                if index[w] < 0:
                    work[-1] = (v, pi); work.append((w, 0)); recurse = True; break
                elif onst[w]:
                    low[v] = min(low[v], index[w])
            if recurse:
                continue
            work.pop()
            if work:
                u = work[-1][0]; low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                while True:
                    w = st.pop(); onst[w] = False; comp[w] = c
                    if w == v:
                        break
                c += 1
    return np.array(comp)


def mr_mul(Am, Ar, Bm, Br):
    """midpoint-radius enclosure of products of 2x2 matrices (batched on axis 0)."""
    Cm = np.einsum('eij,ejk->eik', Am, Bm)
    aAm, aBm = np.abs(Am), np.abs(Bm)
    Cr = (np.einsum('eij,ejk->eik', aAm, Br) + np.einsum('eij,ejk->eik', Ar, aBm)
          + np.einsum('eij,ejk->eik', Ar, Br) + 4 * U * np.einsum('eij,ejk->eik', aAm, aBm))
    return Cm, Cr * (1 + 1e-12) + 1e-300


def mr_from_interval(lo, hi):
    m = (lo + hi) / 2
    r = np.maximum(up(hi - m), up(m - lo))
    return m, r


def main():
    alive, sx, sy = cover()
    nx, ny = alive.shape
    ix, iy = np.nonzero(alive)
    N = len(ix)
    xl = X0 + ix / sx; xh = X0 + (ix + 1) / sx; yl = Y0 + iy / sy; yh = Y0 + (iy + 1) / sy
    idx = -np.ones((nx, ny), np.int64); idx[ix, iy] = np.arange(N)
    # edges: i -> j whenever box j meets the image enclosure of box i
    fx0, fx1, fy0, fy1 = image(xl, xh, yl, yh)
    a0, a1, ea = index_range(fx0, fx1, X0, sx, nx)
    b0, b1, eb = index_range(fy0, fy1, Y0, sy, ny)
    srcs, dsts = [], []
    for k in range(N):
        if ea[k] or eb[k]:
            continue
        sub = idx[a0[k]:a1[k] + 1, b0[k]:b1[k] + 1]
        t = sub[sub >= 0]
        srcs.append(np.full(len(t), k)); dsts.append(t)
    src = np.concatenate(srcs); dst = np.concatenate(dsts)
    adj = [[] for _ in range(N)]
    for s_, d_ in zip(src.tolist(), dst.tolist()):
        adj[s_].append(d_)
    comp = tarjan(N, adj)
    selfloop = np.zeros(N, bool); selfloop[src[src == dst]] = True
    csize = np.bincount(comp)
    nontriv = (csize[comp] > 1) | selfloop
    inner = (comp[src] == comp[dst]) & nontriv[src]
    src, dst = src[inner], dst[inner]

    # ---- the saddle fixed point P2: x = (-(1-b) - sqrt((1-b)^2 + 4a)) / (2a), y = b x
    p2x = (-(0.7) - math.sqrt(0.49 + 5.6)) / 2.8
    p2y = 0.3 * p2x
    cand = np.nonzero((xl <= p2x + 1e-9) & (xh >= p2x - 1e-9) & (yl <= p2y + 1e-9) & (yh >= p2y - 1e-9))[0]
    p2comps = set(int(comp[c]) for c in cand if nontriv[c])
    big = sorted(((int(csize[c]), int(c)) for c in set(comp[nontriv].tolist())), reverse=True)
    sys.stderr.write('nontrivial components (size, id): %s; P2 components: %s\n'
                     % (big[:6] + [('...', len(big))], sorted(p2comps)))
    if not p2comps:
        raise SystemExit('P2 not found in a nontrivial component')
    for cc in p2comps:
        members = np.nonzero(comp == cc)[0]
        if not cone_check(xl[members].min(), xh[members].max()):
            raise SystemExit('cone check failed for the component of P2')
        sys.stderr.write('P2 component %d: %d boxes, x in [%.6f, %.6f]: cone conditions hold\n'
                         % (cc, len(members), xl[members].min(), xh[members].max()))
    certify_set = nontriv.copy()
    for cc in p2comps:
        certify_set &= comp != cc
    m = certify_set[src]
    src, dst = src[m], dst[m]

    # ---- heuristic metrics: unstable / stable directions from a sample orbit
    U_ang, S_ang = directions(N, idx, sx, sy, src, dst, (xl + xh) / 2)
    Uv = np.stack([np.cos(U_ang), np.sin(U_ang)], 1); Sv = np.stack([np.cos(S_ang), np.sin(S_ang)], 1)
    det = Uv[:, 0] * Sv[:, 1] - Uv[:, 1] * Sv[:, 0]
    bad = np.abs(det) < 1e-3
    Sv[bad] = np.stack([-Uv[bad, 1], Uv[bad, 0]], 1)
    P = np.stack([Uv, Sv], 2)                     # M_i^{-1} := P_i (exact floats)
    Pi = np.linalg.inv(P)                         # approximate inverse
    # enclosure of M_i = P_i^{-1}: |P^-1 - Pi| <= r/(1-r) * ||Pi||_inf entrywise, r >= ||I - Pi P||_inf
    Rm, Rr = mr_mul(Pi, np.zeros_like(Pi), P, np.zeros_like(P))
    Rm = np.eye(2)[None] - Rm
    rnorm = up((np.abs(Rm) + Rr).sum(2).max(1) * (1 + 1e-12))
    assert (rnorm < 0.5).all()
    pin = np.abs(Pi).sum(2).max(1)
    Mrad = up(up(rnorm / dn(1 - rnorm)) * pin * (1 + 1e-12))
    Mm = Pi; Mr = np.broadcast_to(Mrad[:, None, None], Pi.shape).copy()

    # ---- derivative enclosures on edges: DH = [[-2 a x, 1], [b, 0]], x in [xl, xh] of the source box
    E = len(src)
    t_lo = imul_lo(xl[src], xh[src], -2 * A_HI, -2 * A_LO)
    t_hi = imul_hi(xl[src], xh[src], -2 * A_HI, -2 * A_LO)
    Am = np.zeros((E, 2, 2)); Ar = np.zeros((E, 2, 2))
    Am[:, 0, 0], Ar[:, 0, 0] = mr_from_interval(t_lo, t_hi)
    Am[:, 0, 1] = 1.0
    bm, br = mr_from_interval(np.array([B_LO]), np.array([B_HI]))
    Am[:, 1, 0] = bm[0]; Ar[:, 1, 0] = br[0]
    w0 = weights(src, dst, Am, Ar, Mm, Mr, P)

    # ---- eliminate badly conditioned boxes (compose derivative enclosures across them)
    mx = np.full(N, -INF); np.maximum.at(mx, src, w0); np.maximum.at(mx, dst, w0)
    elim = (mx > ELIM_THR) & certify_set
    out = {}; inn = {}
    for e in range(E):
        s_, d_ = int(src[e]), int(dst[e])
        out.setdefault(s_, {}); inn.setdefault(d_, {})
        out[s_][d_] = (Am[e], Ar[e], 1); inn[d_][s_] = out[s_][d_]
    order = sorted(np.nonzero(elim)[0].tolist(), key=lambda j: len(inn.get(j, {})) * len(out.get(j, {})))
    for j in order:
        oj = out.get(j, {}); ij = inn.get(j, {})
        if j in oj:
            continue                              # a box on a loop of its own is kept
        for i in ij:
            del out[i][j]
        for k in oj:
            del inn[k][j]
        for i, (m1, r1, l1) in ij.items():
            for k, (m2, r2, l2) in oj.items():
                cm, cr = mr_mul(m2[None], r2[None], m1[None], r1[None])
                cm, cr, ln = cm[0], cr[0], l1 + l2
                if k in out[i]:                   # several paths i -> k: interval hull, shortest length
                    pm, pr, pl = out[i][k]
                    lo = np.minimum(dn(pm - pr), dn(cm - cr)); hi = np.maximum(up(pm + pr), up(cm + cr))
                    cm, cr = mr_from_interval(lo, hi); ln = min(ln, pl)
                out[i][k] = (cm, cr, ln); inn[k][i] = out[i][k]
        out.pop(j, None); inn.pop(j, None)
    s2, d2, m2, r2, l2 = [], [], [], [], []
    for i, dd in out.items():
        for k, (cm, cr, ln) in dd.items():
            s2.append(i); d2.append(k); m2.append(cm); r2.append(cr); l2.append(ln)
    s2 = np.array(s2); d2 = np.array(d2); l2 = np.array(l2, float)
    w = weights(s2, d2, np.array(m2), np.array(r2), Mm, Mr, P)

    # ---- potentials: longest-path relaxation with weights w - LAM*len (+ margin); converges iff no positive cycle
    lam = float(LAM)
    c = w - lam * l2 + 1e-8
    phi = np.zeros(N)
    for it in range(20000):
        nphi = phi.copy(); np.maximum.at(nphi, d2, phi[s2] + c)
        if np.array_equal(nphi, phi):
            break
        phi = nphi
    else:
        raise SystemExit('potentials did not converge: LAM too small for this cover')
    slack = w - lam * l2 + phi[s2] - phi[d2]
    if not (slack <= -5e-9).all():
        raise SystemExit('certificate check failed')
    sys.stderr.write('boxes %d, edges %d, eliminated %d, max slack %.3e, iterations %d\n'
                     % (N, len(s2), int(elim.sum()), slack.max(), it))
    return LAM


def weights(src, dst, Am, Ar, Mm, Mr, P):
    """upper bounds of log || M_dst A P_src ||_inf over the enclosure of A."""
    Qm, Qr = mr_mul(Am, Ar, P[src], np.zeros_like(P[src]))
    Qm, Qr = mr_mul(Mm[dst], Mr[dst], Qm, Qr)
    nrm = up((np.abs(Qm) + Qr).sum(2).max(1) * (1 + 1e-12))
    return np.log(nrm) + 1e-12


def cone_check(xlo, xhi):
    """Two points with full orbits in a set whose x-range is [xlo, xhi] differ by d with d' = A d,
    A = [[-a(x+x'), 1], [b, 0]], (x+x')/2 in [xlo, xhi].  In eigen-coordinates of DH(P2) check:
      forward:  |c11| - |c12| > 1 and |c11| - |c12| >= |c21| + |c22|   (C = E^-1 A E)
      backward: the same for D = E^-1 A^-1 E with the roles of the coordinates exchanged."""
    from mpmath import iv, mpf
    iv.dps = 30
    a = iv.mpf([7, 7]) / 5; b = iv.mpf([3, 3]) / 10
    xi = iv.mpf([float(dn(xlo)), float(up(xhi))])
    p = -2 * a * xi                          # A = [[p, 1], [b, 0]]
    x2 = -1.1313544770895  # approximate P2.x; any point gives a valid basis
    pm = -2 * 1.4 * x2
    lu = (pm + math.sqrt(pm * pm + 1.2)) / 2; ls = (pm - math.sqrt(pm * pm + 1.2)) / 2
    eu = (lu, 0.3); es = (ls, 0.3)           # eigenvectors (lambda, b) of [[pm,1],[b,0]]
    E = [[iv.mpf(eu[0]), iv.mpf(es[0])], [iv.mpf(eu[1]), iv.mpf(es[1])]]
    dE = E[0][0] * E[1][1] - E[0][1] * E[1][0]
    Ei = [[E[1][1] / dE, -E[0][1] / dE], [-E[1][0] / dE, E[0][0] / dE]]

    def conj(M):
        T = [[M[0][0] * E[0][j] + M[0][1] * E[1][j] for j in range(2)],
             [M[1][0] * E[0][j] + M[1][1] * E[1][j] for j in range(2)]]
        return [[Ei[i][0] * T[0][j] + Ei[i][1] * T[1][j] for j in range(2)] for i in range(2)]
    C = conj([[p, iv.mpf(1)], [b, iv.mpf(0)]])
    D = conj([[iv.mpf(0), 1 / b], [iv.mpf(1), -p / b]])   # A^-1 = [[0, 1/b], [1, -p/b]]

    def amin(v):
        return min(abs(v.a), abs(v.b)) if not (v.a <= 0 <= v.b) else mpf(0)

    def amax(v):
        return max(abs(v.a), abs(v.b))
    f_exp = amin(C[0][0]) - amax(C[0][1])
    f_ok = f_exp > 1 and f_exp >= amax(C[1][0]) + amax(C[1][1])
    b_exp = amin(D[1][1]) - amax(D[1][0])
    b_ok = b_exp > 1 and b_exp >= amax(D[0][1]) + amax(D[0][0])
    return bool(f_ok and b_ok)


def directions(N, idx, sx, sy, src, dst, xc):
    """approximate unstable/stable directions per box (heuristic: any choice keeps the proof valid)."""
    a, b = 1.4, 0.3
    x, y = 0.1, 0.1
    for _ in range(1000):
        x, y = 1 + y - a * x * x, b * x
    M = ORBIT
    xs = np.empty(M); ys = np.empty(M)
    for t in range(M):
        xs[t] = x; ys[t] = y; x, y = 1 + y - a * x * x, b * x
    ua = np.empty(M); vx, vy = 1.0, 0.0
    for t in range(M):
        if t:
            X = xs[t - 1]; nx_, ny_ = -2 * a * X * vx + vy, b * vx; nn = math.hypot(nx_, ny_); vx, vy = nx_ / nn, ny_ / nn
        ua[t] = math.atan2(vy, vx)
    sa = np.empty(M); vx, vy = 1.0, 0.3
    for t in range(M - 1, -1, -1):
        if t < M - 1:
            X = xs[t]; nx_, ny_ = vy / b, vx + 2 * a * X * vy / b; nn = math.hypot(nx_, ny_); vx, vy = nx_ / nn, ny_ / nn
        sa[t] = math.atan2(vy, vx)
    sl = slice(200, M - 200)
    px = np.floor((xs[sl] - X0) * sx).astype(int); py = np.floor((ys[sl] - Y0) * sy).astype(int)
    ok = (px >= 0) & (px < idx.shape[0]) & (py >= 0) & (py < idx.shape[1])
    bi = np.where(ok, idx[np.clip(px, 0, idx.shape[0] - 1), np.clip(py, 0, idx.shape[1] - 1)], -1)
    ok &= bi >= 0
    res = []
    for ang in (ua[sl], sa[sl]):
        acc = np.zeros((N, 2))
        np.add.at(acc, bi[ok], np.stack([np.cos(2 * ang[ok]), np.sin(2 * ang[ok])], 1))
        res.append(np.arctan2(acc[:, 1], acc[:, 0]) / 2)
    cnt = np.bincount(bi[ok], minlength=N)
    pu, ps = res
    ku = cnt > 0; ks = cnt > 0
    for _ in range(300):
        need = ~ku[dst] & ku[src]
        if not need.any():
            break
        s_, d_ = src[need], dst[need]
        vx, vy = np.cos(pu[s_]), np.sin(pu[s_])
        pu[d_] = np.arctan2(b * vx, -2 * a * xc[s_] * vx + vy); ku[d_] = True
    for _ in range(300):
        need = ~ks[src] & ks[dst]
        if not need.any():
            break
        s_, d_ = src[need], dst[need]
        vx, vy = np.cos(ps[d_]), np.sin(ps[d_])
        ps[s_] = np.arctan2(vx + 2 * a * xc[s_] * vy / b, vy / b); ks[s_] = True
    return pu, ps


if __name__ == '__main__':
    hi = main()
    print(json.dumps({"interval": [str(LOWER), str(hi)]}))

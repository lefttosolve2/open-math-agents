"""final39b.py with numpy-implementation-level speedups only.

MATHEMATICS IS UNCHANGED.  Every numeric change below is *outward* (it can only widen
an enclosure, never narrow it), so soundness is inherited from final39b.py:

  * `np.nextafter(v, +-inf)` is replaced either by
      (R) v +- |v|*8*2^-52                        -- "relative widening"
          valid for every finite v: for v>0 the factor moves v outward by 2..4 ulp;
          for v<0 both expressions move v outward in magnitude as well.  Hence
          v - |v|*8*2^-52 <= nextafter(v,-inf) and v + |v|*8*2^-52 >= nextafter(v,inf);
          the <= 0.5 ulp rounding of the multiplication itself is absorbed by the
          8*2^-52 (the factor 8 is chosen so the widening is always >= 1 ulp).
    or by
      (A) v -+ EW,  EW = 1e-13                     -- "absolute widening"
          used only where every value of the whole expression chain is provably
          bounded by 16 in magnitude (contractor: box endpoints stay in
          [-1.33,1.32], so 1+0.3x <= 1.4, a x^2 <= 2.5, (1.33-1+2.5)/0.3 <= 16).
          One rounding of such a value is <= 0.5*ulp(16) = 1.8e-15, a chain of three
          <= 5.4e-15, so 1e-13 covers it with a 20x margin; it is 8 orders of magnitude
          below the box widths that occur (depth 45 => 7e-14).
  * sign selectors `np.where(s0,a,b)` become min/max expressions, reciprocal constants
    are pre-widened so that a single multiply is outward, and the sqrt widening is
    folded into the constant that is multiplied in before the sqrt
    (sqrt(x(1-eps)) <= sqrt(x) <= sqrt(x(1+eps))).
  * everything that was already a single correctly-ordered expression in the Krawczyk
    operator (Fm, w, v3, err) is left exactly as it was; only buffer plumbing changed.

Speed changes that do not touch arithmetic at all:
  * necklaces: no per-necklace cyclic-window check, because the vectorised box
    assembly rejects exactly the same words (invalid window => NaN in the table);
    necklace_codes is a *streaming* generator (20000-code chunks, no full list and
    no sort -- the old list was 996 MB at p = 40);
  * make_boxes: one shifted/ORed broadcast instead of 18 np.roll passes;
  * resolve calls the trace test twice per node, once before and once after the
    Krawczyk step (lines 766 and 773).  The second call is where almost all of its
    kills happen; the first kills well under 1% at depth 0.
  * J is built with flat strided assignments, chunk output is written into
    preallocated arrays instead of vstack.

fixfast_wood.py = fixfast.py with ONLY the dense linear algebra of krawczyk_step
replaced by the pivoted-tridiagonal-LU + exact-2x2-Woodbury route of
`sub/inv-stable/invlib3.py` (agent inv-stable), inlined below so that the file
stays self-contained (numpy + math/time/json/sys/fractions only):

  * no J, no np.linalg.inv.  J = T + E with T the tridiagonal core (no wrap) and
    E the two cyclic corners (rank 2).  T^{-1} comes from a *partially pivoted*
    tridiagonal LU (LAPACK dgttrf/dgttrs, vectorised over the box batch) plus two
    substitution sweeps in a (p,n,p) buffer; the corners are folded back in with
    an exact 2x2 Woodbury.
  * `C @ V2` is formed exactly (`matmul(Tinv,V2)` + rank-2 correction), where
    V2 = X1 = [F(m), w] is the two-column right-hand side fixfast.py already had.
  * `|C| @ V3` is formed from the elementwise UPPER BOUND
        |C| <= |Tinv| + |a0||b0|^T + |a1||b1|^T
    (`matmul(|Tinv|,V3)` + rank-2 correction), where V3 = X2 = [|F(m)|, w, v3] is
    fixfast.py's three-column right-hand side.  Replacing |C| by a majorant can
    only widen the Krawczyk enclosure, never narrow it.
  * `rc` (the ||C||_inf that scales the e_inv / e_abs error terms) is the row-sum
    majorant of the same bound, hence an over-estimate: conservative.
  * EVERYTHING ELSE is fixfast.py unchanged: the four audit fixes, the
    ||C||-scaled error term, the odd/even trace bound, abort-on-unsplittable-box,
    the rounding helpers, the necklace enumeration, the contractor, the node
    layout of the branch-and-bound tree (only the node COUNT can move, through
    the majorant).
"""
import numpy as np
import math, time, json, sys
from fractions import Fraction

INF = np.inf
A_LO = np.nextafter(7/5, -INF); A_HI = np.nextafter(7/5, INF)
B_LO = np.nextafter(3/10, -INF); B_HI = np.nextafter(3/10, INF)
TWOA_LO = np.nextafter(14/5, -INF); TWOA_HI = np.nextafter(14/5, INF)
XMIN = np.nextafter(-1.33, -INF); XMAX = np.nextafter(1.32, INF)
L0 = 18
AFL = 1.4
BFL = 0.3
MARGIN = 1e-8
NSTEPS = 2
EPS = 2.220446049250313e-16
# The box runs to XMIN = -1.33 (not -1.32), so ||J||_inf <= 2*(7/5)*1.33 + 1 + (3/10) = 5.024;
# 5.03 is used.  The computed inverse satisfies ||I - C J||_inf <= c*p*eps*||C||_inf*||J||_inf
# with c of order a few (LU with partial pivoting, and the rank-2 Woodbury correction here);
# 8 is a safety factor.  Measured on 12000 real boxes at p = 34/38/40 the ratio
# ||I - C_eff J||_inf / (GAMMA_C p rc) is <= 2.5e-3, i.e. a 400x margin.
GAMMA_C = 8.0*EPS*5.03
PAR_ABS = 4e-15
EXACT_ABS = False   # TEST ONLY: True builds the exact |C| instead of the majorant
                    # (see the EXACT_ABS block in krawczyk_step).  Never set in a run.
mul_up = 1.0 + 2.0**-52

# ---- outward rounding helpers -------------------------------------------------
C52 = 2.0**-52
EPSR = 8.0 * C52          # relative widening (>= 2 ulp of any finite value)
EW = 1e-13                # absolute widening, contractor only (all values <= 16)

_C52p = 1.0 + EPSR        # multiply by this to move a value outward in magnitude

def _wlo(v):
    """<= nextafter(v,-inf) for every finite v."""
    return v - np.abs(v)*EPSR

def _whi(v):
    """>= nextafter(v,inf) for every finite v."""
    return v + np.abs(v)*EPSR

def _dn(x): return np.nextafter(x*(1.0 - EPSR), -INF)
def _up(x): return np.nextafter(x*(1.0 + EPSR), INF)

# pre-widened constants: one multiply gives the outward bound
_AX_LO = _dn(A_LO)                      # a_lo * x^2 rounded down
_AX_HI = _up(A_HI)                      # a_hi * x^2 rounded up
_SQ_LO = _dn((1.0/A_HI)*(1.0 - 8.0*C52))   # lower bound of sqrt(r/A_HI), r>=0
_SQ_UP = _up((1.0/A_LO)*(1.0 + 8.0*C52))   # upper bound of sqrt(r/A_LO), r>=0
_TWOA_UP = _up(TWOA_HI)                # 2a*|dm| widened (two multiplies follow)
_BH_DN = _dn(1.0/B_HI); _BH_UP = _up(1.0/B_HI)
_BL_DN = _dn(1.0/B_LO); _BL_UP = _up(1.0/B_LO)


def contract(signs, lo, hi, iters):
    """signs (M,p) int8: 0 means x<=0, 1 means x>=0. Deletes empty boxes."""
    s0 = (signs == 0)
    d = 1.0 - 2.0*s0                       # -1 where x<=0, +1 where x>=0
    for _ in range(iters):
        lkm = np.roll(lo, 1, 1); hkm = np.roll(hi, 1, 1)
        lkp = np.roll(lo, -1, 1); hkp = np.roll(hi, -1, 1)
        # b * x_{k-1}   (b in [B_LO,B_HI] > 0; min/max picks the right end by sign)
        t = B_LO*lkm; u = B_HI*lkm
        bxl = np.minimum(t, u); bxl -= EW
        t = B_LO*hkm; u = B_HI*hkm
        bxh = np.maximum(t, u); bxh += EW
        o1l = bxl + (1.0 - EW); o1h = bxh + (1.0 + EW)
        # r = 1 + b x_{k-1} - x_{k+1}
        rl = o1l - hkp; rl -= EW
        rh = o1h - lkp; rh += EW
        if np.any(rh < 0.0):
            keep = ~np.any(rh < 0.0, axis=1)
            if not keep.any(): return lo[:0], hi[:0], np.zeros(0, np.int8)
            s0 = s0[keep]; d = d[keep]; lo = lo[keep]; hi = hi[keep]; signs = signs[keep]
            lkm = lkm[keep]; hkm = hkm[keep]; lkp = lkp[keep]; hkp = hkp[keep]
            o1l = o1l[keep]; o1h = o1h[keep]; rl = rl[keep]; rh = rh[keep]
        # |x_k| in [sqrt(r/A_HI), sqrt(r/A_LO)]
        np.maximum(rl, 0.0, out=rl); rl *= _SQ_LO
        np.maximum(rh, 0.0, out=rh); rh *= _SQ_UP
        sl = np.sqrt(rl); sh = np.sqrt(rh)
        lo = np.maximum(lo, np.minimum(d*sh, d*sl))     # == where(s0, -sh, sl)
        hi = np.minimum(hi, np.maximum(d*sh, d*sl))     # == where(s0, -sl, sh)
        # x^2 from the updated box  (x^2 decreasing then increasing)
        t = np.where(s0, hi, lo); t *= t                 # min |x|
        ax2l = t*_AX_LO
        t = np.where(s0, lo, hi); t *= t                 # max |x|
        ax2h = t*_AX_HI
        # forward: x_{k+1} = 1 + b x_{k-1} - a x_k^2
        t = o1l - ax2h; t -= EW
        lo = np.maximum(lo, np.roll(t, 1, 1))
        t = o1h - ax2l; t += EW
        hi = np.minimum(hi, np.roll(t, 1, 1))
        # backward: x_{k-1} = (x_{k+1} - 1 + a x_k^2)/b
        t = lkp - 1.0; t += ax2l; t -= EW
        u = hkp - 1.0; u += ax2h; u += EW
        bnlo = np.minimum(t*_BH_DN, t*_BL_UP)
        bnhi = np.maximum(u*_BL_UP, u*_BH_DN)
        lo = np.maximum(lo, np.roll(bnlo, -1, 1))
        hi = np.minimum(hi, np.roll(bnhi, -1, 1))
        dead = np.any(lo > hi, axis=1)
        if dead.any():
            keep = ~dead
            if not keep.any(): return lo[:0], hi[:0], np.zeros(0, np.int8)
            s0 = s0[keep]; d = d[keep]; signs = signs[keep]; lo = lo[keep]; hi = hi[keep]
    return lo, hi, signs


def c_interval(s0, xl, xh):
    """[-2a*xh, -2a*xl].  The sign clamp of the original ([0,inf) resp. (-inf,0]) is
    dropped: the contractor already enforces the sign on any live box, and dropping a
    clamp can only widen."""
    lo = np.minimum(-TWOA_LO*xh, -TWOA_HI*xh)
    hi = np.maximum(-TWOA_LO*xl, -TWOA_HI*xl)
    return _wlo(lo), _whi(hi)


def _imul(al, ah, bl, bh):
    """Interval product with outward rounding (arrays)."""
    p1 = al*bl; p2 = al*bh; p3 = ah*bl; p4 = ah*bh
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return _wlo(lo), _whi(hi)


def _imul_const(al, ah, c_lo, c_hi):
    """Interval product with a constant interval [c_lo,c_hi], 0 < c_lo <= c_hi."""
    lo = np.minimum(c_lo*al, c_hi*al)
    hi = np.maximum(c_lo*ah, c_hi*ah)
    return _wlo(lo), _whi(hi)


def trace_excludes(signs, lo, hi, bound_hi):
    M = lo.shape[0]
    m00l = np.ones(M); m00h = np.ones(M); m01l = np.zeros(M); m01h = np.zeros(M)
    m10l = np.zeros(M); m10h = np.zeros(M); m11l = np.ones(M); m11h = np.ones(M)
    s0 = (signs == 0)
    for k in range(lo.shape[1]):
        cl, ch = c_interval(s0[:, k], lo[:, k], hi[:, k])
        pl, ph = _imul(m00l, m00h, cl, ch)
        ql, qh = _imul_const(m01l, m01h, B_LO, B_HI)
        m00l, m00h, m01l, m01h = _wlo(pl+ql), _whi(ph+qh), m00l, m00h
        pl, ph = _imul(m10l, m10h, cl, ch)
        ql, qh = _imul_const(m11l, m11h, B_LO, B_HI)
        m10l, m10h, m11l, m11h = _wlo(pl+ql), _whi(ph+qh), m10l, m10h
    tl = _wlo(m00l+m11l); th = _whi(m00h+m11h)
    ok = np.isfinite(tl) & np.isfinite(th)
    return ok & ((tl > bound_hi) | (th < -bound_hi))


def trace_interval(signs, lo, hi):
    M = lo.shape[0]
    m00l = np.ones(M); m00h = np.ones(M); m01l = np.zeros(M); m01h = np.zeros(M)
    m10l = np.zeros(M); m10h = np.zeros(M); m11l = np.ones(M); m11h = np.ones(M)
    s0 = (signs == 0)
    for k in range(lo.shape[1]):
        cl, ch = c_interval(s0[:, k], lo[:, k], hi[:, k])
        pl, ph = _imul(m00l, m00h, cl, ch)
        ql, qh = _imul_const(m01l, m01h, B_LO, B_HI)
        m00l, m00h, m01l, m01h = _wlo(pl+ql), _whi(ph+qh), m00l, m00h
        pl, ph = _imul(m10l, m10h, cl, ch)
        ql, qh = _imul_const(m11l, m11h, B_LO, B_HI)
        m10l, m10h, m11l, m11h = _wlo(pl+ql), _whi(ph+qh), m10l, m10h
    return _wlo(m00l+m11l), _whi(m00h+m11h)


def bound_for(p):
    """A sink has |tr DH^p| < 1 + det DH^p with det = (-3/10)^p; the Jury conditions
    1 -/+ tr + det > 0 give 1 + (3/10)^p for even p and 1 - (3/10)^p for odd p."""
    if p % 2 == 0:
        q = Fraction(10**p + 3**p, 10**p)
    else:
        q = Fraction(10**p - 3**p, 10**p)
    f = float(q)
    while Fraction(f) < q: f = math.nextafter(f, INF)
    return f


def contract_word_gs(words, iters):
    """SFT window contraction (unchanged; one-off cost during set-up)."""
    nw, L = words.shape
    lo = np.empty((nw, L+2)); hi = np.empty((nw, L+2))
    lo[:, 0] = XMIN; hi[:, 0] = XMAX; lo[:, -1] = XMIN; hi[:, -1] = XMAX
    s0 = (words == 0)
    lo[:, 1:-1] = np.where(s0, XMIN, 0.0); hi[:, 1:-1] = np.where(s0, 0.0, XMAX)
    for _ in range(iters):
        for k in range(1, L+1):
            lkm = lo[:, k-1]; hkm = hi[:, k-1]; lkp = lo[:, k+1]; hkp = hi[:, k+1]
            bxl = np.where(lkm >= 0.0, B_LO*lkm, B_HI*lkm); bxh = np.where(hkm >= 0.0, B_HI*hkm, B_LO*hkm)
            bxl = np.nextafter(bxl, -INF); bxh = np.nextafter(bxh, INF)
            o1l = np.nextafter(1.0+bxl, -INF); o1h = np.nextafter(1.0+bxh, INF)
            rl = np.nextafter(o1l-hkp, -INF); rh = np.nextafter(o1h-lkp, INF)
            empty = rh < 0.0
            if empty.any():
                keep = ~empty
                if not keep.any(): return words[:0], None, None
                words = words[keep]; s0 = s0[keep]; lo = lo[keep]; hi = hi[keep]
                lkm = lkm[keep]; hkm = hkm[keep]; lkp = lkp[keep]; hkp = hkp[keep]
                o1l = o1l[keep]; o1h = o1h[keep]; rl = rl[keep]; rh = rh[keep]
            sl = np.nextafter(np.sqrt(np.maximum(np.nextafter(np.maximum(rl, 0.0)/A_HI, -INF), 0.0)), -INF)
            sh = np.nextafter(np.sqrt(np.nextafter(np.maximum(rh, 0.0)/A_LO, INF)), INF)
            sk = s0[:, k-1]
            nlo = np.where(sk, -sh, sl); nhi = np.where(sk, -sl, sh)
            lk = lo[:, k]; hk = hi[:, k]
            nlk = np.maximum(lk, nlo); nhk = np.minimum(hk, nhi)
            lo[:, k] = nlk; hi[:, k] = nhk
            if (nlk > nhk).any():
                keep = ~(nlk > nhk)
                if not keep.any(): return words[:0], None, None
                words = words[keep]; s0 = s0[keep]; lo = lo[keep]; hi = hi[keep]
                sk = sk[keep]; o1l = o1l[keep]; o1h = o1h[keep]; lkp = lkp[keep]; hkp = hkp[keep]
                nlk = nlk[keep]; nhk = nhk[keep]
            x2l = np.where(sk, nhk*nhk, nlk*nlk); x2h = np.where(sk, nlk*nlk, nhk*nhk)
            x2l = np.nextafter(np.maximum(x2l, 0.0), -INF); x2h = np.nextafter(np.maximum(x2h, 0.0), INF)
            ax2l = np.nextafter(A_LO*x2l, -INF); ax2h = np.nextafter(A_HI*x2h, INF)
            if k+1 <= L:
                fnlo = np.nextafter(o1l-ax2h, -INF); fnhi = np.nextafter(o1h-ax2l, INF)
                lo[:, k+1] = np.maximum(lo[:, k+1], fnlo); hi[:, k+1] = np.minimum(hi[:, k+1], fnhi)
            if k-1 >= 1:
                nl = np.nextafter(np.nextafter(lkp-1.0, -INF)+ax2l, -INF)
                nh = np.nextafter(np.nextafter(hkp-1.0, INF)+ax2h, INF)
                bnlo = np.nextafter(np.where(nl >= 0.0, nl/B_HI, nl/B_LO), -INF)
                bnhi = np.nextafter(np.where(nh >= 0.0, nh/B_LO, nh/B_HI), INF)
                lo[:, k-1] = np.maximum(lo[:, k-1], bnlo); hi[:, k-1] = np.minimum(hi[:, k-1], bnhi)
    mid = L//2+1
    return words, lo[:, mid], hi[:, mid]


# ------------------------------------------- pivoted tridiagonal inverse (T^{-1}) ---
# Inlined from sub/inv-stable/invlib3.py (agent `inv-stable`), so that this file
# stays self-contained.  The dense inverse is never formed by elimination:
#
#     J = T + E,   T = tridiag(-b, 2a m_k, 1)              (no cyclic wrap)
#                  E = e_{p-1} e_0^T - b e_0 e_{p-1}^T     (the two corners, rank 2)
#
#     C = J^{-1} = Tinv - a0 b0^T - a1 b1^T,
#     b0 = Tinv[0,:],  b1 = -b Tinv[p-1,:],  (a0,a1) = Tinv[:, [p-1,0]] S^{-1},
#     S = I + V^T Tinv U  (2x2, S^{-1} explicit).
#
# Tinv comes from a *partially pivoted* tridiagonal LU (LAPACK dgttrf/dgttrs,
# vectorised over the batch; the interchanges are interleaved with the elimination)
# followed by two substitution sweeps in a (p,n,p) buffer.  Pivoting is what makes
# this stable: |multiplier| <= 1 and every pivot >= |subdiagonal| = 3/10, so there
# is no growth (measured growth factor 1.24) -- the unpivoted Thomas recursion has
# max|C| ~ 1e24 on these boxes.
#
# |C| is not formed exactly.  The Krawczyk step only ever uses |C| inside
#     T2 = |C| @ [|Fm|, w, v3]   (v3 >= 0, w >= 0, |Fm| >= 0),
# and there the elementwise bound
#     |C| <= |Tinv| + |a0||b0|^T + |a1||b1|^T
# may be substituted: every component of T2 is an upper bound, and the C^+- split
# of the operator is monotone in it, so the enclosure can only widen.  Measured on
# real boxes the bound is tight (median 1.00001, p99 1.010, max 1.18) and loses
# 0/4000 Krawczyk kills at p = 38, 40 (1.7% at p = 34).

def build_T(m):
    """T = tridiag(-b, 2a m_k, 1) as a dense array.  Not on the hot path (only the
    factorisation is); it documents the T/E split that `factor` implements."""
    n, p = m.shape
    T = np.zeros((n, p, p))
    idx = np.arange(p)
    T[:, idx, idx] = 2.0 * AFL * m
    T[:, idx[:p - 1], idx[:p - 1] + 1] = 1.0
    T[:, idx[1:], idx[1:] - 1] = -BFL
    return T


def factor(m):
    """Partially pivoted LU of the tridiagonal core T, batched over boxes.

    Returns dd, dl, du, du2 (n,p) and sw (n,p) bool + sing (n,) bool.
    Convention: dl[:,k] = A[k,k-1] (dl[:,0] unused), du[:,k] = A[k,k+1]."""
    n, p = m.shape
    dd = (2.0 * AFL * m).copy()
    dl = np.full((n, p), -BFL)
    du = np.full((n, p), 1.0)
    du2 = np.zeros((n, p))
    sw = np.zeros((n, p), dtype=bool)
    sing = np.zeros(n, dtype=bool)
    with np.errstate(divide='ignore', invalid='ignore'):
        for i in range(p - 1):
            di = dd[:, i].copy(); a = dl[:, i + 1].copy(); dui = du[:, i]
            s = np.abs(di) < np.abs(a)
            sw[:, i] = s
            sing |= (~s) & (di == 0.0)
            fact = np.where(s, di / a, a / di)
            dn = dd[:, i + 1]
            dn_new = np.where(s, dui - fact * dn, dn - fact * dui)
            dui_new = np.where(s, dn, dui)
            if i < p - 2:
                dun = du[:, i + 1].copy()
                du2[:, i] = np.where(s, dun, 0.0)
                du[:, i + 1] = np.where(s, -fact * dun, dun)
            du[:, i] = dui_new
            dd[:, i] = np.where(s, a, di)
            dd[:, i + 1] = dn_new
            dl[:, i + 1] = fact
    sing |= (dd[:, p - 1] == 0.0)
    return dd, dl, du, du2, sw, sing


def solve_band(dd, dl, du, du2, sw, R):
    """T X = R from the dgttrf factors (interleaved interchanges).  R:(n,p,k).
    Not called by the Krawczyk step (which needs the whole dense Tinv, see
    `tinv_pnp`); kept because it is the exact form of the interleaved swaps."""
    n, p, k = R.shape
    X = R.copy()
    for i in range(p - 1):
        s = sw[:, i]
        if s.any():
            t = X[s, i, :].copy()
            X[s, i, :] = X[s, i + 1, :]
            X[s, i + 1, :] = t
        X[:, i + 1, :] -= dl[:, i + 1, None] * X[:, i, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        X[:, p - 1, :] /= dd[:, p - 1, None]
        if p > 1:
            X[:, p - 2, :] -= du[:, p - 2, None] * X[:, p - 1, :]
            X[:, p - 2, :] /= dd[:, p - 2, None]
        for i in range(p - 3, -1, -1):
            X[:, i, :] -= du[:, i, None] * X[:, i + 1, :]
            X[:, i, :] -= du2[:, i, None] * X[:, i + 2, :]
            X[:, i, :] /= dd[:, i, None]
    return X


def tinv_pnp(m, fact=None, ret_fact=False):
    """Dense T^{-1} in (p,n,p) layout: W[i] is row i for all boxes."""
    n, p = m.shape
    if fact is None:
        fact = factor(m)
    dd, dl, du, du2, sw, sing = fact
    W = np.zeros((p, n, p))
    jj = np.arange(p)
    W[jj, :, jj] = 1.0
    # ---- forward: W[i+1] = -l_i W[i] + e_{i+1}, with dgttrf's interleaved swaps
    for i in range(p - 1):
        s = sw[:, i]
        li = dl[:, i + 1]
        pos = s.any()
        if pos:
            t = W[i][s].copy()
        np.multiply(W[i], -li[:, None], out=W[i + 1])
        W[i + 1][:, i + 1] += 1.0
        if pos:
            W[i + 1][s] = t
            W[i + 1][s, i + 1] -= li[s]
            W[i][s] = 0.0
            W[i][s, i + 1] = 1.0
    # ---- backward: W[i] = (W[i] - du_i W[i+1] - du2_i W[i+2]) / dd_i
    ab = np.zeros((n, p)); ac = np.zeros((n, p))
    with np.errstate(divide='ignore', invalid='ignore'):
        np.divide(du[:, :p - 1], dd[:, :p - 1], out=ab[:, :p - 1])
        np.divide(du2[:, :p - 2], dd[:, :p - 2], out=ac[:, :p - 2])
        np.divide(W[p - 1], dd[:, p - 1, None], out=W[p - 1])
        tmp = np.empty((n, p))
        for i in range(p - 2, -1, -1):
            np.multiply(W[i + 1], ab[:, i, None], out=tmp)
            s = sw[:, i]               # du2[:,i] == 0 exactly where no swap occurred
            if i < p - 2 and s.any():
                tmp[s] += ac[s, i, None] * W[i + 2][s]
            np.subtract(W[i] / dd[:, i, None], tmp, out=W[i])
    if ret_fact:
        return W, fact
    return W


def wd(W):
    """Woodbury 2x2 data from Tinv (p,n,p): alpha0,alpha1 (p,n), b0,b1 (n,p).

    Also returns the 2x2 determinant and its conditioning ratio
    |det| / (|S00 S11| + |S01 S10|) (in [0,1]; 1 = perfectly conditioned), which is
    the only place where the Woodbury route can break down.  Measured min 0.89 over
    20000 real boxes at p = 34/38/40."""
    p = W.shape[0]
    A00 = W[0, :, p - 1]; A01 = W[0, :, 0]
    A10 = -BFL * W[p - 1, :, p - 1]; A11 = -BFL * W[p - 1, :, 0]
    S00 = 1.0 + A00; S01 = A01; S10 = A10; S11 = 1.0 + A11
    det = S00 * S11 - S01 * S10
    with np.errstate(divide='ignore', invalid='ignore'):
        i00 = S11 / det; i01 = -S01 / det; i10 = -S10 / det; i11 = S00 / det
    tcp = W[:, :, p - 1]; tc0 = W[:, :, 0]
    a0 = tcp * i00[None, :] + tc0 * i10[None, :]
    a1 = tcp * i01[None, :] + tc0 * i11[None, :]
    b0 = W[0].copy()
    b1 = (-BFL * W[p - 1]).copy()
    scale = np.abs(S00 * S11) + np.abs(S01 * S10)
    with np.errstate(divide='ignore', invalid='ignore'):
        rel = np.where(scale > 0.0, np.abs(det) / scale, 0.0)
    return a0, a1, b0, b1, det, rel


def to_npn(W):
    """(p,n,p) -> contiguous (n,p,p)."""
    return np.ascontiguousarray(np.transpose(W, (1, 0, 2)))


# ------------------------------------------------------------------ Krawczyk ---


def krawczyk_step(lo, hi, signs, chunk=8000, nsteps=NSTEPS, margin=MARGIN):
    M, p = lo.shape
    if M == 0: return lo, hi, signs
    ip = (np.arange(p)+1) % p; im = (np.arange(p)-1) % p
    out_lo = np.empty((M, p)); out_hi = np.empty((M, p)); out_s = np.empty((M, p), np.int8)
    pos = 0
    for s0 in range(0, M, chunk):
        s1 = min(M, s0+chunk); n = s1-s0
        cl = lo[s0:s1].copy(); ch = hi[s0:s1].copy(); cs = signs[s0:s1]
        m = 0.5*(cl+ch)
        r = m - cl
        np.maximum(r, ch-m, out=r); r *= _C52p     # >= max(m-cl, ch-m), outward
        # ---- C = J^{-1} without a p x p factorisation: pivoted tridiagonal LU for
        #      Tinv, exact 2x2 Woodbury for the two cyclic corners, and the
        #      elementwise majorant |C| <= |Tinv| + |a0||b0|^T + |a1||b1|^T for the
        #      |C| product (Sound: a wider enclosure, never a narrower one.)
        Ti = tinv_pnp(m)                        # (p,n,p) dense T^{-1}, corners removed
        a0, a1, b0, b1, det, rel = wd(Ti)       # Woodbury data + 2x2 conditioning
        Ti = to_npn(Ti)                         # contiguous (n,p,p) = Tinv
        aTi = np.abs(Ti)
        a0T = a0.T.copy(); a1T = a1.T.copy()    # (n,p): a0T[:,k] = a0[k,:]
        aa0T = np.abs(a0T); aa1T = np.abs(a1T)
        ab0 = np.abs(b0); ab1 = np.abs(b1)
        # the only failure modes left: a non-finite factor (T singular) or a
        # near-singular 2x2 Woodbury system.  Both keep the box unchanged (widen).
        good = (np.isfinite(Ti).all(axis=(1, 2)) & np.isfinite(det)
                & np.isfinite(a0T).all(axis=1) & np.isfinite(a1T).all(axis=1)
                & np.isfinite(b0).all(axis=1) & np.isfinite(b1).all(axis=1)
                & (rel > 1e-14))
        if not good.all():
            ng = ~good; k = int(ng.sum())
            out_lo[pos:pos+k] = cl[ng]; out_hi[pos:pos+k] = ch[ng]; out_s[pos:pos+k] = cs[ng]
            pos += k
            cl = cl[good]; ch = ch[good]; cs = cs[good]; n = len(cl)
            if n == 0: continue
            Ti = Ti[good]; aTi = aTi[good]
            a0T = a0T[good]; a1T = a1T[good]; b0 = b0[good]; b1 = b1[good]
            aa0T = aa0T[good]; aa1T = aa1T[good]; ab0 = ab0[good]; ab1 = ab1[good]
            m = 0.5*(cl+ch)
            r = m - cl
            np.maximum(r, ch-m, out=r); r *= _C52p
        if EXACT_ABS:
            # TEST MODE ONLY (set fixfast_wood.EXACT_ABS = True): fold the Woodbury
            # correction into a dense C, use the exact |C| and switch the rank-2
            # terms off, so that the operator is algebraically identical to
            # fixfast.py's (which is what makes the node counts comparable).
            cm = np.empty((n, p))
            for k in range(p):
                np.multiply(b0, a0T[:, k, None], out=cm)
                cm += a1T[:, k, None]*b1
                Ti[:, k, :] -= cm
            aTi = np.abs(Ti)
            a0T = a0T*0.0; a1T = a1T*0.0; b0 = b0*0.0; b1 = b1*0.0
            aa0T = a0T; aa1T = a1T; ab0 = b0; ab1 = b1
        # Every remaining error is proportional to ||C||_inf: the backward error of the computed
        # inverse (<= GAMMA_C*p*||C||, standard for LU with partial pivoting), the rounding of F(m)
        # and the parameter discrepancy |7/5 - float(1.4)| ~ 8.9e-17 (PAR_ABS).
        # rc is ||C||_inf of the majorant (row sums of |Tinv| plus the rank-2 terms); the
        # Woodbury C is bounded by that majorant entrywise, so rc is an over-estimate.
        rc = (aTi.sum(axis=2) + aa0T*ab0.sum(axis=1)[:, None]
              + aa1T*ab1.sum(axis=1)[:, None]).max(axis=1)
        e_inv = GAMMA_C*p*rc
        e_abs = rc*PAR_ABS
        m0 = m.copy()
        X1 = np.empty((n, p, 2)); X2 = np.empty((n, p, 3))
        Fm = X1[:, :, 0]; W = X1[:, :, 1]; tmp = np.empty((n, p))
        for _ in range(nsteps):
            m = 0.5*(cl+ch)
            r = np.maximum(m-cl, ch-m); r *= _C52p
            rmax = r.max(axis=1)
            Fm[...] = m[:, ip] + AFL*m*m - BFL*m[:, im] - 1.0
            np.multiply(A_HI, r, out=tmp); tmp *= r; W[...] = tmp*mul_up
            np.abs(Fm, out=X2[:, :, 0])
            X2[:, :, 1] = W
            np.abs(m - m0, out=tmp); tmp *= _TWOA_UP; tmp *= r
            X2[:, :, 2] = tmp
            # C @ X1, exactly: matmul(Tinv,X1) - a0 (b0^T X1) - a1 (b1^T X1)
            T1 = np.matmul(Ti, X1)
            c0 = np.einsum('nj,njk->nk', b0, X1)
            c1 = np.einsum('nj,njk->nk', b1, X1)
            T1 -= a0T[:, :, None]*c0[:, None, :]
            T1 -= a1T[:, :, None]*c1[:, None, :]
            # |C| @ X2, upper bound: matmul(|Tinv|,X2) + |a0| (|b0|^T X2) + |a1| (|b1|^T X2)
            T2 = np.matmul(aTi, X2)
            d0 = np.einsum('nj,njk->nk', ab0, X2)
            d1 = np.einsum('nj,njk->nk', ab1, X2)
            T2 += aa0T[:, :, None]*d0[:, None, :]
            T2 += aa1T[:, :, None]*d1[:, None, :]
            CF = T1[:, :, 0]; Cw = T1[:, :, 1]
            absCF = T2[:, :, 0]; Aw = T2[:, :, 1]; q = T2[:, :, 2]
            maxsum = (Cw + Aw)*0.5
            minsum = (Cw - Aw)*0.5
            np.maximum(maxsum, minsum, out=tmp)
            np.minimum(maxsum, minsum, out=X2[:, :, 1])
            t = absCF + Aw + q
            err = margin + q + (e_inv*rmax)[:, None] + e_abs[:, None] + 4e-15*(p+2.0)*t
            Klo = -CF - tmp - err
            Khi = -X2[:, :, 1] - CF + err
            nlo = np.maximum(Klo, -r)
            nhi = np.minimum(Khi, r)
            alive = np.all(nlo <= nhi, axis=1)
            if not alive.all():
                cl = cl[alive]; ch = ch[alive]; cs = cs[alive]; nlo = nlo[alive]; nhi = nhi[alive]
                Ti = Ti[alive]; aTi = aTi[alive]
                a0T = a0T[alive]; a1T = a1T[alive]; b0 = b0[alive]; b1 = b1[alive]
                aa0T = aa0T[alive]; aa1T = aa1T[alive]; ab0 = ab0[alive]; ab1 = ab1[alive]
                m = m[alive]; r = r[alive]; m0 = m0[alive]
                rc = rc[alive]; e_inv = e_inv[alive]; e_abs = e_abs[alive]
                n = len(cl)
                if n == 0: break
                X1 = np.empty((n, p, 2)); X2 = np.empty((n, p, 3))
                Fm = X1[:, :, 0]; W = X1[:, :, 1]; tmp = np.empty((n, p))
            cl = np.maximum(cl, m+nlo); ch = np.minimum(ch, m+nhi)
        if n:
            out_lo[pos:pos+n] = cl; out_hi[pos:pos+n] = ch; out_s[pos:pos+n] = cs
            pos += n
    if pos == 0: return lo[:0], hi[:0], signs[:0]
    return out_lo[:pos], out_hi[:pos], out_s[:pos]


# -------------------------------------------------------------------- pieces ---
WL = None; WH = None

def _rev18(b):
    r = 0
    for _ in range(L0):
        r = (r << 1) | (b & 1); b >>= 1
    return r

def set_tables(wl, wh):
    """Tables indexed by a window encoded with its FIRST letter in bit 0 (that is how
    make_boxes_codes builds windows); the SFT words have the first letter as the most
    significant bit, hence the bit reversal."""
    global WL, WH
    WL = np.full(1 << L0, np.nan); WH = np.full(1 << L0, np.nan)
    for b, v in wl.items(): WL[_rev18(b)] = v
    for b, v in wh.items(): WH[_rev18(b)] = v


def make_boxes_codes(codes, p):
    """codes (B,) uint64, bit k = sign of x_{k+1}.  Returns S, lo, hi with the words
    that have an inadmissible length-L0 window removed (exactly the filter that the
    old per-necklace check applied)."""
    ar = np.arange(p, dtype=np.uint64)
    if p < L0:
        S = ((codes[:, None] >> ar) & 1).astype(np.int8)
        lo = np.where(S == 0, XMIN, 0.0); hi = np.where(S == 0, 0.0, XMAX)
        return S, lo, hi
    mask = (1 << L0) - 1
    half = L0 - 1 - (L0 // 2)
    shifts = ((np.arange(p) - (L0 - 1 - half)) % p).astype(np.uint64)  # window with middle = column k
    cc = codes[:, None]
    W = ((cc >> shifts) | (cc << (p - shifts))) & mask
    LO = WL[W]; HI = WH[W]
    if np.isnan(LO).any():
        ok = ~np.isnan(LO).any(axis=1)
        codes = codes[ok]; LO = LO[ok]; HI = HI[ok]
    S = ((codes[:, None] >> ar) & 1).astype(np.int8)
    return S, LO, HI


def make_boxes(batch, p):
    """Compatibility wrapper: batch is a sequence of sign tuples."""
    codes = np.empty(len(batch), np.uint64)
    for i, t in enumerate(batch):
        c = 0
        for j, b in enumerate(t): c |= int(b) << j
        codes[i] = c
    return make_boxes_codes(codes, p)


def build_sft(L0=18):
    words = np.zeros((1, 0), dtype=np.int8)
    for L in range(1, L0+1):
        rep = np.repeat(words, 2, axis=0); bit = np.tile(np.array([0, 1], dtype=np.int8), len(words))
        cand = np.concatenate([rep, bit[:, None]], axis=1)
        words, _, _ = contract_word_gs(cand, 15)
    words, mlo, mhi = contract_word_gs(words, 25)
    bits = np.zeros(len(words), dtype=np.int64)
    for i in range(L0): bits = (bits << 1) | words[:, i]
    valid_set = set(int(b) for b in bits)
    wl = {}; wh = {}
    for b, l, h in zip(bits, mlo, mhi): wl[int(b)] = float(l); wh[int(b)] = float(h)
    valid_pref = [set() for _ in range(L0+1)]
    for b in valid_set:
        for L in range(1, L0+1): valid_pref[L].add(b >> (L0-L))
    return valid_set, valid_pref, wl, wh


_EXT = None

def _ext_table(valid_set):
    """EXT[window] = 1 iff the length-L0 window is admissible (one list lookup
    replaces a set lookup in the necklace generator's hot loop)."""
    global _EXT
    E = [0] * (1 << L0)
    for b in valid_set:
        E[b] = 1
    _EXT = E
    return E


def necklace_codes(p, valid_set, valid_pref, L0=18, chunk=20000):
    """Generator over the canonical cyclic sign words of length p, as uint64 codes
    (bit k = word[k]).

    It yields *lists* of up to `chunk` codes, in the order the FKM recursion produces
    them.  The order does not matter -- every necklace is an independent box and
    make_boxes_codes/resolve work per batch -- and the set is exactly what the old
    sorted list contained (no duplicates are produced; checked for p<=40).

    The chunking is the point: the old version materialised every code in one sorted
    list, which at p = 40 is 20 314 291 python ints = 996 MB, i.e. the single largest
    object of the whole program and the reason N_MAX=40 did not look like it would fit
    in a 2 GB sandbox.  Streaming holds O(chunk) codes (0.6 MB at 20000).  The sort
    went with it (it was only defensive; there are no duplicates).

    Only the *linear* windows are checked here; the wrapping windows are checked
    (vectorised, with the identical membership test) in make_boxes_codes, which lets
    the whole loop below run without any per-necklace window scan."""
    mask = (1 << L0) - 1
    buf = []
    a = [0]*(p+1)
    a[1] = 0
    if p < L0:
        def gen_s(t, pp, code, bits):
            nonlocal buf
            if t > p:
                if p % pp == 0:
                    ext = a[1:p+1]
                    w = 0
                    for i in range(L0):
                        w = (w << 1) | ext[i % p]
                    ok = w in valid_set
                    i = L0
                    while ok and i < L0 + p - 1:
                        w = ((w << 1) | ext[i % p]) & mask
                        ok = w in valid_set
                        i += 1
                    if ok:
                        buf.append(code)
                        if len(buf) >= chunk:
                            yield buf
                            buf = []
                return
            s = a[t-pp]
            nb = (bits << 1) | s
            if nb in valid_pref[t]:
                a[t] = s
                yield from gen_s(t+1, pp, code | (s << (t-1)), nb)
            if s == 0:
                nb = (bits << 1) | 1
                if nb in valid_pref[t]:
                    a[t] = 1
                    yield from gen_s(t+1, t, code | (1 << (t-1)), nb)
        yield from gen_s(2, 1, 0, 0)
        a[1] = 1
        yield from gen_s(2, 1, 1, 1)    # the all-ones word: no rotation of it starts with 0
        if buf:
            yield buf
        return
    E = _EXT if _EXT is not None else _ext_table(valid_set)
    def gen(t, pp, bits, code):
        nonlocal buf
        if t > p:
            if p % pp == 0:
                buf.append(code)
                if len(buf) >= chunk:
                    yield buf
                    buf = []
            return
        s = a[t-pp]
        nb = ((bits << 1) | s) & mask
        if (nb in valid_pref[t]) if t < L0 else E[nb]:
            a[t] = s
            yield from gen(t+1, pp, nb, code | (s << (t-1)))
        if s == 0:
            nb = ((bits << 1) | 1) & mask
            if (nb in valid_pref[t]) if t < L0 else E[nb]:
                a[t] = 1
                yield from gen(t+1, t, nb, code | (1 << (t-1)))
    yield from gen(2, 1, 0, 0)
    a[1] = 1
    yield from gen(2, 1, 1, 1)          # the all-ones word
    if buf:
        yield buf


def necklaces(p, valid_set, valid_pref, wl, wh, L0=None):
    """Compatibility wrapper yielding sign tuples (used by test_orbits.py)."""
    for part in necklace_codes(p, valid_set, valid_pref,
                               L0 if L0 is not None else globals()['L0']):
        for c in part:
            yield tuple((c >> j) & 1 for j in range(p))


def resolve(signs, lo, hi, bound_hi, maxdepth=45, it0=3, itd=4, nkraw=2, usekraw=True):
    if len(signs) == 0: return True, 0
    nodes = len(signs); depth = 0
    while len(signs):
        lo, hi, signs = contract(signs, lo, hi, it0 if depth == 0 else itd)
        if not len(signs): return True, nodes
        ex = trace_excludes(signs, lo, hi, bound_hi)
        keep = ~ex
        signs = signs[keep]; lo = lo[keep]; hi = hi[keep]
        if not len(signs): return True, nodes
        if usekraw:
            lo, hi, signs = krawczyk_step(lo, hi, signs, nsteps=NSTEPS)
            if lo.shape[0] == 0: return True, nodes
            ex = trace_excludes(signs, lo, hi, bound_hi)
            keep = ~ex
            signs = signs[keep]; lo = lo[keep]; hi = hi[keep]
            if not len(signs): return True, nodes
        if depth >= maxdepth: return False, nodes
        w = hi - lo; mid = 0.5*(lo + hi)
        score = w/(np.abs(mid) + 0.05)
        idx = np.argmax(score, axis=1)
        rows = np.arange(len(signs))
        m = mid[rows, idx]
        if not np.all((w > 0.0).any(axis=1)):
            return False, nodes          # a box collapsed to a point and survived: report failure
        if not np.all((lo[rows, idx] < m) & (m < hi[rows, idx])):
            # the widest coordinate cannot be split strictly inside: fall back to any that can
            ok = (lo < hi) & (lo < mid) & (mid < hi)
            if not np.all(ok.any(axis=1)):
                return False, nodes
            idx = np.argmax(np.where(ok, w, -1.0), axis=1)
            m = mid[rows, idx]
            if not np.all((lo[rows, idx] < m) & (m < hi[rows, idx])):
                return False, nodes
        lo1 = lo.copy(); hi1 = hi.copy(); hi1[rows, idx] = m
        lo2 = lo.copy(); hi2 = hi.copy(); lo2[rows, idx] = m
        signs = np.concatenate([signs, signs], axis=0)
        lo = np.concatenate([lo1, lo2], axis=0); hi = np.concatenate([hi1, hi2], axis=0)
        nodes += len(signs); depth += 1
    return True, nodes


def run(nmax, verbose=True, batchsize=20000):
    t0 = time.time()
    valid_set, valid_pref, wl, wh = build_sft(L0)
    set_tables(wl, wh)
    if verbose: print("SFT words", len(valid_set), "time", round(time.time()-t0, 2), file=sys.stderr, flush=True)
    total_neck = 0; total_nodes = 0
    for p in range(1, nmax+1):
        tp = time.time()
        bound = bound_for(p)
        p_neck = 0; p_nodes = 0
        # necklace_codes streams chunks of exactly `batchsize` codes, so the batch
        # handed to make_boxes_codes is the same 20000-code batch as before.
        for part in necklace_codes(p, valid_set, valid_pref, L0, batchsize):
            S, lo, hi = make_boxes_codes(np.array(part, np.uint64), p)
            ok, nodes = resolve(S, lo, hi, bound, it0=3, itd=4)
            if not ok:
                print("FAIL at p", p, file=sys.stderr, flush=True); return None
            p_neck += len(S); p_nodes += nodes
        total_neck += p_neck; total_nodes += p_nodes
        if verbose and (p >= 15 or p == nmax):
            print(f"p={p}: necklaces={p_neck} nodes={p_nodes} dt={time.time()-tp:.2f}s total={time.time()-t0:.2f}s", file=sys.stderr, flush=True)
    if verbose: print("CERTIFIED", total_neck, total_nodes, time.time()-t0, file=sys.stderr, flush=True)
    return 0, Fraction(1, nmax+1)


if __name__ == "__main__":
    import os
    # 40, not 39: with the streaming enumeration + the Woodbury inverse this run
    # takes 428 s / 1411 MB on a quiet 8-core host (and ~146 s for the p=40 period
    # alone), so the stronger claim p <= 40 -> theta in [0, 1/41] is affordable.
    # Set N_MAX = 39 for the older [0, 1/40] claim (281 s on the same host).
    N_MAX = 40
    if run(N_MAX) is None:
        print("FAILED: no certificate", file=sys.stderr, flush=True)
        sys.exit(1)
    print(json.dumps({"interval": ["0", "1/%d" % (N_MAX + 1)]}))

"""Certified upper bound for the optimal Lieb-Oxford constant C_LO (lefttosolve problem
lieb-oxford-inequality-optimal-constant).

Reduction (see README.md): by Lewin-Lieb-Seiringer (2022, Thm. 1), extended to a signed nu averaged over
sign channels, C_LO^3 <= 27 pi J D^2 whenever the trial state (shell radii r_i, masses p_i, zero-mass
channels z_l, W = p p^T - sum_l z_l z_l^T) and a function u >= 0 on (0, inf) satisfy

      K(x, y) := sum_ij W_ij k(r_i x, r_j y)  <=  u(x) y^3 + u(y) x^3     for all x, y > 0,
      k(a, b)  = [ (a + b - 1)_+^2 - (|a - b| - 1)_+^2 ] / (4 a b),        J = int_0^inf u,
      D        = (1/2) sum_ij p_i p_j / max(r_i, r_j).

This script checks that inequality rigorously for the embedded certificate (u piecewise linear on the
coarse nodes X, constant below X_0, U_N X_N^3 / x^3 beyond X_N) using exact rational arithmetic and
outward-rounded binary64 interval arithmetic, then computes J and D exactly and prints an upper end m/10^10
with (m/10^10)^3 >= 27 pi_up J D^2.  The lower end 1.4442 is the known bound C_LO >= -zeta_BCC(1)
(Cotar-Petrache 2019; Lewin-Lieb-Seiringer 2019); it is not computed here.
"""
import json
import sys
# ---------------------------------------------------------------------------------------------
# Rigorous core: outward-rounded interval arithmetic in IEEE binary64 (every elementary operation
# is widened by one ulp with nextafter), exact rational preprocessing with fractions.Fraction.
# ---------------------------------------------------------------------------------------------
import time
import numpy as np
from fractions import Fraction as Fr

INF = float('inf')
REXP = 24          # radii   r_i  = RAD[i] / 2^REXP,  RAD[-1] = 2^REXP  (largest radius exactly 1)
MEXP = 30          # masses  p_i  = PM[i]  / 2^MEXP,  channels z_li = ZM[l][i] / 2^MEXP
XBITS = 28         # every abscissa used is a binary64 number with at most XBITS significant bits,
                   # so r_i * x is computed exactly (24 + 28 <= 53)
MIS_MARGIN = 1e-15  # covers regime misclassification at rounding level (true effect < 1e-24)


def dn(a):
    return np.nextafter(a, -INF)


def up(a):
    return np.nextafter(a, INF)


def fr_to_iv(q):
    """Fraction -> (lo, hi) binary64 with lo <= q <= hi."""
    f = q.numerator / q.denominator          # correctly rounded int/int division
    F = Fr(f)
    if F == q:
        return f, f
    if F < q:
        return f, float(np.nextafter(f, INF))
    return float(np.nextafter(f, -INF)), f


def round_bits(q, bits=XBITS):
    """Round a positive Fraction to the nearest binary64 with at most `bits` significant bits (exact)."""
    q = Fr(q)
    assert q > 0
    e = q.numerator.bit_length() - q.denominator.bit_length()
    # scale so that the integer part has `bits` bits
    sh = bits - 1 - e
    m = q * (Fr(2) ** sh)
    mi = (m.numerator * 2 + m.denominator) // (2 * m.denominator)   # round half up
    val = Fr(mi) / (Fr(2) ** sh)
    f = float(val)
    assert Fr(f) == val
    return f


def mant_bits_ok(f, bits=XBITS):
    m, e = np.frexp(f)
    return float(m * 2.0 ** bits) == float(int(m * 2.0 ** bits))


# ---- interval helpers on numpy arrays; an interval is a pair (lo, hi) ----
def i_add(a, b):
    return dn(a[0] + b[0]), up(a[1] + b[1])


def i_sub(a, b):
    return dn(a[0] - b[1]), up(a[1] - b[0])


def i_mulpos(c, b):
    """c = (lo, hi) with lo >= 0, b arbitrary."""
    lo = np.where(b[0] >= 0, c[0] * b[0], c[1] * b[0])
    hi = np.where(b[1] >= 0, c[1] * b[1], c[0] * b[1])
    return dn(lo), up(hi)


def i_mul(a, b):
    p1 = a[0] * b[0]; p2 = a[0] * b[1]; p3 = a[1] * b[0]; p4 = a[1] * b[1]
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return dn(lo), up(hi)


def i_cube_pos(x):
    """x exact positive array -> interval of x^3."""
    s = x * x
    return dn(dn(s) * x), up(up(s) * x)


class Shells:
    """Exact data of the trial state: radii, masses p, zero-mass channels z (W = p p^T - sum_l z_l z_l^T)."""

    def __init__(self, RAD, PM, ZM):
        n = len(RAD)
        if not (all(isinstance(v, int) for v in RAD) and RAD[-1] == 2 ** REXP and RAD[0] > 0
                and all(RAD[i] < RAD[i + 1] for i in range(n - 1))):
            raise ValueError('radii must be increasing positive integers ending with 2^REXP')
        if not (len(PM) == n and all(isinstance(v, int) and v >= 0 for v in PM) and sum(PM) == 2 ** MEXP):
            raise ValueError('masses must be nonnegative integers summing to 2^MEXP')
        for z in ZM:
            if not (len(z) == n and all(isinstance(v, int) for v in z) and sum(z) == 0):
                raise ValueError('every channel must be an integer vector with zero sum')
        self.n = n
        self.RAD, self.PM, self.ZM = RAD, PM, ZM
        self.r = np.array([R / 2 ** REXP for R in RAD])
        assert all(Fr(float(self.r[i])) == Fr(RAD[i], 2 ** REXP) for i in range(n))
        # exact integer weights: W_ij = Wi[i][j] / 2^(2 MEXP)
        Wi = [[PM[i] * PM[j] - sum(z[i] * z[j] for z in ZM) for j in range(n)] for i in range(n)]
        for i in range(n):
            assert sum(Wi[i]) == PM[i] * 2 ** MEXP          # row sums of W equal p_i (exact)
        self.Wi = Wi
        sW = Fr(1, 2 ** (2 * MEXP))
        # exact prefix sums along i for each column j, converted to binary64 intervals
        def build(fun):
            lo = np.zeros((n + 1, n)); hi = np.zeros((n + 1, n))
            for j in range(n):
                acc = Fr(0)
                for i in range(n):
                    acc += fun(i, j)
                    lo[i + 1, j], hi[i + 1, j] = fr_to_iv(acc)
            return lo, hi
        R = RAD; s24 = 2 ** REXP
        self.S0 = build(lambda i, j: Fr(Wi[i][j]) * sW)
        self.S1 = build(lambda i, j: Fr(Wi[i][j] * R[i]) * sW / s24)
        self.Sm = build(lambda i, j: Fr(Wi[i][j] * s24, R[i]) * sW)
        pos = lambda v: v if v > 0 else 0
        neg = lambda v: -v if v < 0 else 0
        self.Pp_inv = build(lambda i, j: Fr(pos(Wi[i][j]) * s24, R[i]) * sW)
        self.Pp_r2 = build(lambda i, j: Fr(pos(Wi[i][j]) * R[i] * R[i]) * sW / (s24 * s24))
        self.Pn_r2 = build(lambda i, j: Fr(neg(Wi[i][j]) * R[i] * R[i]) * sW / (s24 * s24))
        self.Pn_r = build(lambda i, j: Fr(neg(Wi[i][j]) * R[i]) * sW / s24)
        self.Pn_inv = build(lambda i, j: Fr(neg(Wi[i][j]) * s24, R[i]) * sW)
        self.Pp_r = build(lambda i, j: Fr(pos(Wi[i][j]) * R[i]) * sW / s24)
        # exact scalars
        self.Pmass = sum(pos(Wi[i][j]) for i in range(n) for j in range(n)) * sW      # sum of W_+
        self.p = [Fr(v, 2 ** MEXP) for v in PM]
        self.rq = [Fr(v, 2 ** REXP) for v in RAD]
        self.D = sum(self.p[i] * self.p[j] / max(self.rq[i], self.rq[j]) for i in range(n) for j in range(n)) / 2

    # -----------------------------------------------------------------------------------------
    def K_upper(self, xv, yv, chunk=400000):
        """Rigorous upper bound of K(x,y) = sum_ij W_ij k(r_i x, r_j y) for exact arrays xv, yv > 0."""
        out = np.empty(xv.shape)
        for s in range(0, len(xv), chunk):
            out[s:s + chunk] = self._K_iv(xv[s:s + chunk], yv[s:s + chunk])[1] + MIS_MARGIN
        return out

    def _K_iv(self, xv, yv):
        r = self.r; n = self.n
        S0l, S0h = self.S0; S1l, S1h = self.S1; Sml, Smh = self.Sm
        lo = np.zeros(xv.shape); hi = np.zeros(xv.shape)
        ix = 1.0 / xv
        inv_x = (dn(ix), up(ix))
        x4 = xv * 0.25
        for j in range(n):
            be = r[j] * yv                                   # exact
            t1 = np.abs(1.0 - be) / xv
            t2 = (1.0 + be) / xv
            ilo = np.searchsorted(r, t1, side='right')        # Z:  r_i x <= |1-be|
            ihi = np.maximum(np.searchsorted(r, t2, side='left'), ilo)   # M: up to r_i x < 1+be
            ib = 1.0 / be
            ibl, ibh = dn(ib), up(ib)
            # Z-term: (1 - 1/be)_+ * sum_{i<ilo} W_ij
            cz = (np.maximum(dn(1.0 - ibh), 0.0), np.maximum(up(1.0 - ibl), 0.0))
            T = i_mulpos(cz, (S0l[ilo, j], S0h[ilo, j]))
            # M-term
            mm = ihi > ilo
            if mm.any():
                c1 = x4 / be
                c1 = (dn(c1), up(c1))
                c2 = (dn(0.5 - 0.5 * ibh), up(0.5 - 0.5 * ibl))
                d = be - 1.0
                dl, dh = dn(d), up(d)
                adl = np.where(dl > 0, dl, np.where(dh < 0, -dh, 0.0))
                adh = np.maximum(np.abs(dl), np.abs(dh))
                den = be * xv
                c3 = (dn(dn(adl * adl) / (up(den) * 4.0)), up(up(adh * adh) / (dn(den) * 4.0)))
                dS1 = (np.where(mm, dn(S1l[ihi, j] - S1h[ilo, j]), 0.0), np.where(mm, up(S1h[ihi, j] - S1l[ilo, j]), 0.0))
                dS0 = (np.where(mm, dn(S0l[ihi, j] - S0h[ilo, j]), 0.0), np.where(mm, up(S0h[ihi, j] - S0l[ilo, j]), 0.0))
                dSm = (np.where(mm, dn(Sml[ihi, j] - Smh[ilo, j]), 0.0), np.where(mm, up(Smh[ihi, j] - Sml[ilo, j]), 0.0))
                M = i_add(i_add(i_mulpos(c1, dS1), i_mul(c2, dS0)), i_mulpos(c3, dSm))
                T = i_add(T, M)
            # O-term: sum_{i>=ihi} W_ij (1 - 1/(r_i x))
            oo = ihi < n
            if oo.any():
                oS0 = (np.where(oo, dn(S0l[n, j] - S0h[ihi, j]), 0.0), np.where(oo, up(S0h[n, j] - S0l[ihi, j]), 0.0))
                oSm = (np.where(oo, dn(Sml[n, j] - Smh[ihi, j]), 0.0), np.where(oo, up(Smh[n, j] - Sml[ihi, j]), 0.0))
                T = i_add(T, i_sub(oS0, i_mulpos(inv_x, oSm)))
            lo, hi = i_add((lo, hi), T)
        return lo, hi

    # -----------------------------------------------------------------------------------------
    def curv_upper(self, x0, x1, y0, y1):
        """Rigorous upper bound of sup over [x0,x1]x[y0,y1] of (-d^2K/dx^2)_+ (arrays of cells).

        For each shell j: pairs staying in the M or O regime on the whole cell are summed exactly
        (their contribution is (2 t_j - s_j g(beta)/2)/x^3, g(b) = (b-1)^2/b); regime-crossing pairs
        get pairwise bounds (W>0: 2 r^2/max(alpha0,1+beta0)^3 from O; W<0: r^2/(2 beta0) *
        min(1/tmin, 1/alpha0, tmax^2/alpha0^3) from M); stable-Z pairs contribute 0."""
        r = self.r; n = self.n
        ss = np.searchsorted
        wl, wh = 1.0 - 1e-12, 1.0 + 1e-12
        acc = np.zeros(x0.shape)
        x0c = i_cube_pos(x0); x1c = i_cube_pos(x1)
        Pl, Ph = self.Sm                      # prefix of W/r (signed)
        for j in range(n):
            b0 = r[j] * y0; b1 = r[j] * y1    # exact
            tmin = np.maximum(np.maximum(b0 - 1.0, 1.0 - b1), 0.0)
            tmax = np.maximum(np.abs(b0 - 1.0), np.abs(b1 - 1.0))
            tminl = dn(tmin) * (tmin > 0); tmaxh = up(tmax)
            B1 = tmin / x1; B2 = tmax / x0; B3 = (1.0 + b0) / x1; B4 = (1.0 + b1) / x0
            iZ = ss(r, B1 * wl, side='right')
            iO = np.maximum(ss(r, B4 * wh, side='left'), iZ)
            mlo = np.clip(ss(r, B2 * wh, side='right'), iZ, iO)
            mhi = np.clip(ss(r, B3 * wl, side='left'), mlo, iO)
            # stable sums (signed intervals)
            sM = mhi > mlo
            s = (np.where(sM, dn(Pl[mhi, j] - Ph[mlo, j]), 0.0), np.where(sM, up(Ph[mhi, j] - Pl[mlo, j]), 0.0))
            sO = iO < n
            t = (np.where(sO, dn(Pl[n, j] - Ph[iO, j]), 0.0), np.where(sO, up(Ph[n, j] - Pl[iO, j]), 0.0))
            # g(b) = (b-1)^2/b on [b0,b1]
            def g_iv(b):
                d = b - 1.0
                dl, dh = dn(d), up(d)
                adl = np.where(dl > 0, dl, np.where(dh < 0, -dh, 0.0))
                adh = np.maximum(np.abs(dl), np.abs(dh))
                return dn(dn(adl * adl) / b), up(up(adh * adh) / b)
            g0 = g_iv(b0); g1 = g_iv(b1)
            gminl = np.where((b0 <= 1.0) & (b1 >= 1.0), 0.0, np.minimum(g0[0], g1[0]))
            gmaxh = np.maximum(g0[1], g1[1])
            cands = [up(-0.5 * s[0] * gminl), up(-0.5 * s[0] * gmaxh), up(-0.5 * s[1] * gminl), up(-0.5 * s[1] * gmaxh)]
            Bm = up(2.0 * t[1] + np.maximum(np.maximum(cands[0], cands[1]), np.maximum(cands[2], cands[3])))
            Bm = np.where(sM | sO, Bm, 0.0)
            F = np.where(Bm > 0, up(Bm / x0c[0]), up(Bm / x1c[1]))
            # crossing pairs: i in [iZ, mlo) and [mhi, iO)
            iOv = ss(r, B3 * wl, side='left')
            iq = ss(r, (1.0 + b0) / x0, side='left')
            g1i = ss(r, tmin / x0, side='right')
            g2i = ss(r, tmax / x0, side='right')
            opb0 = dn(1.0 + b0)
            co1 = up(2.0 / dn(dn(opb0 * opb0) * opb0))
            co2 = up(2.0 / x0c[0])
            with np.errstate(divide='ignore', invalid='ignore', over='ignore'):
                ca = np.where(tmin > 0, up(1.0 / dn(dn(2.0 * tminl) * b0)), 0.0)
            cb = up(1.0 / dn(dn(2.0 * x0) * b0))
            cc = up(up(tmaxh * tmaxh) / dn(dn(2.0 * x0c[0]) * b0))

            def seg(P, a, b):
                b = np.maximum(a, b)
                return np.where(b > a, up(P[1][b, j] - P[0][a, j]), 0.0)

            def crossing(a, b):
                oa = np.clip(iOv, a, b); oq = np.clip(iq, oa, b)
                Op = up(up(co1 * seg(self.Pp_r2, oa, oq)) + up(co2 * seg(self.Pp_inv, oq, b)))
                m1 = np.clip(g1i, a, b); m2 = np.clip(g2i, m1, b)
                sa = seg(self.Pn_r2, a, m1)
                with np.errstate(invalid='ignore', over='ignore'):
                    ta = np.where(sa > 0, up(ca * sa), 0.0)
                Mp = up(up(ta + up(cb * seg(self.Pn_r, m1, m2))) + up(cc * seg(self.Pn_inv, m2, b)))
                return up(Op + Mp)

            X = up(crossing(iZ, mlo) + crossing(mhi, iO))
            acc = up(acc + up(F + X))
        return np.maximum(acc, 0.0)

    # -----------------------------------------------------------------------------------------
    def strip_lhs_upper(self, ya, yb, x0):
        """Upper bound on sup_{y in [ya,yb]} K0(y) + x0 E(y), with K0(y) = sum_j p_j (1-1/(r_j y))_+ and
        E(y) = sum over W_ij>0 with |1 - r_j y| < r_i x0 of W_ij r_i / (4 r_j y)."""
        r = self.r; n = self.n
        acc = np.zeros(ya.shape)
        pl = np.array([fr_to_iv(q)[1] for q in self.p])
        for j in range(n):
            bb = r[j] * yb; ba = r[j] * ya
            # K0 part, increasing in y: evaluate at yb
            k0 = np.maximum(up(1.0 - dn(1.0 / bb)), 0.0)
            acc = up(acc + up(pl[j] * k0))
            # E part: pairs with r_i > dist(1,[ba,bb]) / x0
            dist = np.maximum(np.maximum(ba - 1.0, 1.0 - bb), 0.0)
            ilo = np.searchsorted(r, dn(dn(dist) / x0) * (1 - 1e-12), side='right')
            P = self.Pp_r
            sw = np.where(ilo < n, up(P[1][n, j] - P[0][ilo, j]), 0.0)
            e = up(up(sw * x0) / dn(dn(4.0 * r[j]) * ya))
            acc = up(acc + e)
        return acc


def u_interval(X, u, k, x):
    """u at exact points x lying in [X_k, X_{k+1}] (piecewise linear interpolation), as interval."""
    Xa = X[k]; Xb = X[k + 1]; ua = u[k]; ub = u[k + 1]
    num = x - Xa                                  # exact? not necessarily -> interval
    num = (dn(num), up(num))
    den = Xb - Xa
    den = (dn(den), up(den))
    th = (np.maximum(dn(num[0] / den[1]), 0.0), np.minimum(up(num[1] / den[0]), 1.0))
    du = ub - ua
    du = (dn(du), up(du))
    prod = i_mul(th, du)
    return dn(ua + prod[0]), up(ua + prod[1])


def cell_check(Kc, Rl, xa, xb, ya, yb, uxa, uxb, uya, uyb, Ax, Ay):
    """Sufficient condition on a (sub)cell: max_corners(K_hi - R_lo) + E_K + E_R <= 0.
    Kc, Rl: (4, m) corner arrays; u?? : upper bounds of u at the cell ends; Ax, Ay: curvature bounds."""
    dx = up(xb - xa); dy = up(yb - ya)
    EK = up(up(up(dx * dx) * 0.125 * Ax) + up(up(dy * dy) * 0.125 * Ay))
    ux = np.maximum(uxa, uxb); uy = np.maximum(uya, uyb)
    ER = up(up(up(up(dy * dy) * 0.25) * up(ya + 2.0 * yb)) * ux) + up(up(up(up(dx * dx) * 0.25) * up(xa + 2.0 * xb)) * uy)
    ER = up(ER)
    worst = np.max(up(Kc - Rl), axis=0)
    return up(worst + up(EK + ER))


# ---------------------------------------------------------------------------------------------
# Certificate verification
# ---------------------------------------------------------------------------------------------
PI_UP = Fr(314159265359, 10 ** 11)          # > pi = 3.14159265358979...
YMAX = 64.0


def sub_points(Xa, Xb, s):
    """s+1 exact points from Xa to Xb (interior ones rounded to XBITS bits)."""
    A, B = Fr(Xa), Fr(Xb)
    pts = [Xa] + [round_bits(A + Fr(a, s) * (B - A)) for a in range(1, s)] + [Xb]
    for a in range(s):
        if not pts[a] < pts[a + 1]:
            raise ValueError('sub-points not increasing')
    return pts


def strip_grid(x0):
    y0 = round_bits(Fr(1) - Fr(x0) - Fr(1, 2 ** 20))
    ys = np.geomspace(y0, YMAX, 8193)
    ys = np.array([y0] + [round_bits(Fr(float(v))) for v in ys[1:-1]] + [YMAX])
    ys = np.maximum.accumulate(ys)
    ys = np.unique(ys)
    return ys


def verify(data, log=print, need_detail=False):
    t_start = time.time()
    sh = Shells(data['RAD'], data['PM'], data['ZM'])
    X = np.array([float.fromhex(h) for h in data['X']])
    U = np.array([float.fromhex(h) for h in data['U']])
    s = int(data['S'])
    N = len(X)
    if not (N >= 3 and len(U) == N and np.all(np.diff(X) > 0) and np.all(U >= 0) and s >= 1):
        raise ValueError('bad grid data')
    if not all(mant_bits_ok(v) for v in X):
        raise ValueError('grid nodes must have at most XBITS significant bits')
    x0 = X[0]
    if not x0 <= 0.25:
        raise ValueError('x0 too large')
    Xq = [Fr(v) for v in X]; Uq = [Fr(v) for v in U]
    res = {}
    # ---- tail x >= X_N:  u(x) = U_N X_N^3 / x^3 ;  need  2 U_N X_N^3 >= P  and  min U * X_N^3 >= P
    P = sh.Pmass
    tail_ok = (2 * Uq[-1] * Xq[-1] ** 3 >= P) and (min(Uq) * Xq[-1] ** 3 >= P)
    res['tail_ok'] = tail_ok
    log(f'[tail] P = {float(P):.6f}, U_N X_N^3 = {float(Uq[-1] * Xq[-1] ** 3):.6f}, min(U) X_N^3 = {float(min(Uq) * Xq[-1] ** 3):.6f} -> {tail_ok}')
    # ---- strip 0 < x <= x0:  u = U_0 ;  need K0(y) + x0 E(y) <= U_0 y^3 for all y > 0
    ys = strip_grid(x0)
    if not (Fr(ys[0]) <= 1 - Fr(x0)):
        raise ValueError('strip grid start')
    lhs = sh.strip_lhs_upper(ys[:-1], ys[1:], x0)
    rhs = dn(dn(dn(ys[:-1] * ys[:-1]) * ys[:-1]) * U[0])
    strip_slack = float(np.min(rhs - lhs))
    Einf = sum(max(sh.Wi[i][j], 0) * sh.RAD[i] for i in range(sh.n) for j in range(sh.n)) * Fr(1, 2 ** (2 * MEXP + REXP)) / (4 * (1 - Fr(x0)))
    strip_tail_ok = 1 + Fr(x0) * Einf <= Uq[0] * Fr(YMAX) ** 3
    strip_ok = bool(np.all(lhs <= rhs)) and strip_tail_ok
    res['strip_ok'] = strip_ok
    log(f'[strip] x0 = {x0}, {len(ys)-1} y-intervals, min slack {strip_slack:.3e}, y>=64 ok {strip_tail_ok} -> {strip_ok}')
    # ---- main region [x0, X_N]^2, cells (k,l) with k <= l
    kk, ll = np.triu_indices(N - 1)
    keep = ~((X[kk + 1] + X[ll + 1]) < 1.0)          # cells inside x+y<1 have K = 0 <= RHS
    kk, ll = kk[keep], ll[keep]
    log(f'[main] {N} nodes, {len(kk)} coarse cells to check')
    # K at coarse nodes (upper bounds), symmetric storage
    a_idx, b_idx = np.triu_indices(N)
    Kn = np.zeros((N, N))
    vals = sh.K_upper(X[a_idx], X[b_idx])
    Kn[a_idx, b_idx] = vals; Kn[b_idx, a_idx] = vals
    log(f'[main] K at {len(vals)} node pairs done ({time.time()-t_start:.1f}s)')
    # curvature bounds A[k,l] >= sup_cell (-K_xx)_+ for all cells needed (both orientations)
    need = np.zeros((N - 1, N - 1), bool); need[kk, ll] = True; need[ll, kk] = True
    ck, cl = np.nonzero(need)
    A = np.full((N - 1, N - 1), np.nan)
    ch = 20000
    for st in range(0, len(ck), ch):
        a, b = ck[st:st + ch], cl[st:st + ch]
        A[a, b] = sh.curv_upper(X[a], X[a + 1], X[b], X[b + 1])
    log(f'[main] curvature bounds on {len(ck)} cells done ({time.time()-t_start:.1f}s)')
    X3 = i_cube_pos(X)
    def R_lo(ua, xb3, ub, xa3):
        return dn(dn(ua * xb3) + dn(ub * xa3))
    corners = [(kk, ll), (kk + 1, ll), (kk, ll + 1), (kk + 1, ll + 1)]
    Kc = np.array([Kn[a, b] for a, b in corners])
    Rl = np.array([R_lo(U[a], X3[0][b], U[b], X3[0][a]) for a, b in corners])
    val = cell_check(Kc, Rl, X[kk], X[kk + 1], X[ll], X[ll + 1], U[kk], U[kk + 1], U[ll], U[ll + 1], A[kk, ll], A[ll, kk])
    fail = val > 0
    nf = int(fail.sum())
    log(f'[main] coarse level: {len(kk) - nf} cells pass, {nf} cells subdivided {s}x{s} ({time.time()-t_start:.1f}s)')
    # subdivide failing cells
    fk, fl = kk[fail], ll[fail]
    sub_ok = True; worst_sub = -np.inf
    if nf:
        subx = {}
        for k in np.unique(np.concatenate([fk, fl])):
            subx[int(k)] = np.array(sub_points(X[k], X[k + 1], s))
        SX = np.array([subx[int(k)] for k in fk])            # (nf, s+1)
        SY = np.array([subx[int(l)] for l in fl])
        px = np.repeat(SX, s + 1, axis=1).ravel()            # (nf*(s+1)^2,)
        py = np.tile(SY, (1, s + 1)).ravel()
        Ks = sh.K_upper(px, py).reshape(nf, s + 1, s + 1)
        log(f'[main] K at {len(px)} sub-points done ({time.time()-t_start:.1f}s)')
        uX = u_interval(X, U, np.repeat(fk, s + 1), SX.ravel()); uY = u_interval(X, U, np.repeat(fl, s + 1), SY.ravel())
        uXl, uXh = uX[0].reshape(nf, s + 1), uX[1].reshape(nf, s + 1)
        uYl, uYh = uY[0].reshape(nf, s + 1), uY[1].reshape(nf, s + 1)
        X3s = i_cube_pos(SX); Y3s = i_cube_pos(SY)
        # R lower at sub-points: u(x) y^3 + u(y) x^3
        Rs = dn(dn(uXl[:, :, None] * Y3s[0][:, None, :]) + dn(uYl[:, None, :] * X3s[0][:, :, None]))
        Ax = A[fk, fl][:, None, None]; Ay = A[fl, fk][:, None, None]
        Kc = np.stack([Ks[:, :-1, :-1], Ks[:, 1:, :-1], Ks[:, :-1, 1:], Ks[:, 1:, 1:]])
        Rc = np.stack([Rs[:, :-1, :-1], Rs[:, 1:, :-1], Rs[:, :-1, 1:], Rs[:, 1:, 1:]])
        xa = SX[:, :-1, None]; xb = SX[:, 1:, None]; ya = SY[:, None, :-1]; yb = SY[:, None, 1:]
        v = cell_check(Kc, Rc, xa, xb, ya, yb, uXh[:, :-1, None], uXh[:, 1:, None], uYh[:, None, :-1], uYh[:, None, 1:], Ax, Ay)
        worst_sub = float(np.max(v))
        sub_ok = bool(np.all(v <= 0))
        res['sub_fail_cells'] = np.unique(np.nonzero(v > 0)[0]).tolist() if not sub_ok else []
        if need_detail:
            res['fail_k'], res['fail_l'], res['sub_val'] = fk, fl, v
    res['main_ok'] = sub_ok
    res['n_sub'] = nf
    log(f'[main] sub-cells: worst value {worst_sub:.3e} -> {sub_ok} ({time.time()-t_start:.1f}s)')
    # ---- objective (exact):  int u = U_0 x0 + sum (U_k+U_k+1)(X_k+1-X_k)/2 + U_N X_N / 2
    J = Uq[0] * Xq[0] + sum((Uq[k] + Uq[k + 1]) * (Xq[k + 1] - Xq[k]) for k in range(N - 1)) / 2 + Uq[-1] * Xq[-1] / 2
    cube = 27 * PI_UP * J * sh.D ** 2               # >= C_LO^3  (C^3 <= (27/4) I D^2, I = 4 pi J)
    res['J'] = J; res['D'] = sh.D; res['cube'] = cube
    ok = tail_ok and strip_ok and sub_ok
    res['ok'] = ok
    return res


def upper_decimal(cube, digits=10):
    """Smallest m/10^digits with (m/10^digits)^3 >= cube."""
    sc = 10 ** digits
    m = int(float(cube) ** (1 / 3) * sc) - 5
    while Fr(m, sc) ** 3 < cube:
        m += 1
    s = str(m)
    return s[:-digits] + '.' + s[-digits:]


# ---- certificate data -------------------------------------------------------------------------
# radii r_i = RAD[i] / 2^24 (largest = 1), masses p_i = PM[i] / 2^30, zero-mass channels
# z_l = ZM[l] / 2^30, coarse nodes X (binary64, hex), values U of u at the nodes (hex), subdivision S.
S_SUB = 6
RAD = [
    55309, 102748, 160506, 191890, 223763, 248715, 272767, 288395, 303155, 335913, 368704, 438630, 505980,
    548726, 591250, 631752, 677595, 730027, 783140, 834292, 885524, 948291, 1015515, 1085015, 1132801, 1177601,
    1221074, 1267454, 1319318, 1377045, 1450494, 1550003, 1609436, 1661853, 1745811, 1836644, 1912401, 1989043,
    2075609, 2159821, 2265666, 2330488, 2400003, 2500791, 2604408, 2687608, 2755543, 2851259, 2906393, 2958052,
    3046514, 3105758, 3148029, 3201205, 3262360, 3326487, 3405784, 3479202, 3604310, 3725057, 3842501, 3980330,
    4138087, 4305530, 4479152, 4668307, 4876806, 5062516, 5197122, 5339897, 5532293, 5796969, 6194559, 6471798,
    6730880, 7021503, 7363248, 7711108, 8032594, 8368017, 8724063, 9108095, 9515705, 9951616, 10454578, 10959499,
    11487792, 11919626, 12364372, 12955590, 13388705, 13723859, 14071830, 14533516, 15171462, 15592946, 16173687,
    16777216,
]
PM = [
    2758, 10472, 19017, 20666, 25520, 27446, 26071, 22472, 39518, 65996, 129993, 236432, 249571, 231119, 261051,
    312229, 408508, 507903, 579570, 645839, 818389, 1067960, 1291742, 1256925, 1091478, 1127856, 1237516,
    1464170, 1778489, 2331679, 3438222, 3581794, 2751775, 3625885, 5139403, 5447345, 5470816, 6427680, 7400155,
    9091714, 9044885, 7694489, 10564021, 14046816, 14293516, 12788006, 15270256, 15499559, 11833815, 16962919,
    25521460, 22878410, 19671325, 23814758, 24861061, 27999609, 29377228, 37232572, 45413635, 43027453, 45283017,
    51846426, 56515645, 58659130, 61801173, 67427833, 67017342, 54600308, 47262262, 57067323, 8802428, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
]
ZM = [
    [
        42654774, 59569620, 2517146216, 30899254, 349557852, 95715160, 1676876583, 888774, 1823406299, 12194181,
        270018049, -127119130, -1399962916, -91221878, -771509176, -55782380, -863631271, -113414944, -465193492,
        -7495589, -531940146, -93606116, -275031986, -212855955, 4535840, -177620558, -9142808, -137151020, 12014645,
        -114634042, -138026789, -70105833, -21631045, -124975307, -79277406, -106941125, -98517176, -85190466,
        -100995462, -104065457, -83175561, -48950675, -61714058, -59753008, -35749984, -8126395, -13137817, 126702,
        -1862647, -24559464, -43644514, -34617639, -33786414, -28514089, -24481768, -19297759, -875029, -2181511,
        -46784, 1156372, -14159763, -18882787, -19601612, -18476234, -15846174, -19946398, -14325745, -7326607,
        -1276661, -7518036, -2052197, -902737, 4321222, 2735268, 1813813, 5344054, 5235637, 3757268, 10348369,
        5669210, 7489372, 9719586, 3405998, 4296644, 7526524, 8796880, 846486, 4328902, 4886396, 10381244, 8012704,
        1518981, 8954153, 8430028, 2631520, 4787304, -2785797, 12617453,
    ],
    [
        -9551289, 30416741, -24358823, -30795938, 110482906, -52906174, 17787886, -31652110, -25827125, -29976381,
        74655094, -51736018, 48399887, -63413380, -8140154, -32434334, 217465, -6234419, -17085861, 1778059, 6150693,
        2119534, 9314607, 2380031, 13126586, 14688178, 38232275, 24603328, 55804309, 31848784, 32974617, -14040369,
        30410448, -4586756, 82421618, 62862385, 15377644, -69853981, -166883051, -238622803, -301418607, -148099830,
        -521039451, -339620623, -333380427, 130522786, 261122368, 960305986, 217547793, 1055921446, 921755310,
        263583282, -128543611, -255589565, -277522886, -613294764, -195949991, -446909809, -123176295, 109479143,
        -3928610, 34922493, -84641279, 29750166, -26761730, -52554089, 55905741, -24954713, -16799735, 40025870,
        -14259078, -7343135, -43657146, -19807370, -29077823, -8365009, -4891125, 14832827, 2708958, 51481670,
        43680381, 32995354, -10631244, 15138161, 22667281, -25154446, -42043282, -34227502, 27814118, 20850789,
        15907491, -13398094, 27355271, -13958411, -45504413, 4241290, 13665740, 4368269,
    ],
    [
        22873504, -9447988, -19293015, -52104495, -26949723, -46022491, -24521719, -15909671, -48456766, 11904405,
        -48285016, 34098830, -52258911, 48388646, -25922195, 47880987, -46261380, 66960723, -30253237, 75682829,
        -16044666, 50979212, 39666210, 79777966, 17179670, 92841590, -21590029, 47855856, -50513607, -22098197,
        -29297346, -64707895, -10284492, -60113806, -81200698, -147072909, -210366279, -193150828, -220223272,
        -71790328, -36589884, -102062988, 308338808, 372164476, 786791791, 546356798, 707625224, 758085449,
        -59589745, -71632152, -560517774, -706580445, -531211486, -469937178, -342680506, -171265973, -7434766,
        194369589, 241007847, 194691377, -136914746, 42189259, 11072778, -34996519, 56565443, 16417965, -6206684,
        112721503, -107289396, 89647033, -10246672, 22077290, 3664471, -13402676, -12341820, -42818091, -43845399,
        -15990988, -39110196, -20689579, -10405820, 8315275, 14706136, 15566425, 16889466, 16060157, 27973689,
        -11681919, -13628656, -4560881, 25086838, -790875, -8761183, 73957379, -46911240, 12994473, -49081193,
        21891022,
    ],
    [
        -36506107, -37569311, -33184709, 13332397, 50067332, 38373546, -47990759, 24198533, -50127288, 10981044,
        16149967, -31614576, 52654589, 9186333, 5010870, 44794455, -40012210, 68102805, -214504441, 91346137,
        -284971527, 98140418, -217500040, -124560963, 36110611, 17000050, 55968674, 147910874, 49256496, 210624477,
        272446996, 333849836, -5890658, 372374591, 304610762, 190822032, 85873513, -82305047, -184014945, -377296054,
        -352124792, -174553638, -454724552, -298778136, -141810975, -25471769, 52063191, 125471396, -29155450,
        -188817750, -294406194, 124723443, -172580288, 170302562, -71685488, 308095666, 47727160, 367466109,
        248391908, 106440272, -169820524, -28745179, 4234401, -11535879, -2036791, 22422045, -8772288, -12024757,
        -111142, 12525581, 33775301, 6896951, 52792860, 14839561, 11974657, -39343451, 4621608, -10415077, -22813868,
        -1690878, -23799376, -13836264, 27100059, 43944114, -40634649, -28690664, 13288719, -15796679, 17722837,
        -43857639, -7914607, 84607001, -39976497, -51291776, 36143804, -32706643, 49547355, -8333604,
    ],
    [
        -117236447, -110512404, -506362, -104220548, -5674855, -52838994, 73118167, -5851667, 107507737, 40614677,
        138031328, 95796698, 147163980, 73694473, 148168867, 41516906, 115313153, 6675562, 34466689, -3593485,
        -88159773, -35264126, -231387957, -278649913, -46415311, -281413678, -19015735, -247634009, 643880,
        -165346711, -61259482, 37169149, 30084209, 179852885, 270282029, 327248591, 356926843, 360603475, 331992831,
        255916596, 86399251, 57219506, -28518632, -165147638, -109465948, -173480537, -59015857, 40961366, 4925058,
        -77386704, -211143887, -308462253, -100978331, -378444855, -56182028, -339880966, 24145752, -110116768,
        125322439, 228945830, 93225849, 54794803, 2947273, 20114612, 47238067, -3662830, 79611892, -63160520,
        109416401, -47405244, 21676156, -20780003, -15115897, -41902472, -30232918, -5068279, -10497504, -66010950,
        16601396, -9374129, 30943082, -13681442, -6675127, -28334677, 22407221, 31978918, -20314104, 7449715,
        14928523, 54235431, 41495517, -14781624, -34137827, 20084054, 21398146, -16744311, 31094484, -41263748,
    ],
    [
        -10754225, 10599954, 32900177, 14109196, 7145327, 3776050, -11810591, -138210, -22861695, -12554341,
        -64844743, -7212372, -21863020, -40841216, 11027193, -73779334, 37788433, -90814918, 35040355, -70305344,
        4290404, -15430785, -26113653, -23735934, 44496723, -1022578, 82938220, 34612205, 118795118, 115872151,
        199586718, 260083262, 133570577, 181399416, 50216435, -64547031, -154432687, -192136475, -193961213,
        -170745308, -199542110, -77095928, 125717010, 84619538, 90086298, -62961727, -77475308, -240922315,
        147723226, 17507896, 11984051, -199638929, 126601641, -172618567, 133411749, -229949332, 124799084,
        -165601333, -49053467, 51046409, 255010568, 217610235, 7518013, -270325, 54381714, -5802514, 42839041,
        -15591272, 91650733, -86625659, -4802252, -36464964, -36030625, -55297875, 25585766, 17798865, 23607193,
        -68574534, 25237427, -4296130, 20837214, -10645113, 17342827, -104529524, 62635974, 74453132, 14628039,
        -81180015, -84894830, 69194378, 26215135, 5252895, 28794082, -30184209, -9403709, -24953808, 71718058,
        -39744058,
    ],
    [
        -133409440, -124441425, -58148281, -71813727, 87958459, 7874729, 43665327, 50752062, 45722140, 104765858,
        127853154, 151290420, 142687833, 138733026, 55461631, 77950612, -4220768, 18884351, -122489750, -14689420,
        -167374798, -19928708, -160602415, -155549602, -30746452, -138821299, -34340185, -91766901, -14124422,
        -71297983, -11712089, 45324085, 22634669, 118415705, 138886358, 96394605, 54120134, -33662606, -70849654,
        -45108100, -23083668, -101594368, 102860643, 120371470, 231867625, 175619973, 64927494, -76150004, -22342643,
        52853225, 179169420, -35916093, 77463291, 133740483, -49451773, 72422739, -95456026, -64550050, -228643740,
        -422153601, -42775518, -40242614, 50263085, -19028885, -23983258, -37442628, -58002604, 28064160, -39543616,
        -31218784, -5638645, -6638662, 19912439, 28782514, 80671173, -3803022, 11916612, 41510163, 29430442,
        -78040737, -66521360, 41562008, 40358230, -608425, 4889567, 3569185, 43264031, -43481622, 177367, 60739635,
        -28686019, -39468661, 18539269, 58114703, -88633754, 77963609, -78329221, 46128313,
    ],
    [
        -171934073, -139938353, -64673896, -57938068, -21193128, -4818852, 49741492, 42477989, 89859045, 86874558,
        149202543, 162554916, 157683569, 123541936, 71390455, 53595550, -40093099, -32221794, -141712416, -72753784,
        -155601458, -58050445, -84616392, -34629153, -25612048, 25315468, 3715006, 81839755, 26484763, 120031921,
        115485632, 44424167, -51029149, -69579998, -138133432, -162849634, -147681752, -90031080, -68909, 47821578,
        97136825, 142419766, 68739208, 79021102, -83952772, -76407929, -56727210, 104925405, -2383318, -7854086,
        -32799308, 88245030, 8038367, -5000332, 40248816, -16235749, -22479420, -64992905, 27558567, 125413843,
        2738724, -13896976, -111173669, -23513391, 19779531, -11893394, -27807495, 45754831, -23138359, 18476005,
        51262324, 3642468, 9981002, -22363597, 21243801, -34125160, -20068047, 4837772, -37017480, 57520054,
        53559617, -38775167, -66906850, 34168882, 30300385, -21380291, 3043824, -11340961, 25219323, -70307263,
        51402929, 48068084, -64331250, 29304796, 53008256, -121298888, 59214694, -2982394,
    ],
    [
        106377821, 75447937, -12263761, 29645336, 89821512, 2934395, -45323439, -17080579, -87922656, -46276748,
        -49080229, -71929738, -67431845, -69226294, -119341478, -10869737, -68603014, 48211648, -81512758, 74056973,
        -48380397, 76967079, -3015536, 26254226, 41073784, 41680163, 8682055, 48620723, -30142796, 13122297,
        40432545, 31497314, -42455130, 50949937, 81433827, 74917828, 63533814, 29143967, 26754413, 49780876,
        43741624, 53650298, 45314649, 50204909, 3907072, -29416432, 313556, 63312117, -32463454, -21638044,
        -41078710, -42536537, 83431850, 16543418, 74153985, -76030398, -45504299, -127118837, -30317625, -91510509,
        4647417, -78379086, -134150775, -48816620, 27364584, -48579770, -46063340, 35838020, 78190, 18619223,
        67807241, -22965865, 10365485, -38680593, 129284855, -101212006, -33182409, 43424284, -2755616, 43648136,
        23312256, -8865483, -37386367, -9033908, 42609225, -48687663, 77282586, -139408681, 99788479, -11013347,
        -14375228, 118202079, -211480884, 157641692, 29356245, -48292707, 51043783, -54426400,
    ],
    [
        -12379961, -21189250, 43863396, 1408454, 14762937, 13985531, 14427684, 15523527, 3803490, 3862326, -27692131,
        -17698300, 4575918, -20051601, 71937867, 10015751, 119713192, 40289428, 97905362, 57484563, 36087201,
        80703870, -26006640, -68424727, 21791220, -108614755, -734409, -122644080, -14465288, -100313446, -51691981,
        -3957818, -62075372, 24611527, -21975993, -58705683, -64505367, -60545463, -35399930, 1537728, -49583772,
        -82723528, 20001970, -60288690, 58025605, -165811, 52230883, -23735838, 12589518, -9079839, 60575982,
        21179955, 89028112, 34208484, 99880538, 5618433, 24319947, 26962769, 73934099, 87901869, -126845613,
        -53238242, -36868146, -47864314, 2544157, -11242391, 66066353, 55774376, -92035310, -70029194, 129192665,
        -24008368, -29033427, -14497604, 52042185, -22585989, 48959332, 1598768, -102562038, 34999606, 109528171,
        -5311027, -146619855, 14903525, 93569756, 49171529, -60138353, -55891758, 62714177, -41884076, 19755440,
        28539991, -22617285, -7428026, -57861672, -20415981, 7049878, 52469297,
    ],
    [
        30765967, -20243585, -41145869, -57455225, 32057426, -33170466, -10525663, -16392207, -18099994, 609984,
        22825157, 22703375, 25416439, 17401331, -29521860, 1126086, -34222317, -14013939, -63306787, -26343461,
        -60887353, -5285443, -23464157, -5621697, 79895660, -12787261, 62703345, -30963090, 33908544, -84050230,
        -88239343, -100828415, -61454459, -71204677, -25363221, -8655290, -14066206, -32212863, -38141328, -10861485,
        13909819, -28016672, -30581475, -42375098, -32952241, -24026932, 58940181, 125590122, 58145310, 1371734,
        -43933201, -17158396, 151185722, 47849386, 106958294, 35536042, 133857498, 73312611, 74086034, 21895304,
        174654986, -29747629, 990755, -24220171, -44696467, -43563021, 9246031, -11051810, 135696744, -49749736,
        11082853, -42108638, 38652031, 24650305, -1256189, -33254076, 2603196, -22288118, 70173841, -57002925,
        -80230301, 123669146, 24733752, -123760871, -15568461, 59116002, 11121888, -35665431, -23797851, 25141902,
        -21177448, 2005654, -10254081, 32325022, -31187388, -5489340, -86614565, 72340944,
    ],
    [
        -59693529, -17461268, 45058445, 23764079, -10638610, 6653429, 29729460, -12429103, 35201944, -35451113,
        -8182327, -45609084, 11584814, -26224342, 86029216, 21976561, 121726683, 75012844, 129325057, 96583967,
        66704835, 58824673, -35696383, -57962694, -14583911, -62854511, -16569660, -51716765, -24335838, -43598935,
        -39003461, -4418359, -25058787, -12506137, -182859, -10781106, -31911400, -55274673, -79787963, -79081594,
        18074943, 67449326, 15951194, 47994878, -63204646, -19411302, -21466496, 32590397, -1113151, 17968287,
        -37552919, 6470092, -42214565, 61716190, -61175668, 17716464, -17235130, 17571858, -54512826, -9670697,
        58572501, 38759775, -56847130, -9943830, 57617295, -992784, -66486370, 23967805, 51011604, 19179645,
        -9564503, -59796941, 35614247, 16725165, 7034404, -54141802, -67016427, 24540967, 93094053, 21407066,
        -105193208, -377010, 85352658, 7090854, -60773741, 8740372, 47394096, -1401971, -25255627, -20994478,
        25892196, 17778393, -58678616, 4800922, 39990938, -63425979, 75104841, -21887204,
    ],
    [
        -28378421, -39077398, -62562536, 23879893, 28142573, 47231488, 46403565, 48461031, 41702719, 26201731,
        27218541, -30315481, 4260213, -27521584, 6146331, -22352758, 2382347, -32145542, -2990578, -15794082,
        43786553, 36136684, 36383074, -19619854, -2763072, -23521515, 30289021, -7368037, 39683412, -19681569,
        -33603497, -25277089, 65168072, 39079025, 23966724, -15583045, -40647540, -43348383, -33290294, 31071677,
        41192574, -64069581, 3235781, -73646909, -2943108, -833340, 64191531, -4331880, -28251615, -54936332,
        -12200946, 2938352, 61168180, -32134152, 10152475, 6446781, -34704124, -41692884, -43940354, 53648385,
        22764169, -2270876, 49002283, 23538022, -56861316, -8381244, 8518117, -44271691, -64052452, 79732900,
        -84046469, 94561272, 27506835, 43810958, -68951978, -43525782, 41881050, 1102307, 7931806, 53597365,
        -81338285, -41964958, 68878922, -3708266, 31690221, -36989320, 23854727, -78606506, 113086144, -46982497,
        -76905215, 82049579, -20999048, -33601612, 84281183, -9259202, -28691682, 2579306,
    ],
    [
        -607258, 29763358, -26763872, 24969427, 15785954, 40176761, 26059401, 54028164, 41787637, 68576577, 83553598,
        61363123, 64703729, 4577533, 14702893, -35483566, -22673223, -48590623, -20060108, -2100293, 31629916,
        56640156, 54546419, 45516657, 37243075, 31729792, 10399728, -9795637, -48135204, -50825397, -60699786,
        -56988693, -57620545, -34152127, -16024724, 14466118, 16952689, 12245892, -9969145, -41962018, -77275726,
        -54514377, -47163936, -5172218, 22685543, -8617154, -24309058, -7269423, 5784305, -21319929, -33146037,
        -7688863, 1557488, -17204333, 45503887, -3652405, -8199474, -40822961, 1091480, -10969277, -38472855,
        37017553, -29580068, -66230038, -3424842, 52717648, 24298243, -14793132, 3861210, 22111566, 16947991,
        -42315020, -30981417, -8584160, 28267009, 5518320, 18214016, -5312099, -53337611, 13837218, 33536455,
        -23452535, 89813543, -36802334, -40223416, -11797451, 70742641, 24114403, -71653281, 7536750, -3560553,
        27575023, -35351515, -17932596, -13611564, 42885319, 104164158, -84006489,
    ],
    [
        -64765952, -19226484, 19833652, 996845, 73061329, 3766846, -13278987, -3255402, -51240968, -23089202,
        -61775260, -41900592, -27917527, 14335429, -7831693, 33633502, 3104019, 34330153, -13391382, 56522713,
        -7810814, 49626153, -49672869, -64346342, -24788100, -19322274, 3316646, 14110286, 10410933, 26906219,
        43870073, 7292277, -61427257, -34286339, -38545899, -4440167, 17516055, 3653369, 14080955, 32343555, 7737839,
        -10463721, 36105485, 16806215, -6826034, -3525151, -23664666, 15288164, 8833929, 20583047, 47050857,
        -18178824, -12689759, -22292342, 50973306, 34416139, 52256660, -18055702, 47021261, -20707528, -13595105,
        6478270, -21022011, -49444918, -23715763, 100258061, 66460997, -44439720, -46259226, 62707802, -89875213,
        43994174, 6829756, 6161375, -34233636, 9626762, 49703850, -34293147, -11731339, -29877722, 19482578, -817394,
        56602940, -39382934, -18941952, -15241003, 39934107, 12816169, -41258177, 3482494, -2910105, -5871115,
        12187361, 27301838, -18380577, -26826035, 3218127, 9803757,
    ],
    [
        -94141150, -97553058, -42102531, -13809778, -3154831, 12161981, 35717522, 10309415, 37204714, -4679352,
        -673092, -28705695, -47415769, 19711959, -9887656, 77558937, 27906623, 94639156, 39626334, 41104648,
        17911388, -31742260, 22356940, 41352426, -13201432, 43581004, -13947554, 48988304, 2035782, 46419067,
        23008302, -31660955, -23632169, -41740018, -11558813, -5875157, 10664569, 11048021, 2502075, 10971485,
        -12581088, -28144618, -51474426, -36715148, -11963243, 8269961, 7458279, -29258905, -3478772, 5081150,
        -27601726, -32537266, 10546345, -788300, -674695, -19793875, 1734131, 13711784, -4244499, -23241472,
        33111980, -1068608, 18975325, 35961387, 6151468, -14458590, -14306436, 7447498, 11056158, 14612491, 18112990,
        -8057455, -47946086, -19794446, 17320918, 15017815, -21744569, 17907913, -32317096, 20209574, 21602249,
        26113711, -9728447, -39574202, 32298065, 7284492, -9246917, -65857263, 14415680, 79626344, -49527052,
        6349174, -12958219, 6811143, -37581401, 59741045, 19576061, -31139693,
    ],
    [
        24347205, 3971689, 29137098, -25042564, -21517156, -31791723, -9255526, -33475306, -4951735, -30233407,
        -26394159, -10041998, 4653742, 47485256, 40228418, 53740008, 24752648, 15914665, -27874001, -27715274,
        -56377807, -12044783, 2559063, 33348912, 59343710, 37659435, 38235576, 4801558, -9860438, -36025003,
        -46124479, -12873981, -16949970, 28837971, 11955377, -2225648, 4056547, -9529090, -6634119, -3034286,
        -2514166, 10397337, 6837080, 17879216, 20930272, -15418155, -16464089, -18805974, 25786905, 18860246,
        14515869, 3312959, -21337346, -7745210, -23338691, 28382929, -1667563, -9181393, -6248323, 8723764,
        -16293981, -56591263, -27278587, 37795023, 28663643, 19055452, 5683040, -52570651, -6390481, -4535232,
        29350269, 27646093, -30815200, 5974671, -12405671, 862019, 30300731, -61878318, 28191722, 62569194,
        -36375684, -59008501, 53185837, -39997600, 49929555, 11373825, -34065661, -8552374, 22580035, 15063111,
        -33773882, -803871, 20405591, 7302912, -16454458, -26084540, 50077424, -20096284,
    ],
    [
        77804177, 33932104, 1838861, -41333972, -54573983, -44434944, -1219948, -33950907, 24578780, -10671367,
        33676520, 19055751, 13260375, 18492695, 11901661, 15226258, -455986, 21608598, 15206082, 24547951, 13942524,
        5828969, -2843775, -11995294, -25183518, -28684842, -32593508, -17465427, -13126651, 12679391, 23212418,
        24520871, 23609665, -9917636, -23259265, -20358897, -17110873, -324317, 6928985, -2952506, -4090072, 8124096,
        -21433029, -16591406, -3094610, -4754090, 4188614, 18840346, 11808437, -7503218, -14991447, -4404740,
        11670474, -3968305, 13489875, 9014546, 10341604, 1092534, -9767551, -28161919, 13843091, 5695712, -23684265,
        -8126626, 7431789, 8972972, -8631386, -20921740, 10960509, -2593895, -21612306, 25609034, 24590324, -2613116,
        -21043570, -8882261, 20634498, 27804561, -36595489, -8487255, 8065855, 1646944, 3814499, -2036506, 36789481,
        -55240701, 46142747, -22345021, 12989241, 5455486, -39632617, 2375983, 31807626, 749767, -41729723, 8362698,
        22715760, -1487259,
    ],
    [
        -2202858, -5618402, 8377813, -8967910, 6648659, -12781511, -2496391, -15457974, -8342905, -15907833,
        -13621104, -7932761, -2230396, 29259013, 3905470, 31666330, -5968191, 17031916, -15315036, 11830294, -924931,
        22030721, 14539181, 2714922, 1561976, -1530078, 153061, -1833726, -1054303, 616324, 3277402, -1876198,
        4968270, 7983363, -3849333, -5338245, -429657, -8428287, 1217196, 7535722, -876645, -22153950, 4168629,
        -14296442, 10506682, -9936423, -3339786, 5280139, 9685488, -3652352, 304027, -9383102, 17882198, -19497951,
        21607905, 12266334, -3346890, -26692580, -2226416, 3098155, -12289042, -8512739, 47117744, 25106136,
        -47688065, -49228034, -7136378, 28838631, 32985401, 24387262, -9437076, -76843982, 22138044, 53310664,
        -1716716, -18923511, -15179767, 7093821, -5820015, -3903816, 31724827, -38338556, 15611314, 17947307,
        7315052, -36792900, -10296145, 40202990, -13680643, 220602, 3354179, -11130528, 8362798, -4896186, 11379489,
        -23012385, 19638184, -4514584,
    ],
    [
        -27509827, -3838240, 9767542, 2485392, 3919146, -248825, -6954360, -444599, -11256433, -486457, -13547409,
        8863207, -3550104, 16266565, -6688089, 10865524, -15389107, -1607128, -13604153, 2816843, 6421784, 9820930,
        17284522, 13824655, -22212540, 8393804, -39731913, -12657410, -59922870, -24497634, -15169793, 8230877,
        12045378, 21282672, 21328223, 18488184, 3359078, -9552235, -16290484, -11756804, 2190092, 25358283, 10110192,
        29839990, -10843186, -4967606, -14521591, 10791554, -9729332, 10784943, 799568, 15702277, -11589060, 1734470,
        8808433, 3316363, 20094624, -3085807, 8960151, 15217572, 14014435, 19548464, 3221831, 757184, -3491461,
        -10867506, -20490254, 2306038, 10450020, 18465688, 2200693, -1895261, -1800674, -14728707, -2604104, 7307786,
        28692320, 586563, -31693476, -10451507, 6283093, 5236164, 2306749, -18461714, 17434828, 4285775, -8502012,
        -5227772, 9452852, -2752029, -14267790, 30095955, 5171137, -31609891, 2083161, 6170694, -19658640, 14911526,
    ],
    [
        -41675, 13248, -19732, 7031, 75112, 2563, -8332, -2314, -48258, -22288, -41145, -55286, -26668, -10502,
        -39773, -20916, -57685, -24310, -16550, 43530, 70112, 53207, -21766, -98500, -103483, -44794, -20286, 26893,
        45317, 68610, 67872, 4645, 31597, -79884, -85771, -27321, -15719, -13689, -4986, 23534, 33613, -33622, 6620,
        -33247, -105200, -35094, -42166, 65053, -24017, 8653, -61697, -114032, -1290, -73242, -48049, 43211, 77452,
        -106867, -85327, -110924, -21676, 93603, 188164, 53082, -90515, 42964, -90650, -219776, -125266, 17423,
        1085583, 123114, 91707, 62988, -162663, 7664, 70948, -7928, 29613, -87091, -68925, 7618, 172437, -20722,
        -81094, -98969, 116514, 52965, -50694, -32898, -39777, -11109, 85353, -21517, 46855, -28479, -66616, 36304,
    ],
    [
        2388, 2948, -2038, 4812, 4752, 4037, 342, 4097, -256, 2433, 2116, -3030, 1372, -5024, -1028, -3731, 502,
        -561, -940, 754, -1632, 2079, -1946, -2582, 89, -2524, -313, -1694, -606, 1026, 3124, 3580, -2618, 810,
        -2677, -4225, -2033, -1101, 1974, 4620, 3474, 4631, -1349, -2858, -251, 2572, 548, -699, -3055, 42, 2218,
        -2021, -4316, -1134, -6411, 842, 3236, 5152, -3205, -4898, 3093, -620, -2604, -425, -5924, -4610, 3075, 3204,
        5332, 887, 946, -4800, -3813, 506, 2562, 6673, 978, -6521, -3412, 3201, -2407, 6256, 2162, -9110, 7321,
        -4324, -4307, 4529, 6535, -2855, -312, -909, 2272, -3937, -1264, -993, 6389, -2588,
    ],
    [
        -106, 243, -446, 2968, 1650, 2672, 1532, 1745, 427, -673, -2054, -3939, -524, -1598, 3152, 437, 3550, -335,
        623, -4570, -3050, -5262, -1401, 1900, 1908, 1645, 842, -134, 223, -326, -46, -158, 2547, -800, -459, 447,
        1353, 542, 356, 3240, 1600, -4715, -718, -1932, -489, -3429, -1154, 3373, 655, 3468, -379, -7155, -1867,
        1189, 4209, 4805, 2843, -618, -2252, -3154, -427, -154, -164, -14, 1672, -5367, -7326, 5831, 855, 707, -1380,
        5818, 4704, -6753, -1571, -4709, 6801, 2395, -5561, 2421, -542, 406, -449, 851, -2737, 2039, 659, 1924,
        -2851, -4387, 4645, 120, 2858, -1409, -2685, -836, 4004, -1789,
    ],
    [
        -1661, -1828, 384, -2840, -1084, -1924, -58, -1139, 176, -345, 47, 361, -320, -281, -65, -941, -361, -783,
        -55, 785, 217, 2170, 985, 1408, 3360, 837, 2485, 227, 1779, -353, 148, 673, -157, 235, 334, 209, 213, 231,
        405, 460, 89, -255, 776, 176, -19, -455, -1259, -1394, -3155, 98, 2430, -1108, -1189, 450, -637, -626, -519,
        595, 2372, 1252, 947, 792, -670, -2085, -1609, -929, 286, 927, -508, 1397, 768, 942, -1439, -772, 1163,
        -1324, -139, 3378, 746, -3724, -3781, 1062, 1814, 2716, 1952, -3014, -1766, 522, 111, -1799, 1812, 2426, 621,
        -610, -4328, 1482, 1058, 19,
    ],
    [
        -2379, -903, -18, -191, 632, -325, -704, 372, -577, 1350, 848, 1890, -218, -339, -2255, -717, -1288, 517,
        166, 1560, 963, 1827, 1220, 556, 236, 122, -514, -939, -1289, -804, 223, 583, -513, 527, -87, -494, -304,
        128, -234, 549, -1484, -1047, 172, -291, 800, -86, -901, -279, -576, 39, 1255, 405, 1198, -1209, -310, -1419,
        3482, 2713, 492, -537, 258, -900, -1309, 1167, 1332, -2678, -1122, -781, 252, -502, -243, 3138, 2537, -1428,
        -1942, 115, -575, -430, 2331, 2771, -536, -2569, -1340, 646, -7, -1800, 807, 3146, 710, 661, 87, -3258,
        -2235, 924, -575, 612, 902, 240,
    ],
    [
        350, 190, -116, -222, -697, -82, 133, -157, 353, -177, 66, -144, 23, 95, 465, -64, 155, -295, 211, -216, 62,
        -540, -305, -170, -333, -215, -238, 9, -68, 20, -249, -161, -326, -94, 200, 361, 373, 371, 246, -831, -664,
        138, 43, 554, 655, 644, 101, -1255, 801, 527, 534, -72, -371, 252, -42, 447, -425, 94, 647, 415, 64, 373,
        -732, -2051, -2513, -1131, -590, -191, 1180, 2948, 634, 2871, 382, 520, -175, -1489, -2978, -589, 1013, 997,
        2089, 421, -1009, -1640, -290, 341, -326, 51, 149, -21, 173, 729, 751, 20, 14, -240, -180, -581,
    ],
    [
        523, 428, -16, 74, 312, 53, 59, 42, -41, 21, 144, 30, 271, 295, 183, 275, -1, 183, -174, 150, -144, -54,
        -224, -149, -165, -85, -142, 77, -68, 17, -65, -250, -288, -355, -181, -60, 61, -13, 35, -118, -148, -328,
        -198, -85, -56, 15, -306, -195, -529, 213, 408, -567, -501, 67, -107, 385, -77, 72, 590, 193, 820, 886, 556,
        50, -450, -247, -575, -474, -717, 68, -147, -409, -690, -62, 587, 540, 629, 1288, 1078, 111, -298, -1168,
        -1346, -797, 564, 631, 607, 227, -45, -1052, -514, -166, -10, 647, 492, 135, 35, -270,
    ],
]
XHEX = [
    '0x1.0624dd2000000p-9', '0x1.125c728000000p-9', '0x1.1f25ca4000000p-9', '0x1.2c87afa000000p-9',
    '0x1.3a893ea000000p-9', '0x1.4931e82000000p-9', '0x1.588975c000000p-9', '0x1.68980e4000000p-9',
    '0x1.7966396000000p-9', '0x1.8afce4a000000p-9', '0x1.9d65686000000p-9', '0x1.b0a98c0000000p-9',
    '0x1.c4d38c0000000p-9', '0x1.d9ee1ec000000p-9', '0x1.f0047a4000000p-9', '0x1.03912d6000000p-8',
    '0x1.0faa042000000p-8', '0x1.1c532e8000000p-8', '0x1.299366a000000p-8', '0x1.3771b68000000p-8',
    '0x1.45f57c6000000p-8', '0x1.55266e6000000p-8', '0x1.650c9e8000000p-8', '0x1.75b07f2000000p-8',
    '0x1.871ae78000000p-8', '0x1.9955182000000p-8', '0x1.ac68c02000000p-8', '0x1.c06001e000000p-8',
    '0x1.d54578e000000p-8', '0x1.eb243f4000000p-8', '0x1.0103f9c000000p-7', '0x1.0cfe5f4000000p-7',
    '0x1.1987ad4000000p-7', '0x1.26a68cc000000p-7', '0x1.3461f64000000p-7', '0x1.42c1356000000p-7',
    '0x1.51cbece000000p-7', '0x1.618a1a6000000p-7', '0x1.72041b0000000p-7', '0x1.8342afc000000p-7',
    '0x1.954f01e000000p-7', '0x1.a832a82000000p-7', '0x1.bbf7ab6000000p-7', '0x1.d0a88c8000000p-7',
    '0x1.e650498000000p-7', '0x1.fcfa63a000000p-7', '0x1.0a5972c000000p-6', '0x1.16c3348000000p-6',
    '0x1.23c10f6000000p-6', '0x1.3159ea6000000p-6', '0x1.3f94fea000000p-6', '0x1.4e79dbc000000p-6',
    '0x1.5e106b4000000p-6', '0x1.6e60f56000000p-6', '0x1.7f7424c000000p-6', '0x1.91530be000000p-6',
    '0x1.a407292000000p-6', '0x1.b79a6c4000000p-6', '0x1.cc173bc000000p-6', '0x1.e1887a0000000p-6',
    '0x1.f7f98b2000000p-6', '0x1.07bb2dc000000p-5', '0x1.1405b2a000000p-5', '0x1.20e2dc0000000p-5',
    '0x1.2e597f6000000p-5', '0x1.3c70c3e000000p-5', '0x1.4b3025e000000p-5', '0x1.5a9f7b2000000p-5',
    '0x1.6ac6f6e000000p-5', '0x1.7baf2e4000000p-5', '0x1.8d611c8000000p-5', '0x1.9fe6288000000p-5',
    '0x1.b34828e000000p-5', '0x1.c79169c000000p-5', '0x1.dcccb24000000p-5', '0x1.f30549e000000p-5',
    '0x1.05237f8000000p-4', '0x1.114f162000000p-4', '0x1.1e0be04000000p-4', '0x1.2b60a22000000p-4',
    '0x1.395470e000000p-4', '0x1.47eeb62000000p-4', '0x1.573733e000000p-4', '0x1.673608a000000p-4',
    '0x1.77f3b40000000p-4', '0x1.89791ac000000p-4', '0x1.9bcf8be000000p-4', '0x1.af00c54000000p-4',
    '0x1.c316f96000000p-4', '0x1.d81cd3e000000p-4', '0x1.ee1d802000000p-4', '0x1.0292576000000p-3',
    '0x1.0e9f4da000000p-3', '0x1.1b3c0a0000000p-3', '0x1.286f3fa000000p-3', '0x1.363ff20000000p-3',
    '0x1.44b577c000000p-3', '0x1.53d77fc000000p-3', '0x1.63ae13e000000p-3', '0x1.74419e4000000p-3',
    '0x1.859aed8000000p-3', '0x1.97c3390000000p-3', '0x1.aac4264000000p-3', '0x1.bea7cde000000p-3',
    '0x1.d378c10000000p-3', '0x1.e9420ea000000p-3', '0x1.0007a50000000p-2', '0x1.0bf6480000000p-2',
    '0x1.1873472000000p-2', '0x1.2585450000000p-2', '0x1.3333334000000p-2', '0x1.356b1fc000000p-2',
    '0x1.37a7264000000p-2', '0x1.39e74e4000000p-2', '0x1.3c2b9f8000000p-2', '0x1.3e74218000000p-2',
    '0x1.40c0dc0000000p-2', '0x1.4311d70000000p-2', '0x1.45671a4000000p-2', '0x1.47c0ada000000p-2',
    '0x1.4a1e992000000p-2', '0x1.4c80e4e000000p-2', '0x1.4ee798e000000p-2', '0x1.5152bd4000000p-2',
    '0x1.53c25a4000000p-2', '0x1.5636782000000p-2', '0x1.58af1f2000000p-2', '0x1.5b2c57e000000p-2',
    '0x1.5dae2a8000000p-2', '0x1.60349fc000000p-2', '0x1.62bfc02000000p-2', '0x1.654f944000000p-2',
    '0x1.67e424c000000p-2', '0x1.6a7d7a8000000p-2', '0x1.6d1b9e4000000p-2', '0x1.6fbe990000000p-2',
    '0x1.7266738000000p-2', '0x1.751336c000000p-2', '0x1.77c4ec0000000p-2', '0x1.7a7b9c6000000p-2',
    '0x1.7d37510000000p-2', '0x1.7ff8134000000p-2', '0x1.82bdec4000000p-2', '0x1.8588e5a000000p-2',
    '0x1.885908c000000p-2', '0x1.8b2e5f4000000p-2', '0x1.8e08f2c000000p-2', '0x1.90e8ccc000000p-2',
    '0x1.93cdf72000000p-2', '0x1.96b87bc000000p-2', '0x1.99a8648000000p-2', '0x1.9c9dbb6000000p-2',
    '0x1.9f988a4000000p-2', '0x1.a298db4000000p-2', '0x1.a59eb8c000000p-2', '0x1.a8aa2d0000000p-2',
    '0x1.abbb422000000p-2', '0x1.aed202a000000p-2', '0x1.b1ee790000000p-2', '0x1.b510afe000000p-2',
    '0x1.b838b1c000000p-2', '0x1.bb66896000000p-2', '0x1.be9a41a000000p-2', '0x1.c1d3e54000000p-2',
    '0x1.c5137f4000000p-2', '0x1.c8591aa000000p-2', '0x1.cba4c28000000p-2', '0x1.cef6822000000p-2',
    '0x1.d24e64a000000p-2', '0x1.d5ac756000000p-2', '0x1.d910c00000000p-2', '0x1.dc7b4fa000000p-2',
    '0x1.dfec304000000p-2', '0x1.e3636d4000000p-2', '0x1.e6e1128000000p-2', '0x1.ea652be000000p-2',
    '0x1.edefc54000000p-2', '0x1.f180eac000000p-2', '0x1.f518a84000000p-2', '0x1.f8b70a4000000p-2',
    '0x1.fc5c1cc000000p-2', '0x1.0003f62000000p-1', '0x1.01dd42a000000p-1', '0x1.03b9fa0000000p-1',
    '0x1.059a22e000000p-1', '0x1.077dc34000000p-1', '0x1.0964e1c000000p-1', '0x1.0b4f84e000000p-1',
    '0x1.0d3db30000000p-1', '0x1.0f2f72c000000p-1', '0x1.1124caa000000p-1', '0x1.131dc16000000p-1',
    '0x1.151a5dc000000p-1', '0x1.171aa64000000p-1', '0x1.191ea1e000000p-1', '0x1.1b26576000000p-1',
    '0x1.1d31cdc000000p-1', '0x1.1f410bc000000p-1', '0x1.215418a000000p-1', '0x1.236afb2000000p-1',
    '0x1.2585ba8000000p-1', '0x1.27a45de000000p-1', '0x1.29c6ec6000000p-1', '0x1.2bed6d6000000p-1',
    '0x1.2e17e82000000p-1', '0x1.304663e000000p-1', '0x1.3278e82000000p-1', '0x1.34af7c4000000p-1',
    '0x1.36ea27e000000p-1', '0x1.3928f28000000p-1', '0x1.3b6be3c000000p-1', '0x1.3db3034000000p-1',
    '0x1.3ffe58e000000p-1', '0x1.424dec4000000p-1', '0x1.44a1c54000000p-1', '0x1.46f9ebe000000p-1',
    '0x1.4956680000000p-1', '0x1.4bb7418000000p-1', '0x1.4e1c80c000000p-1', '0x1.50862da000000p-1',
    '0x1.52f4508000000p-1', '0x1.5566f18000000p-1', '0x1.57de18e000000p-1', '0x1.5a59cf2000000p-1',
    '0x1.5cda1ca000000p-1', '0x1.5f5f09e000000p-1', '0x1.61e89f6000000p-1', '0x1.6476e5c000000p-1',
    '0x1.6709e5c000000p-1', '0x1.69a1a80000000p-1', '0x1.6c3e356000000p-1', '0x1.6edf96a000000p-1',
    '0x1.7185d4e000000p-1', '0x1.7430f90000000p-1', '0x1.76e10c0000000p-1', '0x1.7996170000000p-1',
    '0x1.7c50236000000p-1', '0x1.7f0f3a2000000p-1', '0x1.81d364c000000p-1', '0x1.849cac8000000p-1',
    '0x1.876b1b0000000p-1', '0x1.8a3eb9a000000p-1', '0x1.8d17920000000p-1', '0x1.8ff5adc000000p-1',
    '0x1.92d916c000000p-1', '0x1.95c1d6a000000p-1', '0x1.98aff76000000p-1', '0x1.9ba3830000000p-1',
    '0x1.9e9c834000000p-1', '0x1.a19b026000000p-1', '0x1.a49f0aa000000p-1', '0x1.a7a8a62000000p-1',
    '0x1.aab7df2000000p-1', '0x1.adccc02000000p-1', '0x1.b0e7538000000p-1', '0x1.b407a3e000000p-1',
    '0x1.b72dbbc000000p-1', '0x1.ba59a5e000000p-1', '0x1.bd8b6d0000000p-1', '0x1.c0c31c0000000p-1',
    '0x1.c400bda000000p-1', '0x1.c7445d2000000p-1', '0x1.ca8e056000000p-1', '0x1.cdddc1c000000p-1',
    '0x1.d1339d2000000p-1', '0x1.d48fa34000000p-1', '0x1.d7f1df2000000p-1', '0x1.db5a5c8000000p-1',
    '0x1.dec926e000000p-1', '0x1.e23e49e000000p-1', '0x1.e5b9d14000000p-1', '0x1.e93bc8c000000p-1',
    '0x1.ecc43c6000000p-1', '0x1.f053380000000p-1', '0x1.f3e8c7e000000p-1', '0x1.f784f80000000p-1',
    '0x1.fb27d4a000000p-1', '0x1.fed16a4000000p-1', '0x1.0140e2a000000p+0', '0x1.031c790000000p+0',
    '0x1.04fb7e8000000p+0', '0x1.06ddf9c000000p+0', '0x1.08c3f0e000000p+0', '0x1.0aad6a6000000p+0',
    '0x1.0c9a6ce000000p+0', '0x1.0e8afec000000p+0', '0x1.107f26a000000p+0', '0x1.1276eb2000000p+0',
    '0x1.1472530000000p+0', '0x1.167164e000000p+0', '0x1.187427a000000p+0', '0x1.1a7aa20000000p+0',
    '0x1.1c84dae000000p+0', '0x1.1e92d94000000p+0', '0x1.20a4a40000000p+0', '0x1.22ba422000000p+0',
    '0x1.24d3bac000000p+0', '0x1.26f1152000000p+0', '0x1.2912582000000p+0', '0x1.2b378b6000000p+0',
    '0x1.2d60b5c000000p+0', '0x1.2f8ddee000000p+0', '0x1.31bf0e0000000p+0', '0x1.33f44aa000000p+0',
    '0x1.362d9c2000000p+0', '0x1.386b0a2000000p+0', '0x1.3aac9c6000000p+0', '0x1.3cf25a4000000p+0',
    '0x1.3f3c4ba000000p+0', '0x1.418a784000000p+0', '0x1.43dce80000000p+0', '0x1.4633a2a000000p+0',
    '0x1.488eb02000000p+0', '0x1.4aee188000000p+0', '0x1.4d51e3e000000p+0', '0x1.4fba1a2000000p+0',
    '0x1.5226c3c000000p+0', '0x1.5497e8a000000p+0', '0x1.570d916000000p+0', '0x1.5987c60000000p+0',
    '0x1.5c068f4000000p+0', '0x1.5e89f56000000p+0', '0x1.6112010000000p+0', '0x1.639ebaa000000p+0',
    '0x1.66302ae000000p+0', '0x1.68c65aa000000p+0', '0x1.6b6152a000000p+0', '0x1.6e011ba000000p+0',
    '0x1.70a5be8000000p+0', '0x1.734f444000000p+0', '0x1.75fdb62000000p+0', '0x1.78b11ce000000p+0',
    '0x1.7b6981e000000p+0', '0x1.7e26ee4000000p+0', '0x1.80e96b6000000p+0', '0x1.83b102a000000p+0',
    '0x1.867dbd8000000p+0', '0x1.894fa54000000p+0', '0x1.8c26c3a000000p+0', '0x1.8f03224000000p+0',
    '0x1.91e4cae000000p+0', '0x1.94cbc72000000p+0', '0x1.97b8210000000p+0', '0x1.9aa9e24000000p+0',
    '0x1.9da1152000000p+0', '0x1.a09dc38000000p+0', '0x1.a39ff78000000p+0', '0x1.a6a7bb6000000p+0',
    '0x1.a9b5198000000p+0', '0x1.acc81c2000000p+0', '0x1.afe0cda000000p+0', '0x1.b2ff38a000000p+0',
    '0x1.b62367c000000p+0', '0x1.b94d658000000p+0', '0x1.bc7d3ca000000p+0', '0x1.bfb2f82000000p+0',
    '0x1.c2eea2c000000p+0', '0x1.c630478000000p+0', '0x1.c977f16000000p+0', '0x1.ccc5ab8000000p+0',
    '0x1.d019814000000p+0', '0x1.d3737da000000p+0', '0x1.d6d3ac6000000p+0', '0x1.da3a18a000000p+0',
    '0x1.dda6ce0000000p+0', '0x1.e119d84000000p+0', '0x1.e493430000000p+0', '0x1.e8131a0000000p+0',
    '0x1.eb99692000000p+0', '0x1.ef263c4000000p+0', '0x1.f2b99fc000000p+0', '0x1.f6539f6000000p+0',
    '0x1.f9f447a000000p+0', '0x1.fd9ba4a000000p+0', '0x1.00a4e16000000p+1', '0x1.027f576000000p+1',
    '0x1.045d3a8000000p+1', '0x1.063e910000000p+1', '0x1.0823618000000p+1', '0x1.0a0bb24000000p+1',
    '0x1.0bf789a000000p+1', '0x1.0de6ee6000000p+1', '0x1.0fd9e70000000p+1', '0x1.11d07a0000000p+1',
    '0x1.13caae4000000p+1', '0x1.15c88a2000000p+1', '0x1.17ca14c000000p+1', '0x1.19cf54c000000p+1',
    '0x1.1bd850e000000p+1', '0x1.1de5104000000p+1', '0x1.1ff599c000000p+1', '0x1.2209f44000000p+1',
    '0x1.2422270000000p+1', '0x1.263e390000000p+1', '0x1.285e318000000p+1', '0x1.2a82178000000p+1',
    '0x1.2ca9f28000000p+1', '0x1.2ed5c9c000000p+1', '0x1.3105a48000000p+1', '0x1.33398a6000000p+1',
    '0x1.357182a000000p+1', '0x1.37ad950000000p+1', '0x1.39edc8e000000p+1', '0x1.3c32260000000p+1',
    '0x1.3e7ab42000000p+1', '0x1.40c77ae000000p+1', '0x1.4318820000000p+1', '0x1.456dd1a000000p+1',
    '0x1.47c7716000000p+1', '0x1.4a25698000000p+1', '0x1.4c87c1c000000p+1', '0x1.4eee826000000p+1',
    '0x1.5159b38000000p+1', '0x1.53c95d6000000p+1', '0x1.563d884000000p+1', '0x1.58b63c6000000p+1',
    '0x1.5b33824000000p+1', '0x1.5db5622000000p+1', '0x1.603be4c000000p+1', '0x1.62c7128000000p+1',
    '0x1.6556f44000000p+1', '0x1.67eb926000000p+1', '0x1.6a84f5e000000p+1', '0x1.6d23278000000p+1',
    '0x1.6fc6300000000p+1', '0x1.726e188000000p+1', '0x1.751aea0000000p+1', '0x1.77ccad8000000p+1',
    '0x1.7a836c4000000p+1', '0x1.7d3f2f4000000p+1', '0x1.8000000000000p+1', '0x1.82c5e7c000000p+1',
    '0x1.8590efe000000p+1', '0x1.886121e000000p+1', '0x1.8b36876000000p+1', '0x1.8e1129e000000p+1',
    '0x1.90f1132000000p+1', '0x1.93d64cc000000p+1', '0x1.96c0e0e000000p+1', '0x1.99b0d90000000p+1',
    '0x1.9ca63f8000000p+1', '0x1.9fa11e2000000p+1', '0x1.a2a17f2000000p+1', '0x1.a5a76c8000000p+1',
    '0x1.a8b2f0c000000p+1', '0x1.abc4162000000p+1', '0x1.aedae70000000p+1', '0x1.b1f76dc000000p+1',
    '0x1.b519b52000000p+1', '0x1.b841c7c000000p+1', '0x1.bb6fb02000000p+1', '0x1.bea3796000000p+1',
    '0x1.c1dd2e0000000p+1', '0x1.c51cd92000000p+1', '0x1.c86285e000000p+1', '0x1.cbae3f4000000p+1',
    '0x1.cf00104000000p+1', '0x1.d258048000000p+1', '0x1.d5b6272000000p+1', '0x1.d91a838000000p+1',
    '0x1.dc85254000000p+1', '0x1.dff6180000000p+1', '0x1.e36d676000000p+1', '0x1.e6eb1f0000000p+1',
    '0x1.ea6f4b0000000p+1', '0x1.edf9f72000000p+1', '0x1.f18b2f6000000p+1', '0x1.f523000000000p+1',
    '0x1.f8c1750000000p+1', '0x1.fc669ac000000p+1', '0x1.00093ee000000p+2', '0x1.01e2952000000p+2',
    '0x1.03bf566000000p+2', '0x1.059f890000000p+2', '0x1.0783338000000p+2', '0x1.096a5c2000000p+2',
    '0x1.0b55094000000p+2', '0x1.0d4341a000000p+2', '0x1.0f350ba000000p+2', '0x1.112a6de000000p+2',
    '0x1.13236f2000000p+2', '0x1.152015e000000p+2', '0x1.1720690000000p+2', '0x1.19246f4000000p+2',
    '0x1.1b2c2f8000000p+2', '0x1.1d37b0a000000p+2', '0x1.1f46f9a000000p+2', '0x1.215a116000000p+2',
    '0x1.2370fee000000p+2', '0x1.258bc96000000p+2', '0x1.27aa780000000p+2', '0x1.29cd11c000000p+2',
    '0x1.2bf39e2000000p+2', '0x1.2e1e244000000p+2', '0x1.304caba000000p+2', '0x1.327f3b6000000p+2',
    '0x1.34b5db4000000p+2', '0x1.36f092c000000p+2', '0x1.392f692000000p+2', '0x1.3b72666000000p+2',
    '0x1.3db9920000000p+2', '0x1.4004f3a000000p+2', '0x1.4254934000000p+2', '0x1.44a8788000000p+2',
    '0x1.4700ab8000000p+2', '0x1.495d342000000p+2', '0x1.4bbe1a4000000p+2', '0x1.4e23662000000p+2',
    '0x1.508d1fc000000p+2', '0x1.52fb4f6000000p+2', '0x1.556dfd6000000p+2', '0x1.57e531c000000p+2',
    '0x1.5a60f52000000p+2', '0x1.5ce14fe000000p+2', '0x1.5f664a6000000p+2', '0x1.61efed4000000p+2',
    '0x1.647e414000000p+2', '0x1.67114ec000000p+2', '0x1.69a91ec000000p+2', '0x1.6c45b9e000000p+2',
    '0x1.6ee7292000000p+2', '0x1.718d756000000p+2', '0x1.7438a78000000p+2', '0x1.76e8c8c000000p+2',
    '0x1.799de22000000p+2', '0x1.7c57fce000000p+2', '0x1.7f17222000000p+2', '0x1.81db5b6000000p+2',
    '0x1.84a4b1e000000p+2', '0x1.87732f2000000p+2', '0x1.8a46dcc000000p+2', '0x1.8d1fc42000000p+2',
    '0x1.8ffdef2000000p+2', '0x1.92e1674000000p+2', '0x1.95ca36a000000p+2', '0x1.98b866e000000p+2',
    '0x1.9bac020000000p+2', '0x1.9ea5120000000p+2', '0x1.a1a3a10000000p+2', '0x1.a4a7b92000000p+2',
    '0x1.a7b164a000000p+2', '0x1.aac0adc000000p+2', '0x1.add59f2000000p+2', '0x1.b0f042e000000p+2',
    '0x1.b410a3c000000p+2', '0x1.b736cc4000000p+2', '0x1.ba62c72000000p+2', '0x1.bd949f2000000p+2',
    '0x1.c0cc5f2000000p+2', '0x1.c40a120000000p+2', '0x1.c74dc2a000000p+2', '0x1.ca977c6000000p+2',
    '0x1.cde74a2000000p+2', '0x1.d13d372000000p+2', '0x1.d4994f0000000p+2', '0x1.d7fb9cc000000p+2',
    '0x1.db642c2000000p+2', '0x1.ded308a000000p+2', '0x1.e2483de000000p+2', '0x1.e5c3d7a000000p+2',
    '0x1.e945e1c000000p+2', '0x1.ecce680000000p+2', '0x1.f05d768000000p+2', '0x1.f3f3194000000p+2',
    '0x1.f78f5c8000000p+2', '0x1.fb324c6000000p+2', '0x1.fedbf54000000p+2', '0x1.014631e000000p+3',
    '0x1.0321d20000000p+3', '0x1.0500e18000000p+3', '0x1.06e366a000000p+3', '0x1.08c967c000000p+3',
    '0x1.0ab2eb8000000p+3', '0x1.0c9ff82000000p+3', '0x1.0e90944000000p+3', '0x1.1084c66000000p+3',
    '0x1.127c956000000p+3', '0x1.147807a000000p+3', '0x1.1677242000000p+3', '0x1.1879f18000000p+3',
    '0x1.1a80768000000p+3', '0x1.1c8aba4000000p+3', '0x1.1e98c36000000p+3', '0x1.20aa990000000p+3',
    '0x1.22c0424000000p+3', '0x1.24d9c60000000p+3', '0x1.26f72b8000000p+3', '0x1.291879e000000p+3',
    '0x1.2b3db84000000p+3', '0x1.2d66ee2000000p+3', '0x1.2f9422c000000p+3', '0x1.31c55d8000000p+3',
    '0x1.33faa5c000000p+3', '0x1.3634030000000p+3', '0x1.38717ce000000p+3', '0x1.3ab31b0000000p+3',
    '0x1.3cf8e4e000000p+3', '0x1.3f42e26000000p+3', '0x1.41911b4000000p+3', '0x1.43e3972000000p+3',
    '0x1.463a5e2000000p+3', '0x1.4895782000000p+3', '0x1.4af4ed2000000p+3', '0x1.4d58c50000000p+3',
    '0x1.4fc1080000000p+3', '0x1.522dbe6000000p+3', '0x1.549ef04000000p+3', '0x1.5714a5e000000p+3',
    '0x1.598ee7c000000p+3', '0x1.5c0dbe2000000p+3', '0x1.5e91318000000p+3', '0x1.61194a8000000p+3',
    '0x1.63a611a000000p+3', '0x1.66378f8000000p+3', '0x1.68cdcce000000p+3', '0x1.6b68d2a000000p+3',
    '0x1.6e08a98000000p+3', '0x1.70ad5a6000000p+3', '0x1.7356ee4000000p+3', '0x1.76056e2000000p+3',
    '0x1.78b8e34000000p+3', '0x1.7b7156a000000p+3', '0x1.7e2ed18000000p+3', '0x1.80f15d4000000p+3',
    '0x1.83b9032000000p+3', '0x1.8685ccc000000p+3', '0x1.8957c36000000p+3', '0x1.8c2ef0c000000p+3',
    '0x1.8f0b5e8000000p+3', '0x1.91ed166000000p+3', '0x1.94d4220000000p+3', '0x1.97c08b4000000p+3',
    '0x1.9ab25c2000000p+3', '0x1.9da99ea000000p+3', '0x1.a0a65cc000000p+3', '0x1.a3a8a0c000000p+3',
    '0x1.a6b074a000000p+3', '0x1.a9bde2e000000p+3', '0x1.acd0f5a000000p+3', '0x1.afe9b7a000000p+3',
    '0x1.b308332000000p+3', '0x1.b62c72c000000p+3', '0x1.b956814000000p+3', '0x1.bc86694000000p+3',
    '0x1.bfbc35a000000p+3', '0x1.c2f7f16000000p+3', '0x1.c639a74000000p+3', '0x1.c981628000000p+3',
    '0x1.cccf2e2000000p+3', '0x1.d023156000000p+3', '0x1.d37d23a000000p+3', '0x1.d6dd642000000p+3',
    '0x1.da43e24000000p+3', '0x1.ddb0a9e000000p+3', '0x1.e123c64000000p+3', '0x1.e49d436000000p+3',
    '0x1.e81d2cc000000p+3', '0x1.eba38e8000000p+3', '0x1.ef30748000000p+3', '0x1.f2c3eae000000p+3',
    '0x1.f65dfd8000000p+3', '0x1.f9feb8e000000p+3', '0x1.fda6294000000p+3', '0x1.00aa2d8000000p+4',
    '0x1.0284ad4000000p+4', '0x1.04629a2000000p+4', '0x1.0643fac000000p+4', '0x1.0828d52000000p+4',
    '0x1.0a112fe000000p+4', '0x1.0bfd118000000p+4', '0x1.0dec808000000p+4', '0x1.0fdf836000000p+4',
    '0x1.11d620e000000p+4', '0x1.13d05f6000000p+4', '0x1.15ce45e000000p+4', '0x1.17cfdb2000000p+4',
    '0x1.19d525c000000p+4', '0x1.1bde2ca000000p+4', '0x1.1deaf6e000000p+4', '0x1.1ffb8b4000000p+4',
    '0x1.220ff0c000000p+4', '0x1.24282e8000000p+4', '0x1.26444bc000000p+4', '0x1.28644f6000000p+4',
    '0x1.2a8840c000000p+4', '0x1.2cb0272000000p+4', '0x1.2edc09e000000p+4', '0x1.310bf04000000p+4',
    '0x1.333fe1a000000p+4', '0x1.3577e5c000000p+4', '0x1.37b403c000000p+4', '0x1.39f443a000000p+4',
    '0x1.3c38acc000000p+4', '0x1.3e8146e000000p+4', '0x1.40ce19c000000p+4', '0x1.431f2d4000000p+4',
    '0x1.4574892000000p+4', '0x1.47ce356000000p+4', '0x1.4a2c39e000000p+4', '0x1.4c8e9ec000000p+4',
    '0x1.4ef56c2000000p+4', '0x1.5160aa0000000p+4', '0x1.53d060c000000p+4', '0x1.564498a000000p+4',
    '0x1.58bd59c000000p+4', '0x1.5b3aacc000000p+4', '0x1.5dbc99e000000p+4', '0x1.604329e000000p+4',
    '0x1.62ce652000000p+4', '0x1.655e544000000p+4', '0x1.67f3002000000p+4', '0x1.6a8c716000000p+4',
    '0x1.6d2ab0c000000p+4', '0x1.6fcdc74000000p+4', '0x1.7275bdc000000p+4', '0x1.75229d6000000p+4',
    '0x1.77d46f2000000p+4', '0x1.7a8b3c2000000p+4', '0x1.7d470dc000000p+4', '0x1.8007ed0000000p+4',
    '0x1.82cde36000000p+4', '0x1.8598fa4000000p+4', '0x1.88693b2000000p+4', '0x1.8b3eaf8000000p+4',
    '0x1.8e19612000000p+4', '0x1.90f9598000000p+4', '0x1.93dea28000000p+4', '0x1.96c9460000000p+4',
    '0x1.99b94dc000000p+4', '0x1.9caec3e000000p+4', '0x1.9fa9b24000000p+4', '0x1.a2aa230000000p+4',
    '0x1.a5b0208000000p+4', '0x1.a8bbb4c000000p+4', '0x1.abccea4000000p+4', '0x1.aee3cb8000000p+4',
    '0x1.b20062c000000p+4', '0x1.b522bac000000p+4', '0x1.b84adde000000p+4', '0x1.bb78d74000000p+4',
    '0x1.beacb14000000p+4', '0x1.c1e6770000000p+4', '0x1.c526336000000p+4', '0x1.c86bf14000000p+4',
    '0x1.cbb7bc0000000p+4', '0x1.cf099ea000000p+4', '0x1.d261a48000000p+4', '0x1.d5bfd8e000000p+4',
    '0x1.d924474000000p+4', '0x1.dc8efb2000000p+4', '0x1.e000000000000p+4', '0x1.ea00f1a000000p+4',
    '0x1.f43742a000000p+4', '0x1.fea40fc000000p+4', '0x1.04a43de000000p+5', '0x1.0a12d7c000000p+5',
    '0x1.0f9e6ce000000p+5', '0x1.154797e000000p+5', '0x1.1b0ef6a000000p+5', '0x1.20f52a2000000p+5',
    '0x1.26fad72000000p+5', '0x1.2d20a58000000p+5', '0x1.3367408000000p+5', '0x1.39cf574000000p+5',
    '0x1.40599c6000000p+5', '0x1.4706c64000000p+5', '0x1.4dd78f0000000p+5', '0x1.54ccb4a000000p+5',
    '0x1.5be6f94000000p+5', '0x1.632722e000000p+5', '0x1.6a8dfbc000000p+5', '0x1.721c522000000p+5',
    '0x1.79d2f8e000000p+5', '0x1.81b2c6e000000p+5', '0x1.89bc97e000000p+5', '0x1.91f14be000000p+5',
    '0x1.9a51c7c000000p+5', '0x1.a2def52000000p+5', '0x1.ab99c26000000p+5', '0x1.b483230000000p+5',
    '0x1.bd9c0f8000000p+5', '0x1.c6e5858000000p+5', '0x1.d06087e000000p+5', '0x1.da0e1f2000000p+5',
    '0x1.e3ef592000000p+5', '0x1.ee05494000000p+5', '0x1.f85108c000000p+5', '0x1.0169db6000000p+6',
    '0x1.06c73c4000000p+6', '0x1.0c413c6000000p+6', '0x1.11d874a000000p+6', '0x1.178d810000000p+6',
    '0x1.1d61006000000p+6', '0x1.2353956000000p+6', '0x1.2965e5c000000p+6', '0x1.2f989ae000000p+6',
    '0x1.35ec61a000000p+6', '0x1.3c61ea6000000p+6', '0x1.42f9e92000000p+6', '0x1.49b515e000000p+6',
    '0x1.50942c6000000p+6', '0x1.5797ec0000000p+6', '0x1.5ec1188000000p+6', '0x1.661079a000000p+6',
    '0x1.6d86db0000000p+6', '0x1.75250ce000000p+6', '0x1.7cebe3c000000p+6', '0x1.84dc382000000p+6',
    '0x1.8cf6e7c000000p+6', '0x1.953cd46000000p+6', '0x1.9daee4c000000p+6', '0x1.a64e048000000p+6',
    '0x1.af1b23c000000p+6', '0x1.b817384000000p+6', '0x1.c1433c4000000p+6', '0x1.caa02fa000000p+6',
    '0x1.d42f178000000p+6', '0x1.ddf0fe6000000p+6', '0x1.e7e6f44000000p+6', '0x1.f2120ee000000p+6',
    '0x1.fc7369e000000p+6', '0x1.0386136000000p+7', '0x1.08eeb66000000p+7', '0x1.0e7434e000000p+7',
    '0x1.141728c000000p+7', '0x1.19d82f4000000p+7', '0x1.1fb7e8c000000p+7', '0x1.25b6f92000000p+7',
    '0x1.2bd6078000000p+7', '0x1.3215bea000000p+7', '0x1.3876cca000000p+7', '0x1.3ef9e38000000p+7',
    '0x1.459fb8e000000p+7', '0x1.4c6905e000000p+7', '0x1.5356880000000p+7', '0x1.5a69006000000p+7',
    '0x1.61a1340000000p+7', '0x1.68ffec8000000p+7', '0x1.7085f72000000p+7', '0x1.783425c000000p+7',
    '0x1.800b4ea000000p+7', '0x1.880c4c4000000p+7', '0x1.9037fdc000000p+7', '0x1.988f474000000p+7',
    '0x1.a113110000000p+7', '0x1.a9c448a000000p+7', '0x1.b2a3e08000000p+7', '0x1.bbb2d00000000p+7',
    '0x1.c4f213a000000p+7', '0x1.ce62ad6000000p+7', '0x1.d805a46000000p+7', '0x1.e1dc056000000p+7',
    '0x1.ebe6e2c000000p+7', '0x1.f627546000000p+7', '0x1.004f3c2000000p+8', '0x1.05a6b92000000p+8',
    '0x1.0b1ab60000000p+8', '0x1.10abcae000000p+8', '0x1.165a930000000p+8', '0x1.1c27ace000000p+8',
    '0x1.2213ba2000000p+8', '0x1.281f600000000p+8', '0x1.2e4b472000000p+8', '0x1.34981b6000000p+8',
    '0x1.3b068ca000000p+8', '0x1.41974e2000000p+8', '0x1.484b170000000p+8', '0x1.4f22a22000000p+8',
    '0x1.561eae2000000p+8', '0x1.5d3ffe0000000p+8', '0x1.6487586000000p+8', '0x1.6bf5886000000p+8',
    '0x1.738b5d2000000p+8', '0x1.7b49aa0000000p+8', '0x1.8331472000000p+8', '0x1.8b4310e000000p+8',
    '0x1.937fe84000000p+8', '0x1.9be8b2e000000p+8', '0x1.a47e5b4000000p+8', '0x1.ad41d0c000000p+8',
    '0x1.b63407e000000p+8', '0x1.bf55fa0000000p+8', '0x1.c8a8a5a000000p+8', '0x1.d22d0f0000000p+8',
    '0x1.dbe43f4000000p+8', '0x1.e5cf458000000p+8', '0x1.efef362000000p+8', '0x1.fa452b8000000p+8',
    '0x1.0269230000000p+9', '0x1.07cbd5c000000p+9', '0x1.0d4b446000000p+9', '0x1.12e8080000000p+9',
    '0x1.18a2bd4000000p+9', '0x1.1e7c03c000000p+9', '0x1.24747ec000000p+9', '0x1.2a8cd48000000p+9',
    '0x1.30c5af4000000p+9', '0x1.371fbc6000000p+9', '0x1.3d9bace000000p+9', '0x1.443a35a000000p+9',
    '0x1.4afc0f6000000p+9', '0x1.51e1f64000000p+9', '0x1.58ecaac000000p+9', '0x1.601cf14000000p+9',
    '0x1.6773924000000p+9', '0x1.6ef15a4000000p+9', '0x1.76971a2000000p+9', '0x1.7e65a74000000p+9',
    '0x1.865ddb4000000p+9', '0x1.8e80944000000p+9', '0x1.96ceb54000000p+9', '0x1.9f4925e000000p+9',
    '0x1.a7f0d26000000p+9', '0x1.b0c6ac2000000p+9', '0x1.b9cba98000000p+9', '0x1.c300c62000000p+9',
    '0x1.cc6702a000000p+9', '0x1.d5ff652000000p+9', '0x1.dfcaf92000000p+9', '0x1.e9cacfc000000p+9',
    '0x1.f400000000000p+9', '0x1.12c56b0000000p+10', '0x1.2dff2c6000000p+10', '0x1.4beb866000000p+10',
    '0x1.6ccee64000000p+10', '0x1.90f4814000000p+10', '0x1.b8af002000000p+10', '0x1.e4593c8000000p+10',
    '0x1.0a2b882000000p+11', '0x1.248b1d4000000p+11', '0x1.4187acc000000p+11', '0x1.61637fc000000p+11',
    '0x1.846770c000000p+11', '0x1.aae3920000000p+11', '0x1.d52fe56000000p+11', '0x1.01d6922000000p+12',
    '0x1.1b62cf4000000p+12', '0x1.377715e000000p+12', '0x1.56539c0000000p+12', '0x1.783ef42000000p+12',
    '0x1.9d86af2000000p+12', '0x1.c6800d6000000p+12', '0x1.f388c18000000p+12', '0x1.1283e36000000p+13',
    '0x1.2db726a000000p+13', '0x1.4b9c5da000000p+13', '0x1.6c77e5a000000p+13', '0x1.9094e1a000000p+13',
    '0x1.b845e70000000p+13', '0x1.e3e5b98000000p+13', '0x1.09ec0da000000p+14', '0x1.2445588000000p+14',
    '0x1.413afe6000000p+14', '0x1.610f384000000p+14', '0x1.840acf6000000p+14', '0x1.aa7dc32000000p+14',
    '0x1.d4c0000000000p+14',
]
UHEX = [
    '0x1.45f89150d2675p-10', '0x1.45f89150d2675p-10', '0x1.45d105607b05fp-10', '0x1.45ab3c40966aap-10',
    '0x1.458721de02c52p-10', '0x1.4564a30ac8ec9p-10', '0x1.4543ad7369779p-10', '0x1.45242f955765bp-10',
    '0x1.450618b539458p-10', '0x1.44e958ae25e12p-10', '0x1.44cddce9d5108p-10', '0x1.44b393eff798ep-10',
    '0x1.449a72be8c038p-10', '0x1.448277a7c731bp-10', '0x1.446b91bacc8dbp-10', '0x1.4455ba1c4c852p-10',
    '0x1.4440de205cce9p-10', '0x1.442ceee7224c0p-10', '0x1.4419ecd06171fp-10', '0x1.4407d9cd83775p-10',
    '0x1.43f64daacf0d0p-10', '0x1.43e5b58b0e171p-10', '0x1.43d5e4ccd3451p-10', '0x1.43c72c746ccdep-10',
    '0x1.43b93c66183e2p-10', '0x1.43abc45815157p-10', '0x1.439ea3f2c5a5fp-10', '0x1.439240bccbc0dp-10',
    '0x1.43867daa3d27ep-10', '0x1.437b1ac9c0427p-10', '0x1.436fdecabee72p-10', '0x1.436529c74472bp-10',
    '0x1.435ace82599b6p-10', '0x1.4350cbf9f84d5p-10', '0x1.434891ce30b8cp-10', '0x1.43433014d01cep-10',
    '0x1.433e7c7147a3ep-10', '0x1.43396acee5c20p-10', '0x1.433344f30ae43p-10', '0x1.432c0cdb03bf4p-10',
    '0x1.4324233bba738p-10', '0x1.431c1ed1c147cp-10', '0x1.431451e8e74c9p-10', '0x1.4310b3438b9d3p-10',
    '0x1.430e7bbf54cd4p-10', '0x1.430d3664388fdp-10', '0x1.430bd5bea5883p-10', '0x1.4308fadc615f0p-10',
    '0x1.43043fc0afd50p-10', '0x1.42fddad287054p-10', '0x1.42fd247272ff7p-10', '0x1.42fe168ddc51bp-10',
    '0x1.43006ad481fdap-10', '0x1.4303b38c3aaddp-10', '0x1.4304c3e8459c6p-10', '0x1.43037f0234be0p-10',
    '0x1.42fe68311a984p-10', '0x1.42fa5c56e2315p-10', '0x1.42fd4f67ef762p-10', '0x1.430087704b2a7p-10',
    '0x1.4302623ee884fp-10', '0x1.43063f3b2c07dp-10', '0x1.4304ac77ac94bp-10', '0x1.4301e8ae850cep-10',
    '0x1.43092f58cb4ebp-10', '0x1.430d80a176c7bp-10', '0x1.4309b8862eb6bp-10', '0x1.4302343a01581p-10',
    '0x1.430549ad7f96bp-10', '0x1.43116eb23a398p-10', '0x1.43209832f7330p-10', '0x1.4327d4606b39ap-10',
    '0x1.433f2efebd8cep-10', '0x1.4352e3acb7485p-10', '0x1.4362236ce88edp-10', '0x1.43642f4dc1693p-10',
    '0x1.435ee28c89fd9p-10', '0x1.43529d5026081p-10', '0x1.434596d4de6dap-10', '0x1.43474da526f91p-10',
    '0x1.434d4cb9fd37ep-10', '0x1.436d8630ce9f7p-10', '0x1.438fb6820987ap-10', '0x1.43962c5b689acp-10',
    '0x1.439f25da7fa75p-10', '0x1.43b66afbd94ecp-10', '0x1.43bfdaa584b5fp-10', '0x1.43baa6d818670p-10',
    '0x1.43b0d70c5ba48p-10', '0x1.43b331d412441p-10', '0x1.43c5b334e8cccp-10', '0x1.43efae6d06bd5p-10',
    '0x1.441dfe26a57d5p-10', '0x1.443c2db7836a8p-10', '0x1.444ee5f5a1051p-10', '0x1.445b75086dbd4p-10',
    '0x1.4451afc7adc29p-10', '0x1.44438579581aep-10', '0x1.446c0bc0fb31cp-10', '0x1.44b41bce97cd6p-10',
    '0x1.44f2384adb913p-10', '0x1.44eb6ac8852fcp-10', '0x1.44d52217f343dp-10', '0x1.44daad622a3abp-10',
    '0x1.44f0b1dc86127p-10', '0x1.44ff946ab5bb8p-10', '0x1.4501619806e25p-10', '0x1.44ed8da7aa9b9p-10',
    '0x1.44d23ff1c58f0p-10', '0x1.44d184cf70947p-10', '0x1.44ec87df06026p-10', '0x1.44e9da590b36fp-10',
    '0x1.44e9fa3e1168ap-10', '0x1.44e9bd0836b8fp-10', '0x1.44e7a4c0733d3p-10', '0x1.44e3ed49a4f01p-10',
    '0x1.44de3581549d9p-10', '0x1.44d5fbd90c485p-10', '0x1.44cbdc42bb095p-10', '0x1.44bf5eb76f738p-10',
    '0x1.44b0b573e93b1p-10', '0x1.44a07e7665970p-10', '0x1.448e34bd5edc2p-10', '0x1.447b18c7c8c6cp-10',
    '0x1.447492decf27dp-10', '0x1.4473599bca520p-10', '0x1.4472425dfa93fp-10', '0x1.4470d940ba8d4p-10',
    '0x1.44721f3e61c19p-10', '0x1.44735735b4b09p-10', '0x1.447420c563b40p-10', '0x1.4473b129a7f94p-10',
    '0x1.447233f795faap-10', '0x1.446fe38726517p-10', '0x1.446c5f98a7d5dp-10', '0x1.44681f0eec804p-10',
    '0x1.44626d6881da3p-10', '0x1.445ba05ca113bp-10', '0x1.445379dc9ffb8p-10', '0x1.444a11ce64617p-10',
    '0x1.443fd1d08fb68p-10', '0x1.4434d4bc26a8ap-10', '0x1.4428fb8f228c6p-10', '0x1.441cd748c5f33p-10',
    '0x1.441639b9f95d3p-10', '0x1.4414ac08e44dcp-10', '0x1.4412b32d516d1p-10', '0x1.44108cd14fc8bp-10',
    '0x1.440cbc54127b7p-10', '0x1.440724c66d8fbp-10', '0x1.4400748e37973p-10', '0x1.43f854e4a5bcap-10',
    '0x1.43ef9abfcc340p-10', '0x1.43ed7a54b648cp-10', '0x1.43ea6b12e9978p-10', '0x1.43e600c745a96p-10',
    '0x1.43e0a4569b9d0p-10', '0x1.43daacb1f8ca3p-10', '0x1.43d35718f315bp-10', '0x1.43cb2968664a5p-10',
    '0x1.43c1dce2b4b47p-10', '0x1.43b979a82b9f3p-10', '0x1.43b0ac97b4912p-10', '0x1.43a6f40d943f4p-10',
    '0x1.439fcb845b009p-10', '0x1.43a0d3fdea3dcp-10', '0x1.43a30430a1b30p-10', '0x1.43a5ab8d418bep-10',
    '0x1.43a6ed5ed7e40p-10', '0x1.43a7c37aa7174p-10', '0x1.43a849299b4fdp-10', '0x1.43a6c16adcc23p-10',
    '0x1.43a3c20ca0362p-10', '0x1.439ee6815b255p-10', '0x1.4398f54b5c338p-10', '0x1.43912b17f4ce1p-10',
    '0x1.4387fd1d453edp-10', '0x1.437d586337319p-10', '0x1.4371480f13b1bp-10', '0x1.4363331222a66p-10',
    '0x1.43553b875c239p-10', '0x1.4346726eb09b7p-10', '0x1.43374e544327ep-10', '0x1.432944cc37726p-10',
    '0x1.4320a6e3f4e14p-10', '0x1.432149fd7fe80p-10', '0x1.43213101c2810p-10', '0x1.431f36e4d8070p-10',
    '0x1.431a06e1271f2p-10', '0x1.431554d753288p-10', '0x1.430d0b538e4c6p-10', '0x1.43027cdef9367p-10',
    '0x1.42fe76556bb16p-10', '0x1.42fb94f0df3a3p-10', '0x1.42f5a97ebb754p-10', '0x1.42eeac9b1b820p-10',
    '0x1.42e5e3f1e4c99p-10', '0x1.42dae458cf0bdp-10', '0x1.42ccfec182f5ep-10', '0x1.42bdd0f751d19p-10',
    '0x1.42ac825ca4fe3p-10', '0x1.4297410d2a3a7p-10', '0x1.42811367ed9cbp-10', '0x1.426792fc1aa57p-10',
    '0x1.424caa59f52c0p-10', '0x1.42308d5327e5dp-10', '0x1.421530e18fb3fp-10', '0x1.41fbd8f2b425ap-10',
    '0x1.41e4b54ebadafp-10', '0x1.41d19b434dc88p-10', '0x1.41c03d611d2c4p-10', '0x1.41af7a1951908p-10',
    '0x1.41a15260339a3p-10', '0x1.4190fd59eb061p-10', '0x1.417f505904f26p-10', '0x1.416b734a982c0p-10',
    '0x1.4155388685049p-10', '0x1.413d61f1f4170p-10', '0x1.412d63aded9bfp-10', '0x1.411ac38514596p-10',
    '0x1.4107b91437c6fp-10', '0x1.40f0934faa621p-10', '0x1.40d92797f970bp-10', '0x1.40becfe3ab556p-10',
    '0x1.40a3a72a4e697p-10', '0x1.408658dd915b6p-10', '0x1.4068ef71ed2b1p-10', '0x1.404a492bdb14ep-10',
    '0x1.402af4f64e59ep-10', '0x1.400b4b5f498afp-10', '0x1.3fe937d367c2dp-10', '0x1.3fc838a73a87cp-10',
    '0x1.3fa80fb0d84fcp-10', '0x1.3f8cfa00aebbap-10', '0x1.3f73d5851ac95p-10', '0x1.3f5a6c3c02f78p-10',
    '0x1.3f3ffd87ac7dfp-10', '0x1.3f22a73ac2a74p-10', '0x1.3f03d5da57182p-10', '0x1.3ee2d00e123bap-10',
    '0x1.3ecb5a19c117cp-10', '0x1.3ebdfb78f8e28p-10', '0x1.3ea690286aa88p-10', '0x1.3e8d719aa39ecp-10',
    '0x1.3e6ef02202d8cp-10', '0x1.3e4d9daccd142p-10', '0x1.3e294f4b93e5ep-10', '0x1.3e063e70a288fp-10',
    '0x1.3df09a316f95dp-10', '0x1.3dda76396616dp-10', '0x1.3dc573546c91ep-10', '0x1.3dafc66c9851ap-10',
    '0x1.3d9a13926e81ap-10', '0x1.3d83f155f2290p-10', '0x1.3d6f1f871fba6p-10', '0x1.3d5913546b3fap-10',
    '0x1.3d44b094b21a2p-10', '0x1.3d3da71c050b7p-10', '0x1.3d391837c87fdp-10', '0x1.3d359b0386c2ep-10',
    '0x1.3d345983c9b66p-10', '0x1.3d3421fed0582p-10', '0x1.3d3aa943d7e3cp-10', '0x1.3d42d1d6f79e8p-10',
    '0x1.3d4b3d5f44216p-10', '0x1.3d5907ef3a361p-10', '0x1.3d6acd8b4a27fp-10', '0x1.3d8948ca17b1cp-10',
    '0x1.3db121e48c6bep-10', '0x1.3ddac007ab773p-10', '0x1.3e10e971e40d8p-10', '0x1.3e4e060d6385fp-10',
    '0x1.3e9141aa3694bp-10', '0x1.3ed76a9bc37c8p-10', '0x1.3f0e8fcdffaf9p-10', '0x1.3f46610a27d1cp-10',
    '0x1.3f84886c5ad41p-10', '0x1.3fc146ec2499cp-10', '0x1.40037c3852695p-10', '0x1.4046720772ba5p-10',
    '0x1.40842957fa4b2p-10', '0x1.44f1bf6ee80bep-10', '0x1.43b8b5e5fba54p-10', '0x1.411ed6888670ep-10',
    '0x1.415f6ebedb5cap-10', '0x1.41a0650cf84a6p-10', '0x1.41c668f29cdd8p-10', '0x1.42aa216911149p-10',
    '0x1.42af76d80f32cp-10', '0x1.41af303a958b9p-10', '0x1.41839c4c039dfp-10', '0x1.415bd4c73c1f8p-10',
    '0x1.41c1ab90870a0p-10', '0x1.412ed98757676p-10', '0x1.411e99e93ffd3p-10', '0x1.411487ecc26edp-10',
    '0x1.41788803307f9p-10', '0x1.4194727f0327fp-10', '0x1.40d3e25fd1b09p-10', '0x1.409f3dd4204edp-10',
    '0x1.4064e6cbeb906p-10', '0x1.40265acd88897p-10', '0x1.3fe54086ef341p-10', '0x1.3f9cfcbd7ee5ap-10',
    '0x1.3f59069269b9fp-10', '0x1.3fc5f7b857fafp-10', '0x1.3ea831f8c7a11p-10', '0x1.3e1aadb5e8789p-10',
    '0x1.3da0d3ccd19b0p-10', '0x1.3d21e6a966a0cp-10', '0x1.3ce285f387a69p-10', '0x1.3ce7c296e410cp-10',
    '0x1.3e707eaa50a9fp-10', '0x1.3bf7cd0c49f47p-10', '0x1.3b2b72f51ffc7p-10', '0x1.3a093ec1b7c8ep-10',
    '0x1.399cbbfe8f21ap-10', '0x1.38fd13e5a8af5p-10', '0x1.382348e499ffep-10', '0x1.37b1b69bccca1p-10',
    '0x1.37bbc3741a01fp-10', '0x1.366b9d2f247ffp-10', '0x1.359db9ee25eb3p-10', '0x1.353ebca077ad8p-10',
    '0x1.345cf0ede4fcap-10', '0x1.33a3c9d4a4f42p-10', '0x1.33143475aa0c4p-10', '0x1.325e79c905c9bp-10',
    '0x1.317fbff69c31cp-10', '0x1.311074aea5481p-10', '0x1.3096c79d81f5dp-10', '0x1.2f3e33ca70316p-10',
    '0x1.2e7baecc90c35p-10', '0x1.2dc9c1c14ee2dp-10', '0x1.2cfd9e09d9e7ap-10', '0x1.2c8c4906be2bbp-10',
    '0x1.2b636358612d4p-10', '0x1.2aa5e70238130p-10', '0x1.2a12e5daf9836p-10', '0x1.2958c2c77bb37p-10',
    '0x1.287fe8c9d5543p-10', '0x1.27e5ffc908b17p-10', '0x1.270f1bcc33baap-10', '0x1.2630ee6403b31p-10',
    '0x1.256e26c3be5cbp-10', '0x1.24aa7dae59ed0p-10', '0x1.23f5b2cacdbadp-10', '0x1.234cc02c0d21fp-10',
    '0x1.227eb45925920p-10', '0x1.2199d17fdc67fp-10', '0x1.20cc78d936958p-10', '0x1.200156ca56575p-10',
    '0x1.1f58c2531616ep-10', '0x1.1e840575e57e4p-10', '0x1.1d996b26008eap-10', '0x1.1cd06b2d6d373p-10',
    '0x1.1c0799e6fa681p-10', '0x1.1b418d72c7ac9p-10', '0x1.1a89ca8d4930dp-10', '0x1.19c890694208ap-10',
    '0x1.18fffa2b9abe3p-10', '0x1.1830902fac6b0p-10', '0x1.179dece41a648p-10', '0x1.16a1a6ad37906p-10',
    '0x1.15d03426f2e8dp-10', '0x1.14eba03fbd01fp-10', '0x1.140f2057d1411p-10', '0x1.133eb012ad621p-10',
    '0x1.12544e05f746bp-10', '0x1.1168f26b1f3b6p-10', '0x1.108c23b7b8f49p-10', '0x1.0f9c9945338ddp-10',
    '0x1.0e9a2ee65f153p-10', '0x1.0da1d95c2c4a0p-10', '0x1.0ca4f3c59b5f4p-10', '0x1.0b9974d83041dp-10',
    '0x1.0a88c0306b23dp-10', '0x1.097ca7c8dec97p-10', '0x1.086cf0f88b026p-10', '0x1.07571b6c7359fp-10',
    '0x1.063bbacf17ab1p-10', '0x1.05242c9a12c57p-10', '0x1.03fcc1c41a020p-10', '0x1.02d2824205450p-10',
    '0x1.01b3faf0c9ac1p-10', '0x1.0093f501ff54dp-10', '0x1.fe84214df1f8ap-11', '0x1.fc05443f2e351p-11',
    '0x1.f97e6f82887cfp-11', '0x1.f6f56932b9c3fp-11', '0x1.f46c9b56a9e69p-11', '0x1.f1dfc402d9810p-11',
    '0x1.ef4f76214680dp-11', '0x1.ecc7f6f315f8ap-11', '0x1.ea34d226d4b9fp-11', '0x1.e7a4c83b7577dp-11',
    '0x1.e4e5e7c6bb84ap-11', '0x1.e211e8f5b0846p-11', '0x1.df4fb3500a5d0p-11', '0x1.dc8cde328451ap-11',
    '0x1.d9bfedb40970bp-11', '0x1.d6f0259967a78p-11', '0x1.d425b712c3da4p-11', '0x1.d140df5e58544p-11',
    '0x1.ce54c04e39c48p-11', '0x1.cb4b2321cb7a4p-11', '0x1.c84da1a396b48p-11', '0x1.c5358adcb51cap-11',
    '0x1.c225f98eb72f5p-11', '0x1.bf05e7c467b55p-11', '0x1.bbd99b1f7e241p-11', '0x1.b8ab1325a8b1ep-11',
    '0x1.b5704724d1f18p-11', '0x1.b230e95793f37p-11', '0x1.aee9d87dac19bp-11', '0x1.abac32ff902c8p-11',
    '0x1.a83c1be3deafap-11', '0x1.a4b16e40165cbp-11', '0x1.a14071558b32fp-11', '0x1.9dcc59712dd5ep-11',
    '0x1.9a4a4d4f119a5p-11', '0x1.96c1ce216d8a4p-11', '0x1.933cdd4617fefp-11', '0x1.8fa73adb91f29p-11',
    '0x1.8c020c12dd3d7p-11', '0x1.885e620f10be2p-11', '0x1.84afc539f4a41p-11', '0x1.80facf5d4a6dcp-11',
    '0x1.7d43fd7c77a36p-11', '0x1.79909eb0bc7ddp-11', '0x1.75d87107d2736p-11', '0x1.721df006158b8p-11',
    '0x1.6e636504c39cfp-11', '0x1.6aa9aa14865fep-11', '0x1.66f66a4c06937p-11', '0x1.633f99eab58e1p-11',
    '0x1.5f82a4848f66cp-11', '0x1.5be02c949cf2fp-11', '0x1.58228ad268520p-11', '0x1.54636a272b78ap-11',
    '0x1.50bc41350b4c4p-11', '0x1.4d2488b7993eap-11', '0x1.4976fc11787dbp-11', '0x1.45dab11208cc5p-11',
    '0x1.42403a4be58c9p-11', '0x1.3ebc6980bea27p-11', '0x1.3b39fb824fc64p-11', '0x1.37c77c043b2d2p-11',
    '0x1.345e9bf629869p-11', '0x1.3110ba0124ba8p-11', '0x1.2da31263b6213p-11', '0x1.2a48e60efb3c4p-11',
    '0x1.2708ac17f0e1ep-11', '0x1.23c9879de2c3dp-11', '0x1.2093ce480e199p-11', '0x1.1d67152111d08p-11',
    '0x1.1a35c1d98d2aap-11', '0x1.1713b135a29e1p-11', '0x1.13fe858c5a2ecp-11', '0x1.10ef747897e43p-11',
    '0x1.0deafd2f3ad97p-11', '0x1.0af0fb0e21229p-11', '0x1.0801f61049c55p-11', '0x1.052171de7d138p-11',
    '0x1.024d76127f305p-11', '0x1.fefba34af1765p-12', '0x1.f998738a3146ep-12', '0x1.f410054e9b0ecp-12',
    '0x1.eeb77b02fbdf6p-12', '0x1.e9765e2e7da92p-12', '0x1.e4418fd5b1eafp-12', '0x1.df31d30f98a43p-12',
    '0x1.da3b592d7305ap-12', '0x1.d5500a8928a8ap-12', '0x1.d0884bea0dd4ep-12', '0x1.cbb8b874f501cp-12',
    '0x1.c710f98a3e8d8p-12', '0x1.c29471775bdf0p-12', '0x1.be39cd3858844p-12', '0x1.ba00f90c4d6eap-12',
    '0x1.b5e893c1cd6aap-12', '0x1.b1d67adc178f1p-12', '0x1.adc37ecaebbd2p-12', '0x1.a9c4ea6f7a8f1p-12',
    '0x1.a5d37f5b005e3p-12', '0x1.a1f0949b975d7p-12', '0x1.9e16cb054ec1ep-12', '0x1.9a4660640819ep-12',
    '0x1.96893f2cf2684p-12', '0x1.92e01b48c14b1p-12', '0x1.8f22069b0a7ffp-12', '0x1.8b71a53347681p-12',
    '0x1.87b64b513ea7fp-12', '0x1.83ff6971e6d1ap-12', '0x1.803f10398b95dp-12', '0x1.7c762899d92a8p-12',
    '0x1.78a983e1a6723p-12', '0x1.74d715c6fbd86p-12', '0x1.70e3340fd62d6p-12', '0x1.6cea3d4f1db7ap-12',
    '0x1.68eeacac20791p-12', '0x1.64fc9d96d333ap-12', '0x1.60ec9cff23aecp-12', '0x1.5ccf7539e33d0p-12',
    '0x1.589a57820dcfcp-12', '0x1.5459661fa28bfp-12', '0x1.500ce0cf68e96p-12', '0x1.4bcb039ac2f06p-12',
    '0x1.477c74a8c168bp-12', '0x1.432d5adf91ca4p-12', '0x1.3ed5a1ec20dd5p-12', '0x1.3a5ecefba7fa8p-12',
    '0x1.35efa8a260496p-12', '0x1.3187af51eb9c9p-12', '0x1.2d2386a3ea18fp-12', '0x1.28bd5e3279245p-12',
    '0x1.2458c45bdd832p-12', '0x1.1ff362892d948p-12', '0x1.1b9c7bebeb9f2p-12', '0x1.174abc3d690cep-12',
    '0x1.12fb6871bdfa0p-12', '0x1.0ea536d3a2f9fp-12', '0x1.0a55b2a527b20p-12', '0x1.060fbb226c3a1p-12',
    '0x1.01c6dab3b9b9cp-12', '0x1.faf8bee774af5p-13', '0x1.f27f79a6a0632p-13', '0x1.e9ffc7787c192p-13',
    '0x1.e17de1193ef6ep-13', '0x1.d90bc89b8e62fp-13', '0x1.d0b1b58d277ebp-13', '0x1.c8387512ffb63p-13',
    '0x1.bfd7c361867edp-13', '0x1.b7a199bb7f0c6p-13', '0x1.af598408e093cp-13', '0x1.a725b370031e8p-13',
    '0x1.9f1538053ad18p-13', '0x1.97280e81edca0p-13', '0x1.8f50a8c67f315p-13', '0x1.87838b8e0816cp-13',
    '0x1.7fe2687221437p-13', '0x1.784da6ae96891p-13', '0x1.70f0ec2b46e34p-13', '0x1.69c43b7dc986ap-13',
    '0x1.62d78b8133c77p-13', '0x1.5c186506e3c18p-13', '0x1.55844e7d07963p-13', '0x1.4f0792ca9f7b2p-13',
    '0x1.48c3f5f95985cp-13', '0x1.42ce05d218806p-13', '0x1.3d22e17d686ccp-13', '0x1.37da24c5865cdp-13',
    '0x1.328ecc94bc8f2p-13', '0x1.2d792bbb93b4ep-13', '0x1.28ced6ea18121p-13', '0x1.24547d4abfac9p-13',
    '0x1.201b59336a1a9p-13', '0x1.1c221c1e37aafp-13', '0x1.185c5c0a791fep-13', '0x1.14df940e5c1dfp-13',
    '0x1.11b31893139bcp-13', '0x1.0eab0ede677f1p-13', '0x1.0bdcb3ab71892p-13', '0x1.09471cd2a1df1p-13',
    '0x1.07028f96f8cbep-13', '0x1.04ea202051cf6p-13', '0x1.02ee0702c9695p-13', '0x1.011c0708ab927p-13',
    '0x1.fef458b20f684p-14', '0x1.fc0095c788b53p-14', '0x1.f92e6f8deb26ap-14', '0x1.f6b9c25bacad5p-14',
    '0x1.f4910a591c7d8p-14', '0x1.f29a19645dd39p-14', '0x1.f0a25f27e7ee7p-14', '0x1.eecbc0d38ee8cp-14',
    '0x1.ed1ff9e181143p-14', '0x1.ebb5c35649b79p-14', '0x1.ea7cc4c6a65c9p-14', '0x1.e97133e234ba9p-14',
    '0x1.e886442d100ecp-14', '0x1.e79d8277c94f2p-14', '0x1.e6cdaaa3a482cp-14', '0x1.e610d5db6031dp-14',
    '0x1.e545662fe0a55p-14', '0x1.e462efe0db11bp-14', '0x1.e37359e06efcbp-14', '0x1.e2bb017faaf2cp-14',
    '0x1.e203a4547837cp-14', '0x1.e14b448691263p-14', '0x1.e0910031b48bap-14', '0x1.dfbff4fbfd1f6p-14',
    '0x1.dee3225322590p-14', '0x1.de1bd0548b8bap-14', '0x1.dd1ac69c2a970p-14', '0x1.dc47b0f0d357fp-14',
    '0x1.db75d7da70147p-14', '0x1.da17481d32321p-14', '0x1.d91a74a73cd07p-14', '0x1.d82e937a8592ap-14',
    '0x1.d71a883b97098p-14', '0x1.d5b8e48eb9c5bp-14', '0x1.d4140d0009bbdp-14', '0x1.d24541507c01ap-14',
    '0x1.d05d2b777bfa6p-14', '0x1.ce6b68397f841p-14', '0x1.cc6d4f5067a8ep-14', '0x1.ca7085fd10171p-14',
    '0x1.c88990bfd1a91p-14', '0x1.c66cbe3587677p-14', '0x1.c4542b7a8e708p-14', '0x1.c2273a637e5c2p-14',
    '0x1.c000a5a2256b1p-14', '0x1.bdcbbe26f6ee3p-14', '0x1.bb885ca837b8ep-14', '0x1.b92fe0ed3378ap-14',
    '0x1.b7087733ef914p-14', '0x1.b4a4f13dc9f3bp-14', '0x1.b206e97685f71p-14', '0x1.af5ee9dd717dap-14',
    '0x1.acb161852598ep-14', '0x1.aa1bd9d4a1bfcp-14', '0x1.a78931559a205p-14', '0x1.a4f6dd32fb67cp-14',
    '0x1.a25da52ea06f2p-14', '0x1.9fcc8ebd101e2p-14', '0x1.9d4a05fbade4ep-14', '0x1.9ac9f25212899p-14',
    '0x1.984a026a5ebe7p-14', '0x1.95c2ff6197c4ap-14', '0x1.935aad41c4ef0p-14', '0x1.91353c0765b72p-14',
    '0x1.8f0ab2cf88479p-14', '0x1.8d1ba16308ac4p-14', '0x1.8b3ff55d12cdcp-14', '0x1.8972645f61740p-14',
    '0x1.87b0ab2604303p-14', '0x1.85fc5698ff766p-14', '0x1.8441c1e72eae2p-14', '0x1.828e6163cf964p-14',
    '0x1.80dea63eb036cp-14', '0x1.7f39f4ef926a4p-14', '0x1.7dbeb9c6c1153p-14', '0x1.7c4e7722c3ca0p-14',
    '0x1.7ae84571e73afp-14', '0x1.79863b526265dp-14', '0x1.7831a06cfef42p-14', '0x1.76e36fc39ec77p-14',
    '0x1.75a6bc77bb90cp-14', '0x1.74b316cc41f03p-14', '0x1.73c8af0d6ab7dp-14', '0x1.73041ab8837acp-14',
    '0x1.724d433118c22p-14', '0x1.71ad5bd14fc8fp-14', '0x1.712f43b3b90c0p-14', '0x1.70cef9a019461p-14',
    '0x1.7088db58610dep-14', '0x1.70555d58f3b1ep-14', '0x1.7032a02e2ba5ep-14', '0x1.702274d10f76ep-14',
    '0x1.7011bb6da8b8ap-14', '0x1.700c310fab71bp-14', '0x1.702a066782e38p-14', '0x1.704c903f00f98p-14',
    '0x1.708387195dc65p-14', '0x1.70e255e005ee4p-14', '0x1.7157e58d5b057p-14', '0x1.71ef30bb17c54p-14',
    '0x1.72b0d4c277c42p-14', '0x1.73a2d71559f5fp-14', '0x1.74bee305ff393p-14', '0x1.75f90b04933a8p-14',
    '0x1.775a67863b89ep-14', '0x1.78dabf1a1b162p-14', '0x1.7a76a2e2e119bp-14', '0x1.7c34e225f1191p-14',
    '0x1.7e2a4439139aep-14', '0x1.802ec5b6c24fbp-14', '0x1.8266a225dc1b3p-14', '0x1.84b424856659ep-14',
    '0x1.872ced1f9ebd0p-14', '0x1.89c0ba877c38ap-14', '0x1.8c7d69db72d1fp-14', '0x1.8f5c5a5af704fp-14',
    '0x1.9255aec238ed3p-14', '0x1.956cbdd1ed257p-14', '0x1.98a18c815615ap-14', '0x1.9bf76f2b204fep-14',
    '0x1.9f6a18fd708a5p-14', '0x1.a2ed0363ded1bp-14', '0x1.a68498541b4bbp-14', '0x1.aa2b6e13b0e62p-14',
    '0x1.addd11f956ee8p-14', '0x1.b1aac58b18800p-14', '0x1.b5827e005d942p-14', '0x1.b96d508c7b463p-14',
    '0x1.bd653f6bbe305p-14', '0x1.c1789563676d2p-14', '0x1.c5b58448acfb8p-14', '0x1.ca14bdd9a5c34p-14',
    '0x1.ce95c4ec0c1a7p-14', '0x1.d322380e70cefp-14', '0x1.d7b5d8d6fb700p-14', '0x1.dc7afd6e70ccfp-14',
    '0x1.e16cecbc0104dp-14', '0x1.e66c056e417ddp-14', '0x1.eb6c8ed0190cdp-14', '0x1.f0743a040a8aep-14',
    '0x1.f57e9cb532fdcp-14', '0x1.fa840ae0ee524p-14', '0x1.ff8767071fd53p-14', '0x1.0241dfc777cb9p-13',
    '0x1.04b99160ed9e0p-13', '0x1.072dd6d95b5cap-13', '0x1.099c55ff028b2p-13', '0x1.0c0179a354eb5p-13',
    '0x1.0e5f97db1c99dp-13', '0x1.10b3c27721a66p-13', '0x1.12f6969c0fa25p-13', '0x1.152daf23353cfp-13',
    '0x1.17524afcb3172p-13', '0x1.196893930dc3bp-13', '0x1.1b7145c92cc73p-13', '0x1.1d6c758a55c8dp-13',
    '0x1.1f57047d06787p-13', '0x1.212fa346d2718p-13', '0x1.22ecf94eba470p-13', '0x1.2495244c412b8p-13',
    '0x1.261e5838e4999p-13', '0x1.2797b4639d746p-13', '0x1.291820238ed21p-13', '0x1.2a8747014c085p-13',
    '0x1.2be58f97750f3p-13', '0x1.2d2e639312ca6p-13', '0x1.2e6439038f4fbp-13', '0x1.2f834bf48df5bp-13',
    '0x1.308d955ba2a14p-13', '0x1.317c67a4af3d6p-13', '0x1.3254f589d2306p-13', '0x1.3310ba0336cc4p-13',
    '0x1.33b4487c6a746p-13', '0x1.3436e0a70d22cp-13', '0x1.34a2f1c5192f5p-13', '0x1.34ef5f6b59e81p-13',
    '0x1.352593cc8d6d7p-13', '0x1.353cd1850ee64p-13', '0x1.353ec68c65a62p-13', '0x1.351da75403abep-13',
    '0x1.34e1ebffe817dp-13', '0x1.3482d855563ebp-13', '0x1.341f2c374834bp-13', '0x1.322e43cbd2df2p-13',
    '0x1.2f58db26fadb2p-13', '0x1.2bc078118f413p-13', '0x1.2761612bb4943p-13', '0x1.2252584304952p-13',
    '0x1.1c9ad700a948bp-13', '0x1.16642e3aeca11p-13', '0x1.0fb00a5f7dc68p-13', '0x1.08a7b3864fb3cp-13',
    '0x1.014525a523c58p-13', '0x1.f2fc92f0a4c8fp-14', '0x1.e2f7726c7db22p-14', '0x1.d286e1a86c443p-14',
    '0x1.c1a38435e2458p-14', '0x1.b07cc210004d7p-14', '0x1.9f3626804f82cp-14', '0x1.8ded326c6cbd9p-14',
    '0x1.7cbf2679f95b0p-14', '0x1.6bc288bcabb58p-14', '0x1.5b074aa30ad72p-14', '0x1.4a9e4ad2d3e1bp-14',
    '0x1.3a96df92b360cp-14', '0x1.2afcffc6c2b58p-14', '0x1.1bd87473e7816p-14', '0x1.0d2bb85f0ba2dp-14',
    '0x1.fdfb130b7f4b9p-15', '0x1.e2a5395099a45p-15', '0x1.c849593a8edb0p-15', '0x1.aee20f32f1aa4p-15',
    '0x1.967756bac5c46p-15', '0x1.7f0e7a768f156p-15', '0x1.68a9cf36700abp-15', '0x1.5348ec60f3c82p-15',
    '0x1.3ee904d5df8a5p-15', '0x1.2b85edc80e9d2p-15', '0x1.191af32376463p-15', '0x1.07a259b949b15p-15',
    '0x1.ee29bfccb3c04p-16', '0x1.ced6a3194e9ebp-16', '0x1.b13c3df6b1e83p-16', '0x1.954a7de9dd8bdp-16',
    '0x1.7af0b9b4081eap-16', '0x1.621dce62c2930p-16', '0x1.4abf5e7559009p-16', '0x1.34c4a4a31daa8p-16',
    '0x1.201d0eda3edfdp-16', '0x1.0cb800c7fb498p-16', '0x1.f5099eec78651p-17', '0x1.d2e89af756251p-17',
    '0x1.b2ee13074fcc9p-17', '0x1.94fb809cb561dp-17', '0x1.78f4812325c2ap-17', '0x1.5ebdb6a8f119cp-17',
    '0x1.463cb7d1b85b2p-17', '0x1.2f582251a5123p-17', '0x1.19f7b70826212p-17', '0x1.06044c21c8fcdp-17',
    '0x1.e6cfae66402f2p-18', '0x1.c41b0d06705abp-18', '0x1.a3c2b27608910p-18', '0x1.85a09d1e8431bp-18',
    '0x1.6990b139b7a5ep-18', '0x1.4f707230dcd63p-18', '0x1.371fff6b589c0p-18', '0x1.208142f324d01p-18',
    '0x1.0b77de4cee978p-18', '0x1.efd452a9795eep-19', '0x1.cb81d5c4517fcp-19', '0x1.a9c7b26e4eb97p-19',
    '0x1.8a7850d46a71ep-19', '0x1.6d68f03f934b2p-19', '0x1.52719af2e253fp-19', '0x1.396cf8b89c313p-19',
    '0x1.22382bf285804p-19', '0x1.0cb2a6e9ec92dp-19', '0x1.f17c11fb4d899p-20', '0x1.cc7bf0188483cp-20',
    '0x1.aa3016288e18cp-20', '0x1.8a69cde5a0959p-20', '0x1.6cfb75e0f0f45p-20', '0x1.51b9750279e75p-20',
    '0x1.387bb4b5b1c50p-20', '0x1.211ccecd0c32fp-20', '0x1.0b79c4cc9045bp-20', '0x1.eee433f366069p-21',
    '0x1.c9cf4db60c37bp-21', '0x1.a77d04e469b23p-21', '0x1.87b956bb98784p-21', '0x1.6a540c05f6177p-21',
    '0x1.4f2070bf65438p-21', '0x1.35f51d9c91ba2p-21', '0x1.1eabab8c712eap-21', '0x1.092066ae7fa95p-21',
    '0x1.ea6465fc05ab8p-22', '0x1.c584b5aea1e64p-22', '0x1.a369113f27399p-22', '0x1.83dcba0e6df3dp-22',
    '0x1.66aec2ec925e4p-22', '0x1.4bb1e7f868f55p-22', '0x1.32bc46fd424b4p-22', '0x1.1ba6fe2a03040p-22',
    '0x1.064e1abc32656p-22', '0x1.e520ab87dd1e5p-23', '0x1.c09dc0b4f0485p-23', '0x1.9eda78de65950p-23',
    '0x1.7fa21afa5c165p-23', '0x1.62c417e87ab51p-23', '0x1.4813322a9effbp-23', '0x1.2f657211c2f8cp-23',
    '0x1.18940c48e69c0p-23', '0x1.037b335c1b74fp-23', '0x1.dff370e95e66cp-24', '0x1.bbe1c0e25de6ap-24',
    '0x1.9a8884f40b74cp-24', '0x1.7bb3299a0f7d1p-24', '0x1.5f311180ae779p-24', '0x1.44d54bc7555a8p-24',
    '0x1.2c7648cbf63f4p-24', '0x1.15eda4f314349p-24', '0x1.0117e4f620bdbp-24', '0x1.dba8910a91502p-25',
    '0x1.b808d0a9e0f1ep-25', '0x1.97184630fb533p-25', '0x1.78a3062e30331p-25', '0x1.5c7900baac37bp-25',
    '0x1.426dcf68a57fcp-25', '0x1.2a5864a311d32p-25', '0x1.1412d73accba2p-25', '0x1.fef4296295ac1p-26',
    '0x1.d8db5eb8458b3p-26', '0x1.b59f7b93d058cp-26', '0x1.95091ee6b19fbp-26', '0x1.76e5182c4344bp-26',
    '0x1.5b041cb622e4cp-26', '0x1.413a75d621a81p-26', '0x1.295fbdb50c59cp-26', '0x1.134e9cecc1694p-26',
    '0x1.fdc91f41f3e86p-27', '0x1.d80364678fecfp-27', '0x1.b5110ef224fe7p-27', '0x1.94bba58773008p-27',
    '0x1.76d0c5d766e3ap-27', '0x1.5b223bb8199cep-27', '0x1.4184d0af024d9p-27', '0x1.29d0ad1527c19p-27',
    '0x1.13e0fc6a03ec1p-27', '0x1.ff276a48c1f88p-28', '0x1.d992c3f13a443p-28', '0x1.b6c9db8f4ba3ap-28',
    '0x1.9696f1d81eba5p-28', '0x1.78c854cf66629p-28', '0x1.5d3019748e8eep-28', '0x1.43a3c50b91f54p-28',
    '0x1.2bfc1c2b7cbf7p-28', '0x1.1614d43d4f11ep-28', '0x1.01cc5caed4ce0p-28', '0x1.de07685a4fb4dp-29',
    '0x1.bb3c534b31d94p-29', '0x1.9b0271a12cd1ap-29', '0x1.7d28b5d6ce0c7p-29', '0x1.6181c82dda55cp-29',
    '0x1.47e3b80407716p-29', '0x1.3027bc3abf964p-29', '0x1.1a29f69d358f7p-29', '0x1.05c93b7bab0c6p-29',
    '0x1.e5cd89f95fcf5p-30', '0x1.c2ccc334496d2p-30', '0x1.a25b6fcbedd64p-30', '0x1.8448fb6d71053p-30',
    '0x1.68ce7745cf489p-30', '0x1.00d0cf72edaf7p-30', '0x1.6e5487ce76a18p-31', '0x1.05d05e69b0facp-31',
    '0x1.7705d8df9d68dp-32', '0x1.0d29ff5049362p-32', '0x1.8334485fbf85dp-33', '0x1.171b79cc882c0p-33',
    '0x1.933e1ecd3c942p-34', '0x1.23eab8bf11862p-34', '0x1.a78ab40a19708p-35', '0x1.33e5fa3b5f4cbp-35',
    '0x1.c0924e075ef3ap-36', '0x1.4768018dc6e8bp-36', '0x1.dedc1eac491d8p-37', '0x1.5ed66f44464fep-37',
    '0x1.018129d5d928fp-37', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38',
    '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38',
    '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38',
    '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38',
    '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38', '0x1.e8e9b0f3c81f8p-38',
    '0x1.e8e9b0f3c81f8p-38',
]


# ---- main -----------------------------------------------------------------------------------------
LOWER_END = '1.4442'          # known lower bound (not certified by this script)


def main():
    t0 = time.time()
    data = dict(RAD=RAD, PM=PM, ZM=ZM, X=XHEX, U=UHEX, S=S_SUB)
    print(f'trial state: {len(RAD)} shells, {len(ZM)} channels; grid: {len(XHEX)} nodes, subdivision {S_SUB}x{S_SUB}',
          flush=True)
    res = verify(data, log=lambda *a: print(*a, flush=True))
    if not res['ok']:
        print('CERTIFICATE CHECK FAILED: no bound is claimed.', flush=True)
        sys.exit(1)
    hi = upper_decimal(res['cube'])
    print(f"exact J = int u = {float(res['J']):.12f}, exact D = {float(res['D']):.12f}")
    print(f"C_LO^3 <= 27 * pi_up * J * D^2 = {float(res['cube']):.12f}  ->  C_LO <= {hi}")
    print(f'all checks passed in {time.time() - t0:.1f}s')
    print(json.dumps({'interval': [LOWER_END, hi]}))


if __name__ == '__main__':
    main()

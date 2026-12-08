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
    56028, 104052, 162212, 194397, 226584, 251982, 277369, 292156, 306908, 340242, 373558, 444137, 514925,
    556150, 597806, 640402, 683541, 739193, 795002, 845242, 894475, 960666, 1025528, 1103068, 1148341, 1193712,
    1237496, 1281528, 1336389, 1391353, 1471215, 1573999, 1629229, 1684590, 1767593, 1854718, 1931423, 2003694,
    2079388, 2172670, 2286063, 2348095, 2410786, 2529412, 2618438, 2691202, 2764743, 2843881, 2904113, 2966563,
    3075072, 3163066, 3221804, 3282644, 3354447, 3419610, 3489129, 3556437, 3687244, 3813752, 3911542, 4009659,
    4180043, 4353328, 4540851, 4735983, 4949891, 5166556, 5285571, 5404112, 5636526, 5870904, 6288085, 6551262,
    6812453, 7147843, 7446915, 7838548, 8120585, 8445159, 8853853, 9258155, 9663672, 10093816, 10574533,
    11102300, 11643612, 12086170, 12455587, 13115441, 13604021, 13881738, 14256305, 14606475, 15328720, 15843955,
    16356638, 16777216,
]
PM = [
    2849, 10386, 19262, 21443, 26254, 28506, 26620, 22121, 40596, 68525, 133632, 246542, 258206, 228081, 267621,
    312161, 411918, 543931, 599806, 637515, 833359, 1085835, 1351854, 1335094, 1082833, 1153825, 1223884,
    1485175, 1800914, 2419960, 3694873, 3627264, 2760833, 3732640, 5071136, 5416287, 5389025, 5827873, 7282916,
    9896784, 9355134, 7216399, 11376269, 14548813, 12535626, 12340221, 13921247, 13630391, 12835510, 21375986,
    40378778, 31361695, 24638759, 26156735, 26569491, 25918722, 26198734, 37113104, 47116997, 40195146, 34384585,
    46037877, 58288024, 60276211, 63401940, 67093526, 70046754, 54552731, 38137240, 55634825, 726014, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
]
ZM = [
    [
        26993, 28967, -10270, 32998, 6383, 26396, 5936, 19897, 7157, 9769, 10716, -11768, 1931, -14435, -3196, -6787,
        -1398, -11272, -1024, -21449, 7098, -38290, -7784, -19898, -55725, -15802, -37084, 2156, -5685, 26171, 20136,
        7148, 26376, -9660, -4018, 12154, 17414, 17214, 335, -16927, 32935, 65274, 15677, 16245, -31287, -7720,
        -8780, 16860, -37183, -17402, 3179, 21935, -32450, -5092, -34047, -18899, -22664, 7536, -6865, 30880, -14456,
        -3431, 1769, 8863, -30377, 11683, 31126, -18364, 6926, -16250, -12047, -15458, 13291, 52169, 25976, -39423,
        -39019, 2432, 6159, 4248, -389, -20626, 21343, 31078, -4734, 13838, -7546, -25668, -9483, 27974, -5002,
        -21734, -9984, 4612, 9384, 6767, 5505, -157,
    ],
    [
        12034, 22213, -28452, 36166, 1457, 34893, 10512, 27181, 15036, 15913, 21112, -4413, 22327, -22965, 5758,
        -44300, -11807, -62992, -32752, -64427, -32174, -43894, -11448, -1551, -476, 2266, -2025, -7799, -22694,
        -19526, -18271, 388, -19462, 20772, 9882, -5448, -14957, -22529, -15352, -4923, -15224, 3754, -2067, 6230,
        50531, 40201, 22679, -62441, 37248, 24583, 20200, -8596, 11599, -6807, 40325, -610, 27960, 19187, 363, 5309,
        -4203, 21599, 38432, 45323, -20046, 12538, 23292, 24181, 15472, -9810, 20762, -76355, -79239, -34109, 10986,
        39071, 30816, 31779, 27739, -23489, -39714, -14245, -14978, 30962, 3883, 43434, 1113, -43139, -37454, 22086,
        11401, 5404, 4635, 6749, -14653, -36361, -16128, 34569,
    ],
    [
        -23775, -12696, 7226, -6642, -4581, -18995, -5184, -27858, -3488, -29028, 1965, 7736, 13075, 72985, 14450,
        90484, -7950, 54551, -29300, -278, -26189, -29418, 20832, 31250, -17854, 16783, -28148, 5546, -37321, 6983,
        14467, -2428, -20941, -47187, -49668, -16376, 15903, 31155, 19942, -37174, -40020, 35979, -24229, 39844,
        25202, 50564, 10239, -35205, -4407, -28302, 34809, 39441, -25484, -82676, -28218, -7023, 36184, -42253,
        -20714, 32781, 99905, -14217, 3776, 4871, 54876, -29748, -3585, -13510, 24462, -40503, 107594, -88149,
        -28227, -21184, 84934, -267, -87630, -16896, 50479, 23155, -27265, 48533, -55289, -353, 50470, -71160, 2508,
        29398, 27828, -14500, -4853, 1012, -20400, 8342, 15402, 13420, -29127, 6532,
    ],
    [
        73273, 52751, 14775, 9675, -14763, -10844, -4807, -13444, 5685, -5598, 27774, 21175, 48693, 29939, 35523,
        13752, 947, -10112, -25537, -32798, -28885, -28809, -1451, 11937, 10956, -2980, 1440, -13111, -732, -6492,
        1830, -1901, 3368, -16899, -2531, 15606, 30809, 41083, 38933, 5230, -27056, -48819, -32502, -16439, 10958,
        35872, 25446, -24862, -8098, 8643, -27826, -17159, 287, 62549, -46853, 21287, -84581, -44075, -21129, 51237,
        105117, 75647, -78578, -171868, -126893, -159716, -25650, 110048, 90102, 218486, -202875, -16140, -5162,
        -17073, 60847, 4620, -10401, 40005, 51650, 29629, -31043, -49965, -52035, 45180, 61034, -41669, -11738,
        -4742, -5463, -3578, 13547, 2852, -2305, 11376, -1575, 2243, -6856, 12602,
    ],
    [
        29682447, 23144909, -4315589, 10836604, -9779309, 8108737, 12735754, 7117274, 22219038, 6745441, 26204672,
        4237545, 25819457, -360495, 24927493, -4329248, 11861501, -9387321, -2098449, -9435774, -6732943, 3772583,
        11638313, 19990218, 21740993, 15413752, 9008550, 6054918, -7520322, -675066, -5005731, -3225501, -10472716,
        410989, 520355, -2072718, -4240558, -4834589, -5312536, -9546182, -7147722, 2495198, -21331703, -18784696,
        -9008891, 5573133, 12281028, 4293610, -1708035, -17976239, -31470070, -23813297, -2822685, 10617628,
        20231356, -8621478, -14586333, -22828467, -35328142, -48599169, -41434752, -13778726, 14425235, 17703698,
        4844057, -16845919, -36826916, 13729946, 19356501, 17302942, 18877032, -32028131, 25207615, 26951270,
        3865360, -30489295, -38325095, 455878, -591757, 13177266, 8284993, 44639002, 3093036, -24121653, -34140970,
        8343084, 22545577, 3409216, 8322152, -4683859, -9749810, -6197842, 2984685, 2060798, 2135399, -2375071,
        7147735, 8415797,
    ],
    [
        72248760, 44879121, 17090315, -11384971, -38968229, -34667800, -5973647, -35087223, 8793331, -23560196,
        18925184, 13145403, 41146128, 23195801, 44610602, 7806762, 4711777, -18082464, -28176427, -41066961,
        -47839829, -30231831, -13277119, 15508657, 30812364, 20406801, 28882244, 19113710, 25858865, 24151562,
        22003227, 7533886, 15376997, -29674805, -29872085, -18342676, -8718062, 16265628, 29396672, 33296074,
        10116611, -9732120, 2762556, -11309679, -21106289, -48774714, -26896365, 45985550, -9718174, -4248260,
        -32624362, -17619191, 15213460, 19010416, 5410333, -16580203, -28670246, -27537623, -35377691, -23220952,
        -11606452, 20570387, -17613543, -14383416, 57853735, 53547067, 20595429, 1318391, -50224801, -78992416,
        8069224, 14663967, 4800302, -22920454, 15939712, 11136337, 35319118, 29136195, 15689679, -11415829,
        -21498732, -48469414, -34040603, 41821375, 43653523, -8411553, -9252900, -8457848, -17501267, -9567258,
        9989232, 7965768, 2107759, 8799757, 13079, 4343629, 4594714, -2890496,
    ],
    [
        -42283711, -28101327, -32946366, 8952884, -28654104, 26297173, 51382357, 31209376, 76567603, 29514768,
        62644217, 7304562, 19037565, -22062058, 20305769, -31020321, 10365691, -19407343, 46006520, 11884743,
        73916633, 35259469, 66334001, 43547509, 31479878, 28350869, 42903191, 29692236, 46605964, 32172954, 12549230,
        1596369, 15590125, 4551083, 1711157, -2756585, -6504705, -12461310, -26843242, -30438196, -39010268,
        -37408384, -28809218, -20188600, 10473578, -14332332, -38165422, -108404193, -35039038, -1195482, 22112902,
        -32380724, -63147248, -75610788, -72548777, -46152532, -45963160, -35113822, -34189227, 35728945, -19259949,
        6330707, -22797767, 13176977, 13310074, 35402555, 34253077, 14116734, -41054227, 11169001, -13136181,
        32609198, -24670013, -30778278, -7250765, 3416196, 173159, 3746589, 18487554, 17640041, 1981620, -15930191,
        -1138544, 21149947, 19483562, -16117766, -30278688, 3546787, 6348638, 7982547, -644982, -11770682, -21717127,
        -2271160, 40805158, 28192348, 6008918, -5425905,
    ],
    [
        132209407, 106960701, 52036997, 40365466, 23560256, 2661010, -42713766, -18248004, -65070681, -35436100,
        -65633619, -55744226, -52744909, -59258363, -51511724, -44324017, -13585983, -7367836, 29018223, 27083609,
        51861075, 42072727, 44243885, 20725759, 35022350, -24244767, 7797130, -63191626, -5256803, -72234370,
        -42606379, -927044, 19956562, 40498914, 61101235, 71833387, 66661233, 46449579, 18624655, -13731047,
        -55408834, -81039522, -33469147, -15512259, 64925272, 32103157, 28390548, -29680613, -21182818, 15695981,
        35009328, -11763279, -18532913, 25195241, -35661174, 5253851, -43828273, 37027237, 16986195, 2231744,
        -53212047, -79556564, -69684986, -22631515, 42320721, -14678474, 56201051, 26034282, -31872725, -58366767,
        80925855, -10543398, 17652229, -25712756, 44103861, -45911281, -46531508, 8321809, 43951223, 42640432,
        -833594, -31850817, -2152917, 15089830, -1338471, -31625355, -20077287, 1056751, 17791925, 13459266,
        33932835, 11182217, 7253034, -9996585, -34493414, -9936834, -11376229, 26813585,
    ],
    [
        -66291345, -59286602, -98060640, -8698212, 35444088, 34176552, 28207010, 58166184, 41346874, 75132388,
        114309887, 62038387, 60782140, 1385485, -58293777, -40142662, -103787140, -48104118, -88445721, -9359814,
        4680751, 39715513, 45704385, 14221629, 22997707, -11768019, 18525521, -19156573, 21042198, -35871348,
        -59901574, -102105436, -20969436, -70530546, -29261738, 7792543, 31413884, 39153851, 26638027, 14088541,
        27807122, -45348829, -80341813, -22931443, -15555441, -22461411, 22491774, 117932331, -3822146, -28375544,
        -65343215, 67441407, 37280287, 34776808, -7128776, 95735716, 6877826, 70573814, 41270101, 27676709, 22445567,
        -89027968, -57169367, -49054392, 5085957, 26629613, 35749816, 6676086, 22614220, -38954429, 35582302,
        -19457238, 1318862, -9628309, -18419030, -27185139, -19411793, 34360716, 42633945, 10413036, -10004926,
        -31082977, 10037355, 18640444, -2942001, -31622800, 19062379, 2818566, 37907219, 17205216, -4665110,
        -28672561, -30355393, -12075675, -22131770, 21982467, -9570826, 14783817,
    ],
    [
        48275657, 38342301, 67559769, 3024953, -104739244, -19679181, 34062344, -31084854, 70353813, -37093140,
        737315, -24975824, 33262730, 4587828, 148300053, 24473715, 156928177, 31639399, 187981823, 16023198,
        120750683, -5667695, 29430373, -10323615, -6374335, -64251140, -15105731, -109469871, -26511224, -108191178,
        -123029645, -82281539, -2456779, -91875383, -89535111, -82694384, -87406982, -59293577, -71196548, -75771541,
        -23799043, 10594417, -62281469, -57915475, -74185925, -38466385, 7793481, 43060101, 34585756, 1971022,
        -52213575, 46158836, -13046773, 66046696, 19560633, 38281731, 27989350, 93747995, 54800075, 165098002,
        34226154, 51332182, 6043130, -11965782, 4222058, 13597758, 40158076, -16979828, 41749933, -49450606,
        -1511094, -54785311, -27000025, -10611492, 6977294, 7816575, 17649377, 2824319, 7645378, -12811955, 1100030,
        16040830, 15995156, -8213887, -29024020, 39757693, -20348061, 4457959, -9848669, -22761695, -720443,
        -4111551, -5404426, -9721339, -17789250, -14242993, 16534959, 24668506,
    ],
    [
        -126674225, -108909597, 5603168, -50882492, -5604928, -1769658, 44248218, 30943729, 62092516, 61710443,
        72758586, 96220257, 122129152, 108185655, 156405827, 95753594, 118870325, 63060452, 20352264, 28741096,
        -84850402, -10178526, -155438962, -163528205, -70289899, -149353749, -59884353, -104904611, -30310096,
        -57898686, -18639380, 17310697, -35778870, 48757617, 44817732, 28197575, 21161679, -6111604, -8839943,
        7190423, 4206519, -61950156, 51097593, 37450799, 103131868, 72923602, 23929273, -25357735, -72243134,
        55591404, 137040609, -666143, -96218128, 107699130, -74048061, 111742111, -95313970, 40802175, -21231578,
        -95282912, -181786626, -51685647, -48284322, -8884618, 38093740, -3096156, 889516, 77439132, -174411482,
        -2784171, 26200713, -16593095, 44300291, 20537395, 64791690, -9583233, -10592438, 22206054, 9302250,
        56977596, -34861274, -61178939, -30435439, 6919570, 32122702, 9815016, 36548858, -432904, -15398101,
        -11896471, -12715156, 14368759, 10595258, -14960218, -3858384, -24011991, 10663839, 27712201,
    ],
    [
        79056377, 65341839, 22599911, 37980625, 27613160, 19110699, 21585912, 11620713, 11626331, 8056699, -7953580,
        4129428, -39247687, -16570355, -51909642, -27868705, -19816944, -22193186, 90198140, -15337655, 172908576,
        -15148407, 154492706, 97780041, -17546224, 24596296, -38292505, -55270204, -60216624, -131712024, -205773697,
        -260680887, -61605253, -273146413, -208753777, -108410268, -10564142, 71126499, 127425544, 216978100,
        246182141, 101614077, 196935876, 138740411, -19011307, -8938700, -163034593, -230858293, -21062474,
        124613040, 331504138, 120528128, 105887226, 95360114, 45530889, 89349019, -29426910, -97301546, -238831672,
        -303367892, -10954371, -89684689, 2012883, 10465792, -92724785, -12099146, -14984849, -53849945, -51101864,
        68071027, -23340399, 42389563, -46203933, 46866856, -23643554, 62293432, 40954163, 26074696, 14494574,
        3292629, 34948389, 16901859, -10793665, -8124589, 26158754, -53586873, -32575036, 23057072, 14998085,
        -19341072, 2011074, -36896972, -5023627, 43803497, 5616527, 29529308, 1630655, -31262555,
    ],
    [
        66676811, 53891676, 20090955, 20041583, -118969701, 2248769, -75735887, -3361115, -62926115, -8076542,
        -120165591, -7475016, -127198748, 18777524, -91606889, 29710165, -108459956, 17345274, -71828864, -12398052,
        -15996151, -42052592, 119999909, 217985544, -27308178, 284327646, -35351545, 274321537, -48419315, 213807215,
        120985332, 48025335, -10274378, -81124485, -182281813, -220222701, -241579923, -225292764, -201338996,
        -195768555, -73243744, -17407278, 71531971, 194376185, 121377653, 115093412, 13912628, -110570947,
        -107182092, -179294543, -69731418, 191152114, -137706324, 290551456, -13623987, 425076004, -48184991,
        280079044, 112391965, 30947843, -197368053, -50302545, -13251171, -38511576, 9345216, 59073728, -43470764,
        116194995, -181489805, 109915018, -13858874, 46831705, 29150628, 8131127, 3137733, -28264654, -43424404,
        45660670, -8406490, 82295481, -26347785, -49499900, -14274851, -10421410, 22627166, -19569562, 17879857,
        6062020, -69222254, -37812189, -26117800, 69253131, 6374427, -13129214, 30097162, -25697338, -44791788,
        30636009,
    ],
    [
        246898, 7328239, -17816048, 18805301, 76946175, 19962271, 47692196, 14096241, -5986296, 2246172, -46747575,
        -22215712, -72792595, -25016783, -33184028, -14584432, -19317759, -2048562, 48038974, 9218902, 97081893,
        11866405, 95094817, 62641925, -4581175, 32455206, -2759684, -17623090, 1090799, -92363612, -129658621,
        -207799695, -11043135, -223735314, -211202961, -218394134, -211497843, -110587141, -49064834, 201868295,
        164962048, -26614774, 380600337, 302528873, 547276661, 312363175, 437799673, 645023728, -32468284, 84480694,
        -175648172, -465968696, -189428586, -371258027, -143880264, -311830273, -87496802, -113797835, 16821916,
        151547732, -119745257, 13577912, -27488117, -26957847, 4618718, 5552888, 3888663, 78807622, -124282500,
        103118164, -37025779, 2942523, -2406758, -24779941, 5804044, -50556519, 10320398, -18989027, -3728783,
        8949223, -2183534, -18388363, 14581355, 19907897, -8387302, 31464193, 18230301, 285831, -26292398, 5172166,
        23403862, 25453973, 8405927, 4050235, -6242874, -10506976, -20596863, 18350139,
    ],
    [
        -32630221, -34112485, 14633609, -24479459, -155314265, -11471521, -7091618, 1675618, 53240744, 15636052,
        -30463095, 37225596, -32697496, 55861481, 59562470, 55638009, 63478610, 40061662, 93464372, 15987973,
        40844664, -9770487, -22156001, -60283048, -39711544, -97454631, -44044162, -107192828, -40662725, -95030042,
        -98323105, -47739864, -17959635, 27566004, 28942435, 104369018, 179341540, 275801412, 321412386, 347810641,
        265772231, 67609182, 317714319, 125803658, 273694798, -94878423, -118286201, -659616645, -32612901,
        -692287805, -788582540, -341186498, 21215586, -111936551, 74591130, 170449048, 53774331, 246388244,
        164599127, 79913265, 15490579, -40146143, 75970594, 5935906, 62601209, 63092113, 8975830, 4637093, 37371716,
        -3341143, -4184393, 6151420, 7163162, 11852581, -39479126, -3463955, -46939527, 10808624, -8497994, -2622219,
        -11315558, -52604570, -13302044, -14681002, 12402260, -7229063, 32950307, 4747236, -9336062, -19577678,
        -15269831, 23864148, 20581563, 24574840, 33314384, -6599721, -17252038, 7253083,
    ],
    [
        25269930, 22374558, 2589022190, 11911377, 235675924, 3317052, 1632103390, -2311367, 1818081041, -8197901,
        238317075, -15761320, -1297926401, -16053476, -603667996, -13869566, -956696768, -11584595, -459486900,
        -9835901, -644227744, -6321073, -423453387, -186189281, 5692068, -228524037, 5090379, -160070404, 2080213,
        -60212861, -188418942, -15701305, 8089601, -163351766, -39431888, -40407629, -132065342, -49463661,
        -80805124, -108461750, -107283014, -2939868, -90691997, -57875103, -39148493, -39369724, -36781924,
        -51464648, -6472731, -77454881, -66019664, -23212132, -14113258, -20998544, -2309312, -1771595, 468538,
        -4595970, 1215107, -12972247, -7792567, -23053148, -23681900, -28643485, -23208542, -22256799, -26718824,
        -2207074, -9603027, -6258028, -3267482, -2970286, 2780630, -1592462, -1845387, -602046, -176411, 5261320,
        1710967, 10572019, 9537659, 9714262, 11125083, 11717066, 11086796, 12438660, 13050956, 5394386, 5816487,
        12311151, 5851342, 11492311, 5451763, 5117039, 11852960, 430629, -5173105, 5602134,
    ],
]
XHEX = [
    '0x1.0624dd2000000p-9', '0x1.152706a000000p-9', '0x1.2505296000000p-9', '0x1.35cbdda000000p-9',
    '0x1.4788740000000p-9', '0x1.5a49004000000p-9', '0x1.6e1c64c000000p-9', '0x1.83125d8000000p-9',
    '0x1.993b8dc000000p-9', '0x1.b0a98c0000000p-9', '0x1.c96ef12000000p-9', '0x1.e39f65e000000p-9',
    '0x1.ff4fb3e000000p-9', '0x1.0e4aea6000000p-8', '0x1.1dc4828000000p-8', '0x1.2e20ea6000000p-8',
    '0x1.3f6d1e6000000p-8', '0x1.51b6d92000000p-8', '0x1.650c9e8000000p-8', '0x1.797dc72000000p-8',
    '0x1.8f1a8c8000000p-8', '0x1.a5f4160000000p-8', '0x1.be1c864000000p-8', '0x1.d7a70a0000000p-8',
    '0x1.f2a7e6a000000p-8', '0x1.079a456000000p-7', '0x1.16b1cfc000000p-7', '0x1.26a68cc000000p-7',
    '0x1.3785268000000p-7', '0x1.495b00a000000p-7', '0x1.5c36430000000p-7', '0x1.7025e50000000p-7',
    '0x1.8539b94000000p-7', '0x1.9b827aa000000p-7', '0x1.b311d8a000000p-7', '0x1.cbfa86a000000p-7',
    '0x1.e650498000000p-7', '0x1.0114042000000p-6', '0x1.0fcbee2000000p-6', '0x1.1f5b912000000p-6',
    '0x1.2fcf472000000p-6', '0x1.41341ec000000p-6', '0x1.5397e66000000p-6', '0x1.6709366000000p-6',
    '0x1.7b977d6000000p-6', '0x1.91530be000000p-6', '0x1.a84d21a000000p-6', '0x1.c097fb4000000p-6',
    '0x1.da46e0a000000p-6', '0x1.f56e342000000p-6', '0x1.0911c18000000p-5', '0x1.183ecb4000000p-5',
    '0x1.284a42a000000p-5', '0x1.3940e40000000p-5', '0x1.4b3025e000000p-5', '0x1.5e26446000000p-5',
    '0x1.72324c2000000p-5', '0x1.8764268000000p-5', '0x1.9dcca5c000000p-5', '0x1.b57d932000000p-5',
    '0x1.ce89bc4000000p-5', '0x1.e905026000000p-5', '0x1.0282352000000p-4', '0x1.114f162000000p-4',
    '0x1.20f4e3a000000p-4', '0x1.3180090000000p-4', '0x1.42fda76000000p-4', '0x1.557ba0e000000p-4',
    '0x1.6908a2e000000p-4', '0x1.7db4318000000p-4', '0x1.938eb4e000000p-4', '0x1.aaa9856000000p-4',
    '0x1.c316f96000000p-4', '0x1.dcea742000000p-4', '0x1.f838756000000p-4', '0x1.0a8b548000000p-3',
    '0x1.19cdfc2000000p-3', '0x1.29f04e8000000p-3', '0x1.3aff198000000p-3', '0x1.4d07e76000000p-3',
    '0x1.6019084000000p-3', '0x1.74419e4000000p-3', '0x1.8991a96000000p-3', '0x1.a01a140000000p-3',
    '0x1.b7ecc06000000p-3', '0x1.d11c974000000p-3', '0x1.ebbd960000000p-3', '0x1.03f26fa000000p-2',
    '0x1.12d465c000000p-2', '0x1.22907d4000000p-2', '0x1.3333334000000p-2', '0x1.35eec3e000000p-2',
    '0x1.38b08d8000000p-2', '0x1.3b789e6000000p-2', '0x1.3e4704e000000p-2', '0x1.411bcf6000000p-2',
    '0x1.43f70c4000000p-2', '0x1.46d8ca6000000p-2', '0x1.49c1188000000p-2', '0x1.4cb005a000000p-2',
    '0x1.4fa5a0c000000p-2', '0x1.52a1f92000000p-2', '0x1.55a51e2000000p-2', '0x1.58af1f2000000p-2',
    '0x1.5bc00be000000p-2', '0x1.5ed7f42000000p-2', '0x1.61f6e7a000000p-2', '0x1.651cf68000000p-2',
    '0x1.684a310000000p-2', '0x1.6b7ea78000000p-2', '0x1.6eba6a4000000p-2', '0x1.71fd8a2000000p-2',
    '0x1.754817a000000p-2', '0x1.789a23e000000p-2', '0x1.7bf3c00000000p-2', '0x1.7f54fd0000000p-2',
    '0x1.82bdec4000000p-2', '0x1.862e9f8000000p-2', '0x1.89a7284000000p-2', '0x1.8d27986000000p-2',
    '0x1.90b0020000000p-2', '0x1.9440772000000p-2', '0x1.97d90a2000000p-2', '0x1.9b79cd6000000p-2',
    '0x1.9f22d3c000000p-2', '0x1.a2d42fe000000p-2', '0x1.a68df4e000000p-2', '0x1.aa5035e000000p-2',
    '0x1.ae1b060000000p-2', '0x1.b1ee790000000p-2', '0x1.b5caa26000000p-2', '0x1.b9af960000000p-2',
    '0x1.bd9d680000000p-2', '0x1.c1942c8000000p-2', '0x1.c593f7c000000p-2', '0x1.c99cde8000000p-2',
    '0x1.cdaef54000000p-2', '0x1.d1ca514000000p-2', '0x1.d5ef076000000p-2', '0x1.da1d2d0000000p-2',
    '0x1.de54d78000000p-2', '0x1.e2961cc000000p-2', '0x1.e6e1128000000p-2', '0x1.eb35cee000000p-2',
    '0x1.ef94680000000p-2', '0x1.f3fcf48000000p-2', '0x1.f86f8ae000000p-2', '0x1.fcec424000000p-2',
    '0x1.00b998a000000p-1', '0x1.030237e000000p-1', '0x1.05500a6000000p-1', '0x1.07a31c0000000p-1',
    '0x1.09fb78c000000p-1', '0x1.0c592ca000000p-1', '0x1.0ebc43e000000p-1', '0x1.1124caa000000p-1',
    '0x1.1392cd8000000p-1', '0x1.160658c000000p-1', '0x1.187f790000000p-1', '0x1.1afe3b2000000p-1',
    '0x1.1d82abe000000p-1', '0x1.200cd82000000p-1', '0x1.229ccce000000p-1', '0x1.2532978000000p-1',
    '0x1.27ce452000000p-1', '0x1.2a6fe34000000p-1', '0x1.2d177f4000000p-1', '0x1.2fc5270000000p-1',
    '0x1.3278e82000000p-1', '0x1.3532d08000000p-1', '0x1.37f2ee2000000p-1', '0x1.3ab94f4000000p-1',
    '0x1.3d86022000000p-1', '0x1.4059150000000p-1', '0x1.4332968000000p-1', '0x1.4612954000000p-1',
    '0x1.48f9200000000p-1', '0x1.4be645c000000p-1', '0x1.4eda158000000p-1', '0x1.51d49e4000000p-1',
    '0x1.54d5efa000000p-1', '0x1.57de18e000000p-1', '0x1.5aed29a000000p-1', '0x1.5e03318000000p-1',
    '0x1.612040a000000p-1', '0x1.644466c000000p-1', '0x1.676fb42000000p-1', '0x1.6aa2390000000p-1',
    '0x1.6ddc05c000000p-1', '0x1.711d2b2000000p-1', '0x1.7465b9c000000p-1', '0x1.77b5c28000000p-1',
    '0x1.7b0d568000000p-1', '0x1.7e6c86c000000p-1', '0x1.81d364c000000p-1', '0x1.854201e000000p-1',
    '0x1.88b86fc000000p-1', '0x1.8c36c06000000p-1', '0x1.8fbd058000000p-1', '0x1.934b514000000p-1',
    '0x1.96e1b60000000p-1', '0x1.9a80462000000p-1', '0x1.9e27144000000p-1', '0x1.a1d6332000000p-1',
    '0x1.a58db5a000000p-1', '0x1.a94daf0000000p-1', '0x1.ad16328000000p-1', '0x1.b0e7538000000p-1',
    '0x1.b4c125a000000p-1', '0x1.b8a3bcc000000p-1', '0x1.bc8f2cc000000p-1', '0x1.c08389e000000p-1',
    '0x1.c480e84000000p-1', '0x1.c8875ca000000p-1', '0x1.cc96fb8000000p-1', '0x1.d0afd9e000000p-1',
    '0x1.d4d20cc000000p-1', '0x1.d8fda96000000p-1', '0x1.dd32c54000000p-1', '0x1.e17175e000000p-1',
    '0x1.e5b9d14000000p-1', '0x1.ea0bed2000000p-1', '0x1.ee67e00000000p-1', '0x1.f2cdc02000000p-1',
    '0x1.f73da42000000p-1', '0x1.fbb7a2c000000p-1', '0x1.001de98000000p+0', '0x1.0265262000000p+0',
    '0x1.04b1930000000p+0', '0x1.07033bc000000p+0', '0x1.095a2c6000000p+0', '0x1.0bb6710000000p+0',
    '0x1.0e1815a000000p+0', '0x1.107f26a000000p+0', '0x1.12ebb04000000p+0', '0x1.155dbee000000p+0',
    '0x1.17d55f4000000p+0', '0x1.1a529e0000000p+0', '0x1.1cd587e000000p+0', '0x1.1f5e29e000000p+0',
    '0x1.21ec90e000000p+0', '0x1.2480ca2000000p+0', '0x1.271ae2e000000p+0', '0x1.29bae88000000p+0',
    '0x1.2c60e88000000p+0', '0x1.2f0cf06000000p+0', '0x1.31bf0e0000000p+0', '0x1.34774f2000000p+0',
    '0x1.3735c1e000000p+0', '0x1.39fa742000000p+0', '0x1.3cc5746000000p+0', '0x1.3f96d0c000000p+0',
    '0x1.426e97e000000p+0', '0x1.454cd84000000p+0', '0x1.4831a0c000000p+0', '0x1.4b1d002000000p+0',
    '0x1.4e0f058000000p+0', '0x1.5107c00000000p+0', '0x1.54073ec000000p+0', '0x1.570d916000000p+0',
    '0x1.5a1ac74000000p+0', '0x1.5d2ef00000000p+0', '0x1.604a1bc000000p+0', '0x1.636c5a4000000p+0',
    '0x1.6695bb8000000p+0', '0x1.69c6502000000p+0', '0x1.6cfe282000000p+0', '0x1.703d544000000p+0',
    '0x1.7383e52000000p+0', '0x1.76d1eba000000p+0', '0x1.7a2778c000000p+0', '0x1.7d849da000000p+0',
    '0x1.80e96b6000000p+0', '0x1.8455f3c000000p+0', '0x1.87ca482000000p+0', '0x1.8b467a6000000p+0',
    '0x1.8eca9c4000000p+0', '0x1.9256c00000000p+0', '0x1.95eaf7e000000p+0', '0x1.9987560000000p+0',
    '0x1.9d2bed4000000p+0', '0x1.a0d8d04000000p+0', '0x1.a48e11c000000p+0', '0x1.a84bc50000000p+0',
    '0x1.ac11fd4000000p+0', '0x1.afe0cda000000p+0', '0x1.b3b84a0000000p+0', '0x1.b79885e000000p+0',
    '0x1.bb81956000000p+0', '0x1.bf738c8000000p+0', '0x1.c36e7fa000000p+0', '0x1.c772830000000p+0',
    '0x1.cb7fab8000000p+0', '0x1.cf960dc000000p+0', '0x1.d3b5bf0000000p+0', '0x1.d7ded42000000p+0',
    '0x1.dc1162e000000p+0', '0x1.e04d808000000p+0', '0x1.e493430000000p+0', '0x1.e8e2c02000000p+0',
    '0x1.ed3c0e4000000p+0', '0x1.f19f43a000000p+0', '0x1.f60c76c000000p+0', '0x1.fa83be8000000p+0',
    '0x1.ff0531a000000p+0', '0x1.01c873c000000p+1', '0x1.04137bc000000p+1', '0x1.0663bc8000000p+1',
    '0x1.08b9420000000p+1', '0x1.0b14182000000p+1', '0x1.0d744b0000000p+1', '0x1.0fd9e70000000p+1',
    '0x1.1244f84000000p+1', '0x1.14b58b6000000p+1', '0x1.172bacc000000p+1', '0x1.19a7690000000p+1',
    '0x1.1c28cd0000000p+1', '0x1.1eafe5a000000p+1', '0x1.213cbfc000000p+1', '0x1.23cf68c000000p+1',
    '0x1.2667ed8000000p+1', '0x1.29065ba000000p+1', '0x1.2baac06000000p+1', '0x1.2e55298000000p+1',
    '0x1.3105a48000000p+1', '0x1.33bc3f8000000p+1', '0x1.3679084000000p+1', '0x1.393c0cc000000p+1',
    '0x1.3c055b6000000p+1', '0x1.3ed5024000000p+1', '0x1.41ab100000000p+1', '0x1.4487934000000p+1',
    '0x1.476a9a8000000p+1', '0x1.4a5434a000000p+1', '0x1.4d4470c000000p+1', '0x1.503b5de000000p+1',
    '0x1.53390b4000000p+1', '0x1.563d884000000p+1', '0x1.5948e46000000p+1', '0x1.5c5b2f4000000p+1',
    '0x1.5f7478c000000p+1', '0x1.6294d0c000000p+1', '0x1.65bc474000000p+1', '0x1.68eaec8000000p+1',
    '0x1.6c20d10000000p+1', '0x1.6f5e052000000p+1', '0x1.72a2998000000p+1', '0x1.75ee9ee000000p+1',
    '0x1.7942266000000p+1', '0x1.7c9d410000000p+1', '0x1.8000000000000p+1', '0x1.836a74c000000p+1',
    '0x1.86dcb0e000000p+1', '0x1.8a56c60000000p+1', '0x1.8dd8c62000000p+1', '0x1.9162c32000000p+1',
    '0x1.94f4cf6000000p+1', '0x1.988efd0000000p+1', '0x1.9c315ea000000p+1', '0x1.9fdc070000000p+1',
    '0x1.a38f090000000p+1', '0x1.a74a778000000p+1', '0x1.ab0e65a000000p+1', '0x1.aedae70000000p+1',
    '0x1.b2b00ee000000p+1', '0x1.b68df12000000p+1', '0x1.ba74a18000000p+1', '0x1.be64342000000p+1',
    '0x1.c25cbd6000000p+1', '0x1.c65e516000000p+1', '0x1.ca6904e000000p+1', '0x1.ce7ceca000000p+1',
    '0x1.d29a1da000000p+1', '0x1.d6c0ace000000p+1', '0x1.daf0afe000000p+1', '0x1.df2a3c2000000p+1',
    '0x1.e36d676000000p+1', '0x1.e7ba476000000p+1', '0x1.ec10f24000000p+1', '0x1.f0717e8000000p+1',
    '0x1.f4dc028000000p+1', '0x1.f95094e000000p+1', '0x1.fdcf4ca000000p+1', '0x1.012c206000000p+2',
    '0x1.0375c46000000p+2', '0x1.05c49e0000000p+2', '0x1.0818b92000000p+2', '0x1.0a7221a000000p+2',
    '0x1.0cd0e3c000000p+2', '0x1.0f350ba000000p+2', '0x1.119ea58000000p+2', '0x1.140dbdc000000p+2',
    '0x1.1682610000000p+2', '0x1.18fc9bc000000p+2', '0x1.1b7c7ae000000p+2', '0x1.1e020b0000000p+2',
    '0x1.208d594000000p+2', '0x1.231e72c000000p+2', '0x1.25b564a000000p+2', '0x1.28523c2000000p+2',
    '0x1.2af506c000000p+2', '0x1.2d9dd20000000p+2', '0x1.304caba000000p+2', '0x1.3301a14000000p+2',
    '0x1.35bcc10000000p+2', '0x1.387e18c000000p+2', '0x1.3b45b6e000000p+2', '0x1.3e13a96000000p+2',
    '0x1.40e7fee000000p+2', '0x1.43c2c5c000000p+2', '0x1.46a40ce000000p+2', '0x1.498be30000000p+2',
    '0x1.4c7a56e000000p+2', '0x1.4f6f77c000000p+2', '0x1.526b54c000000p+2', '0x1.556dfd6000000p+2',
    '0x1.587780e000000p+2', '0x1.5b87eee000000p+2', '0x1.5e9f574000000p+2', '0x1.61bdc9e000000p+2',
    '0x1.64e356c000000p+2', '0x1.68100e2000000p+2', '0x1.6b44002000000p+2', '0x1.6e7f3d6000000p+2',
    '0x1.71c1d66000000p+2', '0x1.750bdc0000000p+2', '0x1.785d5f2000000p+2', '0x1.7bb670c000000p+2',
    '0x1.7f17222000000p+2', '0x1.827f84a000000p+2', '0x1.85efa9c000000p+2', '0x1.8967a32000000p+2',
    '0x1.8ce782a000000p+2', '0x1.906f5a4000000p+2', '0x1.93ff3c2000000p+2', '0x1.97973a8000000p+2',
    '0x1.9b37680000000p+2', '0x1.9edfd72000000p+2', '0x1.a2909ac000000p+2', '0x1.a649c5e000000p+2',
    '0x1.aa0b6b8000000p+2', '0x1.add59f2000000p+2', '0x1.b1a8740000000p+2', '0x1.b583fe0000000p+2',
    '0x1.b96850c000000p+2', '0x1.bd55806000000p+2', '0x1.c14ba12000000p+2', '0x1.c54ac72000000p+2',
    '0x1.c953074000000p+2', '0x1.cd6475e000000p+2', '0x1.d17f284000000p+2', '0x1.d5a3332000000p+2',
    '0x1.d9d0ac2000000p+2', '0x1.de07a88000000p+2', '0x1.e2483de000000p+2', '0x1.e692826000000p+2',
    '0x1.eae68bc000000p+2', '0x1.ef44706000000p+2', '0x1.f3ac46c000000p+2', '0x1.f81e258000000p+2',
    '0x1.fc9a236000000p+2', '0x1.00902bc000000p+3', '0x1.02d86ca000000p+3', '0x1.0525dfe000000p+3',
    '0x1.0778918000000p+3', '0x1.09d08d6000000p+3', '0x1.0c2ddfa000000p+3', '0x1.0e90944000000p+3',
    '0x1.10f8b78000000p+3', '0x1.1366560000000p+3', '0x1.15d97c0000000p+3', '0x1.1852362000000p+3',
    '0x1.1ad0912000000p+3', '0x1.1d5499e000000p+3', '0x1.1fde5d4000000p+3', '0x1.226de82000000p+3',
    '0x1.2503480000000p+3', '0x1.279e89e000000p+3', '0x1.2a3fbb4000000p+3', '0x1.2ce6e9c000000p+3',
    '0x1.2f9422c000000p+3', '0x1.3247744000000p+3', '0x1.3500ec0000000p+3', '0x1.37c0982000000p+3',
    '0x1.3a86868000000p+3', '0x1.3d52c5c000000p+3', '0x1.402563e000000p+3', '0x1.42fe6fc000000p+3',
    '0x1.45ddf7c000000p+3', '0x1.48c40aa000000p+3', '0x1.4bb0b78000000p+3', '0x1.4ea40d4000000p+3',
    '0x1.519e1b2000000p+3', '0x1.549ef04000000p+3', '0x1.57a69c4000000p+3', '0x1.5ab52ea000000p+3',
    '0x1.5dcab72000000p+3', '0x1.60e7458000000p+3', '0x1.640ae9e000000p+3', '0x1.6735b46000000p+3',
    '0x1.6a67b52000000p+3', '0x1.6da0fcc000000p+3', '0x1.70e19ba000000p+3', '0x1.7429a2a000000p+3',
    '0x1.777922a000000p+3', '0x1.7ad02c8000000p+3', '0x1.7e2ed18000000p+3', '0x1.819522e000000p+3',
    '0x1.8503324000000p+3', '0x1.8879112000000p+3', '0x1.8bf6d16000000p+3', '0x1.8f7c84e000000p+3',
    '0x1.930a3dc000000p+3', '0x1.96a00e6000000p+3', '0x1.9a3e090000000p+3', '0x1.9de4404000000p+3',
    '0x1.a192c6e000000p+3', '0x1.a549b00000000p+3', '0x1.a9090e8000000p+3', '0x1.acd0f5a000000p+3',
    '0x1.b0a1790000000p+3', '0x1.b47aac2000000p+3', '0x1.b85ca2a000000p+3', '0x1.bc4770c000000p+3',
    '0x1.c03b2a8000000p+3', '0x1.c437e42000000p+3', '0x1.c83db22000000p+3', '0x1.cc4ca94000000p+3',
    '0x1.d064de6000000p+3', '0x1.d486668000000p+3', '0x1.d8b156e000000p+3', '0x1.dce5c50000000p+3',
    '0x1.e123c64000000p+3', '0x1.e56b70a000000p+3', '0x1.e9bcda2000000p+3', '0x1.ee1818e000000p+3',
    '0x1.f27d436000000p+3', '0x1.f6ec700000000p+3', '0x1.fb65b5c000000p+3', '0x1.ffe92ba000000p+3',
    '0x1.023b744000000p+4', '0x1.0487822000000p+4', '0x1.06d8cb2000000p+4', '0x1.092f5b2000000p+4',
    '0x1.0b8b3e4000000p+4', '0x1.0dec808000000p+4', '0x1.10532e4000000p+4', '0x1.12bf53c000000p+4',
    '0x1.1530fd6000000p+4', '0x1.17a837e000000p+4', '0x1.1a250fc000000p+4', '0x1.1ca791e000000p+4',
    '0x1.1f2fcb2000000p+4', '0x1.21bdc8a000000p+4', '0x1.2451976000000p+4', '0x1.26eb44a000000p+4',
    '0x1.298addc000000p+4', '0x1.2c30706000000p+4', '0x1.2edc09e000000p+4', '0x1.318db82000000p+4',
    '0x1.344588e000000p+4', '0x1.37038a4000000p+4', '0x1.39c7ca4000000p+4', '0x1.3c92570000000p+4',
    '0x1.3f633f0000000p+4', '0x1.423a90c000000p+4', '0x1.45185aa000000p+4', '0x1.47fcaba000000p+4',
    '0x1.4ae7926000000p+4', '0x1.4dd91e2000000p+4', '0x1.50d15de000000p+4', '0x1.53d060c000000p+4',
    '0x1.56d6366000000p+4', '0x1.59e2ee2000000p+4', '0x1.5cf697e000000p+4', '0x1.6011434000000p+4',
    '0x1.6333004000000p+4', '0x1.665bdf0000000p+4', '0x1.698befc000000p+4', '0x1.6cc342e000000p+4',
    '0x1.7001e8e000000p+4', '0x1.7347f28000000p+4', '0x1.7695708000000p+4', '0x1.79ea73e000000p+4',
    '0x1.7d470dc000000p+4', '0x1.80ab4f6000000p+4', '0x1.84174a4000000p+4', '0x1.878b0fe000000p+4',
    '0x1.8b06b22000000p+4', '0x1.8e8a42e000000p+4', '0x1.9215d42000000p+4', '0x1.95a9780000000p+4',
    '0x1.9945412000000p+4', '0x1.9ce941e000000p+4', '0x1.a0958d0000000p+4', '0x1.a44a356000000p+4',
    '0x1.a8074e2000000p+4', '0x1.abccea4000000p+4', '0x1.af9b1d8000000p+4', '0x1.b371fb2000000p+4',
    '0x1.b75196e000000p+4', '0x1.bb3a04e000000p+4', '0x1.bf2b590000000p+4', '0x1.c325a7c000000p+4',
    '0x1.c729054000000p+4', '0x1.cb35866000000p+4', '0x1.cf4b3fe000000p+4', '0x1.d36a46a000000p+4',
    '0x1.d792b00000000p+4', '0x1.dbc4914000000p+4', '0x1.e000000000000p+4', '0x1.ec2c9fc000000p+4',
    '0x1.f8a84b8000000p+4', '0x1.02ba826000000p+5', '0x1.094a6cc000000p+5', '0x1.1004f2e000000p+5',
    '0x1.16eb294000000p+5', '0x1.1dfe2b8000000p+5', '0x1.253f1cc000000p+5', '0x1.2caf26e000000p+5',
    '0x1.344f7c0000000p+5', '0x1.3c21558000000p+5', '0x1.4425f4e000000p+5', '0x1.4c5ea40000000p+5',
    '0x1.54ccb4a000000p+5', '0x1.5d7181a000000p+5', '0x1.664e6e2000000p+5', '0x1.6f64e6c000000p+5',
    '0x1.78b6612000000p+5', '0x1.82445c4000000p+5', '0x1.8c10610000000p+5', '0x1.961c026000000p+5',
    '0x1.a068dd2000000p+5', '0x1.aaf8990000000p+5', '0x1.b5cce80000000p+5', '0x1.c0e787a000000p+5',
    '0x1.cc4a404000000p+5', '0x1.d7f6e62000000p+5', '0x1.e3ef592000000p+5', '0x1.f035858000000p+5',
    '0x1.fccb63e000000p+5', '0x1.04d97ce000000p+6', '0x1.0b772ce000000p+6', '0x1.123fd1e000000p+6',
    '0x1.193482e000000p+6', '0x1.20565de000000p+6', '0x1.27a6880000000p+6', '0x1.2f262e2000000p+6',
    '0x1.36d6848000000p+6', '0x1.3eb8c72000000p+6', '0x1.46ce3a4000000p+6', '0x1.4f182a4000000p+6',
    '0x1.5797ec0000000p+6', '0x1.604edcc000000p+6', '0x1.693e630000000p+6', '0x1.7267ee2000000p+6',
    '0x1.7bccf6a000000p+6', '0x1.856eff0000000p+6', '0x1.8f4f934000000p+6', '0x1.9970498000000p+6',
    '0x1.a3d2c22000000p+6', '0x1.ae78a82000000p+6', '0x1.b963b14000000p+6', '0x1.c4959e8000000p+6',
    '0x1.d0103c2000000p+6', '0x1.dbd5620000000p+6', '0x1.e7e6f44000000p+6', '0x1.f446e2e000000p+6',
    '0x1.007b956000000p+7', '0x1.06fceae000000p+7', '0x1.0da87d4000000p+7', '0x1.147f5ee000000p+7',
    '0x1.1b82a90000000p+7', '0x1.22b37bc000000p+7', '0x1.2a12ff0000000p+7', '0x1.31a261c000000p+7',
    '0x1.3962dae000000p+7', '0x1.4155a92000000p+7', '0x1.497c134000000p+7', '0x1.51d7688000000p+7',
    '0x1.5a69006000000p+7', '0x1.63323b2000000p+7', '0x1.6c34820000000p+7', '0x1.7571478000000p+7',
    '0x1.7eea076000000p+7', '0x1.88a0472000000p+7', '0x1.9295960000000p+7', '0x1.9ccb8d6000000p+7',
    '0x1.a743d12000000p+7', '0x1.b2000fc000000p+7', '0x1.bd0202c000000p+7', '0x1.c84b6e8000000p+7',
    '0x1.d3de234000000p+7', '0x1.dfbbfca000000p+7', '0x1.ebe6e2c000000p+7', '0x1.f860c9c000000p+7',
    '0x1.0295d96000000p+8', '0x1.0924d5c000000p+8', '0x1.0fde67c000000p+8', '0x1.16c3a3e000000p+8',
    '0x1.1dd5a58000000p+8', '0x1.25158fa000000p+8', '0x1.2c848c0000000p+8', '0x1.3423cc6000000p+8',
    '0x1.3bf48a4000000p+8', '0x1.43f806e000000p+8', '0x1.4c2f8ba000000p+8', '0x1.549c6aa000000p+8',
    '0x1.5d3ffe0000000p+8', '0x1.661ba90000000p+8', '0x1.6f30d80000000p+8', '0x1.7881006000000p+8',
    '0x1.820da0e000000p+8', '0x1.8bd8426000000p+8', '0x1.95e2774000000p+8', '0x1.a02ddc8000000p+8',
    '0x1.aabc192000000p+8', '0x1.b58edf6000000p+8', '0x1.c0a7ec4000000p+8', '0x1.cc0907e000000p+8',
    '0x1.d7b4062000000p+8', '0x1.e3aac70000000p+8', '0x1.efef362000000p+8', '0x1.fc834c0000000p+8',
    '0x1.04b486e000000p+9', '0x1.0b5146e000000p+9', '0x1.1218f5e000000p+9', '0x1.190caa8000000p+9',
    '0x1.202d82c000000p+9', '0x1.277ca3c000000p+9', '0x1.2efb39e000000p+9', '0x1.36aa794000000p+9',
    '0x1.3e8b9de000000p+9', '0x1.469febe000000p+9', '0x1.4ee8af4000000p+9', '0x1.57673ca000000p+9',
    '0x1.601cf14000000p+9', '0x1.690b336000000p+9', '0x1.7233722000000p+9', '0x1.7b9725e000000p+9',
    '0x1.8537d0e000000p+9', '0x1.8f16fee000000p+9', '0x1.993645c000000p+9', '0x1.a39745a000000p+9',
    '0x1.ae3ba96000000p+9', '0x1.b925268000000p+9', '0x1.c4557da000000p+9', '0x1.cfce7ae000000p+9',
    '0x1.db91f5c000000p+9', '0x1.e7a1d24000000p+9', '0x1.f400000000000p+9', '0x1.180331c000000p+10',
    '0x1.39a0c16000000p+10', '0x1.5f4769c000000p+10', '0x1.897330c000000p+10', '0x1.b8af002000000p+10',
    '0x1.ed966e6000000p+10', '0x1.146bdfe000000p+11', '0x1.359b124000000p+11', '0x1.5ac61da000000p+11',
    '0x1.846770c000000p+11', '0x1.b3082d0000000p+11', '0x1.e741ea4000000p+11', '0x1.10e0586000000p+12',
    '0x1.31a297c000000p+12', '0x1.56539c0000000p+12', '0x1.7f6c41a000000p+12', '0x1.ad73e7e000000p+12',
    '0x1.e1022e8000000p+12', '0x1.0d60746000000p+13', '0x1.2db726a000000p+13', '0x1.51efb42000000p+13',
    '0x1.7a816d0000000p+13', '0x1.a7f1f40000000p+13', '0x1.dad6f6e000000p+13', '0x1.09ec0da000000p+14',
    '0x1.29d893e000000p+14', '0x1.4d9a366000000p+14', '0x1.75a6bd8000000p+14', '0x1.a282154000000p+14',
    '0x1.d4c0000000000p+14',
]
UHEX = [
    '0x1.4a2652e782b6bp-10', '0x1.4a2652e782b6bp-10', '0x1.49e32f89182cdp-10', '0x1.49a3aee6d4255p-10',
    '0x1.49679e9acac2dp-10', '0x1.492ecef9256e8p-10', '0x1.48f912eaf0117p-10', '0x1.48c63fc97d904p-10',
    '0x1.48962d3eba42bp-10', '0x1.4868b5224b20bp-10', '0x1.483db35e13b27p-10', '0x1.481505cf2583fp-10',
    '0x1.47ee8c2cf1168p-10', '0x1.47ca27ed5b6fap-10', '0x1.47a7bc2e903a8p-10', '0x1.47872ca30ff36p-10',
    '0x1.4768627cf5798p-10', '0x1.474b16107e8f6p-10', '0x1.472f8a509c06ap-10', '0x1.47154003ba3a1p-10',
    '0x1.46fc4d6d62ae6p-10', '0x1.46e55bd820333p-10', '0x1.46cfc5f76518dp-10', '0x1.46bb239a0191fp-10',
    '0x1.46a81403530b7p-10', '0x1.469679e6f36cdp-10', '0x1.468616ee67b1dp-10', '0x1.4676cffa41034p-10',
    '0x1.4668806745a56p-10', '0x1.465b14429edd2p-10', '0x1.464e79cbb308dp-10', '0x1.464293d01aa61p-10',
    '0x1.463735e076743p-10', '0x1.462c401dd2250p-10', '0x1.4621a49aec7f2p-10', '0x1.4617368d541d9p-10',
    '0x1.460d388d244efp-10', '0x1.4603814043e44p-10', '0x1.45f97b06fad4cp-10', '0x1.45f09323705fep-10',
    '0x1.45e71a7edaa44p-10', '0x1.45e2e4ceb0fc3p-10', '0x1.45dccb83ce54ap-10', '0x1.45d37e70f0777p-10',
    '0x1.45cbfe4fdcd1dp-10', '0x1.45c89ba142b19p-10', '0x1.45cad55c550d4p-10', '0x1.45cd51023453cp-10',
    '0x1.45cd8804c6dd8p-10', '0x1.45cabd72b7be2p-10', '0x1.45c41d1e9d202p-10', '0x1.45ccedda670f0p-10',
    '0x1.45d575bb5335ep-10', '0x1.45dd16ad450d4p-10', '0x1.45e430df57d22p-10', '0x1.45ecf89b45ebep-10',
    '0x1.45f5cd5627741p-10', '0x1.46035a976d7b1p-10', '0x1.460e259857b26p-10', '0x1.461bd2aae244dp-10',
    '0x1.462681ff8b8b9p-10', '0x1.463367466dabdp-10', '0x1.464e5e4aa02fcp-10', '0x1.46631a749867dp-10',
    '0x1.467c1e04158dep-10', '0x1.469f3195b935fp-10', '0x1.46cdd7613af86p-10', '0x1.46f3a59b9a072p-10',
    '0x1.4708b21a37270p-10', '0x1.470daf3eb4156p-10', '0x1.4705ab44eade0p-10', '0x1.46f9607cb3882p-10',
    '0x1.46f21f7119ca1p-10', '0x1.470aeafffc2adp-10', '0x1.4737f8ab9998dp-10', '0x1.4763b6ea06720p-10',
    '0x1.478db62a3b454p-10', '0x1.47b115f043430p-10', '0x1.47cc9a84f1cb7p-10', '0x1.47e9c5fabe7dcp-10',
    '0x1.4850e2040e81bp-10', '0x1.48d10b9da1df2p-10', '0x1.493901c9f3cfdp-10', '0x1.49722670f4ab5p-10',
    '0x1.498b20abaaf5ap-10', '0x1.499b1e44b9440p-10', '0x1.49bd68c70e221p-10', '0x1.49ea6065c7a5ep-10',
    '0x1.4a07994c7e455p-10', '0x1.4a446ee07a19fp-10', '0x1.4a96743e8a59cp-10', '0x1.4a97d52434731p-10',
    '0x1.4a9e74acc2146p-10', '0x1.4aa3346c65ac5p-10', '0x1.4aa5bdb2921aap-10', '0x1.4aa66f7612a9ap-10',
    '0x1.4aa4b26ced4cep-10', '0x1.4aa150458faa4p-10', '0x1.4a9bd4e8390dfp-10', '0x1.4a96166765370p-10',
    '0x1.4a8e5d02969abp-10', '0x1.4a8536b412bcdp-10', '0x1.4a7a9c31b85bep-10', '0x1.4a6e9f4c9eab4p-10',
    '0x1.4a617f35152a9p-10', '0x1.4a54085d4fe8cp-10', '0x1.4a473972834e0p-10', '0x1.4a3926ed19c95p-10',
    '0x1.4a29e915dc119p-10', '0x1.4a1a5b2921af6p-10', '0x1.4a09e13c96465p-10', '0x1.49f8ee895802ep-10',
    '0x1.49e8815154822p-10', '0x1.49d768867346fp-10', '0x1.49c5607e89056p-10', '0x1.49b27e51a1b27p-10',
    '0x1.499e9abf83e19p-10', '0x1.498a07f8ca28ap-10', '0x1.4974cb3d858d3p-10', '0x1.495e941f4aa79p-10',
    '0x1.494812142ac57p-10', '0x1.493ca1b19c22ep-10', '0x1.49304831a146cp-10', '0x1.4922f6e2a795dp-10',
    '0x1.4914a106fed7ap-10', '0x1.49068635eee0dp-10', '0x1.48f79e50d0146p-10', '0x1.48e7981c32ab1p-10',
    '0x1.48d6924a7b5c8p-10', '0x1.48d3922f837bap-10', '0x1.48d0729e36483p-10', '0x1.48cb8fa9b1a4bp-10',
    '0x1.48c54dc3153a3p-10', '0x1.48bd030ae1e52p-10', '0x1.48b359dd8f458p-10', '0x1.48a7da1012f62p-10',
    '0x1.489adcfb2b3fbp-10', '0x1.488cd50a36641p-10', '0x1.487d3c775094cp-10', '0x1.486cc7de5a2a7p-10',
    '0x1.485af78c275c2p-10', '0x1.48477b08fa124p-10', '0x1.48399ad90894dp-10', '0x1.482b6539b121bp-10',
    '0x1.481b46d9898e0p-10', '0x1.48088792fa159p-10', '0x1.47f46fcee8f94p-10', '0x1.47de284b2e917p-10',
    '0x1.47c49cb5d213dp-10', '0x1.47a88403d4488p-10', '0x1.4788fa1633bc6p-10', '0x1.47670049ad7fdp-10',
    '0x1.4743f8a6363a4p-10', '0x1.471e43dbd0271p-10', '0x1.46f6b6582778bp-10', '0x1.46cc8d17cd95ap-10',
    '0x1.46a4c4477e5c5p-10', '0x1.467f4307288cbp-10', '0x1.46588aa26723dp-10', '0x1.4630e9f733228p-10',
    '0x1.4607e25007772p-10', '0x1.45de6c30e5285p-10', '0x1.45b4a574b6e15p-10', '0x1.458b702e7236ep-10',
    '0x1.456275a21ee91p-10', '0x1.453afbdf7facfp-10', '0x1.4513d287fd9a9p-10', '0x1.44ec801d81a63p-10',
    '0x1.44c3fd2a6ffc7p-10', '0x1.449b00895b08cp-10', '0x1.447345c828ea1p-10', '0x1.444f251f95a22p-10',
    '0x1.442ee0c25237fp-10', '0x1.440c4b278e389p-10', '0x1.43e642e519b6fp-10', '0x1.43bec3ef4ae5fp-10',
    '0x1.4394c22c29066p-10', '0x1.4368a914456a6p-10', '0x1.433a3b8aadf61p-10', '0x1.430cf09d636e1p-10',
    '0x1.42e4a5f07b3d5p-10', '0x1.42bc09d0cfc4dp-10', '0x1.42935ad0e8ccbp-10', '0x1.426aa39ca1709p-10',
    '0x1.42413a431ac44p-10', '0x1.421757e219437p-10', '0x1.41edb11f1c4f9p-10', '0x1.41c4241b1366ep-10',
    '0x1.419a3a9a39fbfp-10', '0x1.416ffba98058cp-10', '0x1.4144c98f5c4e2p-10', '0x1.41194f096cfdap-10',
    '0x1.40ee011b25a16p-10', '0x1.40cbeb09d1d1ap-10', '0x1.40ace31afe03bp-10', '0x1.408e47771c275p-10',
    '0x1.406f75b6b79f7p-10', '0x1.40511a3c2be1bp-10', '0x1.4033cf29a1d01p-10', '0x1.40186b11f209ep-10',
    '0x1.3ffec0a252a58p-10', '0x1.3fe670006be84p-10', '0x1.3fd090a9f56d4p-10', '0x1.3fbe32ea773b9p-10',
    '0x1.3fae671c33ecap-10', '0x1.3f9f2ff9fab08p-10', '0x1.3f915ccc6b151p-10', '0x1.3f8570e28d9e3p-10',
    '0x1.3f7b9cf215c99p-10', '0x1.3f728a27eaafap-10', '0x1.3f6a8b72fffc1p-10', '0x1.3f65d07d20065p-10',
    '0x1.3f65a739dc1d5p-10', '0x1.3f69b65d2f13bp-10', '0x1.3f70af1901e90p-10', '0x1.3f7acf0dfe609p-10',
    '0x1.3f8a94e8cd4afp-10', '0x1.3fac084496f07p-10', '0x1.3fcf66e206342p-10', '0x1.3ff696c1382e6p-10',
    '0x1.40240e26bd966p-10', '0x1.4056f98840850p-10', '0x1.408a48200b6d1p-10', '0x1.40bddc7456332p-10',
    '0x1.40f3ff5affe2cp-10', '0x1.4134b4774c631p-10', '0x1.4177ebc3cfb7ap-10', '0x1.41bd60e1965a0p-10',
    '0x1.420991a6e162dp-10', '0x1.425eba85b4f2ap-10', '0x1.42bdd40d28a31p-10', '0x1.432884aa5db63p-10',
    '0x1.43ba107af2c31p-10', '0x1.4442a2b84ef7cp-10', '0x1.44bfc14295944p-10', '0x1.4530abe01005dp-10',
    '0x1.48666359c01e0p-10', '0x1.4b6b7b42b04ebp-10', '0x1.46d8f70a1d2aep-10', '0x1.47627537536fep-10',
    '0x1.47d4350fac7eep-10', '0x1.482f3ed624ca0p-10', '0x1.496f3b5b565d2p-10', '0x1.4a831687b9cedp-10',
    '0x1.499157befef14p-10', '0x1.497d312adb73fp-10', '0x1.499e8ba619b5ep-10', '0x1.4ba138a0e8d59p-10',
    '0x1.4ae1747fc0f0ep-10', '0x1.49b3b2ade00d5p-10', '0x1.49b64d01a95f4p-10', '0x1.498770498022dp-10',
    '0x1.492154afde97dp-10', '0x1.48c05653efe1ep-10', '0x1.4c6ed3873e165p-10', '0x1.47ed5d255e08ep-10',
    '0x1.479179dd16e68p-10', '0x1.47100b230c13bp-10', '0x1.466a4226d358ap-10', '0x1.45cf994bf425bp-10',
    '0x1.4548bc1dbe0acp-10', '0x1.44ce1d4ab8faap-10', '0x1.44558f2d51299p-10', '0x1.43bc3b33671c3p-10',
    '0x1.4310592506b29p-10', '0x1.42471ca71b5fbp-10', '0x1.42093b076c18bp-10', '0x1.40e4550457f08p-10',
    '0x1.40418eb0dba3fp-10', '0x1.3f9a3a400ad0cp-10', '0x1.3f9acef46b6d2p-10', '0x1.3eea44c814736p-10',
    '0x1.3dba86d0ce039p-10', '0x1.3d16231777f1fp-10', '0x1.3cae1ed9ec4f5p-10', '0x1.3bf564721d31dp-10',
    '0x1.3b4c1ebed7c94p-10', '0x1.3b032e70916c9p-10', '0x1.39e1c43f4e645p-10', '0x1.391fcd5de8a5ap-10',
    '0x1.386288d292b48p-10', '0x1.37a073201769ap-10', '0x1.36b7e6e331fb0p-10', '0x1.35d3bce7d4f94p-10',
    '0x1.34eb389e3d382p-10', '0x1.33f9e5db9449dp-10', '0x1.330cf75972a2cp-10', '0x1.31f33b3c7dfa5p-10',
    '0x1.30dfd597e454bp-10', '0x1.2fecfb74499c2p-10', '0x1.2ed3c90650f6ep-10', '0x1.2d6fa84e87fefp-10',
    '0x1.2c2f7644c8b67p-10', '0x1.2ade685bc9557p-10', '0x1.297b3fca135fcp-10', '0x1.280734ea72a10p-10',
    '0x1.268596b2b151dp-10', '0x1.24f8db226fe96p-10', '0x1.247c4a4852f9bp-10', '0x1.21b6643f0092bp-10',
    '0x1.1ffdd01e1fad6p-10', '0x1.1e38752838924p-10', '0x1.1c6de9b0062b5p-10', '0x1.1aa095a29defap-10',
    '0x1.18ca73f2a05fdp-10', '0x1.16eec44c39bcbp-10', '0x1.150fbcbe8ca1ap-10', '0x1.13285636da4cdp-10',
    '0x1.11363e8f26055p-10', '0x1.0f3b604ea4518p-10', '0x1.0d32b92016d5dp-10', '0x1.0b22be54d58ccp-10',
    '0x1.090d81c6ebec0p-10', '0x1.06f259a95bab9p-10', '0x1.04cfbe4e9c26fp-10', '0x1.02a96f6ea37d3p-10',
    '0x1.0079bf00237b8p-10', '0x1.fc93bb63de3adp-11', '0x1.f830a2dfb6e59p-11', '0x1.f3c4dd475c038p-11',
    '0x1.ef604975946d0p-11', '0x1.eaf89a674867ep-11', '0x1.e68e17fe8b481p-11', '0x1.e2207182fc5bcp-11',
    '0x1.ddb0f75dd8f3bp-11', '0x1.d93fb3a6b46d5p-11', '0x1.d4cecf69428fap-11', '0x1.d06101c9f425ep-11',
    '0x1.cc1a0e802a195p-11', '0x1.c7880b7fac700p-11', '0x1.c3093b23b5348p-11', '0x1.be9623e690ab1p-11',
    '0x1.ba2084463df6bp-11', '0x1.b5a1969d06563p-11', '0x1.b14f1f81bfd9cp-11', '0x1.acaa29e26c1dbp-11',
    '0x1.a82e93484f0eap-11', '0x1.a3b5941f8621fp-11', '0x1.9f35a01f56e3dp-11', '0x1.9ab00f84c65f6p-11',
    '0x1.9636171450814p-11', '0x1.9188444afda22p-11', '0x1.8ceb5be695688p-11', '0x1.883c705baac95p-11',
    '0x1.836fd8cc014b0p-11', '0x1.7e838be3b3b5bp-11', '0x1.799299dede75dp-11', '0x1.7489363b5cda7p-11',
    '0x1.6f785afe9a84cp-11', '0x1.6a5ff7ed5f14ap-11', '0x1.651158bd7a0a2p-11', '0x1.5fd05db94af91p-11',
    '0x1.5a8f315b58040p-11', '0x1.554a42c319e9ep-11', '0x1.50108c9086717p-11', '0x1.4ad1cfd94a2f5p-11',
    '0x1.4588b334a3673p-11', '0x1.405a2cb46598ap-11', '0x1.3b3449f95d28cp-11', '0x1.361cd40188944p-11',
    '0x1.3121ed8c2cd7ep-11', '0x1.2c49934efad0ep-11', '0x1.279a8d029bec5p-11', '0x1.22e6e9b36417cp-11',
    '0x1.1e3a05c5077efp-11', '0x1.19a7b31b0b13bp-11', '0x1.1546fba34281bp-11', '0x1.10fe18ae20544p-11',
    '0x1.0cd6d41d616e9p-11', '0x1.08d491db99343p-11', '0x1.04fd7c370f9f9p-11', '0x1.012fcb658b119p-11',
    '0x1.faee13c3256dbp-12', '0x1.f4049f0e92942p-12', '0x1.ed18bf0395fb0p-12', '0x1.e684e2f3f92f2p-12',
    '0x1.e03529d3db818p-12', '0x1.da09bf345391dp-12', '0x1.d414cb29402e5p-12', '0x1.ce4e7fa5d4cb3p-12',
    '0x1.c8af527a9aea7p-12', '0x1.c3283cb8963f8p-12', '0x1.bdbccf33d7223p-12', '0x1.b8684d6733f38p-12',
    '0x1.b343b0fa621d8p-12', '0x1.adfc53c9b276bp-12', '0x1.a8b3ea612d95bp-12', '0x1.a391de3e841adp-12',
    '0x1.9e8304cecf775p-12', '0x1.9981fb5bc92bbp-12', '0x1.947817c7bc1d1p-12', '0x1.8f452c8a6adffp-12',
    '0x1.8a0382fed7f34p-12', '0x1.84d8c325af7c0p-12', '0x1.7fbee849a3dd5p-12', '0x1.7ad4d41d6900dp-12',
    '0x1.75c6199f48836p-12', '0x1.70f64a31c5c0ap-12', '0x1.6c3747adc5d5bp-12', '0x1.67d24adbd8f36p-12',
    '0x1.6304e3f488937p-12', '0x1.5e5de6fbb3ac9p-12', '0x1.59ad30d8dac57p-12', '0x1.54df4e065d9d6p-12',
    '0x1.500e375a2be81p-12', '0x1.4b46013164970p-12', '0x1.4686c2169476dp-12', '0x1.41c9985b30f7ap-12',
    '0x1.3cf0a4100293bp-12', '0x1.37f9b095111cep-12', '0x1.32eaa4b991458p-12', '0x1.2dd7e3d10aaa1p-12',
    '0x1.28d367cc26753p-12', '0x1.23709d38ee56fp-12', '0x1.1e1d283587d0ep-12', '0x1.18daea2e073d2p-12',
    '0x1.13866199efee1p-12', '0x1.0e1f047ada33ap-12', '0x1.08b2b8be79aa8p-12', '0x1.0332c7e36145ep-12',
    '0x1.fb39c7b5a58fdp-13', '0x1.f03b072ddbad8p-13', '0x1.e556c70cc876ep-13', '0x1.da9f8c46c52e2p-13',
    '0x1.d01ba17ba6ec0p-13', '0x1.c5d9dd9ec47ebp-13', '0x1.bbc8da93b85acp-13', '0x1.b1ec5f3337d21p-13',
    '0x1.a84a9795adf7cp-13', '0x1.9ed1270880facp-13', '0x1.95943c74691d8p-13', '0x1.8c928fd599417p-13',
    '0x1.846bea6ad35fcp-13', '0x1.7c3c0fff0d9a1p-13', '0x1.72bbc69958921p-13', '0x1.6aaacb187dfa3p-13',
    '0x1.62794e47f6aeap-13', '0x1.5a9386ce03f36p-13', '0x1.52d3b432d135ep-13', '0x1.4b3bbf75cc906p-13',
    '0x1.43b3e135795bep-13', '0x1.3c47aa68c9012p-13', '0x1.350abb37b25bbp-13', '0x1.2e326cf4d9cabp-13',
    '0x1.278f1d25e88fcp-13', '0x1.2123ea5cd8d36p-13', '0x1.1b10b88cb42bep-13', '0x1.15555e635c974p-13',
    '0x1.0fe6feff2bbedp-13', '0x1.0a6b22b518e16p-13', '0x1.056d1d396c3b2p-13', '0x1.00e0c95f68969p-13',
    '0x1.f97db5461fd97p-14', '0x1.f1ed487c78a56p-14', '0x1.eaca6dd684262p-14', '0x1.e48f5c62dc1c8p-14',
    '0x1.df175c0365be8p-14', '0x1.da730b349faa4p-14', '0x1.d67d48b0529a9p-14', '0x1.d2b239453caf9p-14',
    '0x1.d0022c6ed4c75p-14', '0x1.cd66906ceb169p-14', '0x1.cb8bf88a1b828p-14', '0x1.ca3caa25875e8p-14',
    '0x1.c90858e2c4953p-14', '0x1.c83d375787cebp-14', '0x1.c80c0af3b95bap-14', '0x1.c7dede80d08fap-14',
    '0x1.c7db322147d53p-14', '0x1.c83fda9cf405ap-14', '0x1.c8f517583abeap-14', '0x1.c9913afb69b0dp-14',
    '0x1.ca2e0c4a5bcaap-14', '0x1.cacae0782da11p-14', '0x1.cb33b0d70e2d1p-14', '0x1.cbc511fba06d5p-14',
    '0x1.cc71dc590232bp-14', '0x1.cd2aff4f85c54p-14', '0x1.ce1194108f175p-14', '0x1.cef17d9845a54p-14',
    '0x1.cfd03bd9c9d5cp-14', '0x1.d08cb0da2cf60p-14', '0x1.d0d0a31f60ff5p-14', '0x1.d149e055b1d46p-14',
    '0x1.d17030ce594d3p-14', '0x1.d152aafb74ec8p-14', '0x1.d0dcdd51e868ap-14', '0x1.d038dd856eca4p-14',
    '0x1.cf48384f8f194p-14', '0x1.cddb660bc5cb0p-14', '0x1.cc1d0e9fc219bp-14', '0x1.ca74349e3ba51p-14',
    '0x1.c8b96a119ee53p-14', '0x1.c6d47caaf56b8p-14', '0x1.c4c90eb940e8cp-14', '0x1.c27f9bb2f39adp-14',
    '0x1.c021c0cf3ec60p-14', '0x1.bdce043a8fc42p-14', '0x1.bb5d55c41a0cdp-14', '0x1.b8b6574d3ca0fp-14',
    '0x1.b61acd348d4d7p-14', '0x1.b33157c7bc4b1p-14', '0x1.b00b87baf406bp-14', '0x1.ad1f08a899af2p-14',
    '0x1.aa16658ca8e59p-14', '0x1.a68c42eb273d6p-14', '0x1.a37f662244c89p-14', '0x1.a0637b3386ca9p-14',
    '0x1.9d4a2e633ba7fp-14', '0x1.9a43c4032a28ap-14', '0x1.977044f8980a4p-14', '0x1.94bcfe03f97aep-14',
    '0x1.922ce21530c3cp-14', '0x1.8fcf70aa8a6d7p-14', '0x1.8da03dd52b899p-14', '0x1.8b9e9ae91a546p-14',
    '0x1.89c37a53b749ep-14', '0x1.882c78fc47fb6p-14', '0x1.869d7b1741590p-14', '0x1.858582cc36a9ap-14',
    '0x1.8465d294753bcp-14', '0x1.836891a63a787p-14', '0x1.82b247a3d6a3cp-14', '0x1.8256a30dbb7e9p-14',
    '0x1.821ac9dd35642p-14', '0x1.81e01c5a96c14p-14', '0x1.8189f06557936p-14', '0x1.81bc02b763584p-14',
    '0x1.826a35d04738cp-14', '0x1.8364ea026e941p-14', '0x1.849a463e73689p-14', '0x1.860cd5772176bp-14',
    '0x1.87d9629823414p-14', '0x1.89d285e156f3dp-14', '0x1.8bdcd781eeba0p-14', '0x1.8e06f86157c29p-14',
    '0x1.902f4e34be799p-14', '0x1.92660de3752bdp-14', '0x1.94d3f640f0ee3p-14', '0x1.9782ebec1fa6cp-14',
    '0x1.9a64d20f1f620p-14', '0x1.9d76db89b62dbp-14', '0x1.a0dce77191585p-14', '0x1.a495d60475692p-14',
    '0x1.a8b64088d8105p-14', '0x1.acf4ce1f12cd7p-14', '0x1.b15865d9346a7p-14', '0x1.b5ddd4c171eeep-14',
    '0x1.bab71e7e61db4p-14', '0x1.bf9bcd63624abp-14', '0x1.c4a44d8ebec1dp-14', '0x1.c9bdc650de084p-14',
    '0x1.cefea7b826b08p-14', '0x1.d47589b100fcbp-14', '0x1.da084b038c607p-14', '0x1.dfbb88d25dafcp-14',
    '0x1.e588c3d056f2ep-14', '0x1.eb6881dd3f5a8p-14', '0x1.f154e0a7c38cbp-14', '0x1.f754c327a1fdep-14',
    '0x1.fd5eb50342c29p-14', '0x1.01cc2ed0b40c1p-13', '0x1.04de6f3cc8565p-13', '0x1.07e00a69fd98cp-13',
    '0x1.0ad2667f24ed5p-13', '0x1.0dac5959ecafdp-13', '0x1.1093a54ec86dbp-13', '0x1.13881e5595728p-13',
    '0x1.1687cc1bb35b2p-13', '0x1.198cdd3621c40p-13', '0x1.1c9430b59f670p-13', '0x1.1f91b209ee015p-13',
    '0x1.2293987900288p-13', '0x1.2594354ab23d0p-13', '0x1.289091b450a3cp-13', '0x1.2b803bb5f6569p-13',
    '0x1.2e62d310a56c0p-13', '0x1.31428e61fee25p-13', '0x1.34160457072a8p-13', '0x1.36da0ba890d86p-13',
    '0x1.398c5ba8832e8p-13', '0x1.3c20bca16d181p-13', '0x1.3e9346a05aeabp-13', '0x1.40e25fd883aaap-13',
    '0x1.430a12afe8b70p-13', '0x1.450b89620cf06p-13', '0x1.46e3b49bd5b88p-13', '0x1.48943fa0b3112p-13',
    '0x1.4a19f63cc2f2bp-13', '0x1.4b75da1b534b3p-13', '0x1.4cbc4ec13e6c6p-13', '0x1.4de6cf7656dd6p-13',
    '0x1.4ef73e647c4eep-13', '0x1.4fe86db5f59d0p-13', '0x1.50bc987ebc0fcp-13', '0x1.516cef68ff547p-13',
    '0x1.51fe7424d83fep-13', '0x1.526a2142ccff8p-13', '0x1.52b0f938d9ac7p-13', '0x1.52d085d1ba2b6p-13',
    '0x1.52cb63d6b5e93p-13', '0x1.529833c6c22a9p-13', '0x1.523cd4bbdbae1p-13', '0x1.51b5fcc00ae35p-13',
    '0x1.5109075012860p-13', '0x1.5032f82347bb2p-13', '0x1.4f365a5ba6b37p-13', '0x1.4e054417e5c63p-13',
    '0x1.4caf2674f31fdp-13', '0x1.4b2977491acafp-13', '0x1.499da65c4d92dp-13', '0x1.442864ee77cfbp-13',
    '0x1.3d8d284618964p-13', '0x1.3617973043891p-13', '0x1.2db083f8237d8p-13', '0x1.24a676d7d4a8cp-13',
    '0x1.1b00984c1e5e0p-13', '0x1.11059e5695758p-13', '0x1.069bfca116ccap-13', '0x1.f7b5a08cb7fa9p-14',
    '0x1.e1c9a9f3cb696p-14', '0x1.cb6fb43f6bda0p-14', '0x1.b4e0b34f997dap-14', '0x1.9e5f6acbf8343p-14',
    '0x1.881e33d57e01dp-14', '0x1.7247477357009p-14', '0x1.5cf7ddcdf5215p-14', '0x1.4849c1781fa43p-14',
    '0x1.3451b6a433fefp-14', '0x1.211d7ef446b30p-14', '0x1.0eb08dad81adbp-14', '0x1.fa285ac7f55f0p-15',
    '0x1.d89a0d2720123p-15', '0x1.b898a6e87e349p-15', '0x1.9a2042bac2666p-15', '0x1.7d38813fcda11p-15',
    '0x1.61e325c8e4441p-15', '0x1.481ca0bd8f71cp-15', '0x1.2fdd057ba9827p-15', '0x1.191ae7d7bea12p-15',
    '0x1.03ca7f5f2befap-15', '0x1.dfbb9ced0d553p-16', '0x1.ba8c2c33ae99ap-16', '0x1.97e7d85da0c61p-16',
    '0x1.77ae81a5547ecp-16', '0x1.59bee4e688ed4p-16', '0x1.3df727cc1f8e7p-16', '0x1.2437cebd243ecp-16',
    '0x1.0c61e2a6ef8aap-16', '0x1.ecace6ce916acp-17', '0x1.c3f17de624f56p-17', '0x1.9e5808f5add04p-17',
    '0x1.7baac60d9c058p-17', '0x1.5bb6aa2c07ccbp-17', '0x1.3e4b1e43db57cp-17', '0x1.2339f439a7814p-17',
    '0x1.0a579d9bd51a0p-17', '0x1.e6f5f4f475224p-18', '0x1.bcfaf76ad9710p-18', '0x1.967622b379f1bp-18',
    '0x1.7323bf737de71p-18', '0x1.52c3eee3b1664p-18', '0x1.351b646461b20p-18', '0x1.19f35abeb9532p-18',
    '0x1.0118d58af46e1p-18', '0x1.d4beb28b60b2bp-19', '0x1.ab38ebb3f1b5fp-19', '0x1.854c964d7ca33p-19',
    '0x1.62ac712446827p-19', '0x1.43116c74bbe86p-19', '0x1.263a06783c775p-19', '0x1.0bea1888c19a3p-19',
    '0x1.e7d4b80ec0e2dp-20', '0x1.bc102c7d1d493p-20', '0x1.942c3aa418881p-20', '0x1.6fd608a040723p-20',
    '0x1.4ebd614ebcc1ap-20', '0x1.309980daa6ebcp-20', '0x1.1527dcdfdba50p-20', '0x1.f856f57c43d3dp-21',
    '0x1.cad92551a5b74p-21', '0x1.a17094f7ceeb4p-21', '0x1.7bc0728e1ef08p-21', '0x1.5973f3dcd8765p-21',
    '0x1.3a3db0d757c86p-21', '0x1.1dd71f61ab478p-21', '0x1.03ffe3d65b821p-21', '0x1.d8fabae1ee853p-22',
    '0x1.ae342fde38687p-22', '0x1.874adcc364bc9p-22', '0x1.63e5d2d2906bdp-22', '0x1.43b40623fbdf1p-22',
    '0x1.266bb577e38c2p-22', '0x1.0bc9a1dec1325p-22', '0x1.e72148a95c006p-23', '0x1.bb121ebbb46bbp-23',
    '0x1.930065bbc685fp-23', '0x1.6e8ff7e27e2a6p-23', '0x1.4d6d135557b74p-23', '0x1.2f4b1df10c4f8p-23',
    '0x1.13e46d4bd1a9dp-23', '0x1.f5f33888bb136p-24', '0x1.c8a228c96b1b1p-24', '0x1.9f6cad1b110c9p-24',
    '0x1.79f352c33c9fdp-24', '0x1.57df55baa5116p-24', '0x1.38e1bad72f253p-24', '0x1.1cb2e2a03afcfp-24',
    '0x1.03118a29bdea8p-24', '0x1.d784c245f745bp-25', '0x1.ad1ef1ce339bfp-25', '0x1.868f6b81b4772p-25',
    '0x1.637d01ce29450p-25', '0x1.4396869742b58p-25', '0x1.26923807dbe71p-25', '0x1.0c2d0b1ba3222p-25',
    '0x1.e8542d563f649p-26', '0x1.bca3e419f330fp-26', '0x1.94e4804153bbdp-26', '0x1.70ba829b718cbp-26',
    '0x1.4fd2b1566c633p-26', '0x1.31e169d6a5623p-26', '0x1.16a1ed519e51ap-26', '0x1.fbab76575b1d2p-27',
    '0x1.ce880ecaa8dffp-27', '0x1.a5725d5b2f8f8p-27', '0x1.800c7e55c3e64p-27', '0x1.5e011ae22c324p-27',
    '0x1.3f02927d4b4e9p-27', '0x1.22cac2e98b6e0p-27', '0x1.091962bd94860p-27', '0x1.e36821c6f0c33p-28',
    '0x1.b8cb749f51413p-28', '0x1.91fc3c218a87cp-28', '0x1.6ea2bbad8fb1fp-28', '0x1.4e6f247dd5878p-28',
    '0x1.311905c5d476ep-28', '0x1.165e5d567c366p-28', '0x1.fc06747bbb821p-29', '0x1.cfa21f96ff262p-29',
    '0x1.a72c89b381e1ap-29', '0x1.824b7b6e59dfcp-29', '0x1.60ace66a27f7dp-29', '0x1.42062598902d0p-29',
    '0x1.2613529646d2dp-29', '0x1.0c96a78a6a7a8p-29', '0x1.eaafe101e0a1ap-30', '0x1.c04813757f489p-30',
    '0x1.9998d691b500ep-30', '0x1.764d76d5de811p-30', '0x1.568a16b525addp-30', '0x1.c8be772355e7fp-31',
    '0x1.3168f5a0128d5p-31', '0x1.99aef51dcce4fp-32', '0x1.139fa32c33c77p-32', '0x1.74030b80706e8p-33',
    '0x1.f7a87338c4ea1p-34', '0x1.55fdf96a26562p-34', '0x1.d1d6ebfbee51fp-35', '0x1.3e34d6174a917p-35',
    '0x1.b3f8b7df52b32p-36', '0x1.2b7d6f64ba855p-36', '0x1.9c90821dcc931p-37', '0x1.1ce2c087ab808p-37',
    '0x1.8a66c4745eebfp-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38',
    '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38',
    '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38',
    '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38', '0x1.64706894e38f4p-38',
    '0x1.64706894e38f4p-38',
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

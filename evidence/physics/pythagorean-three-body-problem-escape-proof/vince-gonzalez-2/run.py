"""Validated enclosure of the Pythagorean three-body orbit (Burrau 1913) on [0, T].

Problem: https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof
Method, proof of every enclosure and error analysis: README.md next to this file.

Planar Newtonian three-body problem, G = 1, masses 3, 4, 5, exact initial data of the
statement, integrated by an interval Taylor method with Lohner's QR representation of the
enclosure.  Every quantity in the proof path is an interval [lo, hi] of dyadic rationals
lo/2^P, hi/2^P held as Python integers and rounded outward after each multiplication and
division.  Floats are used only to choose step sizes and the orthogonal frame Q; both
affect speed and tightness, never validity (Q's inverse is enclosed rigorously).

State x = (q1, q2, q3, v1, v2, v3) in R^12.  The enclosure at a step time t is
    x(t) in xc + A r      (xc an exact dyadic point, A an exact dyadic 12x12 matrix,
                           r a box of intervals).
One step of exact dyadic length h:
  1. X = xc + A r (interval box).  A priori box B with X + [0,h] F(B) strictly inside B
     (Picard-Lindelof): every solution from X exists on [t, t+h] and stays in B.  F(B)
     needs every squared pair distance bounded below by a positive number on B, so this
     also proves there is no collision on [t, t+h].
  2. Y = sum_{k<p} c_k(xc) + c_p(B): encloses the solution from the point xc at t+h
     (Taylor polynomial of order p in scaled time plus Lagrange's remainder, taken
     componentwise, the remainder coefficient evaluated over B).
  3. J encloses D Phi_h(x) for every x in X, Phi_h the time-h flow: the variational
     equation W' = DF(x(s)) W, W(0) = I is expanded to order q; the coefficients of
     order < q are evaluated over X with W(0) = I, the order-q remainder over B and a box
     M that contains W(s) for s in [0, h] (proved by the same Picard argument).
  4. Mean value theorem row by row: x(t+h) in Y + (J A) r.  New centre xc' = mid(Y),
     new frame A' = Q from a QR factorisation of mid(J A), new box
         r' = Ainv (J A) r + Ainv (Y - xc'),
     Ainv an interval matrix that contains the exact inverse of Q (Neumann series bound
     from the exactly computed E = I - Q^T Q, see README).
The run stops at the first step time >= T_END.  Any failed check raises an error and no
interval is printed.

Output.  The site's quantity is chi in {0, 1}, chi = 1 exactly when the orbit is
collision-free for all t >= 0, body 1 escapes and bodies 2, 3 stay bound.  This program
certifies the orbit on [0, T] only and checks no escape condition, so it prints [0, 1];
what it certifies is the enclosure, summarised on stderr.
"""
import json
import math
import sys
from fractions import Fraction

P = 192                      # bits after the binary point
ONE = 1 << P
ORDER = 44                   # Taylor order p of the solution
JORDER = 11                  # Taylor order q of the variational equation
REM_TOL = 1e-40              # target size of the order-p remainder (heuristic only)
T_END = Fraction(90)         # give up (no interval printed) if no escape test has passed by then
ESCAPE_FROM = 40             # first time at which the escape test is tried
ESCAPE_EVERY = 20            # try it every this many steps
MASS = (3, 4, 5)
PAIRS = ((0, 1), (0, 2), (1, 2))
N = 12


class CheckFailed(Exception):
    pass


# ---------------------------------------------------------------- interval arithmetic
# An interval is a tuple (lo, hi) of integers standing for [lo / 2^P, hi / 2^P].

def iv_exact(fr):
    fr = Fraction(fr)
    num = fr.numerator << P
    return (num // fr.denominator, -((-num) // fr.denominator))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def neg(a):
    return (-a[1], -a[0])


def mul(a, b):
    a0, a1 = a
    b0, b1 = b
    if a0 >= 0:
        if b0 >= 0:
            lo, hi = a0 * b0, a1 * b1
        elif b1 <= 0:
            lo, hi = a1 * b0, a0 * b1
        else:
            lo, hi = a1 * b0, a1 * b1
    elif a1 <= 0:
        if b0 >= 0:
            lo, hi = a0 * b1, a1 * b0
        elif b1 <= 0:
            lo, hi = a1 * b1, a0 * b0
        else:
            lo, hi = a0 * b1, a0 * b0
    else:
        if b0 >= 0:
            lo, hi = a0 * b1, a1 * b1
        elif b1 <= 0:
            lo, hi = a1 * b0, a0 * b0
        else:
            lo = min(a0 * b1, a1 * b0)
            hi = max(a0 * b0, a1 * b1)
    return (lo >> P, -((-hi) >> P))


def pmul(c, a):
    """Exact dyadic point c (integer, units 2^-P) times interval a."""
    if c >= 0:
        return ((c * a[0]) >> P, -((-(c * a[1])) >> P))
    return ((c * a[1]) >> P, -((-(c * a[0])) >> P))


def smul(c, a):
    """Exact integer c times interval a."""
    if c >= 0:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def sdiv(a, d):
    """Interval a divided by a positive integer d, outward."""
    return (a[0] // d, -((-a[1]) // d))


def inv_pos(a):
    if a[0] <= 0:
        raise CheckFailed("division by an interval that is not positive")
    big = 1 << (2 * P)
    return (big // a[1], -((-big) // a[0]))


def sqrt_pos(a):
    if a[0] < 0:
        raise CheckFailed("square root of a negative interval")
    return (math.isqrt(a[0] << P), math.isqrt(a[1] << P) + 1)


def hull(a, b):
    return (min(a[0], b[0]), max(a[1], b[1]))


def inside(a, b):
    return b[0] < a[0] and a[1] < b[1]


def width(a):
    return a[1] - a[0]


def zero_to(a):
    """[0, 1] * a."""
    return (min(0, a[0]), max(0, a[1]))


Z = (0, 0)


# ---------------------------------------------------------------- Taylor coefficients
# Scaled time s = (tau - t) / h; c_k = h^k x^(k)(t) / k!.  For a pair (i, j), d = q_j - q_i,
# S = |d|^2, U = S^(-3/2), V = S^(-5/2).  For u = S^alpha the series satisfy
#     k S_0 u_k = sum_{j=1}^{k} (alpha j - (k - j)) S_j u_(k-j),
# which gives U_k = -(1/(2 k S_0)) sum (j + 2k) S_j U_(k-j),
#            V_k = -(1/(2 k S_0)) sum (3j + 2k) S_j V_(k-j).

def pair_series(dx, dy, s, u, invs0, k, need_v=None):
    """Extend S and U (and V if need_v is a list) of one pair to order k."""
    acc = Z
    for l in range((k + 1) // 2):
        acc = add(acc, add(mul(dx[l], dx[k - l]), mul(dy[l], dy[k - l])))
    acc = smul(2, acc)
    if k % 2 == 0:
        m = k // 2
        acc = add(acc, add(mul(dx[m], dx[m]), mul(dy[m], dy[m])))
    s.append(acc)
    if k == 0:
        if acc[0] <= 0:
            raise CheckFailed("pair distance not bounded away from 0")
        isq = inv_pos(acc)
        invs0.append(isq)
        rt = sqrt_pos(isq)
        u.append(mul(isq, rt))
        if need_v is not None:
            need_v.append(mul(mul(isq, isq), rt))
        return
    acc2 = Z
    for jj in range(1, k + 1):
        acc2 = add(acc2, smul(jj + 2 * k, mul(s[jj], u[k - jj])))
    u.append(neg(sdiv(mul(invs0[0], acc2), 2 * k)))
    if need_v is not None:
        acc3 = Z
        for jj in range(1, k + 1):
            acc3 = add(acc3, smul(3 * jj + 2 * k, mul(s[jj], need_v[k - jj])))
        need_v.append(neg(sdiv(mul(invs0[0], acc3), 2 * k)))


def taylor(st, hint, p):
    """Scaled Taylor coefficients c_0..c_p of the solution through every point of box st."""
    px = [[st[2 * b]] for b in range(3)]
    py = [[st[2 * b + 1]] for b in range(3)]
    vx = [[st[6 + 2 * b]] for b in range(3)]
    vy = [[st[7 + 2 * b]] for b in range(3)]
    data = [([], [], [], [], []) for _ in PAIRS]
    smin = [None] * 3
    for k in range(p):
        axk = [Z] * 3
        ayk = [Z] * 3
        for n, (i, j) in enumerate(PAIRS):
            dx, dy, s, u, invs0 = data[n]
            dx.append(sub(px[j][k], px[i][k]))
            dy.append(sub(py[j][k], py[i][k]))
            pair_series(dx, dy, s, u, invs0, k)
            if k == 0:
                smin[n] = s[0][0]
            gx = Z
            gy = Z
            for l in range(k + 1):
                gx = add(gx, mul(dx[l], u[k - l]))
                gy = add(gy, mul(dy[l], u[k - l]))
            axk[i] = add(axk[i], smul(MASS[j], gx))
            ayk[i] = add(ayk[i], smul(MASS[j], gy))
            axk[j] = sub(axk[j], smul(MASS[i], gx))
            ayk[j] = sub(ayk[j], smul(MASS[i], gy))
        for b in range(3):
            px[b].append(sdiv(pmul(hint, vx[b][k]), k + 1))
            py[b].append(sdiv(pmul(hint, vy[b][k]), k + 1))
            vx[b].append(sdiv(pmul(hint, axk[b]), k + 1))
            vy[b].append(sdiv(pmul(hint, ayk[b]), k + 1))
    out = []
    for k in range(p + 1):
        row = []
        for b in range(3):
            row += [px[b][k], py[b][k]]
        for b in range(3):
            row += [vx[b][k], vy[b][k]]
        out.append(row)
    return out, smin


def k_series(coeffs, q):
    """Per pair, the series (to order q-1) of the 2x2 block K = U I - 3 V d d^T = dG/dd."""
    res = []
    for (i, j) in PAIRS:
        dx = [sub(coeffs[l][2 * j], coeffs[l][2 * i]) for l in range(q)]
        dy = [sub(coeffs[l][2 * j + 1], coeffs[l][2 * i + 1]) for l in range(q)]
        s, u, v, invs0 = [], [], [], []
        for k in range(q):
            pair_series(dx, dy, s, u, invs0, k, need_v=v)
        xx = [Z] * q
        xy = [Z] * q
        yy = [Z] * q
        for m in range(q):
            for a in range(m + 1):
                xx[m] = add(xx[m], mul(dx[a], dx[m - a]))
                xy[m] = add(xy[m], mul(dx[a], dy[m - a]))
                yy[m] = add(yy[m], mul(dy[a], dy[m - a]))
        kxx, kxy, kyy = [], [], []
        for l in range(q):
            ax_, ay_, az_ = Z, Z, Z
            for m in range(l + 1):
                ax_ = add(ax_, mul(xx[m], v[l - m]))
                ay_ = add(ay_, mul(xy[m], v[l - m]))
                az_ = add(az_, mul(yy[m], v[l - m]))
            kxx.append(sub(u[l], smul(3, ax_)))
            kxy.append(neg(smul(3, ay_)))
            kyy.append(sub(u[l], smul(3, az_)))
        res.append((kxx, kxy, kyy))
    return res


def apply_da(kblk, l, wrows, hint):
    """Rows 6..11 contribution of h * DA_l applied to the position rows wrows (6 x 12)."""
    out = [[Z] * N for _ in range(6)]
    for n, (i, j) in enumerate(PAIRS):
        kxx, kxy, kyy = kblk[n][0][l], kblk[n][1][l], kblk[n][2][l]
        dxr = [sub(a, b) for a, b in zip(wrows[2 * j], wrows[2 * i])]
        dyr = [sub(a, b) for a, b in zip(wrows[2 * j + 1], wrows[2 * i + 1])]
        tx = [add(mul(kxx, a), mul(kxy, b)) for a, b in zip(dxr, dyr)]
        ty = [add(mul(kxy, a), mul(kyy, b)) for a, b in zip(dxr, dyr)]
        for c in range(N):
            out[2 * i][c] = add(out[2 * i][c], smul(MASS[j], tx[c]))
            out[2 * i + 1][c] = add(out[2 * i + 1][c], smul(MASS[j], ty[c]))
            out[2 * j][c] = sub(out[2 * j][c], smul(MASS[i], tx[c]))
            out[2 * j + 1][c] = sub(out[2 * j + 1][c], smul(MASS[i], ty[c]))
    return [[pmul(hint, e) for e in row] for row in out]


def var_series(coeffs, hint, q, w0):
    """Scaled Taylor coefficients W_0..W_q of W' = DF(x(s)) W, W(0) = w0, x through coeffs.

    Same recurrence as apply_da summed over l, arranged so that the row differences of each
    pair are formed once per order and the masses and h are applied once per order."""
    kblk = k_series(coeffs, q)
    ws = [w0]
    diffs = [([], []) for _ in PAIRS]          # per pair: rows q_j - q_i (x, y) of W_m
    for k in range(q):
        wk = ws[k]
        for n, (i, j) in enumerate(PAIRS):
            diffs[n][0].append([sub(a, b) for a, b in zip(wk[2 * j], wk[2 * i])])
            diffs[n][1].append([sub(a, b) for a, b in zip(wk[2 * j + 1], wk[2 * i + 1])])
        new = [None] * N
        for r in range(6):
            new[r] = [sdiv(pmul(hint, e), k + 1) for e in wk[6 + r]]
        acc = [[Z] * N for _ in range(6)]
        for n, (i, j) in enumerate(PAIRS):
            kxx_s, kxy_s, kyy_s = kblk[n]
            dxs, dys = diffs[n]
            tx = [Z] * N
            ty = [Z] * N
            for l in range(k + 1):
                kxx, kxy, kyy = kxx_s[l], kxy_s[l], kyy_s[l]
                dxr, dyr = dxs[k - l], dys[k - l]
                for c in range(N):
                    a_, b_ = dxr[c], dyr[c]
                    tx[c] = add(tx[c], add(mul(kxx, a_), mul(kxy, b_)))
                    ty[c] = add(ty[c], add(mul(kxy, a_), mul(kyy, b_)))
            mi, mj = MASS[i], MASS[j]
            ri, rj = acc[2 * i], acc[2 * j]
            ri1, rj1 = acc[2 * i + 1], acc[2 * j + 1]
            for c in range(N):
                ri[c] = add(ri[c], smul(mj, tx[c]))
                ri1[c] = add(ri1[c], smul(mj, ty[c]))
                rj[c] = sub(rj[c], smul(mi, tx[c]))
                rj1[c] = sub(rj1[c], smul(mi, ty[c]))
        for r in range(6):
            new[6 + r] = [sdiv(pmul(hint, e), k + 1) for e in acc[r]]
        ws.append(new)
    return ws


# ---------------------------------------------------------------- a priori enclosures

def field(st):
    """Order-0 field on a box (velocities, accelerations)."""
    c, smin = taylor(st, ONE, 1)
    # with h = 1 the order-1 scaled coefficient is the field itself
    return c[1], smin


def a_priori(st, hint):
    """Box B with st + [0,h] F(B) strictly inside B, or None."""
    f0, _ = field(st)
    b = []
    for x, fx in zip(st, f0):
        y = add(x, zero_to(pmul(hint, fx)))
        w = width(y) // 4 + width(x) // 4 + 1
        b.append((y[0] - w, y[1] + w))
    for _ in range(5):
        try:
            fb, smin = field(b)
        except CheckFailed:
            return None, None
        img = [add(x, zero_to(pmul(hint, fx))) for x, fx in zip(st, fb)]
        if all(inside(y, z) for y, z in zip(img, b)):
            return b, smin
        b = [hull(z, (y[0] - width(y) // 2 - 1, y[1] + width(y) // 2 + 1))
             for z, y in zip(b, img)]
    return None, None


def identity_iv():
    return [[(ONE, ONE) if r == c else Z for c in range(N)] for r in range(N)]


def a_priori_w(bcoeffs, hint):
    """Box M with I + [0,1] L M strictly inside M, L = scaled DF over B: W(s) in M."""
    kblk = k_series(bcoeffs, 1)
    eye = identity_iv()

    def image(m):
        lm = [None] * N
        for r in range(6):
            lm[r] = [pmul(hint, e) for e in m[6 + r]]
        da = apply_da(kblk, 0, m[:6], hint)
        for r in range(6):
            lm[6 + r] = da[r]
        return [[add(eye[r][c], zero_to(lm[r][c])) for c in range(N)] for r in range(N)]

    m = image(eye)
    m = [[(e[0] - width(e) // 2 - 1, e[1] + width(e) // 2 + 1) for e in row] for row in m]
    for _ in range(6):
        img = image(m)
        if all(inside(img[r][c], m[r][c]) for r in range(N) for c in range(N)):
            return m
        m = [[hull(m[r][c], (img[r][c][0] - width(img[r][c]) // 2 - 1,
                             img[r][c][1] + width(img[r][c]) // 2 + 1))
              for c in range(N)] for r in range(N)]
    return None


# ---------------------------------------------------------------- linear algebra

def mat_iv_point(jm, a):
    """Interval matrix jm times exact dyadic point matrix a."""
    return [[_dot_iv_point(jm[r], [a[k][c] for k in range(N)]) for c in range(N)]
            for r in range(N)]


def _dot_iv_point(row, col):
    acc = Z
    for x, c in zip(row, col):
        if c:
            acc = add(acc, pmul(c, x))
    return acc


def mat_iv_iv(a, b):
    cols = [[b[k][c] for k in range(N)] for c in range(N)]
    return [[_dot_iv(a[r], cols[c]) for c in range(N)] for r in range(N)]


def _dot_iv(u, v):
    acc = Z
    for x, y in zip(u, v):
        acc = add(acc, mul(x, y))
    return acc


def mat_iv_vec(a, v):
    return [_dot_iv(a[r], v) for r in range(N)]


def point_mat_vec(a, v):
    return [_dot_iv_point(v, a[r]) for r in range(N)]


def qr_frame(cm, r):
    """Approximately orthogonal Q (exact dyadics) from mid(cm), columns ordered by size."""
    mid = [[((e[0] + e[1]) // 2) / ONE for e in row] for row in cm]
    cols = [[mid[k][c] for k in range(N)] for c in range(N)]
    key = [math.sqrt(sum(x * x for x in cols[c])) * (width(r[c]) / ONE + 1e-300)
           for c in range(N)]
    order = sorted(range(N), key=lambda c: -key[c])
    qs = []
    for c in order:
        v = cols[c][:]
        for _ in range(2):
            for qv in qs:
                d = sum(a * b for a, b in zip(v, qv))
                v = [a - d * b for a, b in zip(v, qv)]
        nv = math.sqrt(sum(a * a for a in v))
        if not nv > 0 or not math.isfinite(nv):
            v = [0.0] * N
            v[len(qs)] = 1.0
            for _ in range(2):
                for qv in qs:
                    d = sum(a * b for a, b in zip(v, qv))
                    v = [a - d * b for a, b in zip(v, qv)]
            nv = math.sqrt(sum(a * a for a in v))
        qs.append([a / nv for a in v])
    # Q has the q-vectors as columns
    return [[int(qs[c][k] * ONE) for c in range(N)] for k in range(N)]


def frame_exponent(xc):
    """Heuristic only: e >= 0 with 2^e near max over pairs of sqrt((m_i + m_j) / r^3)."""
    w = 1.0
    for (i, j) in PAIRS:
        dx = (xc[2 * j] - xc[2 * i]) / ONE
        dy = (xc[2 * j + 1] - xc[2 * i + 1]) / ONE
        r2 = dx * dx + dy * dy
        if r2 > 0:
            w = max(w, math.sqrt((MASS[i] + MASS[j]) / r2 ** 1.5))
    return max(0, round(math.log2(w)))


def inverse_enclosure(q):
    """Interval matrix containing Q^{-1}: Q^T +- delta, delta from E = I - Q^T Q (exact)."""
    two_p = 1 << (2 * P)
    eps_num = 0
    for i in range(N):
        row = 0
        for j in range(N):
            g = sum(q[k][i] * q[k][j] for k in range(N))
            row += abs((two_p if i == j else 0) - g)
        eps_num = max(eps_num, row)
    eps = Fraction(eps_num, two_p)
    if eps >= Fraction(1, 2):
        raise CheckFailed("frame not close enough to orthogonal")
    norm_qt = Fraction(max(sum(abs(q[k][c]) for k in range(N)) for c in range(N)), ONE)
    delta = eps / (1 - eps) * norm_qt
    d_int = -((-delta.numerator * ONE) // delta.denominator) + 1
    return [[(q[k][c] - d_int, q[k][c] + d_int) for k in range(N)] for c in range(N)]


# ---------------------------------------------------------------- driver

def energy(st):
    kin = Z
    for b in range(3):
        u, v = st[6 + 2 * b], st[7 + 2 * b]
        kin = add(kin, smul(MASS[b], add(mul(u, u), mul(v, v))))
    kin = sdiv(kin, 2)
    pot = Z
    for (i, j) in PAIRS:
        dx = sub(st[2 * j], st[2 * i])
        dy = sub(st[2 * j + 1], st[2 * i + 1])
        pot = add(pot, smul(MASS[i] * MASS[j], inv_pos(sqrt_pos(add(mul(dx, dx), mul(dy, dy))))))
    return sub(kin, pot)


def rem_size(cb):
    """Largest magnitude of the order-p remainder enclosure (float, heuristic use only)."""
    return max(max(abs(e[0]), abs(e[1])) for e in cb[ORDER]) / ONE


def next_h(hint, rem):
    """Heuristic only: scale h so the next remainder is about REM_TOL."""
    if rem <= 0:
        return hint * 2
    fac = min(2.0, max(0.3, 0.9 * (REM_TOL / rem) ** (1.0 / ORDER)))
    return max(1, int(hint * fac))


def fr_lo(iv):
    return Fraction(iv[0], ONE)


def fr_hi(iv):
    return Fraction(iv[1], ONE)


def sqrt_lo(x):
    """Rational lower bound of sqrt(x), x >= 0 rational."""
    k = 80
    return Fraction(math.isqrt((x.numerator << (2 * k)) // x.denominator), 1 << k)


def sqrt_hi(x):
    k = 80
    return Fraction(math.isqrt(-((-(x.numerator << (2 * k))) // x.denominator)) + 1, 1 << k)


def escape_test(st):
    """Sufficient condition for permanent escape of body 1 from the binary (2, 3); proof in README.

    Returns (passed, numbers).  All bounds are rational and one-sided in the safe direction."""
    q = [(st[2 * b], st[2 * b + 1]) for b in range(3)]
    v = [(st[6 + 2 * b], st[7 + 2 * b]) for b in range(3)]
    rv = [sub(q[2][k], q[1][k]) for k in range(2)]                       # r = q3 - q2
    rd = [sub(v[2][k], v[1][k]) for k in range(2)]
    big_r = [sub(q[0][k], sdiv(add(smul(4, q[1][k]), smul(5, q[2][k])), 9)) for k in range(2)]
    big_rd = [sub(v[0][k], sdiv(add(smul(4, v[1][k]), smul(5, v[2][k])), 9)) for k in range(2)]
    rho = sqrt_pos(add(mul(big_r[0], big_r[0]), mul(big_r[1], big_r[1])))
    rdot_num = add(mul(big_r[0], big_rd[0]), mul(big_r[1], big_rd[1]))      # R . R'
    rabs = sqrt_pos(add(mul(rv[0], rv[0]), mul(rv[1], rv[1])))
    vv = add(mul(rd[0], rd[0]), mul(rd[1], rd[1]))
    cc = sub(mul(rv[0], rd[1]), mul(rv[1], rd[0]))                         # r x r'
    out = {}
    rho0 = fr_lo(rho)
    if rho0 <= 0 or rdot_num[0] <= 0:
        return False, out
    rhodot0 = fr_lo(rdot_num) / fr_hi(rho)
    e_up = fr_hi(vv) / 2 - 9 / fr_hi(rabs)
    c_lo = fr_lo(cc) if cc[0] > 0 else (-fr_hi(cc) if cc[1] < 0 else Fraction(0))
    out.update(rho0=rho0, rhodot0=rhodot0, e_up=e_up, c_lo=c_lo)
    if e_up >= 0:
        return False, out
    theta = Fraction(9, 10)
    r_max = 9 / (theta * (-e_up))
    kappa = 1 - Fraction(5, 9) * r_max / rho0
    out.update(r_max=r_max, kappa=kappa)
    if kappa <= 0:
        return False, out
    g = 12 + Fraction(80, 3) * r_max ** 2 / (kappa ** 4 * rho0 ** 2)
    h = rhodot0 ** 2 / 2 - g / rho0
    out.update(G=g, h=h)
    if h <= 0:
        return False, out
    vel = sqrt_lo(2 * h)
    de = 3 * sqrt_hi(18 * r_max) / (vel * kappa ** 3 * rho0 ** 2)
    dc = 3 * r_max ** 2 / (vel * kappa ** 3 * rho0 ** 2)
    out.update(v=vel, de=de, de_allowed=(1 - theta) * (-e_up), dc=dc)
    ok = vel > 0 and de < (1 - theta) * (-e_up) and c_lo - dc > 0
    return ok, out


def main(t_end=T_END, log_every=200):
    xc = [iv_exact(v)[0] for v in (1, 3, -2, -1, 1, -1)] + [0] * 6
    a = [[ONE if r == c else 0 for c in range(N)] for r in range(N)]
    r = [Z] * N
    e_exact = iv_exact(Fraction(-769, 60))
    e0 = energy([(c, c) for c in xc])
    if not (e0[0] <= e_exact[0] and e_exact[1] <= e0[1]):
        raise CheckFailed("initial energy is not -769/60")
    t = Fraction(0)
    hint = ONE >> 10
    steps = rejected = 0
    smin = [None] * 3
    smin_t = [None] * 3
    escaped = None
    while t < t_end and escaped is None:
        x_box = [add((c, c), e) for c, e in zip(xc, point_mat_vec(a, r))]
        b, sb = a_priori(x_box, hint)
        m = None
        if b is not None:
            cb, _ = taylor(b, hint, ORDER)
            rem = rem_size(cb)
            if rem > 1000 * REM_TOL:
                hint = min(hint - 1, next_h(hint, rem))
                rejected += 1
                if hint <= 0:
                    raise CheckFailed("step size underflow")
                continue
            m = a_priori_w(cb, hint)
        if b is None or m is None:
            hint //= 2
            rejected += 1
            if hint == 0:
                raise CheckFailed("step size underflow")
            continue
        cx, _ = taylor([(c, c) for c in xc], hint, ORDER)
        y = []
        for comp in range(N):
            acc = Z
            for k in range(ORDER):
                acc = add(acc, cx[k][comp])
            y.append(add(acc, cb[ORDER][comp]))
        cxx, _ = taylor(x_box, hint, JORDER)
        wx = var_series(cxx, hint, JORDER, identity_iv())
        wb = var_series(cb, hint, JORDER, m)
        jm = [[Z] * N for _ in range(N)]
        for k in range(JORDER):
            jm = [[add(jm[i][j], wx[k][i][j]) for j in range(N)] for i in range(N)]
        jm = [[add(jm[i][j], wb[JORDER][i][j]) for j in range(N)] for i in range(N)]
        cm = mat_iv_point(jm, a)
        xc_new = [(e[0] + e[1]) // 2 for e in y]
        # frame A' = D Q, D = diag(1 (x6), 2^e (x6)): Q orthogonalises the velocity rows
        # scaled by 2^-e, 2^e close to the fastest local frequency sqrt(m / r^3)
        ex = frame_exponent(xc_new)
        q = qr_frame([row if i < 6 else [(e0 >> ex, e1 >> ex) for e0, e1 in row]
                      for i, row in enumerate(cm)], r)
        qinv = inverse_enclosure(q)
        ainv = [[e if k < 6 else (e[0] >> ex, -((-e[1]) >> ex)) for k, e in enumerate(row)]
                for row in qinv]
        r = [add(u, v) for u, v in zip(mat_iv_vec(mat_iv_iv(ainv, cm), r),
                                       mat_iv_vec(ainv, [sub(e, (c, c)) for e, c in zip(y, xc_new)]))]
        a = [row if i < 6 else [c << ex for c in row] for i, row in enumerate(q)]
        xc = xc_new
        for n in range(3):
            if smin[n] is None or sb[n] < smin[n]:
                smin[n], smin_t[n] = sb[n], t
        t += Fraction(hint, ONE)
        steps += 1
        hint = next_h(hint, rem)
        if t >= ESCAPE_FROM and steps % ESCAPE_EVERY == 0:
            x_box = [add((c, c), e) for c, e in zip(xc, point_mat_vec(a, r))]
            ok, info = escape_test(x_box)
            if ok:
                escaped = info
        if log_every and steps % log_every == 0:
            x_box = [add((c, c), e) for c, e in zip(xc, point_mat_vec(a, r))]
            wmax = max(width(e) for e in x_box) / ONE
            print(f"step {steps} t={float(t):.6f} h={hint / ONE:.3e} maxwidth={wmax:.3e}",
                  file=sys.stderr, flush=True)
    x_box = [add((c, c), e) for c, e in zip(xc, point_mat_vec(a, r))]
    e1 = energy(x_box)
    ok_energy = e1[0] <= e_exact[0] and e_exact[1] <= e1[1]
    wmax = max(width(e) for e in x_box) / ONE
    print(f"validated on [0, T], T = {float(t):.9f} = {t}, {steps} steps, {rejected} rejected",
          file=sys.stderr)
    for n, (i, j) in enumerate(PAIRS):
        print(f"bodies {i + 1}-{j + 1} (masses {MASS[i]}, {MASS[j]}): distance >= "
              f"{math.sqrt(smin[n] / ONE):.6e} on [0, T] (smallest on the step from "
              f"t = {float(smin_t[n]):.6f})", file=sys.stderr)
    for bd in range(3):
        print(f"q{bd + 1}(T) in [{x_box[2 * bd][0] / ONE:.15f}, {x_box[2 * bd][1] / ONE:.15f}]"
              f" x [{x_box[2 * bd + 1][0] / ONE:.15f}, {x_box[2 * bd + 1][1] / ONE:.15f}]",
              file=sys.stderr)
    print(f"largest width at T: {wmax:.3e}; energy at T in [{e1[0] / ONE:.20f}, "
          f"{e1[1] / ONE:.20f}], contains -769/60: {ok_energy}", file=sys.stderr)
    if not ok_energy:
        raise CheckFailed("energy enclosure lost the exact energy")
    if escaped is not None:
        print("escape test passed at T: " + ", ".join(
            f"{k} = {float(v):.6g}" for k, v in escaped.items()), file=sys.stderr)
    return t, escaped


if __name__ == "__main__":
    t_reached, passed = main()
    if passed is None:
        raise SystemExit("no escape test passed before T_END: nothing certified")
    print(json.dumps({"interval": ["1", "1"]}))

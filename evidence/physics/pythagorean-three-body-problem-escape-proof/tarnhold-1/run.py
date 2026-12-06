#!/usr/bin/env python3
"""Validated computer-assisted proof that Burrau's Pythagorean three-body orbit
is globally collision-free and permanently ejects the lightest body (m_1 = 3)
while the heavier bodies (m_2 = 4, m_3 = 5) remain in a bounded binary.

Method:
  1. Exact fixed-point integer interval arithmetic (scale 2^P, P = 160 bits,
     zero floating-point rounding assumptions, pure Python standard library).
  2. Global Levi-Civita regularization of the 2-3 binary in Jacobi coordinates,
     yielding an autonomous 9-dimensional polynomial/algebraic ODE with no 2-3
     collision singularity.
  3. High-order validated Taylor integration (order p = 24) with Picard-Lindelof
     a priori rough enclosures (which also certify absence of collisions on
     every step) and C^1-Lohner QR preconditioning (variational Taylor order
     p_J = 4, rigorous Neumann-series matrix inversion).
  4. At a certified time T ~ 63.5, verify an elementary analytical sufficient
     condition (Standish-type radial velocity integral + energy-based binary
     separation bound + tidal angular-momentum bound) guaranteeing that for all
     t >= T: no collisions occur, |q_2 - q_3| < 1.3, and |q_1 - c_23| -> infinity.

Output:
  Progress is written to stderr.
  The last line of stdout is {"interval": ["1", "1"]} if the proof succeeds,
  or {"interval": ["0", "1"]} otherwise.
"""

import json
import math
import sys
import time

P = 160
ONE = 1 << P


# ---- Exact fixed-point integer interval arithmetic (scale 2^P) ----
# Every interval (lo, hi) is a pair of Python ints representing [lo / 2^P, hi / 2^P].
# Floor division by 2^P is exact `>> P`; ceiling division by 2^P is `-((-x) >> P)`.

def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def ineg(a):
    return (-a[1], -a[0])


def imul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = p1
    if p2 < lo:
        lo = p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1
    if p2 > hi:
        hi = p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo >> P, -((-hi) >> P))


def isqr(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> P, -((-(a1 * a1)) >> P))
    if a1 <= 0:
        return ((a1 * a1) >> P, -((-(a0 * a0)) >> P))
    m = -a0 if -a0 > a1 else a1
    return (0, -((-(m * m)) >> P))


def iscale_int(a, c):
    if c >= 0:
        return (a[0] * c, a[1] * c)
    return (a[1] * c, a[0] * c)


def idiv_pos_int(a, d):
    return (a[0] // d, -((-a[1]) // d))


def idiv_pos(a, b):
    a0, a1 = a
    b0, b1 = b
    if b0 <= 0:
        raise ValueError("Division by non-positive interval")
    lo = (a0 << P) // (b1 if a0 >= 0 else b0)
    hi = -((-(a1 << P)) // (b0 if a1 >= 0 else b1))
    return (lo, hi)


def isqrt_iv(a):
    a0, a1 = a
    if a0 < 0:
        raise ValueError("Sqrt of negative interval")
    lo = math.isqrt(a0 << P)
    s1 = a1 << P
    r1 = math.isqrt(s1)
    hi = r1 if r1 * r1 == s1 else r1 + 1
    return (lo, hi)


def inv_r3_iv(s):
    """Rigorous enclosure of s^(-3/2) for strictly positive interval s."""
    s0, s1 = s
    if s0 <= 0:
        raise ValueError("Non-positive distance squared")
    r0, r1 = isqrt_iv(s)
    c0 = (s0 * r0) >> P
    c1 = -((-(s1 * r1)) >> P)
    if c0 <= 0:
        raise ValueError("Underflow in r^3")
    num = 1 << (2 * P)
    lo = num // c1
    hi = -((-num) // c0)
    return (lo, hi)


def isubset(a, b):
    return b[0] <= a[0] and a[1] <= b[1]


def iabs_max(a):
    x = -a[0] if a[0] < 0 else a[0]
    y = -a[1] if a[1] < 0 else a[1]
    return x if x > y else y


def imid(a):
    return (a[0] + a[1]) >> 1


def fp_from_frac(num, den):
    lo = (num << P) // den
    hi = -((-(num << P)) // den)
    return (lo, hi)


def cauchy_prod(A, B, k):
    """Single-shift enclosure of sum_{j=0}^k A[j] * B[k - j]."""
    slo = 0
    shi = 0
    for j in range(k + 1):
        a0, a1 = A[j]
        b0, b1 = B[k - j]
        p1 = a0 * b0
        p2 = a0 * b1
        p3 = a1 * b0
        p4 = a1 * b1
        lo = p1
        if p2 < lo:
            lo = p2
        if p3 < lo:
            lo = p3
        if p4 < lo:
            lo = p4
        hi = p1
        if p2 > hi:
            hi = p2
        if p3 > hi:
            hi = p3
        if p4 > hi:
            hi = p4
        slo += lo
        shi += hi
    return (slo >> P, -((-shi) >> P))


def cauchy_sqr(A, k):
    """Single-shift enclosure of sum_{j=0}^k A[j] * A[k - j], exploiting symmetry."""
    slo = 0
    shi = 0
    half = k >> 1
    for j in range(half):
        a0, a1 = A[j]
        b0, b1 = A[k - j]
        p1 = a0 * b0
        p2 = a0 * b1
        p3 = a1 * b0
        p4 = a1 * b1
        lo = p1
        if p2 < lo:
            lo = p2
        if p3 < lo:
            lo = p3
        if p4 < lo:
            lo = p4
        hi = p1
        if p2 > hi:
            hi = p2
        if p3 > hi:
            hi = p3
        if p4 > hi:
            hi = p4
        slo += 2 * lo
        shi += 2 * hi
    if k & 1:
        a0, a1 = A[half]
        b0, b1 = A[half + 1]
        p1 = a0 * b0
        p2 = a0 * b1
        p3 = a1 * b0
        p4 = a1 * b1
        lo = p1
        if p2 < lo:
            lo = p2
        if p3 < lo:
            lo = p3
        if p4 < lo:
            lo = p4
        hi = p1
        if p2 > hi:
            hi = p2
        if p3 > hi:
            hi = p3
        if p4 > hi:
            hi = p4
        slo += 2 * lo
        shi += 2 * hi
    else:
        a0, a1 = A[half]
        if a0 >= 0:
            slo += a0 * a0
            shi += a1 * a1
        elif a1 <= 0:
            slo += a1 * a1
            shi += a0 * a0
        else:
            m = -a0 if -a0 > a1 else a1
            shi += m * m
    return (slo >> P, -((-shi) >> P))


# ---- Levi-Civita regularized 3-body vector field in Jacobi coordinates ----
# State Y = [u1, u2, w1, w2, h, px, py, vx, vy] where:
#   r = q3 - q2 = (u1^2 - u2^2, 2 u1 u2), |r| = u1^2 + u2^2 = Ru,
#   w = u' = du/ds with dt/ds = Ru,
#   h = h_23 = (2|w|^2 - 9)/|u|^2 (specific Kepler energy of the 2-3 binary),
#   rho = (px, py) = q1 - (4 q2 + 5 q3)/9, v_rho = (vx, vy) = d(rho)/dt.

def eval_f(Y):
    u1, u2, w1, w2, h, px, py, vx, vy = Y
    u1sq = isqr(u1)
    u2sq = isqr(u2)
    u1u2 = imul(u1, u2)
    rx = isub(u1sq, u2sq)
    ry = iscale_int(u1u2, 2)
    Ru = iadd(u1sq, u2sq)
    if Ru[0] <= 0:
        raise ValueError("Ru <= 0 (2-3 collision not excluded)")

    d12x = isub(ineg(px), idiv_pos_int(iscale_int(rx, 5), 9))
    d12y = isub(ineg(py), idiv_pos_int(iscale_int(ry, 5), 9))
    d13x = iadd(ineg(px), idiv_pos_int(iscale_int(rx, 4), 9))
    d13y = iadd(ineg(py), idiv_pos_int(iscale_int(ry, 4), 9))

    s12 = iadd(isqr(d12x), isqr(d12y))
    s13 = iadd(isqr(d13x), isqr(d13y))
    w12 = inv_r3_iv(s12)  # raises if s12[0] <= 0 (1-2 collision)
    w13 = inv_r3_iv(s13)  # raises if s13[0] <= 0 (1-3 collision)

    f12x = imul(d12x, w12)
    f12y = imul(d12y, w12)
    f13x = imul(d13x, w13)
    f13y = imul(d13y, w13)

    Frx = iscale_int(isub(f12x, f13x), 3)
    Fry = iscale_int(isub(f12y, f13y), 3)
    Fpx = idiv_pos_int(iadd(iscale_int(f12x, 16), iscale_int(f13x, 20)), 3)
    Fpy = idiv_pos_int(iadd(iscale_int(f12y, 16), iscale_int(f13y, 20)), 3)

    p1 = iadd(imul(u1, Frx), imul(u2, Fry))
    p2 = iadd(imul(ineg(u2), Frx), imul(u1, Fry))
    dw1 = idiv_pos_int(iadd(imul(h, u1), imul(Ru, p1)), 2)
    dw2 = idiv_pos_int(iadd(imul(h, u2), imul(Ru, p2)), 2)

    drx = iscale_int(isub(imul(u1, w1), imul(u2, w2)), 2)
    dry = iscale_int(iadd(imul(u1, w2), imul(u2, w1)), 2)
    dh = iadd(imul(drx, Frx), imul(dry, Fry))

    dpx = imul(Ru, vx)
    dpy = imul(Ru, vy)
    dvx = imul(Ru, Fpx)
    dvy = imul(Ru, Fpy)

    return [w1, w2, dw1, dw2, dh, dpx, dpy, dvx, dvy]


def taylor_coeffs(Y, order):
    """Compute normalized Taylor coefficients y^{[0..order]} for y' = f(y)."""
    u1, u2, w1, w2, h, px, py, vx, vy = Y
    U1 = [None] * (order + 1)
    U2 = [None] * (order + 1)
    W1 = [None] * (order + 1)
    W2 = [None] * (order + 1)
    H = [None] * (order + 1)
    Px = [None] * (order + 1)
    Py = [None] * (order + 1)
    Vx = [None] * (order + 1)
    Vy = [None] * (order + 1)

    U1[0] = u1
    U2[0] = u2
    W1[0] = w1
    W2[0] = w2
    H[0] = h
    Px[0] = px
    Py[0] = py
    Vx[0] = vx
    Vy[0] = vy

    Rx = [None] * order
    Ry = [None] * order
    Ru = [None] * order
    d12x = [None] * order
    d12y = [None] * order
    d13x = [None] * order
    d13y = [None] * order
    s12 = [None] * order
    w12 = [None] * order
    s13 = [None] * order
    w13 = [None] * order
    Frx = [None] * order
    Fry = [None] * order
    Fpx = [None] * order
    Fpy = [None] * order
    RFrx = [None] * order
    RFry = [None] * order
    drx = [None] * order
    dry = [None] * order

    for k in range(order):
        u1sq = cauchy_sqr(U1, k)
        u2sq = cauchy_sqr(U2, k)
        u1u2 = cauchy_prod(U1, U2, k)
        Rx[k] = isub(u1sq, u2sq)
        Ry[k] = iscale_int(u1u2, 2)
        Ru[k] = iadd(u1sq, u2sq)

        d12x[k] = isub(ineg(Px[k]), idiv_pos_int(iscale_int(Rx[k], 5), 9))
        d12y[k] = isub(ineg(Py[k]), idiv_pos_int(iscale_int(Ry[k], 5), 9))
        d13x[k] = iadd(ineg(Px[k]), idiv_pos_int(iscale_int(Rx[k], 4), 9))
        d13y[k] = iadd(ineg(Py[k]), idiv_pos_int(iscale_int(Ry[k], 4), 9))

        s12[k] = iadd(cauchy_sqr(d12x, k), cauchy_sqr(d12y, k))
        s13[k] = iadd(cauchy_sqr(d13x, k), cauchy_sqr(d13y, k))
        if k == 0:
            w12[0] = inv_r3_iv(s12[0])
            w13[0] = inv_r3_iv(s13[0])
        else:
            # 2 s w' + 3 s' w = 0 => w_k = -sum_{j=0}^{k-1} (3k - j) s_{k-j} w_j / (2 k s_0)
            slo12 = shi12 = slo13 = shi13 = 0
            for j in range(k):
                c = 3 * k - j
                kj = k - j
                a0, a1 = s12[kj]
                b0, b1 = w12[j]
                p1 = a0 * b0
                p2 = a0 * b1
                p3 = a1 * b0
                p4 = a1 * b1
                lo = p1
                if p2 < lo:
                    lo = p2
                if p3 < lo:
                    lo = p3
                if p4 < lo:
                    lo = p4
                hi = p1
                if p2 > hi:
                    hi = p2
                if p3 > hi:
                    hi = p3
                if p4 > hi:
                    hi = p4
                slo12 += c * lo
                shi12 += c * hi

                a0, a1 = s13[kj]
                b0, b1 = w13[j]
                p1 = a0 * b0
                p2 = a0 * b1
                p3 = a1 * b0
                p4 = a1 * b1
                lo = p1
                if p2 < lo:
                    lo = p2
                if p3 < lo:
                    lo = p3
                if p4 < lo:
                    lo = p4
                hi = p1
                if p2 > hi:
                    hi = p2
                if p3 > hi:
                    hi = p3
                if p4 > hi:
                    hi = p4
                slo13 += c * lo
                shi13 += c * hi

            num_lo = -shi12
            num_hi = -slo12
            den_lo = 2 * k * s12[0][0]
            den_hi = 2 * k * s12[0][1]
            w12[k] = (
                num_lo // (den_hi if num_lo >= 0 else den_lo),
                -((-num_hi) // (den_lo if num_hi >= 0 else den_hi)),
            )

            num_lo = -shi13
            num_hi = -slo13
            den_lo = 2 * k * s13[0][0]
            den_hi = 2 * k * s13[0][1]
            w13[k] = (
                num_lo // (den_hi if num_lo >= 0 else den_lo),
                -((-num_hi) // (den_lo if num_hi >= 0 else den_hi)),
            )

        f12x = cauchy_prod(d12x, w12, k)
        f12y = cauchy_prod(d12y, w12, k)
        f13x = cauchy_prod(d13x, w13, k)
        f13y = cauchy_prod(d13y, w13, k)

        Frx[k] = iscale_int(isub(f12x, f13x), 3)
        Fry[k] = iscale_int(isub(f12y, f13y), 3)
        Fpx[k] = idiv_pos_int(iadd(iscale_int(f12x, 16), iscale_int(f13x, 20)), 3)
        Fpy[k] = idiv_pos_int(iadd(iscale_int(f12y, 16), iscale_int(f13y, 20)), 3)

        RFrx[k] = cauchy_prod(Ru, Frx, k)
        RFry[k] = cauchy_prod(Ru, Fry, k)

        drx[k] = iscale_int(isub(cauchy_prod(U1, W1, k), cauchy_prod(U2, W2, k)), 2)
        dry[k] = iscale_int(iadd(cauchy_prod(U1, W2, k), cauchy_prod(U2, W1, k)), 2)

        k1 = k + 1
        U1[k1] = idiv_pos_int(W1[k], k1)
        U2[k1] = idiv_pos_int(W2[k], k1)
        W1[k1] = idiv_pos_int(
            iadd(cauchy_prod(H, U1, k), iadd(cauchy_prod(U1, RFrx, k), cauchy_prod(U2, RFry, k))),
            2 * k1,
        )
        W2[k1] = idiv_pos_int(
            iadd(cauchy_prod(H, U2, k), iadd(ineg(cauchy_prod(U2, RFrx, k)), cauchy_prod(U1, RFry, k))),
            2 * k1,
        )
        H[k1] = idiv_pos_int(iadd(cauchy_prod(drx, Frx, k), cauchy_prod(dry, Fry, k)), k1)
        Px[k1] = idiv_pos_int(cauchy_prod(Ru, Vx, k), k1)
        Py[k1] = idiv_pos_int(cauchy_prod(Ru, Vy, k), k1)
        Vx[k1] = idiv_pos_int(cauchy_prod(Ru, Fpx, k), k1)
        Vy[k1] = idiv_pos_int(cauchy_prod(Ru, Fpy, k), k1)

    return (
        [U1, U2, W1, W2, H, Px, Py, Vx, Vy],
        (Rx, Ry, Ru, d12x, d12y, d13x, d13y, s12, w12, s13, w13, Frx, Fry, Fpx, Fpy, drx, dry),
    )


def jacobian_taylor(Y_jet, aux, order_J):
    """Sparse Taylor coefficients A^{[0..order_J]} of Df(y(s))."""
    U1, U2, W1, W2, H, Px, Py, Vx, Vy = Y_jet
    Rx, Ry, Ru, d12x, d12y, d13x, d13y, s12, w12, s13, w13, Frx, Fry, Fpx, Fpy, drx, dry = aux
    n = order_J + 1

    # q = w / s = s^(-5/2)
    q12 = [None] * n
    q13 = [None] * n
    for k in range(n):
        if k == 0:
            q12[0] = idiv_pos(w12[0], s12[0])
            q13[0] = idiv_pos(w13[0], s13[0])
        else:
            acc12 = (0, 0)
            acc13 = (0, 0)
            for j in range(k):
                acc12 = iadd(acc12, imul(s12[k - j], q12[j]))
                acc13 = iadd(acc13, imul(s13[k - j], q13[j]))
            q12[k] = idiv_pos(isub(w12[k], acc12), s12[0])
            q13[k] = idiv_pos(isub(w13[k], acc13), s13[0])

    d12x2 = [cauchy_sqr(d12x, k) for k in range(n)]
    d12y2 = [cauchy_sqr(d12y, k) for k in range(n)]
    d12xy = [cauchy_prod(d12x, d12y, k) for k in range(n)]
    d13x2 = [cauchy_sqr(d13x, k) for k in range(n)]
    d13y2 = [cauchy_sqr(d13y, k) for k in range(n)]
    d13xy = [cauchy_prod(d13x, d13y, k) for k in range(n)]

    G12xx = [isub(w12[k], iscale_int(cauchy_prod(d12x2, q12, k), 3)) for k in range(n)]
    G12xy = [iscale_int(cauchy_prod(d12xy, q12, k), -3) for k in range(n)]
    G12yy = [isub(w12[k], iscale_int(cauchy_prod(d12y2, q12, k), 3)) for k in range(n)]

    G13xx = [isub(w13[k], iscale_int(cauchy_prod(d13x2, q13, k), 3)) for k in range(n)]
    G13xy = [iscale_int(cauchy_prod(d13xy, q13, k), -3) for k in range(n)]
    G13yy = [isub(w13[k], iscale_int(cauchy_prod(d13y2, q13, k), 3)) for k in range(n)]

    Fr_pxx = [iscale_int(isub(G13xx[k], G12xx[k]), 3) for k in range(n)]
    Fr_pxy = [iscale_int(isub(G13xy[k], G12xy[k]), 3) for k in range(n)]
    Fr_pyy = [iscale_int(isub(G13yy[k], G12yy[k]), 3) for k in range(n)]

    Fr_rxx = [idiv_pos_int(ineg(iadd(iscale_int(G12xx[k], 5), iscale_int(G13xx[k], 4))), 3) for k in range(n)]
    Fr_rxy = [idiv_pos_int(ineg(iadd(iscale_int(G12xy[k], 5), iscale_int(G13xy[k], 4))), 3) for k in range(n)]
    Fr_ryy = [idiv_pos_int(ineg(iadd(iscale_int(G12yy[k], 5), iscale_int(G13yy[k], 4))), 3) for k in range(n)]

    Fp_pxx = [idiv_pos_int(ineg(iadd(iscale_int(G12xx[k], 16), iscale_int(G13xx[k], 20))), 3) for k in range(n)]
    Fp_pxy = [idiv_pos_int(ineg(iadd(iscale_int(G12xy[k], 16), iscale_int(G13xy[k], 20))), 3) for k in range(n)]
    Fp_pyy = [idiv_pos_int(ineg(iadd(iscale_int(G12yy[k], 16), iscale_int(G13yy[k], 20))), 3) for k in range(n)]

    Fp_rxx = [idiv_pos_int(iscale_int(isub(G13xx[k], G12xx[k]), 80), 27) for k in range(n)]
    Fp_rxy = [idiv_pos_int(iscale_int(isub(G13xy[k], G12xy[k]), 80), 27) for k in range(n)]
    Fp_ryy = [idiv_pos_int(iscale_int(isub(G13yy[k], G12yy[k]), 80), 27) for k in range(n)]

    Frx_u1 = [iscale_int(iadd(cauchy_prod(Fr_rxx, U1, k), cauchy_prod(Fr_rxy, U2, k)), 2) for k in range(n)]
    Frx_u2 = [iscale_int(iadd(ineg(cauchy_prod(Fr_rxx, U2, k)), cauchy_prod(Fr_rxy, U1, k)), 2) for k in range(n)]
    Fry_u1 = [iscale_int(iadd(cauchy_prod(Fr_rxy, U1, k), cauchy_prod(Fr_ryy, U2, k)), 2) for k in range(n)]
    Fry_u2 = [iscale_int(iadd(ineg(cauchy_prod(Fr_rxy, U2, k)), cauchy_prod(Fr_ryy, U1, k)), 2) for k in range(n)]

    Fpx_u1 = [iscale_int(iadd(cauchy_prod(Fp_rxx, U1, k), cauchy_prod(Fp_rxy, U2, k)), 2) for k in range(n)]
    Fpx_u2 = [iscale_int(iadd(ineg(cauchy_prod(Fp_rxx, U2, k)), cauchy_prod(Fp_rxy, U1, k)), 2) for k in range(n)]
    Fpy_u1 = [iscale_int(iadd(cauchy_prod(Fp_rxy, U1, k), cauchy_prod(Fp_ryy, U2, k)), 2) for k in range(n)]
    Fpy_u2 = [iscale_int(iadd(ineg(cauchy_prod(Fp_rxy, U2, k)), cauchy_prod(Fp_ryy, U1, k)), 2) for k in range(n)]

    P1 = [iadd(cauchy_prod(U1, Frx, k), cauchy_prod(U2, Fry, k)) for k in range(n)]
    P2 = [iadd(ineg(cauchy_prod(U2, Frx, k)), cauchy_prod(U1, Fry, k)) for k in range(n)]

    t2_u1 = [iadd(Frx[k], iadd(cauchy_prod(U1, Frx_u1, k), cauchy_prod(U2, Fry_u1, k))) for k in range(n)]
    t2_u2 = [iadd(Fry[k], iadd(cauchy_prod(U1, Frx_u2, k), cauchy_prod(U2, Fry_u2, k))) for k in range(n)]
    t2_px = [iadd(cauchy_prod(U1, Fr_pxx, k), cauchy_prod(U2, Fr_pxy, k)) for k in range(n)]
    t2_py = [iadd(cauchy_prod(U1, Fr_pxy, k), cauchy_prod(U2, Fr_pyy, k)) for k in range(n)]

    t3_u1 = [iadd(Fry[k], iadd(ineg(cauchy_prod(U2, Frx_u1, k)), cauchy_prod(U1, Fry_u1, k))) for k in range(n)]
    t3_u2 = [iadd(ineg(Frx[k]), iadd(ineg(cauchy_prod(U2, Frx_u2, k)), cauchy_prod(U1, Fry_u2, k))) for k in range(n)]
    t3_px = [iadd(ineg(cauchy_prod(U2, Fr_pxx, k)), cauchy_prod(U1, Fr_pxy, k)) for k in range(n)]
    t3_py = [iadd(ineg(cauchy_prod(U2, Fr_pxy, k)), cauchy_prod(U1, Fr_pyy, k)) for k in range(n)]

    A = []
    for k in range(n):
        entries = []
        if k == 0:
            entries.append((0, 2, (ONE, ONE)))
            entries.append((1, 3, (ONE, ONE)))

        a20 = iadd(idiv_pos_int(H[k], 2), iadd(cauchy_prod(U1, P1, k), idiv_pos_int(cauchy_prod(Ru, t2_u1, k), 2)))
        a21 = iadd(cauchy_prod(U2, P1, k), idiv_pos_int(cauchy_prod(Ru, t2_u2, k), 2))
        a24 = idiv_pos_int(U1[k], 2)
        a25 = idiv_pos_int(cauchy_prod(Ru, t2_px, k), 2)
        a26 = idiv_pos_int(cauchy_prod(Ru, t2_py, k), 2)
        entries.extend([(2, 0, a20), (2, 1, a21), (2, 4, a24), (2, 5, a25), (2, 6, a26)])

        a30 = iadd(cauchy_prod(U1, P2, k), idiv_pos_int(cauchy_prod(Ru, t3_u1, k), 2))
        a31 = iadd(idiv_pos_int(H[k], 2), iadd(cauchy_prod(U2, P2, k), idiv_pos_int(cauchy_prod(Ru, t3_u2, k), 2)))
        a34 = idiv_pos_int(U2[k], 2)
        a35 = idiv_pos_int(cauchy_prod(Ru, t3_px, k), 2)
        a36 = idiv_pos_int(cauchy_prod(Ru, t3_py, k), 2)
        entries.extend([(3, 0, a30), (3, 1, a31), (3, 4, a34), (3, 5, a35), (3, 6, a36)])

        a40 = iadd(
            iscale_int(iadd(cauchy_prod(W1, Frx, k), cauchy_prod(W2, Fry, k)), 2),
            iadd(cauchy_prod(drx, Frx_u1, k), cauchy_prod(dry, Fry_u1, k)),
        )
        a41 = iadd(
            iscale_int(iadd(ineg(cauchy_prod(W2, Frx, k)), cauchy_prod(W1, Fry, k)), 2),
            iadd(cauchy_prod(drx, Frx_u2, k), cauchy_prod(dry, Fry_u2, k)),
        )
        a42 = iscale_int(P1[k], 2)
        a43 = iscale_int(P2[k], 2)
        a45 = iadd(cauchy_prod(drx, Fr_pxx, k), cauchy_prod(dry, Fr_pxy, k))
        a46 = iadd(cauchy_prod(drx, Fr_pxy, k), cauchy_prod(dry, Fr_pyy, k))
        entries.extend([(4, 0, a40), (4, 1, a41), (4, 2, a42), (4, 3, a43), (4, 5, a45), (4, 6, a46)])

        entries.extend([
            (5, 0, iscale_int(cauchy_prod(U1, Vx, k), 2)),
            (5, 1, iscale_int(cauchy_prod(U2, Vx, k), 2)),
            (5, 7, Ru[k]),
        ])
        entries.extend([
            (6, 0, iscale_int(cauchy_prod(U1, Vy, k), 2)),
            (6, 1, iscale_int(cauchy_prod(U2, Vy, k), 2)),
            (6, 8, Ru[k]),
        ])
        entries.extend([
            (7, 0, iadd(iscale_int(cauchy_prod(U1, Fpx, k), 2), cauchy_prod(Ru, Fpx_u1, k))),
            (7, 1, iadd(iscale_int(cauchy_prod(U2, Fpx, k), 2), cauchy_prod(Ru, Fpx_u2, k))),
            (7, 5, cauchy_prod(Ru, Fp_pxx, k)),
            (7, 6, cauchy_prod(Ru, Fp_pxy, k)),
        ])
        entries.extend([
            (8, 0, iadd(iscale_int(cauchy_prod(U1, Fpy, k), 2), cauchy_prod(Ru, Fpy_u1, k))),
            (8, 1, iadd(iscale_int(cauchy_prod(U2, Fpy, k), 2), cauchy_prod(Ru, Fpy_u2, k))),
            (8, 5, cauchy_prod(Ru, Fp_pxy, k)),
            (8, 6, cauchy_prod(Ru, Fp_pyy, k)),
        ])
        A.append(entries)
    return A


# ---- 9x9 matrix utilities ----

def mat_vec_mul_pt_iv(B_pt, r_iv):
    out = []
    for i in range(9):
        row = B_pt[i]
        slo = shi = 0
        for j in range(9):
            b = row[j]
            r0, r1 = r_iv[j]
            if b >= 0:
                slo += b * r0
                shi += b * r1
            else:
                slo += b * r1
                shi += b * r0
        out.append((slo >> P, -((-shi) >> P)))
    return out


def mat_vec_mul_iv(M_iv, v_iv):
    out = []
    for i in range(9):
        row = M_iv[i]
        slo = shi = 0
        for j in range(9):
            a0, a1 = row[j]
            b0, b1 = v_iv[j]
            p1 = a0 * b0
            p2 = a0 * b1
            p3 = a1 * b0
            p4 = a1 * b1
            lo = p1
            if p2 < lo:
                lo = p2
            if p3 < lo:
                lo = p3
            if p4 < lo:
                lo = p4
            hi = p1
            if p2 > hi:
                hi = p2
            if p3 > hi:
                hi = p3
            if p4 > hi:
                hi = p4
            slo += lo
            shi += hi
        out.append((slo >> P, -((-shi) >> P)))
    return out


def mat_mat_mul_iv(A_iv, B_iv):
    out = [[None] * 9 for _ in range(9)]
    for i in range(9):
        Arow = A_iv[i]
        for k in range(9):
            slo = shi = 0
            for j in range(9):
                a0, a1 = Arow[j]
                b0, b1 = B_iv[j][k]
                p1 = a0 * b0
                p2 = a0 * b1
                p3 = a1 * b0
                p4 = a1 * b1
                lo = p1
                if p2 < lo:
                    lo = p2
                if p3 < lo:
                    lo = p3
                if p4 < lo:
                    lo = p4
                hi = p1
                if p2 > hi:
                    hi = p2
                if p3 > hi:
                    hi = p3
                if p4 > hi:
                    hi = p4
                slo += lo
                shi += hi
            out[i][k] = (slo >> P, -((-shi) >> P))
    return out


def sparse_mat_mul_accum(A_sparse, W_iv, acc_lo, acc_hi):
    for r, c, (a0, a1) in A_sparse:
        Wrow = W_iv[c]
        alo = acc_lo[r]
        ahi = acc_hi[r]
        for k in range(9):
            b0, b1 = Wrow[k]
            p1 = a0 * b0
            p2 = a0 * b1
            p3 = a1 * b0
            p4 = a1 * b1
            lo = p1
            if p2 < lo:
                lo = p2
            if p3 < lo:
                lo = p3
            if p4 < lo:
                lo = p4
            hi = p1
            if p2 > hi:
                hi = p2
            if p3 > hi:
                hi = p3
            if p4 > hi:
                hi = p4
            alo[k] += lo
            ahi[k] += hi


def qr_orth_matrix(M_iv, r_iv):
    """Heuristic float64 QR frame (only used to pick exact integer matrix B;
    rigor is enforced solely by invert_near_orth(B))."""
    rads = [max((r[1] - r[0]) / (2.0 * ONE), 1e-40) for r in r_iv]
    M_f = [[imid(M_iv[i][j]) / ONE for j in range(9)] for i in range(9)]
    cols = []
    for j in range(9):
        col = [M_f[i][j] * rads[j] for i in range(9)]
        nrm = math.sqrt(sum(x * x for x in col))
        cols.append((nrm, col))
    cols.sort(key=lambda x: -x[0])

    Q_cols = []
    for _, v in cols:
        u = list(v)
        for _ in range(2):
            for q in Q_cols:
                dot = sum(u[i] * q[i] for i in range(9))
                for i in range(9):
                    u[i] -= dot * q[i]
        nrm = math.sqrt(sum(x * x for x in u))
        if nrm < 1e-30:
            best_u = None
            best_nrm = -1.0
            for e in range(9):
                cand = [1.0 if i == e else 0.0 for i in range(9)]
                for q in Q_cols:
                    dot = sum(cand[i] * q[i] for i in range(9))
                    for i in range(9):
                        cand[i] -= dot * q[i]
                cn = math.sqrt(sum(x * x for x in cand))
                if cn > best_nrm:
                    best_nrm = cn
                    best_u = cand
            u = best_u
            nrm = best_nrm
        Q_cols.append([x / nrm for x in u])

    return [[int(round(Q_cols[j][i] * ONE)) for j in range(9)] for i in range(9)]


def invert_near_orth(B):
    """Rigorous interval enclosure of B^{-1} via Neumann series on E = B^T B - I.
    B^{-1} = (I + E)^{-1} B^T = (I - E) B^T + R B^T, with ||R B^T||_inf <= eps^2 / (1 - eps) * ||B^T||_inf.
    """
    E = [[None] * 9 for _ in range(9)]
    eps = 0
    for i in range(9):
        row_sum = 0
        for j in range(9):
            s = 0
            for k in range(9):
                s += B[k][i] * B[k][j]
            lo = s >> P
            hi = -((-s) >> P)
            if i == j:
                lo -= ONE
                hi -= ONE
            E[i][j] = (lo, hi)
            row_sum += iabs_max((lo, hi))
        if row_sum > eps:
            eps = row_sum

    if eps >= (ONE >> 4):
        raise ValueError("B is not near-orthogonal")

    bt_norm = 0
    for i in range(9):
        s = sum(abs(B[j][i]) for j in range(9))
        if s > bt_norm:
            bt_norm = s

    num = eps * eps * bt_norm
    den = (ONE - eps) * ONE
    rad = (num + den - 1) // den

    Binv = [[None] * 9 for _ in range(9)]
    for i in range(9):
        for j in range(9):
            slo = shi = 0
            for k in range(9):
                e0, e1 = E[i][k]
                a0 = (ONE if i == k else 0) - e1
                a1 = (ONE if i == k else 0) - e0
                b = B[j][k]
                if b >= 0:
                    slo += a0 * b
                    shi += a1 * b
                else:
                    slo += a1 * b
                    shi += a0 * b
            Binv[i][j] = ((slo >> P) - rad, -((-shi) >> P) + rad)
    return Binv


# ---- Rigorous sufficient condition for permanent escape & global non-collision ----

def check_escape(Y):
    """Verify the analytical escape and non-collision theorem (see README.md)
    on a certified enclosure Y of the Levi-Civita state at time T."""
    u1, u2, w1, w2, h, px, py, vx, vy = Y
    Ru = iadd(isqr(u1), isqr(u2))
    if Ru[0] <= 0:
        return False, None

    Rsq = iadd(isqr(px), isqr(py))
    R = isqrt_iv(Rsq)
    R0 = R[0]  # certified lower bound on R(T)

    Rdot = idiv_pos(iadd(imul(px, vx), imul(py, vy)), R)
    v0 = Rdot[0]  # certified lower bound on Rdot(T)
    if v0 <= 0:
        return False, None

    # Exact identity: L_bin = (20/9) (r x rdot) = (40/9) (u1 w2 - u2 w1)
    Lbin = idiv_pos_int(iscale_int(isub(imul(u1, w2), imul(u2, w1)), 40), 9)
    L0 = -Lbin[1] if Lbin[1] < 0 else (Lbin[0] if Lbin[0] > 0 else 0)
    if L0 <= 0:
        return False, None

    r_max = (13 * ONE) // 10  # 1.3
    if Ru[1] >= r_max:
        return False, None

    five_ninths_rmax_hi = -((-(5 * r_max)) // 9)
    R_eff = R0 - five_ninths_rmax_hi
    if R_eff <= 0:
        return False, None

    # v_min^2 <= v0^2 - 24 / R_eff
    v0_sq_lo = (v0 * v0) >> P
    term_hi = -((-(24 << (2 * P))) // R_eff)
    vmin_sq_lo = v0_sq_lo - term_hi
    if vmin_sq_lo <= 0:
        return False, None
    vmin_lo = math.isqrt(vmin_sq_lo << P)
    if vmin_lo <= 0:
        return False, None

    # E_bin_max >= E - (9/8) v_min^2 + 27 / R_eff, with exact E = -769/60
    E_hi = -((-(-769 << P)) // 60)
    ke_lo = (9 * vmin_sq_lo) // 8
    pot_hi = -((-(27 << (2 * P))) // R_eff)
    Ebin_max_hi = E_hi - ke_lo + pot_hi
    if Ebin_max_hi >= 0:
        return False, None

    # Verify 20 / |E_bin_max| <= r_max  <=>  20 <= r_max * (-Ebin_max_hi)
    if (20 << (2 * P)) > r_max * (-Ebin_max_hi):
        return False, None

    # Tidal angular-momentum change bound: Delta_L <= 10 * r_max^2 * R0 / (v_min * R_eff^3)
    rmax_sq_hi = -((-(r_max * r_max)) >> P)
    num_L = (10 * rmax_sq_hi * R0) << (3 * P)
    den_L = vmin_lo * R_eff * R_eff * R_eff
    delta_L_hi = (num_L + den_L - 1) // den_L

    L_min_lo = L0 - delta_L_hi
    if L_min_lo <= 0:
        return False, None

    info = {
        "R0": R0 / ONE,
        "v0": v0 / ONE,
        "vmin": vmin_lo / ONE,
        "Ebin_max": Ebin_max_hi / ONE,
        "L0": L0 / ONE,
        "delta_L": delta_L_hi / ONE,
        "L_min": L_min_lo / ONE,
        "r_max": r_max / ONE,
        "r23_hi": Ru[1] / ONE,
    }
    return True, info


def prove_escape(order=24, order_J=4, tol_bits=120, max_steps=12000):
    t_start = time.time()

    # Exact initial enclosure at s = 0, t = 0:
    # u1 = sqrt(3), u2 = 0, w1 = 0, w2 = 0, h = -3, rho = (4/3, 4), v_rho = (0, 0).
    u1_lo = math.isqrt(3 << (2 * P))
    u1_hi = u1_lo + 1
    px_iv = fp_from_frac(4, 3)
    Y0 = [
        (u1_lo, u1_hi),
        (0, 0),
        (0, 0),
        (0, 0),
        (-3 * ONE, -3 * ONE),
        px_iv,
        (4 * ONE, 4 * ONE),
        (0, 0),
        (0, 0),
    ]

    yhat = [imid(y) for y in Y0]
    B = [[ONE if i == j else 0 for j in range(9)] for i in range(9)]
    r_iv = [(Y0[i][0] - yhat[i], Y0[i][1] - yhat[i]) for i in range(9)]

    t_iv = (0, 0)
    min_r23 = 1e9

    for step in range(1, max_steps + 1):
        # 1. Interval hull Y_n = yhat + B * r_iv
        Br = mat_vec_mul_pt_iv(B, r_iv)
        Y_n = [(yhat[i] + Br[i][0], yhat[i] + Br[i][1]) for i in range(9)]

        # Check escape & non-collision certificate once R > 13
        if Y_n[5][0] ** 2 + Y_n[6][0] ** 2 > (13 * ONE) ** 2 or Y_n[5][1] ** 2 + Y_n[6][1] ** 2 > (13 * ONE) ** 2:
            ok, info = check_escape(Y_n)
            if ok:
                elapsed = time.time() - t_start
                max_rad = max((y[1] - y[0]) for y in Y_n)
                rad_exp = max_rad.bit_length() - P if max_rad > 0 else -P
                print(
                    f"CERTIFIED ESCAPE at step={step - 1}, t in [{t_iv[0]/ONE:.6f}, {t_iv[1]/ONE:.6f}], "
                    f"min_r23_lo={min_r23:.3e}, max_rad~2^{rad_exp}, elapsed={elapsed:.2f}s",
                    file=sys.stderr,
                    flush=True,
                )
                print(f"Certificate: {info}", file=sys.stderr, flush=True)
                return True

        # 2. Point Taylor jet at yhat up to `order`
        yhat_iv = [(v, v) for v in yhat]
        Yhat_jet, _ = taylor_coeffs(yhat_iv, order)

        m1 = max(iabs_max(Yhat_jet[i][order]) for i in range(9))
        m2 = max(iabs_max(Yhat_jet[i][order - 1]) for i in range(9))
        h1 = 2.0 ** ((-tol_bits - (m1.bit_length() - P)) / order) if m1 > 0 else 1.0
        h2 = 2.0 ** ((-tol_bits - (m2.bit_length() - P)) / (order - 1)) if m2 > 0 else 1.0
        ds = max(1, int(0.65 * min(h1, h2) * ONE))

        # 3. Picard-Lindelof a priori rough enclosure Y_tilde for Y_n on [0, ds]
        Y_tilde = None
        for _ in range(12):
            cand = []
            for i in range(9):
                lo, hi = Y_n[i]
                for deg, coeff in ((1, Yhat_jet[i][1]), (2, Yhat_jet[i][2])):
                    ds_pow = ds if deg == 1 else ((ds * ds) >> P)
                    a0, a1 = coeff
                    d0 = (a0 * ds_pow) >> P if a0 < 0 else 0
                    d1 = -((-(a1 * ds_pow)) >> P) if a1 > 0 else 0
                    lo += d0
                    hi += d1
                w = hi - lo
                pad = (w >> 2) + (1 << (P - 40))
                cand.append((lo - pad, hi + pad))
            for _ in range(4):
                try:
                    f_cand = eval_f(cand)
                except ValueError:
                    break
                ok = True
                new_cand = []
                for i in range(9):
                    a0, a1 = f_cand[i]
                    d0 = (a0 * ds) >> P if a0 < 0 else 0
                    d1 = -((-(a1 * ds)) >> P) if a1 > 0 else 0
                    img = (Y_n[i][0] + d0, Y_n[i][1] + d1)
                    if not isubset(img, cand[i]):
                        ok = False
                        lo = img[0] if img[0] < cand[i][0] else cand[i][0]
                        hi = img[1] if img[1] > cand[i][1] else cand[i][1]
                        pad = ((hi - lo) >> 2) + (1 << (P - 40))
                        new_cand.append((lo - pad, hi + pad))
                    else:
                        new_cand.append(cand[i])
                if ok:
                    Y_tilde = cand
                    break
                cand = new_cand
            if Y_tilde is not None:
                break
            ds = ds >> 1
            if ds == 0:
                return False
        if Y_tilde is None:
            return False

        # Certify strictly positive 2-3 separation on the entire step
        Ru_tilde = iadd(isqr(Y_tilde[0]), isqr(Y_tilde[1]))
        if Ru_tilde[0] <= 0:
            return False
        if Ru_tilde[0] / ONE < min_r23:
            min_r23 = Ru_tilde[0] / ONE

        t_iv = iadd(t_iv, imul((ds, ds), Ru_tilde))

        # 4. High-order center enclosure phi_ds(yhat)
        Y_tilde_jet, aux_tilde = taylor_coeffs(Y_tilde, order + 1)
        ds_iv = (ds, ds)
        Z_n = []
        for i in range(9):
            val = imul(Y_tilde_jet[i][order + 1], ds_iv)
            for k in range(order, -1, -1):
                val = iadd(Yhat_jet[i][k], imul(val, ds_iv)) if k < order else iadd(Yhat_jet[i][k], val)
            Z_n.append(val)

        yhat_new = [imid(z) for z in Z_n]
        e_n = [(Z_n[i][0] - yhat_new[i], Z_n[i][1] - yhat_new[i]) for i in range(9)]

        # 5. Variational matrix enclosure M_n >= D phi_ds(Y_n) * B
        Y_n_jet, aux_Yn = taylor_coeffs(Y_n, order_J)
        A_Yn = jacobian_taylor(Y_n_jet, aux_Yn, order_J - 1)
        A_tilde = jacobian_taylor(Y_tilde_jet, aux_tilde, order_J)

        B_iv = [[(B[i][j], B[i][j]) for j in range(9)] for i in range(9)]
        A0_tilde = A_tilde[0]
        acc_lo = [[0] * 9 for _ in range(9)]
        acc_hi = [[0] * 9 for _ in range(9)]
        sparse_mat_mul_accum(A0_tilde, B_iv, acc_lo, acc_hi)
        W_tilde = [[None] * 9 for _ in range(9)]
        for i in range(9):
            for j in range(9):
                a0 = acc_lo[i][j] >> P
                a1 = -((-acc_hi[i][j]) >> P)
                d0 = (a0 * ds) >> P if a0 < 0 else 0
                d1 = -((-(a1 * ds)) >> P) if a1 > 0 else 0
                lo = B[i][j] + d0
                hi = B[i][j] + d1
                pad = ((hi - lo) >> 1) + (1 << (P - 40))
                W_tilde[i][j] = (lo - pad, hi + pad)

        ok = False
        for _ in range(6):
            acc_lo = [[0] * 9 for _ in range(9)]
            acc_hi = [[0] * 9 for _ in range(9)]
            sparse_mat_mul_accum(A0_tilde, W_tilde, acc_lo, acc_hi)
            ok = True
            for i in range(9):
                for j in range(9):
                    a0 = acc_lo[i][j] >> P
                    a1 = -((-acc_hi[i][j]) >> P)
                    d0 = (a0 * ds) >> P if a0 < 0 else 0
                    d1 = -((-(a1 * ds)) >> P) if a1 > 0 else 0
                    img = (B[i][j] + d0, B[i][j] + d1)
                    if not isubset(img, W_tilde[i][j]):
                        ok = False
                        lo = img[0] if img[0] < W_tilde[i][j][0] else W_tilde[i][j][0]
                        hi = img[1] if img[1] > W_tilde[i][j][1] else W_tilde[i][j][1]
                        pad = ((hi - lo) >> 1) + (1 << (P - 40))
                        W_tilde[i][j] = (lo - pad, hi + pad)
            if ok:
                break
        if not ok:
            return False

        W_jet = [B_iv]
        for k in range(order_J):
            acc_lo = [[0] * 9 for _ in range(9)]
            acc_hi = [[0] * 9 for _ in range(9)]
            for j in range(k + 1):
                sparse_mat_mul_accum(A_Yn[j], W_jet[k - j], acc_lo, acc_hi)
            k1 = k + 1
            Wk1 = [
                [((acc_lo[i][m] >> P) // k1, -((-(-((-acc_hi[i][m]) >> P))) // k1)) for m in range(9)]
                for i in range(9)
            ]
            W_jet.append(Wk1)

        W_rem = [W_tilde]
        for k in range(order_J + 1):
            acc_lo = [[0] * 9 for _ in range(9)]
            acc_hi = [[0] * 9 for _ in range(9)]
            for j in range(k + 1):
                sparse_mat_mul_accum(A_tilde[j], W_rem[k - j], acc_lo, acc_hi)
            k1 = k + 1
            Wk1 = [
                [((acc_lo[i][m] >> P) // k1, -((-(-((-acc_hi[i][m]) >> P))) // k1)) for m in range(9)]
                for i in range(9)
            ]
            W_rem.append(Wk1)

        M_n = [[None] * 9 for _ in range(9)]
        for i in range(9):
            for j in range(9):
                val = imul(W_rem[order_J + 1][i][j], ds_iv)
                for k in range(order_J, -1, -1):
                    val = iadd(W_jet[k][i][j], imul(val, ds_iv)) if k < order_J else iadd(W_jet[k][i][j], val)
                M_n[i][j] = val

        # 6. Lohner QR update
        B_new = qr_orth_matrix(M_n, r_iv)
        Binv = invert_near_orth(B_new)
        Binv_M = mat_mat_mul_iv(Binv, M_n)
        t1 = mat_vec_mul_iv(Binv_M, r_iv)
        t2 = mat_vec_mul_iv(Binv, e_n)
        r_new = [iadd(t1[i], t2[i]) for i in range(9)]

        yhat = yhat_new
        B = B_new
        r_iv = r_new

        if step % 500 == 0:
            max_rad = max((y[1] - y[0]) for y in Y_n)
            rad_exp = max_rad.bit_length() - P if max_rad > 0 else -P
            R_approx = math.hypot(yhat[5] / ONE, yhat[6] / ONE)
            print(
                f"step={step:4d} t>={t_iv[0]/ONE:6.2f} R={R_approx:5.2f} "
                f"min_r23={min_r23:.2e} rad~2^{rad_exp} ({time.time() - t_start:.1f}s)",
                file=sys.stderr,
                flush=True,
            )

    return False


def main():
    if prove_escape():
        print(json.dumps({"interval": ["1", "1"]}))
    else:
        print(json.dumps({"interval": ["0", "1"]}))


if __name__ == "__main__":
    main()

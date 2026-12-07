#!/usr/bin/env python3
"""Verified converse KAM for the Chirikov standard map.

The sine-table reduction, double-double operations, and degree-two Taylor
recurrences adapt futurum-dev's Apache-2.0 contribution, PR 219182 at
4fc262f24f97418c1194a9e6a1660e9e4d315bde. This version adds degree-three
Taylor terms, a triangular Jacobi frame, exact integer table verification,
dyadic geometry, and complete recursive partition verification. See README.
"""
import json
import sys
import time
from fractions import Fraction
import numpy as np

K_LO = Fraction(65209683, 67108864)
UPF = 1.0 + 2.0**-40  # rounds a short formula of nonnegative terms upwards
TINY = 1e-300  # absorbs underflow in such formulas
ET = 2.0**-50  # |S - sin c|, |C - cos c| for the float values S, C
EM = 2.0**-49  # |fl(k*S) - k sin c|, |fl(k*C) - k cos c|  (0<=k<=1)
ECEN = 2.0**-58  # error of one step of the centre orbit
ECEN0 = 2.0**-90  # same, component of the previous angle
G = 2.0**-48  # rounding of the coefficient updates
EABS = 2.0**-47  # absolute slack of O(1) signed expressions
CMAX = 3.2  # |centre angle| bound required by sincos
PMAX = 8.0  # |centre momentum| bound
TWO_PI = float.fromhex("0x1.921fb54442d18p+2")  # 2*pi rounded to nearest
TWO_PI_LO = float.fromhex("0x1.1a62633145c07p-52")  # 2*pi - TWO_PI, rounded
INV_2PI = 1.0 / TWO_PI

# heuristics: they decide when a box is given up and bisected, nothing else
NMAX = 40000  # give up after this many iterations
CHUNK = 16384  # boxes handled together

# ----------------------------------------------------------------------------
# Table of sin and cos at the points i/1024, |i| <= NTAB, as double-double
# ----------------------------------------------------------------------------
TAB_H = 1024.0
NTAB = 3328  # 3328/1024 = 3.25 > CMAX + 1/2048


def pi_bounds():
    """Exact rational Machin bounds, using two adjacent alternating partial sums."""

    def atan_inverse(d):
        value = Fraction()
        for j in range(56):
            value += Fraction((-1) ** j, (2 * j + 1) * d ** (2 * j + 1))
        return value, value + Fraction(1, 113 * d**113)

    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    return 16 * a - 4 * d, 16 * b - 4 * c


def build_table():
    """Integer enclosure of each sine and cosine, then a checked pair of doubles."""
    import math

    precision = 192
    unit = 1 << precision
    degree = 94
    if Fraction(13, 4) ** (degree + 1) / math.factorial(degree + 1) >= Fraction(
        1, unit
    ):
        raise ArithmeticError("Taylor tail")
    sr = np.zeros(2 * NTAB + 1)
    sl = sr.copy()
    cr = sr.copy()
    cl = sr.copy()

    def split(lower, upper):
        middle = Fraction(lower + upper, 2 * unit)
        high = float(middle)
        low = float(middle - Fraction(high))
        represented = Fraction(high) + Fraction(low)
        margin = Fraction(1, 2**106)
        if represented - margin > Fraction(
            lower, unit
        ) or represented + margin < Fraction(upper, unit):
            raise ArithmeticError("trigonometric representation")
        return high, low

    for i in range(NTAB + 1):
        a = b = unit
        lower = [0, 0]
        upper = [0, 0]
        for n in range(degree + 1):
            j = n % 2
            if n % 4 < 2:
                lower[j] += a
                upper[j] += b
            else:
                lower[j] -= b
                upper[j] -= a
            denominator = 1024 * (n + 1)
            a = (a * i) // denominator
            b = (b * i + denominator - 1) // denominator
        for lo, hi, table, small, odd in (
            (lower[0], upper[0], cr, cl, False),
            (lower[1], upper[1], sr, sl, True),
        ):
            high, low = split(lo - 1, hi + 1)
            table[NTAB + i] = high
            small[NTAB + i] = low
            table[NTAB - i] = -high if odd else high
            small[NTAB - i] = -low if odd else low
    if (
        min(np.abs(sr[sr != 0])) <= 2.0**-20
        or np.max(np.abs(sr)) > 1
        or np.max(np.abs(cr)) > 1
    ):
        raise ArithmeticError("table high words")
    if np.max(np.abs(sl)) > 2.0**-53 or np.max(np.abs(cl)) > 2.0**-53:
        raise ArithmeticError("table low words")
    # sin(0)=0 and cos(0)=1 exactly; set the exact values explicitly.
    sr[NTAB] = sl[NTAB] = cl[NTAB] = 0.0
    cr[NTAB] = 1.0
    lower_pi, upper_pi = pi_bounds()
    twopi = Fraction(TWO_PI) + Fraction(TWO_PI_LO)
    if not (
        twopi - Fraction(1, 2**100)
        < 2 * lower_pi
        <= 2 * upper_pi
        < twopi + Fraction(1, 2**100)
        and upper_pi < Fraction(22, 7)
        and abs(TWO_PI_LO) < 2.0**-51
    ):
        raise ArithmeticError("circle constants")
    return sr, sl, cr, cl


TSH, TSL, TCH, TCL = build_table()


def sincos(ch, cl):
    """For c = ch + cl with |ch| <= CMAX, |cl| <= 2^-51 return (sh, sL, S, C):
    |sh + sL - sin c| <= 2^-60 (sh, sL floats, real sum), and floats S, C with
    |S - sin c| <= ET, |C - cos c| <= ET.  Proof: README, "Sine and cosine"."""
    fi = np.rint(ch * TAB_H)
    i = fi.astype(np.int64) + NTAB
    dh = ch - fi / TAB_H  # exact
    d2 = dh * dh
    d3 = d2 * dh
    sdl = cl - d3 * (1.0 / 6.0) + d3 * d2 * (1.0 / 120.0)  # sin(delta) = dh + sdl
    q = (
        -0.5 * d2 - dh * cl + d2 * d2 * (1.0 / 24.0) - d2 * d2 * d2 * (1.0 / 720.0)
    )  # cos(delta) = 1 + q
    sth = TSH[i]
    stl = TSL[i]
    cth = TCH[i]
    ctl = TCL[i]
    sL = stl + sth * q + cth * dh + cth * sdl + ctl * dh
    S = sth + sL
    C = cth + (cth * q - sth * (dh + sdl))
    return sth, sL, S, C


def require(cond, what):
    """A hypothesis of the proof: stop without printing an interval if it fails
    (an explicit test, so that it is not removed by python -O)."""
    if not cond:
        sys.stderr.write("run.py: check failed: %s\n" % what)
        sys.exit(1)


def two_sum(a, b):
    """s + e = a + b exactly (Knuth)."""
    s = a + b
    bb = s - a
    e = (a - (s - bb)) + (b - bb)
    return s, e


def two_prod(a, b):
    """p + e = a * b exactly (Dekker/Veltkamp), barring over/underflow."""
    p = a * b
    t = 134217729.0 * a
    ah = t - (t - a)
    al = a - ah
    t = 134217729.0 * b
    bh = t - (t - b)
    bl = b - bh
    e = ((ah * bh - p) + ah * bl + al * bh) + al * bl
    return p, e


def check_arithmetic():
    """Start-up test of the floating-point environment assumed in README
    section 4: binary64, round to nearest even, no extended precision, no fused
    multiply-add, and exactness of two_sum / two_prod (against Fraction).  All
    probes use NumPy float64 arrays, like the proof."""
    one = np.ones(64)
    require(np.all(one + 2.0**-53 == 1.0), "1 + 2^-53 rounds to 1 (ties to even)")
    require(
        np.all((one + 2.0**-52) + 2.0**-53 == 1.0 + 2.0**-51),
        "tie rounds to even upwards",
    )
    require(
        np.all(one + (2.0**-53 + 2.0**-105) == 1.0 + 2.0**-52),
        "no double rounding (extended precision)",
    )
    require(
        np.all(one - 2.0**-54 == 1.0 - 2.0**-54)
        and np.all(one - 2.0**-55 == 1.0),
        "rounding below 1",
    )
    a = one + 2.0**-27
    require(np.all(a * a - (1.0 + 2.0**-26) == 0.0), "no fused multiply-add")
    require(
        np.all((one * 3.0) / 3.0 == 1.0) and np.all(one / 3.0 == float(Fraction(1, 3))),
        "division",
    )
    rng = np.random.default_rng(12345)
    n = 300
    x = rng.uniform(-1, 1, n) * 2.0 ** rng.integers(-60, 4, n)
    y = rng.uniform(-1, 1, n) * 2.0 ** rng.integers(-60, 4, n)
    x[:4] = [1.0, 2.0**-30, 0.9718, 3.0]
    y[:4] = [2.0**-53, -1.0, -8.9e-6, 0.0]
    s, e = two_sum(x, y)
    p, f = two_prod(x, y)
    for j in range(n):
        fx, fy = Fraction(float(x[j])), Fraction(float(y[j]))
        require(
            Fraction(float(s[j])) + Fraction(float(e[j])) == fx + fy, "two_sum exact"
        )
        require(
            Fraction(float(p[j])) + Fraction(float(f[j])) == fx * fy, "two_prod exact"
        )
        require(
            float(s[j]) == float(x[j]) + float(y[j])
            and float(p[j]) == float(x[j]) * float(y[j]),
            "NumPy and Python floats agree",
        )


def prove_rectangles(k, d, pc, w, ell, pc_low):
    """Enclose X and U through the first strict sign obstruction on each rectangle.

    Linear coefficients a,b multiply s,t. Quadratic coefficients f,g,h multiply
    s^2, s*t, t^2. Cubic coefficients t,v,y,j multiply s^3, s^2*t, s*t^2,
    t^3. The leading u denotes the Jacobi solution. A trailing 0, 1, or 2
    denotes the previous, current, or next time.
    """
    N = k.size
    killed_out = np.zeros(N, dtype=bool)
    nkill_out = np.zeros(N, dtype=np.int64)
    idx = np.arange(N)
    z = np.zeros(N)
    # centre orbit in double-double: angle c1 + cl, momentum pm + pml
    c1 = pc.copy()
    pm = pc.copy()
    cl = pc_low.copy()
    pml = cl.copy()
    # Taylor coefficients of x_{n-1} (a0 b0; f0 g0 h0) and of x_n (a1 ...)
    a0 = z.copy()
    b0 = z.copy()
    f0 = z.copy()
    g0 = z.copy()
    h0 = z.copy()
    a1 = w.copy()
    b1 = ell.copy()
    f1 = z.copy()
    g1 = z.copy()
    h1 = z.copy()
    t0, v0, y0, j0 = z.copy(), z.copy(), z.copy(), z.copy()
    t1, v1, y1, j1 = z.copy(), z.copy(), z.copy(), z.copy()
    ut0, uv0, uy0, uj0 = z.copy(), z.copy(), z.copy(), z.copy()
    ut1, uv1, uy1, uj1 = z.copy(), z.copy(), z.copy(), z.copy()
    # Taylor coefficients of u at the previous and current times.
    uc0 = np.ones(N)
    ua0 = z.copy()
    ub0 = z.copy()
    uf0 = z.copy()
    ug0 = z.copy()
    uh0 = z.copy()
    uc1 = 1.0 - 0.5 * k
    ua1 = z.copy()
    ub1 = -0.5 * d
    uf1 = z.copy()
    ug1 = z.copy()
    uh1 = z.copy()
    qframe = z.copy()
    rho1 = np.full(N, 2.0**-93)
    rho2 = z.copy()
    sig1 = np.full(N, 2.0**-50)
    sig2 = z.copy()
    Rprev = z.copy()
    Uprev = np.ones(N)
    active = np.ones(N, dtype=bool)
    steps = 0
    for n in range(1, NMAX + 1):
        steps += idx.size
        valid = (np.abs(c1) <= CMAX) & (np.abs(pm) <= PMAX)
        c1 = np.where(valid, c1, 0.0)  # keeps the table index in range
        sth, sL, S, C = sincos(c1, cl)
        aS = np.abs(S) + ET
        aC = np.abs(C) + ET
        e = rho1
        eu = sig1
        RL = (np.abs(a1) + np.abs(b1)) * UPF
        RQ = (np.abs(f1) + np.abs(g1) + np.abs(h1)) * UPF
        RH = (np.abs(t1) + np.abs(v1) + np.abs(y1) + np.abs(j1)) * UPF
        R = (RL + RQ + RH + e) * UPF  # |x_n - centre|

        kS = k * S
        kC = k * C
        dS = d * S
        dC = d * C
        akS = np.abs(kS) + EM
        m2 = 2.0 - kC
        nonlinear = RQ + RH + e
        qe = nonlinear * (R + RL)
        square_tail = 2.0 * RL * (RH + e) + nonlinear * nonlinear
        cube_tail = nonlinear * (R * R + R * RL + RL * RL)
        RR4 = R * R * R * R * (1.0 / 24.0)
        R3 = R * R * R * (1.0 / 6.0)
        # ---- centre orbit: pm' = pm - k sin c, c' = c + pm' - 2 pi j --------
        p, pe = two_prod(k, sth)
        qh, qerr = two_sum(pm, -p)
        pm2, pml2 = two_sum(qh, (pml + qerr) - (pe + k * sL))
        sh2, se = two_sum(c1, pm2)
        jj = np.rint(sh2 * INV_2PI)
        valid &= np.abs(jj) <= 2.0
        c2, cl2 = two_sum(sh2 - jj * TWO_PI, (cl + pml2 + se) - jj * TWO_PI_LO)
        # ---- x step ---------------------------------------------------------
        a2 = m2 * a1 - a0
        b2 = m2 * b1 - b0 - dS
        hk = 0.5 * kS
        f2 = m2 * f1 - f0 + hk * a1 * a1
        g2 = m2 * g1 - g0 + kS * a1 * b1 - dC * a1
        h2 = m2 * h1 - h0 + hk * b1 * b1 - dC * b1
        # Coefficients of L*Q, L^3/6, and kappa*L^2/2.
        lq0 = a1 * f1
        lq1 = a1 * g1 + b1 * f1
        lq2 = a1 * h1 + b1 * g1
        lq3 = b1 * h1
        aa = a1 * a1
        ab = a1 * b1
        bb = b1 * b1
        lt0 = aa * a1 * (1.0 / 6.0)
        lt1 = 0.5 * aa * b1
        lt2 = 0.5 * a1 * bb
        lt3 = bb * b1 * (1.0 / 6.0)
        t2 = m2 * t1 - t0 + kS * lq0 + kC * lt0
        v2 = m2 * v1 - v0 + kS * lq1 + kC * lt1 - dC * f1 + 0.5 * dS * aa
        y2 = m2 * y1 - y0 + kS * lq2 + kC * lt2 - dC * g1 + dS * ab
        j2 = m2 * j1 - j0 + kS * lq3 + kC * lt3 - dC * h1 + 0.5 * dS * bb
        zx = (
            0.5 * akS * square_tail
            + (np.abs(kC) + EM) * cube_tail * (1.0 / 6.0)
            + RR4
            + d * (aC * (RH + e) + 0.5 * aS * qe + R3)
            + 2 * EM * (d + 3 * R + R * R)
            + ECEN
            + 4 * G * (d + 4 * (R + Rprev) + R * R)
        ) * UPF
        # ---- g = 2 - K cos x_n ----------------------------------------------
        g1s = kS * a1
        g1k = kS * b1 - dC
        hc = 0.5 * kC
        g2ss = kS * f1 + hc * a1 * a1
        g2sk = kS * g1 + kC * a1 * b1 + dS * a1
        g2kk = kS * h1 + hc * b1 * b1 + dS * b1
        c30 = kS * t1 + kC * lq0 - kS * lt0
        c21 = kS * v1 + kC * lq1 - kS * lt1 + dS * f1 + 0.5 * dC * aa
        c12 = kS * y1 + kC * lq2 - kS * lt2 + dS * g1 + dC * ab
        c03 = kS * j1 + kC * lq3 - kS * lt3 + dS * h1 + 0.5 * dC * bb
        eg = (
            akS * e
            + 0.5 * aC * square_tail
            + akS * cube_tail * (1.0 / 6.0)
            + RR4
            + d * (aS * (RH + e) + 0.5 * aC * qe + R3)
            + 4 * EM * (2 + d + 2 * R + R * R)
        ) * UPF
        G3 = (np.abs(c30) + np.abs(c21) + np.abs(c12) + np.abs(c03)) * UPF
        G1 = (np.abs(g1s) + np.abs(g1k)) * UPF
        G2 = (np.abs(g2ss) + np.abs(g2sk) + np.abs(g2kk)) * UPF
        UL = (np.abs(ua1) + np.abs(ub1)) * UPF
        UQ = (np.abs(uf1) + np.abs(ug1) + np.abs(uh1)) * UPF
        UH = (np.abs(ut1) + np.abs(uv1) + np.abs(uy1) + np.abs(uj1)) * UPF
        Uall = (np.abs(uc1) + UL + UQ + UH) * UPF
        # ---- u step ---------------------------------------------------------
        uc2 = m2 * uc1 - uc0
        ua2 = m2 * ua1 + g1s * uc1 - ua0
        ub2 = m2 * ub1 + g1k * uc1 - ub0
        uf2 = m2 * uf1 + g1s * ua1 + g2ss * uc1 - uf0
        ug2 = m2 * ug1 + g1s * ub1 + g1k * ua1 + g2sk * uc1 - ug0
        uh2 = m2 * uh1 + g1k * ub1 + g2kk * uc1 - uh0
        ut2 = m2 * ut1 - ut0 + g1s * uf1 + g2ss * ua1 + c30 * uc1
        uv2 = (
            m2 * uv1 - uv0 + g1s * ug1 + g1k * uf1 + g2ss * ub1 + g2sk * ua1 + c21 * uc1
        )
        uy2 = (
            m2 * uy1 - uy0 + g1s * uh1 + g1k * ug1 + g2sk * ub1 + g2kk * ua1 + c12 * uc1
        )
        uj2 = m2 * uj1 - uj0 + g1k * uh1 + g2kk * ub1 + c03 * uc1
        zu = (
            (G1 + G2 + G3 + eg) * eu
            + eg * Uall
            + G1 * UH
            + G2 * (UQ + UH)
            + G3 * (UL + UQ + UH)
            + 4 * G * ((3.5 + G1 + G2 + G3) * Uall + Uprev)
            + TINY
        ) * UPF
        # Coordinates (e_n, t_n), where t_n = qframe*e_n-e_(n-1).
        # The inverse is exact symbolically because this frame has determinant -1.
        pivot = m2 - qframe
        newq = np.copysign(1.0 / np.maximum(np.abs(pivot), 0.25), pivot)
        absq = np.abs(newq)
        absp = np.abs(pivot) + EABS
        residual = np.abs(newq * pivot - 1.0) + 2.0**-46
        nrho1 = (absp * rho1 + rho2 + zx + TINY) * UPF
        nrho2 = (residual * rho1 + absq * (rho2 + zx) + ECEN0 + TINY) * UPF
        nsig1 = (absp * sig1 + sig2 + zu + TINY) * UPF
        nsig2 = (residual * sig1 + absq * (sig2 + zu) + TINY) * UPF

        # Only a negative centre can have negative upper enclosure. All
        # earlier hypotheses must hold on every rectangle still being tested.
        valid &= R <= 0.5
        require(np.all(valid | ~active), "orbit enclosure remains in its proven range")
        candidates = np.flatnonzero(active & (uc2 < 0.0))
        if candidates.size:
            v = candidates
            L = np.abs(ua2[v]) + np.abs(ub2[v])
            Q = np.maximum(uf2[v], 0.0) + np.abs(ug2[v]) + np.maximum(uh2[v], 0.0)
            H = np.abs(ut2[v]) + np.abs(uv2[v]) + np.abs(uy2[v]) + np.abs(uj2[v])
            norm = (
                np.abs(uc2[v])
                + L
                + np.abs(uf2[v])
                + np.abs(ug2[v])
                + np.abs(uh2[v])
                + H
            ) * UPF
            spread = (L + Q + H + nsig1[v] + G * norm + TINY) * UPF
            good = uc2[v] + spread < -G * (np.abs(uc2[v]) + spread)
            hits = v[good]
            killed_out[idx[hits]] = True
            nkill_out[idx[hits]] = n
            active[hits] = False
        # shift n -> n + 1
        a0, b0, f0, g0, h0 = a1, b1, f1, g1, h1
        t0, v0, y0, j0, t1, v1, y1, j1 = t1, v1, y1, j1, t2, v2, y2, j2
        ut0, uv0, uy0, uj0, ut1, uv1, uy1, uj1 = ut1, uv1, uy1, uj1, ut2, uv2, uy2, uj2
        c1, cl, pm, pml = c2, cl2, pm2, pml2
        a1, b1, f1, g1, h1 = a2, b2, f2, g2, h2
        uc0, ua0, ub0, uf0, ug0, uh0 = uc1, ua1, ub1, uf1, ug1, uh1
        uc1, ua1, ub1, uf1, ug1, uh1 = uc2, ua2, ub2, uf2, ug2, uh2
        qframe, rho1, rho2, sig1, sig2 = newq, nrho1, nrho2, nsig1, nsig2
        Rprev = R
        Uprev = Uall
        if n % 32 == 0 and not active.all():
            keep = active
            active = np.ones(int(keep.sum()), dtype=bool)
            idx = idx[keep]
            if idx.size == 0:
                break
            (
                k,
                d,
                c1,
                cl,
                pm,
                pml,
                a0,
                b0,
                f0,
                g0,
                h0,
                a1,
                b1,
                f1,
                g1,
                h1,
                uc0,
                ua0,
                ub0,
                uf0,
                ug0,
                uh0,
                uc1,
                ua1,
                ub1,
                uf1,
                ug1,
                uh1,
                qframe,
                rho1,
                rho2,
                sig1,
                sig2,
                Rprev,
                Uprev,
                t0,
                v0,
                y0,
                j0,
                t1,
                v1,
                y1,
                j1,
                ut0,
                uv0,
                uy0,
                uj0,
                ut1,
                uv1,
                uy1,
                uj1,
            ) = [
                v[keep]
                for v in (
                    k,
                    d,
                    c1,
                    cl,
                    pm,
                    pml,
                    a0,
                    b0,
                    f0,
                    g0,
                    h0,
                    a1,
                    b1,
                    f1,
                    g1,
                    h1,
                    uc0,
                    ua0,
                    ub0,
                    uf0,
                    ug0,
                    uh0,
                    uc1,
                    ua1,
                    ub1,
                    uf1,
                    ug1,
                    uh1,
                    qframe,
                    rho1,
                    rho2,
                    sig1,
                    sig2,
                    Rprev,
                    Uprev,
                    t0,
                    v0,
                    y0,
                    j0,
                    t1,
                    v1,
                    y1,
                    j1,
                    ut0,
                    uv0,
                    uy0,
                    uj0,
                    ut1,
                    uv1,
                    uy1,
                    uj1,
                )
            ]
    return killed_out, steps, nkill_out


# ----------------------------------------------------------------------------
def unpack_topology(block, size):
    z = np.frombuffer(block, dtype=np.uint8)
    require(z.size == (size + 3) // 4, "tree frontier length")
    a = np.empty(4 * z.size, dtype=np.uint8)
    for shift in range(4):
        a[shift::4] = (z >> (2 * shift)) & 3
    require(not np.any(a[:size] == 3) and not np.any(a[size:]), "tree symbols")
    return a[:size] == 0, a[:size] == 1


# Untrusted two-bit tree labels, packed four per byte.
TREE = (
    "c-ri}PfzR2_Xjq1lgQVVsszPRg1Rsk7y0^CBq&C}D!#I<m{p*01d+P!vKlNvzFq+$DX=mwpuyX!FQV_D%Wk^sy6b+<I05c`p"
    "6B=dwW`!gUkrrAe`e0#&pBs2p8R+F>}&hl{y*Jvrmx>QrHYq-K2_+|-`DoF{kv^?zJ6C0a1nUQKW)6M{=T-a?JJmk1(UDsYx"
    "@c&U)$IA6->Uiuk9<Cd~ILbS1|e7zP7Jm^0j?!U%}*S``W&O$(O{wwy$9F6->UiukCMwiTYbGVPC=IYx~;%*i5GW7EJVi5lm"
    "F`OJ-l&zw!1jgNY;m)GtYWZU4qK%D)UIYW4TEeQp1~oA}QKldtV-`#0YBS1|e7zPA5Yg2~rl@YnY59!%K34kll6`r7`@gNgn"
    "h2NUfpn0#&j_Q6E|7r`WDU%}*S`?n7!<RZ?098A8puk9<Cu>Ak0!&n_f`f;fhDa(`6N-Y)iW@e@_M>vUX{og!T(n0LaY>R7U"
    "nVJc`;$P{QrbacIDNu>=JkjxD(MOGOQH4{%xLt}wvsi&V)k;}fWKL?TX6BS==s$7LsSb+jV6M_$E79qbCGe`7S}qEeB?ZXTb"
    "O!|3BBd9+(@L#^GyLgHSLk+^Zi-CR%7P`O&Hw46MSn?Jrd(tiN57fS@uQ--JS~`A*etVkZe{8p9}9e3{i)TTg)2<c(k#nXGi"
    "I5It=XVAgJ>)V$8`4Bj~YHERwn<@f|=Rq2iMaNByVad7%LnV)G@QP*x!8o^ADm(Ah9fE7H68NssATw$oc!9+{snJG->Me&RP"
    "Adel%g`OqY=$x18eRS7=U><rWU+wxy=r$~Ex($3Gq2^Hfdszx~ln%d}Fir6&8_F|Lw7=pL72v(&$Kt(S>lum_ci)G0Dyl^_3"
    "7+se{RcFq0|5UvaU`!6p1>_z(f<~UiYb5kqq48KY4*zcQDW(6He<ZsEur;R5nY}iWIFIlFgj%BK!el6P4&$yDUwz8yN)m(O2"
    "*k$>-S6h_pUb8|go%GX2vl&#)<f|9#(Ngt)Mbj%9i>gzL9G(7`y8NgmQk(CrR3}*}xeiYu(baz2&KxEWCAnJ44enQFX<6;H$"
    "}+pp)~%?LBrQo<NpDJCeKb{3mg@SXM61p!bot-ZS;e!igE`rKYT8_O<>*Y5R<WvevCk^l|3XGsmJm^y(kb{W@K2tR6HZZIm2"
    "7A~KH-;Iz$?UDu4-o?FMFTH&K;GmrsJzdu>tnv#keFds=d1GL&~n|Bd;146$z_8lJ}iOMczuhDl^woldY*WMP5^FD;}2b7e7"
    "h*@^|tjwa@Dl-;d}FWO1izA#c2Q{Q4oC>e?D(_wPJkRJ$Fv;#+Q2O86TEx;(*I(Wxpc3brI4#hL=z>=h3m6jX<KUUgL+O5Z7"
    "1zEdE+E5C;{bV044&-q&Qb5?1B%a;0YRbMt^g_QXw_KB6`-$&DHjIVg%4S8Zg?dI<SA+24!)00=`qEy08WSgvyKP9J~8kc*x"
    "Y^B5HWxV2WRFMWba8bQub{G4k;Bv6QS622?QJpJ{ze#y2L_;Qtmi*;wCD4AoVxLznkwBUxD4V4!a*;w(U13<0M9W{_EtdjcL"
    "$-l#>U4Oe<~K=RS{XLpjb-yk)B-M1*vjudM8p*#rBY{A0#v@OZ3Wy*?~oLC8Iz5WjVYW?%Bn-V)Pz(de%D$q<;U{FI7=zo8p"
    "}I)?MtZ_@7|bIGMTIlLa9}sPs{SLx|)>p?n00QH8Q|X(?R$&d8(<lrXh7vO_OuHBF>$&ft1J`8fnmVqEQKG4wJ8JW+J%)hx3"
    "XX0cBj5<%=|-O;bw1>C~E^&mm%-Wi#mhP5KW=>Nh2+b0M#GB(J8DOA8}nr9suq8VL{AhB&pNW#x2Xb*)Yk5{jg=B9Rj<Z{?9"
    "Zb*@yxoDX=V$EDOVb=Q~8bQnj+-4zx*Nn^My>1xs?K5R%<6h_43vZKNOh&Ra-VuwoUOre|zGvg{kNycB9W^>bIrWB_tW2vd;"
    "_&Zix-#lnh8XxG|Y%(E@1|lf?XkAJtUvWpL>8rgYVd!sCVS;>>jxv`Nk`eEL_oK<m{N^N&(|7c&y-1GUs)pxgb-Q5182a5L>"
    "0v)SM3s`9$j)CY^*|^<furlbyW3_;`?WGh-l(z4O6fFD(*H<wZIX01n?%E>)*<x!D!Q!NpHv)Ij^6^|owigbjEDHTUlXn$OA"
    "hBM%ndlPsZkQ0<7D#Z22u>_5RAzVsk?VKCa;GY8~=wQalkBcO=MQ0*+}InaM-yniW3t_XbGLc?M<7hRM2N|3L*>XnVKVaM}n"
    "B{Pwy7(^JjMywzjxAsQE$~95lmn5Yl-j%eashY{>UbA+7$B-sg1%VkCkGIek8oI_^q?17W_rfB=-PzLv1(in8-Y5^B*w{wPu"
    "CSt?qJ(~ydUuXie^L?^hU0kJhMBp6C$1Cr*-fXVjR6A?78%P5DVIQ{Us4W@R$lmVu8wV{xfLQSukQi&-v^ud()U`iZGo2i(Z"
    "|Hf2vRCW4^DNbE>BrhAEn5r>py)@ABnW>|jcc!jCGgbBd2U9MAk*Ju`hfppOyIjS8C+(%FnxN+B*_!GwvxACAO?!4~YbmTka"
    "CN_6sFY3{I#M`x(m(>JrauH<XFiF|FKo)8OP-h%R|+^Wzvs!i^hHIdn<?WvIr2n+Dmgjtq8>1m=J02KcsK5|1LcV+8*GEuhH"
    "jgkn$MMO&xz|(=|M1_8ixq4pnx%HSo%p9bqYAc`^Fpj$|jpU(N%OQzarOslrG(00f>YFosA8*UIm111-F&VNZ<{&Ns;}n+$8"
    "zERR_^g&iFMowMqG5<C*-By#JI4SW`G$^`bzPEI+<$_nQYw%loM)+w}{zw$Jw2M%VCIKDb^vuR@BIW{iF}WVdL4BC4q7un7>"
    "7N#Zx9t$}9fSLO0j5UQ;EUJ=?LmT{Tq8$c9}3$CTC6y$aIof9yfYE5#rIide^g$54m<J?_pib99py<T;~@+}asrm(q^l}@zq"
    "#(z&B;UK{WZc`>@mU(Uos-;mLr%9n_1VtttN%btvg^eUxI4JoXRBYDANV;S4st`v>ZJBxUURY^`s#=<Zc36>QoWl;;nLmDhT"
    "|A7AcNmWrquG&|8J+F#%v;najlk>Iz2G1YqoCbFj3>f3Wp<M*N`6J=Ge3ur;TVwWCQ_T{a^8L`Un`sj`!!KYr`>~McCV{E<A"
    "`+KAYGNxzc=ZkXNWQ<bw9$q20=@a5%aBVK}lR6NV9`G6OQi@0WyN-*uQrJ;}okD<|p1AO`0`@J41;&zz8l0{M=cSEE|Y3r;A"
    "{@ltp{rZyq|c-OB}IJO0myv!}<fdwtD@fzj{zuF@GA-xpCFcteRWxDr6pg%Q;9O&N0P#B84+V_uWC?LEtYQ@tSINU&-S*33x"
    "CaAgf9CJM?;=D29k1i({zEq$mS>`D27)IEx51eLFJ>JeKrC1eNi)=gJJ9yR?|9x4QpN)sV-t&IlRsO;=Xwg6B@&UMQ8V|57v"
    "Tz%`mpxc=&(Q{!UT5Al3s1q{rA4!=owY+DiiIvNm4V9~^H`rrh75%(W3*8oGNe{`GbQQK&t<*Jj6Q>B2=ImY-KWx>}w0nd@y"
    "@tFmWvF^B3bNWNBj>7cG&9ejJzJ%LEhONkndfkeuB9{GGE-!X2$?e1u7<*K3ODlt$d&;u;iPj=m~g%+P@O(SoDDl8uQ6C|U4"
    "P@vXn0qzxjnV_qt$EnSkUP88#js{P5r<(0xt->b11e+;72+o_s$6tbOafVuutuGDV(WdgUv_e!%Lh$5fURE8f{bh6DBhvcm^"
    "3K)Q~IGPM6R^ZBYC|o4g@y2%1`58@Pc_zf>KZvSwEz+7rFhajA5T2CN<=$o6%92;+y=DYg%)Hs+MxH@j6T^HgrWP;eu+>e6w"
    "O(7vJaw+dwm|HvH<@97xpYe;-=>Z7~Cb*xR9IqbAz#q+{`<6zhrHu?*<F&a!+(CGyRks1U(wR|zCSS9<CWD0tt!qjByPrQm6"
    "+q@&wd?89m5;Ew+5I>QM6Ud7vGJ|fANpeL}YD+F<R=h#iYHUxc3CdDrsH!zqj7WcKps=Kz8CQdZN>zM=osI~NpsJ>9BS-s9T"
    "*+Q5xZWc<PTr{Nias1aU#T6qyfTK3R~$o0@IR1~B$)~yN!5a<dO>4aNoukSrf!o-7f$w^ntD+lZmQqR38FMli_$uS=M-fowA"
    "9Y=$B_h5CU0r%2WP(!#7!JsU3kU5nVh10b)nc#N~hqOiRcfn(17A8V!uki(ivd+ytETjwbRo1p_!F?s2MfL?Nm64X%^fv6IO"
    "7#iKId2(y<v`h@%Ca)O)XCs|zjdq}0@3zV9_yI~vEg!HXZY7YDP0*=XR_m3HLEd%<klUOdEGhHvy^Z{ZsYhTXj%!EmJ9xxs!"
    "oybb*DVavFAxDH=lmArtZK9aSz6yAY!8-Vq010@as@Q6*CREtQ^Wc?{Sg@rB3IZo99tuCQxi<C*IwmDR|OBveyxW=5f@|G?~"
    "K!O4E5jAp^2QoZ`Nb4xsAV?KQ@y^-H83HG0cqKZTZOU4ZCv^5`TuFa}$AMkS^It)m!^ZWz^I9Igm7Nxojoir5j};9Y4Ti)S3"
    "8V`e;BJSq%X;OmlB+vOR_P*x9aNV!xHJ7ZaC>YtJzgAyi)HNjI}h!JS2wn6qp7#(#lNltf402zM=@Kv!AUq&u{(bDTZ4MP6K"
    "qA+LFh&C(jU%tj~2@Y&no_4%r!P9esYR~RIUujF+6ydB5_IOo|4z!sEP%}M9(I1%s%8%UomvqVnXsmt|%EIzbeUH5bTbiymx"
    "lyi|Bdrs<3y}4n~wJA^AD#QX1$yBUpFYIG08HCc?*LK_LkB{?V{%1V~w5(@+j^?sIu0NaO-nII_!4A#t?(&K1a17?}`V2FHD"
    ">NmoGfY?^#h6sh@IBrKu)Bhv)kpx`N|F~40Hx@G=C>b=Ei!gTF{vi3=C75cXmHF;BuNv>*4>=xfFK?f4&+X+h+iQN?(O_ycL"
    "UJJUxfq%N?l;o*=J4-dB5|;JDvf$3FYFN`vt&xe{qzjTvz2V?Md3~x@4Xe&}s-)j7>}PECES#3x7Jp004^xp^YN=8EXt7jFS"
    "NDL;YRr=hb+BXQ-0Y&%RFiwIAr^M&)=$Z%33KQ}{tX@5m!@8$4m49Xy&Bj}(#*7|WlsO7VJbw;b;DfM62(H34RhB{lXG3pjD"
    "6rt_QD(52~&Ti>iMC)!xqO+E>nz!UqA2;jmS{k)^<Ji18s49?6KOY>3V~ocb*%xM*bii>;;!+8yoe$Z`7mj!|R|uyl%(FqKS"
    "(C;OFSN9=Ci0yQXd&BG!bS=LNVnFkTQ7C~T@^WL(K9qMXCFPFsMCO^VO>%K`P9gx_Rt%@Rg=Orwz&Oi9ZdXzzL53KA=wQX_;"
    "Q*36YByw!D%t41=JLNj#)k}CofiUM`SHU#?(lp|VRUl<ez1FuQ1_`9QMhul!7NIO9nR}|6^loTZVNKoY95L!Q?X#G}7m{LIR"
    "xx%Rw&=_U@gCKb4k*}zuoTQ7~k*))(nfWHWlM%npLu&g;vPtMx(Fb}#pL_H8tsjr~TmAlEJCMQ;-M&|g28iLiu|MuGrCl5O5"
    "WF9Rjc5PHxb}kM$BTWX`Q06aKU&jPy|wK|?)M93^l#hk=^!$UZ_sPxf%o7t@O`k2aO|%5DmgsSS+NfC*io$#AC1&W*-!@K2p"
    "LELA>DVrg#zWSTOsKrgjcA=S?v_6L(qU$-`URh)@;*I?;NN^c0gKHPY1CJ+Jc~6!;A6RWVq~FCuMWw)B{S$Y*0lyP)XTGu$e"
    "j8%m{nu6F9;}=_qu=>~s_a;*;)(x;_zvB;o@9?8>wl<v0Ss6jDpX<^{pw%1)n%zPUFdu;m%I)U2>_!K_r{c9tT7Gn))cFejt"
    "1tm%11pK|y%>Ott;ru9s?>fkTaxn=8(1Sn$;*!9~ZavCutpc7|_Q*_TQM?Y-Z$okku&3v5~IDA-R_fGNrLzE}m=q*)+#n6~e"
    "z0u7+`6;syHt|2_s!ez4XjID4?4+=3I^byoZIs{2H_K_E1aS@@^DJwf7DcX|t8~vxL8SXNFS5fS-V``oW-XOd-cEzQ7H6tzY"
    "OJUdcQj~o)mml#C>?BO+p1no29x(UbFOJQ0qI4S^sBOhoxJUcSI45ENQ?Tn_j2u5(p)d~!rvZoSfE;c&FnMyPnSS5XEda*^T"
    "aacCx@~lj-rLSP;FC^K)DoxMV8y@d4<G~Trw}yLmECzZ+Ap-Qfpj;#uX{-eqP**VuOYc>G10bv)$Nhy%@tVXr5mho-sK7v9}"
    "zb{T%l1FLw^yyRZ{<Pkz+hFupTxf_lAe`0c^@>)87l`L*ND<F?@)^?KbC5BS%<3r6UqzC3Y{9=2Pf@#D|YK`-ha1wqq*nKPw"
    "!meqrY=^%aS)%~Bh$EShfpDMH9u5;WV=aI%e--1i+KO>ELl|{`BB0j2DxWiHRS{CCd2KMMsjUmyae42IN=C71RiOX{Hl*v+c"
    "-mglX-RCj}zm#(CAu!LWpp<DGPN|yCH`uTXr(%cC<pZS+`FC;~#aHe-lU7*oZeGMWRqqlJ>l{fJ8zP~Y$chK)$W6He=bRt+B"
    "?=#XP&XzZAqvneylMx{7K#ASl#~!W<8pnY#wB_1)*HHxhAAFF9#Cj58$y9?Q_Jj>MABgA<s|`3qkrngLF<xKH|k5(<x+Lthw"
    "7qAbpcejsMr10hw83Kb*)hpeW-5CnBuNfcfC^G7^)i?$8H_P{8{D((Qm37k?QWH>gvC%&fuR_$NpY*ol14he^A{ijlZr`=dg"
    "FxEmyL6SKXdeUA9u4s8l!nd)2YOQC;INs$)c5_phqU|4?1?U3F}wy5)bYy0?|;*ii#G<)lTP*qL6~h3VLqlUiA7o25YBq?vL"
    "I?7p~l#+mu(YyyW=%C^kw^rTE)wDL{f;AB_!tM!sP{pxP~Q)-W$TUE(lnU*@HNX<D-dO^W-@1)`?wbRV9Us+Pnv9wHWi^{co"
    "n&zSDC=r2(tDc|jXW27&=S(7=wq4wplectJ-r;1tTckRAX7bZ6DDS`R>sNWf)T;Hz)GpHGz2~CfC%S2t>TQ;aEX_?+Z2Kih!"
    "&_l<6s0I6%|xL1Q$b0gAt0m@{Hkds?A3nOJ68ItH>%Irh@$=vh)~j?Ze8(x^H%Rl!R*>w>>_=JS=p4=YK{edO}ofT{Ytk=%l"
    "cLnEVF6t6C5iXOVuq=YCNNPJV{=#j}e<6`kTIlq>x*#_x`e9ow2i<oXQ>QMOWQL&wY8US!}6Ii?r~$b<IN0T=x7+*g1vIlII"
    "qE-cEDJV$KO(ZOu76IZRFuyWW0n@$I-#zgOZtx7Po;J?ig8y>{dpdqH>{bT=0Z#faQ^>L15}*B<tov-Z8xp4GRn+ut<qg$+0"
    "KF1<w%x*iIzeryEC{_$Pl`M2N3nl)-HyxypxTyGDIz&$piu@T}-ApB3ya4#2;>*AEb-Fd^Uoo{<cC&uVmo)h?&NTR0bw(T1J"
    "Ph>1UASMW=l*P2@1sPVIy~-T4DB<J{8o^dfN;e8reN5v^q!v#l!WH~41I)vjIPkv@KUJ{vg{mvO!)b30YKl1;l|zCz@}4iwg"
    "Bwk{Xl7HM$HwrnE40_8QKYJmT!+B>K#mh~bLE<D38Wt7*i0Lho1q*&bAttudm}TjA&nFHL_1DJivm@g(xmJ<RVHtxn8Tq}j("
    "oWfhd-eLn|9H#JkX^taN67aomnt&fh=uQ0zntF2Q8>3jlyy?b3%!k<cM}(<HQp&f0qujKH4Xxvq|@K8oY~cAtU6En~nKl;=n"
    "*^wS^)LB=}nc=~V_2kb#6=`{JJr#1CDc4CK2skbBtD&;7Axt_-Bbw?`1pX9EePfp~Qo$Q=x1=GF#eAZ-|kTNz03ZXiKrAi;m"
    "mKwh)IF^~leq(NiA<v$z98yN_z48+Ob4dkA3<aYx>NMiZ_BLf-zhX%s_#y|ua$m72<5dIef5&vu;lTQY6_#Ybxp-@?7mP6AH"
    "Xm(iQWSQe2v=o`1QlPL+jhmCEDpH3hYWD&VoC$8>0MgQKjX8y$Bd;C+4*~N?>(wNY32tiRjhuL<ArI#%l2Mv1S!lXL;{dspa"
    "Gi-CnQe2C7xzihEw(Rqe`y-)>*Z7NRBq`#6bH^#)+nF!pDay^q6^>W*<+I2r?=*zg+RxXxj4;nE;3bKY&zYytNA{PrX<%A(9"
    "%$NCRE#I4U;)~CUQ+nkmB+I%dL#2l{TJ;?!;o8^PIw_R?*Fw<5-&DCe7*~E-JcBo}ivVneteqmTo%2e$CA*TYH)iG5MMplq<"
    "RD7N_}UxmD-3?PO0Z)ty6KKe6=0CMMa6$&Ah|uk=}VHBa9P2jS5Xg>6}mTG)=0a$#kf9KuL)8rifoBAw~FrmDGRCu+uv9BR~"
    "5gi?!xbcAImv-Ij&c#3|AWlRcP2TQixt<w#;)Urjz64eQ!=oYzI@N^ec@`UL-6yJY{tL&=0vTKqfrz@`P{c~HtN_TCoP#qoT"
    "s=8|LuQ@u$x%)^svbh)$_m_B^P(ETOQu%q#P?QO=T_ldF!U{QxqYR}Hd=phnhSHI}-_%>tt=mXXsyWfNhEnR#qOuWZBMRm$A"
    "!co)Lj{Ko<zVOChKQJJoLQWt$@yF)?X;Mr_C*2-+du5|o2}*MmPr$OD<)Sq)V4QEGlWBXffvE4@y=~B<6s!n&3@nxQHcyZ*E"
    "bFfW8_Dd-gVgN#cpTnyGrCoZaCbF{Oxdh8MJoemKSULUeNLa<_~<&U-*hK@nR$Fk7Mt~pDLkIAJawGUZ?)ch>oc@{LxF`j=s"
    "B#`XF#U!}sbz<o3O|9vWffp1I)!?FG>w<O}zEI6e0U=)`SOS9RYXwF10G=fO1g4&=FGI(HHWbGOqbSoOVN=|w#t)-s5U(dA;"
    "{w-*Z+XjmsyDd#liTGEJSCznXVkDh=$0KeC=JVb&%W;LdmctZ)UD`!Z((Fyl}7^cxMRfo$qUeF>NwUAKP`{gEK6JY3ebsP=T"
    "{Ry=8TJ7#Iwa>aZ8Cfu=GemWAh<=b%@6te4{j}WVl;tZE=KBM1vxtN5NHOp)st0})weBib`jQnTr?z(qiUIA4spWN4d!PI4u"
    "w$0eEDa^cH5D&g=#$Ro>I?Nbku$5RKI>e}A&ILpT=P9fQUSiZYzb(s&L#RxRud$o3zU5w_Rb8w1@4a46y=hL1~(A&C~hDH15"
    "?df-`(&6MXT%w37HqTKizs8QM-MyaNX#p9t9rj1R)J@t?Xww3Wk159r?kqZ8U=>LhE)gtii}Gjb;eTG$J0jio9rg=MLs>SPg"
    "Z_&Gi)D_1wV-y}^RKAZ(4ujxK|a_w&XWqrD)!HYTz6W<(Qz6x96I(2s^NYom=<9Gw{B$j7-|bVuioqs929?jp7uJ~ZTqds0z"
    "h9qGn*!;Rw>spy)j>?0|+=aq_?YVr`Va17PI>j~nAqDX$HH<c;QRZ=8mnEb9M^IcC3WME{8&((1>JV8)))&}}a2HJ%9$u<>E"
    "MzcD(wbB!%2ns5kTv~pYg_V|~;J`EJ9}=A)3~Rr!!o=?mq)wFP?|s($Wao8aW$jjT#trfcQTEr)Bp?;)GkABl#roV1f1-><M"
    "YgQcxhv1qm~u)&ditH2m0{nlDH4@uPX6a_)vYlhO5_2+am#T~{8&8AG8K@W3RGPgO_yi(>M=)-k}FFryBgPjeoeBQ1aX?Zi6"
    "{Na={hGS!efzZI)xY3cjjXMnLlO9b9v?9C+p@kAXg1US*T?bOSXGm-s&3{xj1AOMKOP#h<nQ}xP06K<!o`AohL=9T;%fDiIq"
    "`qq6-aC&#^cv!IFP-?tj>gnU+qz+xL9SP7Hf?m20QpvaQtmg}{h18gP#krbtTlDo>2Od%tC>M@gbwZ<&dg-}jOY@hwwquIAO"
    "u6B8urmY&hb7)o3)nV&rKtBlgArwl(<Bh8836d?{V^E%sfHhzFW5(gbW8Go?Lkv6Q@<&s@tmnUq+(!C{YGjphTZz31F0k_|_"
    "M7j9`xhSqnXmHh5A&*1|WTf3h5B2Q)LAA!;^qp&P8|C*8iACh6#dd=9MK2f$$1Lo;<Xd7=m%`!8e4<Suq<Z$SWuHIh6Vg*&="
    "$b&tWx5cWoJ!+3Oym~J3za#7>0|+`hxF3aw)Ju~R@l#UXHVaBHgRU=jKO+(o;t*)T@}Wn%&i;s%4u9@PC0(-I>&UoX4Mv|d5"
    "dLqXNDTmMKeL--c7P{kmPesAfMzZ-O)WoV%qqYl#M2i!4R_Z?SzIqb7VxiqiMFz%Z;7;$z|S6p~*!)*|_3bn2Vmek?+`7W@;"
    "wtDTfr1ud+N-#bGzmLVhyAY2urH#b7A2^OKo&h|?Q6_@yCJt>PB^CTjI5FJSKKrgOrc!EUHu9d^ycS!q?1Q-@*hDVckI<?O-"
    "SCrp#<k_9B0X=?HY7@L6I(`!>Cl3lO_b`x$Q8)NFJ=9J*pX^?5;xi~R@nVO!fjwBztV!}Drtnt>nwb#JL9+AIK<kQm+YOXlQ"
    "f+>X(1uHkMOlj^vOm&_lTO2}ycf95`eDd~!fpS8nk=Y3h=J`Ek>z0ig!_M8MvgAQy7+x<G!{v4E-m{?T)%x`Z%2B+QffNE^i"
    "|%3huIu>*f*AJ62)4kUz;Mq^cBkC9$L-0t@w7QrE@H$D;NNj482;R0#-uZ(v}cG2Zcr=VS55T{3K}D7IruJnXd@M?_hZm`X0"
    "+OY-|7#&#<el*`pv<hac-bxqt-X>`?U!h^4`d!`y_*YvyTpb1{8yk{P?Y)-EWROV?kXR?x5dy8`r^gs08hHs}>HHo~I0JJI#"
    "7uZB6QE1pU{Q0dftH0k%LIO=$54Y|zJ>p9Zzk3c^7gxPC-YG{iNbyoVM5Y10y=r<_SU;xuvN5w#iiP+@kDw{$xR71^YuYL&u"
    "<e4AjeEgb&#SneT9x>#SPm;hlLdr>H(kwTu1%CYR&Y_qy_fr9T%UfB`z8dtgO=C>Y|b&mrCklXjRg?#ShwG3iXE?9AAG8vUc"
    "Ej5c{)ngfxb8sRXdoJ02)s}*^OyS8pgVsG2pKs--?plbwGzW}WMfr+K3j7{@YI}~deBL5XPD?6UiIW_hG$?EfmS3+pxqp`(I"
    "+SnQpPFX1T(%7<!Gdb35%>z<_X9Tcyjo3DhrMPrs@2D8h&O|A!*44{E{->Rnz{gclqoo+mX$ero?*~%7Icmj$EOtiC+s|E*H"
    "wj_<i+FP&6daO%_Y+CHZv|F-~0B!d>%0x)R0c%2V`-9Y%2CCfq;|v(n-i!+JRxPMPRg^gJHiNxV2W$>!U0f4QlmXEu@y)%$u"
    "klQ<}=G@2-s!*B+35e40G;$tLf7kjE6GSL+PMb>ABeo8wxvSFbmfd!=3bHtZYJ2t1@-Q=~JHf4DUN$Uwt21#b=lv|_-f>mba"
    "F>9%9!l3mDj5y{dgdr%;KsWV7l>sQ*Q``0TQUee8La)ZZGr&0F2WUupb6V|u!n?2;u(jL$Vc@0fR*TqqnomQ=cK;>t7<xyU?"
    "xX$$cpFK9#JvNZs?7z4DZVz;SH-MuW4-yXopV*>7#YZwDdOoI3oczU)Q10mBy}QX@x+Bu)sQ_YigV7XY8iM)U_FKu})2AOk4"
    "Z#s7G~83FeD|-iTRDw~bJtC)*K(>q-2Ui)`!5l;H7Cs+k(BzpC?B(8r?5*WDH7W*1OnB(un)`PwGi_H;mJx%g!ZB|%k88T*{"
    "z+L4pIplSYv0jFV*R(*7c)mMNtTz<hEYTsJgc8?Nj8j!cGe_ON#5%*_k7lnaC0|8~I?83sGd%$hXS2RUD>ai7d%1I-TqKoSx"
    "h(cxKtUovla6(OpXOwrC`PshVXX$wD}_3){}<Nki2}3rSko6hmpIc`9!_BpRJq*p?&)5jIJY<_O!$if6k#Ez?t{EDL(*DRUk"
    "l;)ZJH3Bt6<rw@i>bKOQvbhH$_>!)*(6-8N;VjeDW5GR5sEt*|Ad9EjpozQs6YFL8jrj4Y-&Q#i?vTM!WA+e-IUf|E(PO@wh"
    "VHYWv{EX9!OgO5XkH-2|equEelM$)lQ2!?Kyn!4CDXE<loE}W%)jbR33nqz$(b$Tak|fe1O-Yv8ig(E^#G<M=j|RLnGo?E-("
    "3zuC>ztdKmEuzdQUr;Goz6eRvWOdy!-rUM4u+8#ndV$Co#L&`Ae91mzKAb%8ZRp$xZP#+r0XT8X{iarA2Jxn7Wq!*Waiw;%A"
    "G<(-eD!W?uZ?<uvNnFb|6;M5^0v&LN61m1ix9L<)#2>s5@vF2m8#*ETjlDQ_C34+gcfl&UfiiG@d24UWu-+>Wm~^NJ-lo-J7"
    "ykGyVFi=qEb=Bxxr%X+YA}*OKNdt(vP@y3(#pDZqkDL7OVw<)Ri+QuzDxbylSxjf~%t#3ZCAY3pz~4N}lEn3j`)|58{{6e9b"
    "ClnSozFQctQEh%Tr6J9v<1RxyH$)J*Q8b@24PJ|I&2cb}PdPh?TIA6_RR3Tecx8x(N^m#27Terv!cU9*)Rmm+a>6WSvlHfC|"
    "bbFiY+xcg=%vGIkVZFPhR=F>eHxa8otLc=G1T0DVC6Z|Mom+i<%1Uo!nm`EYmZqlBv%=&WV9;KRWiumx69vSQ^AE8+shL340"
    "vk(c3|}v^(kY!s{KJVFjFU^_oCZdj15E@?b_jyH3}Oh!3z=}y^LW{>U(QD0#&yIr!`O0mmSX_D;T<DNDv*?Q*KfOnIs$ro`$"
    "viZ><#KueAo>J_@Qx@sB=3#KKyyJ?ausqfOZB*26}t9?ku{QdNXjG{ra)z8w+Dd<Ain8%HMy=J|e^SHD)^6ch)xQe&2Q7!EL"
    "gChR#MxJQ{elKsHzp`awLty}0}l83$u;h8@PpK<Hi^Z%5O;aQomc!ZmUz(4~ySs8gp8`>q$YkOc?I?XQzxE;3?eflu{5r7VW"
    "0#J*QYW_;j}M#i-_aA`zoM437`YVCEVQ=bO?XwO~!pkwTX{oCQ4f~M2&q2b1^-$D4NrjZP{jZuicSu+?6K-p-oP7}jM$bUU!"
    ">W{p>K}n3iZhN~IgrJL(r|9~^UEI_UqhT+oHL&YDjSVdzoNAnDK_fa!H*e5b3C(hb8#uftA9LMgG`u%w8+0${it>h19ZzT;G"
    "<HAISWokrM$*^?J<q7#Z&g#RY0n<Jq8ZI71%c`{{;MpHUgXn$&qz+MXlK>YF(QeaUnL){=_*}G0;2~~U$S5Fc_Kt*yx!7eHo"
    "Esit#{;f@N?Pgqtbl8MzrXGw4*vn;*jou&H`C81l}7xw8!4&7u3uLm(~3HiX+L&6U`wjd56g!kX9)Z9J;2N2OIRbr#|Uc)6u"
    "Ex%}-tDRo9DBvGZ@Z=80P4)p_@d?4jzk#bsMkG81L8mUG49CplLXRMMQ$^Sk;=L)9Q$NPLB4zchEz4Gv(H%-q>|9g{DND51I"
    "#VthhAIlM$dio-?PS3SRG_@3uoKbzrC!>yBPR-QmvYY;~Vw{Qgaw*BCt2pk!8uO7tRgU&<j-VPtgXVC@v4w(_crA^0KYCiRG"
    "93XdP{Mo!~dVYJP00`;_y7hvbeNev})ZLcf@{N9Az<(FV`x~9vw!3}oK41qNu!hsF7So$v^tA2GJWrwt6`eHAjyl~rS^0!t-"
    "`~l;caWyn+wc&B!3B+ASikcI!3cnX?t(u2!^L|Vk#?i~Tells-yqjlf`N3v?a1#&t%D7(K^O!~YA=8n{>Y%Fe|p}???<3t=?"
    "8VdnK$SeejBciq}+AMl@+)xdV6ns>PIbK5*!aUI>BD28@G;qh2{q?Mx>${l^F6qDvb>``uV2VWS{k0R!<m^(J1@klkc2ANuA"
    "^OzI;8rkt+l=D@(i*@0Qs8%@WxTKEM*u)_u7rHa|MLLYglP8_9gxnA9fkCeJ#2M;^&(bYI!8o{@ekr7cREZ&bZD==t3z`8X7"
    "EXBy%){C?p62nLZynY_FO`!p|CzTT*wf2g<=)dPa^^|P@bv8o4-UzF*)gb;@-fRL^uyFRVDt~|8rI-qNIIQjJ_!8BwK`3Ddk"
    "R+8a${thXU#}7GAluv$r55EVPR2ot?1*z<R|F7Ubd2VOatc8ReQ530r={QdIsunaiJ3~^K>GGXrA?9-k85=^bLk}+%1ujNKP"
    "?#p(Xh`ZQj@pH$mnnidQ)Kc}<c?FW6RixP*-q0!%aGCMYJwK*5*eC`OiRnlRHKD5%+;wW+Fq?Rk_%d1hcKf+fH(2pPMpND%U"
    "n;LL@(sS!75KoZYN0hRmZHpc}PCnm9AGKpiJBr777>}ggQtW6I#*4RC9T^FiBFutLsQdmb$vkDmm!3nGnqUm20_WF_J#^m%_"
    "2QT*bq}Pa({tq-o@8j<lB^oufrEXeplR43tPHKb%qr6G%}DWL1{PAx=%ph^QR-E8giW&(f5hXD3l`8^RXZYIKz3M<d3T08Tk"
    "1z7*m}rTiH5q7wm9?7TqItXoxLX+wNYDhd)nL1i7}pXDhsL@p?E&MeBwRNFKYSrF)yTvcLtTy>ozhb$<WPAshy9Ar~!oia<c"
    "XxeFt#4r0zdiuNcz&WVn1<jDRa!1X{MI2;lWv1s@C7Ytm95WFrt$86zl~!-a=<#{05+mL_w4e*KQ1GDRLcZf=A~mnFRHH}Sx"
    "Xt7{B+<xA1xMDaQ*P*(j#XZvcCZ~=htX*ny%8#et!X05Z7U@ysV2%|$VaX6RI)j6NT!{k=&>ssC;PE14OJRUT_>@@Tv6KCwx"
    "d-^ex;;DpyYtcQD|rhC!<Srhoo(miAs+In5mr1pdzWYstQm_+g>de0`)qoly-(Zx=b=5<e0aas+zoxGrhWw4A8OGm%+4Xy(C"
    "s9$m=!cz+NkHJ7m!UJqUVFx6V-!<vgX;iAW6&m8q#*%L8XXDSBRrqRb0DRSOG0s8usv*THsTr6|hbLT18wslfs@X>=M_OC;j"
    "jhx|~B;Pi|z0tTN7M^}YI@^fsuS+B3E9sm!VN6si<Ji&(qMh`v1#4VQO41Jh@3%EKQ$EK%?AqI6_J80GHyicwUx!Z+hLh4CQ"
    "#;!Y1oJ63+l-06L_xS%#dN4cz(-ovy3#s<n(-T@mtXxSC3WjuZW}6nzG`Xly3ZS;sN{oOhgpG%Ix;QX8Mi^~V+Pa)BX2@HH2"
    "QdOlaTZR4$-t%2-0!ak1H+gi&NP%^t+{{T8_{eLbdiBf4L^)obHpzEcAG}Zq9EvpgLu(t|MY`s_ZZEO6*maGgWxh4jW0c8Ty"
    "IdOOrz6%uUQ{bh>jNFUNGt{0wg6!BHXq&Xwryy2vT0$P887dlS<nUZel-Lv{rpI*idP<gJ4L5&z-<n1n1Oo(>KBqbsY8wi@;"
    "lW^{{^&>;=b0*N<FODK65cc6-=Dnlbf{dO>jG(ZIDaF#MM5x9da5rn5k{cQmCLO@6TRVC+C9zK?y2X&C>++wYf<hc<A-dIV<"
    "n0{2+OnRiG7dra|o%U{GlqsvxsZGgB&e>hSk(ZQZeW95smxdAH2=fR~h8cka3_fvlw3|n5?>$ipwffvNJqbO)cH&ooUN5Rk-"
    "wA+JrumHuz&t4qVYl=5g+_*>jz{R6z;r8pytCKQ%$gt{5|EO;m<H0e_o)~#Im;QLLMenZ%t-WBV1cukIdG$ft_j;FMXav(ck"
    "Mb_Xb$z#4t0U`kL-ZE*V#q&=ZVpgn4j-ViAe=6P=x3Ah5q*rq<Gs2S#38nO|8gA6;&>Un>3ycZ>DQ%7MTOJsm#=e{l!{z^C@"
    ")WFP_)LxCa0SONQ3AEht|WPiN%}!Qm0XLy~)|D)2DnqFL!C6T<s#%uP%X?pb>?a-^{*D+?)og2YrG!bTKv3WN)YwXeQJLDI>"
    "ayp+S9pnMTBM@yOJQxZU*`s-*hOY0{1hHsLrSrz>hi9CakwxkeVTqJ(`=a;~4kL*<$1n)N|`ECmNFSwM<W?9Rr)vdvgO4k5<"
    "qvKMUqTtv}BWd1acgNMc9AwZ(V`z5+%2?{~IO;SQA%jaw*$V7ouHaIe<ze=*AEg`w>(v1RYhU!UOk&;|dpO=M{EL$y+fh)WH"
    "vSHJFZgoXH5ieDW9gqj<4XwNjVNDCQ(_qLF|3b=VK`Kqwuvc>WdqJkKlMg{E;{8mJqDfl3VAhM`pO@~!>m0yImfxe7$ncK6p"
    "ASZGclub5j4_NJuK95Gb97LTykIe4ic;HX0`VgFqi?jxS2kI{&00p?eFu|K^in@ZIRV$abn6mKQ2ZYo?eN&Ihv$QZF$e$^hS"
    "zo#ZwNF9UlvHj_Xs{|k`b_^X?UKyXaQZ$Zrl)sQ_W>c(3<vuY{S5~ralzKV;62<+(_T`-8h&;FK+#UkO3VNKE!mx?HnHgkOZ"
    "F{6h=PKsy(c?&~ZDu1bhZlf~UY8)qx;zU(fe$+$jL76HRHbe{ryL2?@0g0<N8h;NJI*;NTcItd3B&h5g_TgkSej-_h7nXV7n"
    "t>TdkthsVP}0*lgAYD15RUU;nqk!cJ;Upt%x$Mtr*NAG{q`(7I=7#ePSRP&lO&kuU%VF(nVsjba=8wlJ~+$JhtP<$Ee^#Vm1"
    "w*9^rf%!edhzR(BYWws^At9z8o_}9-Mo>b9lD<Ek0?YO#Vvg=SbOwPm2kk+#9{77NkV3sjYN&f7uNAb0%7D26X+ZWCOv7*r?"
    "_=I92;+tE5X1Xw%=GCa1mm6WlhZ8>E7%Ij593enC;f(OaFdhsz5B_lqrh>@e=uk15o*okWV(fPiBH%fFQJ<suW}(X?OKlZWb"
    "jT#IG0Ixg2~tVW%vR=(ms*Wes`_aWfCwq`QJI;3JhgO$E=GJ9Pt4IYe0Q2B@W6Z)jlXG3z~K&&qUXZ0JS9r$Jl<1IK7N+dg0"
    "=GoiPN1Fpdxmg49Pam~~R$mBC;J1g@D9I5@$CS|=&dnrx42S|yT0ObzX?k|aQQuFgO>kj>;DD1G%#y*z{cj=_pX7|d4G6Y)}"
    "|?3scJ`y;A+rsa>Q^7dO)sYy98C}bu2zZYcjn;<_SFG#UKi~iqi$nP6K#)g_eq!vAr#~do%C?hOs9aNL20&gsoF=mcDTeEbW"
    "&r+N23^{s66-J?%4&AIl(Po-dRd8IHC&`;tm}N#Q0Tfy4m>FI<N|sEM&n6>d)_9gsR|)D_B%eBcKvltVhZ5HU)iW0+a$=Mar"
    "jDvtEy@JVnJ93CnrNV0Lo!|nx!h4{W+J7Bk2N8zOhr9lT2=xoQG9C_t<;s!lw;ebnhfO26}1?ucvF;|rrUt9?UWLCE465aOJ"
    "OpU7^;@1wnGo&P*zM$m`Re*q@qO1LDgs=05Z@Z{j@YWtsJV_7AjdJ_F(Y@1%-|_kUbYRt#@iuwN0~dkt~z@Bq+a`ZWiJ(cQU"
    "HUiZmA~()7}j|4md#AjYPpegq0PhpUVR=}TnUMd{>>Mo&tOPD-r=RgNZX%SMf$Yw}7I<&38P=6R)H3w0y3iHh7psiQM1(JeX"
    "u36-nVtS(m@vr%x6gc#inqO6~>!dBHH5h?VWGsk`<eL5ztPSXS$v1sH2r9g^;E+=s(s+yw-Q)Nk(B&L}sxt!OH_A*sfxquNt"
    "!>H8LL@ms@Wu>SROw>5GRp`1UbjvCp6Wej9lB59+l+-55cTu3aL4|73SO6$Zq)C~!t<sBLDTk-I#!-$V>(fjD?K$Q(r^41wY"
    "$(UF9F3=BV-_q(O$(u=E5ncqX0UWLS7<7O+RV)2IlNm~+O`R+APr}5G1Ssb-?7a+PibXZXdG&iilvon3c8nq$_na1sYXhpn~"
    "4Q1Epv(!_+<(P3sX*IOQ_P8x2FC{!K6|vk;~(*Or$amOSMW`_$^Hxs`=^8Wswy$NRuR)Md=a5uUqn205!`Phjz`i1v9B*MqX"
    "E-0yLpx)biZYQ`1o$^L~fc0Zo%Ev$9mEg<Yobxo-t6-3*ICJDjFz(b$MI9M~z{!YVYB+2oY~1~`aHtIxuAxcFsTrH<xw6_Rj"
    "pQE9@6maqYxR%e0j!)NGrR-#i~s=+QSx(#b;!lYGgNyio8)vKw?sqH2&NlluW&@w<YVLcImn>5w&j;73I01ur8=gi7XESrWX"
    "IH{YbmL{73GH^Jspy3p%g#lkwGC;$SGmX2YD8AvnI?DM%>PM4{ZI&u68RWp`QP1n81r;Y&N=pQ1v{oPeSFs1Ur_zXwTy0Xdt"
    "2IMZt|nPYV+VyGbHKUi3{^e6Bq{LA%|xz-EWh_9b!Z_jfMZ@{Dy=aMUMv#0X*p&>t2L@*v}&4IxrAyQvT30&IEf10Op`#G1F"
    "iwfR;K6b$s;Z0s}^~YaGNxO&P}~IN^DD1E=52pAL?Fd*wLsxA={IS94Aam^#sk>II-BV62b(>(O}ypEkXlND=%T-s;a@sGhs"
    "_LrWwstWeEV6);88u2UrRwR|s2FF$QR!5mM?ZeF-|!8JM+}()~^XX$`iSFxe2?F?9fs`r0s{U`=AYNr8z>l5Scjw3;rc?W^="
    ";2Q<t@!z@!M9(}?&K&GA*0wRQVGJ3+kTB?-n5155m0sT9KPj&(qv~0c1$T4k%qD(+hSI~}4Pr?1JV6{?knvzP%Yb~4R{jN<T"
    ")euxio<VmVX)d2fk7>ypKCM7bdv1O#D&4vqPA0=aZS3t1x7eT=EEe$rir}5DH?EDl=dISXzFoVnwQGSJh07p*xctUe*H4GXt"
    "v$^f4wmgv!)?AigvUqAm*~N0wCm^R&3bFBw!7{2@a#2u2;;L^L+RHT*F|;z&{+MW+fU7N{W)Cit@itJTB=-8mni9Vy<si%cQ"
    "0672?8P{njLTKwTJw&)g4ZQ{%&9Ohe0rtBpxgMYN=c0TB*B}i)P)J9`yH!lHg$(pLJ#zO}Dm#9g}!;J{UFQhgp1REN3Sj1yx"
    "n9&Ls`V$SWG#E*iVhuaByas~eym>$@#~Xs{rtwNb~=jVGmA1(=2nNwQnRR%^_dkDT7PjDn>f&Ef<Ht}k1AI56>8YcLF!m*44"
    "tQmxK=&D_0qZ@>nF{*ZZ(XTdBuIa@}JW;5t|O~qjK_6x`j7cbF_E^(eaYqE$iqt&7jwn~~*F%b_HS@>0Id+m+$<DpmU@c#E&"
    ")At?%sqb0W>({QDU6;4o@u)uRkK);J5BYG1v<-QF>-YWfsOcHanoD8~jzQFJv+0xdD6G~5shwF6J)SjaaatkVN`!7j+?Z_UE"
    "nkx*SLrh9qo5xs{d#|J7Cm%gnyDBpkYUGr^sYWq0)KS3jE|-Z8rh1L4~yPIu--h#`^7;utsuV@h;sLHSqAiZV~kXIj>P{}uD"
    "7W)OXUuyY@(icyP`d;L2nfET5K}8Sj!>ZM@5cXHc;@tZkC;#0&aIAkb?iBESlC$Z01!n=;iHojvbs)m+S=fy_q9L{;-ZWozw"
    "E8AWP^Iy5~i{KjC;&?39g(Try10-;US|4(-vNr#US%Sw2#O8%VV^Ay=nW&=;7xDHU`@7fpz&O~KAl3<$ZJ<0N^h2(OyWN@Ad"
    "qBbF#ySw1<C@W@~zWfUBRuR$mUxO8WohZxE*`t_0Py~GbuL?0Jt)0Oa7#uJPJy3tmjP;tT5ya-7I=fCJSA+3a{PRdUI6QNLp"
    "$)y~B(c?FC>#}AF*$U}p#S2qNB&FJ*#;KWI_My5*sVJ#brq=!xv0sT;3g^6JM3+(`&u=uTdM)UY57H38gZ-g1Aw_((*8FBaZ"
    ";Yr<lr$iic<HVLcwY4hDkk}FB1UNb5OGfZj|f=_Y~6RT_2dKs-wj&Qt($AGJ*mL9w$&euf`xRx&KhhL0^8v=`vBWTy?W-p&!"
    "+t~*f#qOkH9vTVB6YTgKfiTHvc8qD*p(!gLkkUcaJ65a#kO-e*@d|Cct*9zsq)i2ityyT#7p&ux(8am;~GCJ|wU`2iP`t0k+"
    ">q=Sl^(djQ*62h6o3*oO3goL7<g8`#Q+aNP=QhZWfRHRA(pYf?Ds1xfaJIFMl5{{Y+L>>X^I@knX)*$QkWayD5FV7uEUSo8Y"
    "BrUYC6_ycSQN(HvZ;pI#3Pq38&Y_<OeY?a@^_CkW~R;}6e7V$BGZAj6K!1kQLR*_&E18jR0*s=<2y*1cIz-SP)2e1W?HMRc<"
    "Z1?^ETZ;NYM6Cd9t49zkY6)za1Y7s42e1wP4r~_y+xV|w>;EIzPNc`0pTPF|H?X}VAEr0;&tRJzeFj^JAAbQ`{+|R}{{w6{E"
    "3j4G!PeP+cUh)XVB7e=2e#B_{uyk=--4}DA;BMD>;5CyKD>i%_*bx1eh1t9KMS@E{sFevRV$ysmj4O1>feJcs>R<$Jo*Q)wO"
    "ONEHtfkKu-*KZU|W6$+YX4(qyYH`*s6bmEnk7{qZIK?`QIA!#96K)&lRbuTPAA43>mXSPw1#L&l$BuYRjAWsDCZXrevRHC7^"
    "(&DW7Um<<z=OH{Wxdgd*{6pC2MCe+C>e<j}WV)wj(2*5n%;rLS(uC*_dD7e&dP9KF&FO<PcLf)+KZv_*;9H&N-y`?64fy`84"
    "JXmLAdF!+?;CaOa%a(2kG?UWZLJ)1<cExG(&HM*CYl^P1p>dO+cQr<{aQT?Mvl(kWj(NfDIx9qJP)dG9WIW4<&$W-S^Gr#E;"
    "qoukuuFJ0xq1nXp%SeR0w<H(br0D`?f}Pmwq`H-FBs@tqzHOVDZi82TnD9p$VG#1moY)o!NvJ%L-_Jp_M9eZtQk9t^`S^;f#"
    "K}rfM8g9hksg2fC@|0v-QO<k%mE|SBKetaCCm~TnpW*he)R<@EG=oKI?vy~X$8GN$hjy`v^uc3@-h49GzAMb`b*F;4TaE?>{"
    "hO;shOd6l_N|VJ)_1-Rem*!Ao*HFN~>!TS0rGX`=QGF=LOH0JRq_{-E}sL4b+g|q)0UThn+W7d{k}4-jD-2>e?7UJB=n~a=u"
    "BL(0z3(=56{O36rFl*@^gO7tMqps=BRcmU^h`;)-l5uZewC%^*%yl?!~?I*qC2#7)U{T2h9~@?OrdSLr)b5?fa8^gSkek!a$"
    "A^Tbl~Z@Naqf;E#AdJFdHdvaKAl_VC(LmC2+OD$O{_{}W2cCtenQ_&J#Yi8^=XKInD4)AW<%&)2e3HlBouF>ip8Ow5Fxum5S"
    "xzK464bL<EPfJ)SEGu7&k1uM0i#Tu?M=xM0j+~Va`e1&ruG~%?a3#MGr?M_f8pOx94bnHVqy<c7)$qp=6O`qGrdkwoOsvp^s"
    "%x2<(_*yrTmo}!)sj;WXv9*3Y%FP*aIGvC5VIy{-DKrz$sagO=EzAPG%{1#jw#G7`<$E?7NBYD#L@E$@)dwZqA@e0Z#JXl&T"
    "09LGLcJf3PH0vq!H3LqlqGwGgwFu&>f9KuUZta3AXF#b`346)ImXzL$j{w%dEJSo3!M*#4<V2y&4EC<m7G#<R#UNi%bL6WE7"
    "^Brb(g!#}b;Ft=ML27FV=vokoKgwjfA>-2r>ayr6D5$Y+;%CTGQ{8RRZZUBD&O)G`wUAK(lJ&ghPH%4meSr0-y37dbGrpsx="
    "j!Rr=1-k|BK&eD5bU(K<XL;vMfR_IPfN&@nnuGaUhw3<j<L+_*yxe~seYJ>td&1%;q@R&Jgg|rE?(8+MCCvjnkS5UexjgnTI"
    "*G*OZFbWfU$S550d|I?GO{*aw`9+m9<Vg6hrq%2enyjPK=oX~n==fZ<L$W5U<76eGq*$S++Tj}6Rn>%zAHrz1$%oKZ=429X9"
    "Kt4g6j)`zgOY}f=^HgN`aUYj09k@l$hAEV32a2(!1dZMfDJ66;2Vjlr-Weg?t{s4O<Dq3E!4;99*0w@k7n8kLE4v7buv-v65"
    "TD6zDW(u61wMrGC=t$&D+xCQi5_!imL=>yd>2St(s{&!jjm?@|32IrK*!#kiTZlHC5AqUNst^PAzWA?<7enD!`@bxs57LsFn"
    ")wvuq9eI&tjx#kI&18re!=P<fU$-XB#0oIfH1fDcs)li!d7M5lD5EC5aXnr3jry0lc#qujMZ<Z`L#>S~;uLES~waLKIq07N0"
    "86t;uI=p#$s^t(aaxjegxMsfG$=5ousYD7n8N0Z3w1@%SX`a3ZyfxU1M?JZ7!?VyG+;$?hVU)Go5Jx*BoM(DlWoxY+r8qA`_"
    ";R90fD44}}QKzvTMPX|;yp6oqIJ`R>cW4!dVQ}+{R=Ai&voP3;Z=$`|<7oOAxk0lv3<lV_G#=vP+q%14xU+}l;^y*cvA79Nm"
    "s?M>+rYc?yjC#vX%P{RZjnF7@zfKu<Ebxt%jZrf@`F9s4Q^=43l012wc6uFZ*dmHckY8Xi^8jL=|27hF=0Tzv+vnifZ}Z#yx"
    "pCJiv`VynI4_T-;d7*Gnz(3laGEa&yE(caTA3v%U@tGx`}$novZM2`aQmjhj(!pKgPq?<Bne+*1X_h-;bk3v^>~b1W0hF4_D"
    "xGb`bb&FSvOK7G5}u-g+o3DhA!Bg|Qbt^_DLiJCWy2eH3@SAZSv(a^u}B7lZKW@$$xdn(f~n?N2?oXT)F(1)&r{`{}`t{Cn@"
    "p?Yeh2?pAN7w>b_UW>MfR{9e%9zcpg;HT~InzNIxV!gzUe1`WT~W~esNLQ_nGphsG}IiyKm(R4W&FE57=@!0o+PB85~xXUOU"
    "89~!<p=od*&N@*PEzjd=I9)_TR7LI(^-|PZ#umgAM^{U*bh#JyrgtZ|myef$5&OYvB!C_%_K(6|WXz*zym<W9nRhmf;a)(Gj"
    "#i8HhQqtyxN#FN+~DEnxO06r4u8T<+Ck93Dd*c$$x<A4-e^Ju3?;(R^Vj-}o>~rq7I75Ot^Vg*TmyoZtp^xNXSRnfT8ntPH+"
    "_iq{GiopJ%sU^p*U(RkE5Gl)(YIA;ZA367%t<7s)3jI@+Nq?2|B&YlLQ<Y!JS;}xSFkP9J|l);>HtkaO}@_#^4Bg21k)AA7%"
    "|gT6;&<ld{ZNtm;X*CtUpn$Dj66!E{tTw@ll^fFAUe=e-1fY@%+z=@XO$7n{YLm+JMLzco;rma1_2<rYUZ_Uue((22h8u-ur"
    "ZC3|w%TLV?jygEz#pn~SQET1|#-4n;Yw~p9MsjBPKO><SY_xy<RWwYEZi`UIpr)08&Z}_}hDp!v=opOz~8zw6^O7%@YdZ#g`"
    "-n%&esUb_JXKFU5@2AMi=S>a!oj3h{e*T6E4m+>s1&Gpd&g&!UPCBo7s^{}J{jJ=jdHe_kxDdxm)N1UFp4Uc8=$iBLiWqro0"
    "Q!Y&O3TsqTcbNic16qBsSP3oMSOX5wNl7$N{QDBk+PqCQp$8C{`lj>#p=AHKa^seD*J1W!9gW%$u3@=H!Cr!uScX5n?$?$!E"
    "sq>uSRDH{k+^fRUS(&IX=pvF{zZNN_c4Zo#m^y%;CSYtdi!~o8Fz%9PuYd$vy}@@9@fQo;T0SUn^Cwb@Hf*xi~D7SCp{&s#U"
    "(Sn=Z5i`tr(dF3`7lqP9qNhvkzvge6qgl~>k96)lVql`jpM(D#QBiE}cW*Uf@@B(2=z>SsquA7356v*-n{!R&Z(e9`DE>%F6"
    "Cba!?h4`Sc&L&JNx`|&C<s}~gU<5=SM^2r!?qQhf?b}twYUVau2K^(acap1&{K^zAU3q*jUyXkS{-Z!J!@ZmKY060cLa{#oR"
    "?I936#1994M4^XJ`)pPZ2E$fhJVd~g>2jfOw4<NPhxjPm>s*E*U^}|HcsvMQ4^hXzp{c0u8nyxK6>N{!ux$Xg3E}*}=(+xJF"
    "l)XVci!Id-b1|KI~sS+jzA1OkREyu3mH@w2suArBcQemcs{EygNv8?gB#Oe#CY)i=v4-<S#)=_GXw4JPJ9tXNA1_UyVlaEKS"
    "E|ezN_e`LD4my4P@lq>A7JXFTHq^B9IYyIOfheL5N`WG7F~Bn!#DvjV@>7<<WRbAr;|fN)HdpxauB-jc76N?Co7XZbkF08y6"
    "6N2gcAIxWwsqv+y{W>_wg9z-u%vr%`-5i4Z7h6$`Xr9sm==5b>5D!jCAd?7g1H?qla34uvxYPq%QfDYWJ~2Oji?6OPAWC%!r"
    "!5TxD!(4!fmk3Se1fbke%;9(rc1mj+B5zG`1(c4&@EwF1DK|G7&=m;zsn^Ao2We12m;qNFOd1q0KR3eTgii>F9Z}+O0BvCx_"
    "Mjf|nED;ssy`?lB_u*>hje~DErFMHg^1+gfI|Lz}hxq;~R+cTwmFnO*Cyt_Eha#<uJO_Ez_vO<~@1aKzBDR+|(M>!vK(;%aB"
    "I8&ww1|7-t9TGTxW3T}+UE~#3cdgzYGAoUkBGF<v@IiP=#OM1HRKv2v<C7r*xP$r2It<}!{iMdNgJH5jz{nCR}FE7D{PppU`"
    ";~cRq(NwFz@UW1n#{<;3E730)a2j4&SOGj#5f&BP=f@Y+W&lTKr8S2ax(uY?bN-g@y^ht-|y3D_%CrT>#t>r%7)s2xJxNH`a"
    "K1Jy!{?5F8%o_oX1DWN$n8yn_7-V4gQQ6Nf^-a8CaY18e9B%>ubr;qG=0*t#eYJIng3lULF1*L&<NRuMM;!7FfkkFdA%d`=^"
    "<A5ea=xeA=+>*fjpWn_MKh}&PN6(mR#A$MghpZCH_A-^eQu~vwb{lh1vELP%wS)b@hJ<)k*e`X7L-CSo2GM30lyvi1U%2JH_"
    "qm0D46zxa0P_82}use4y%6YDwt~ox3#-viN-lNwC%g7bPZ!C*%f;0!wN}Yn|a{f-?rPTEnwOT88s#bU2bz)H{dCMN>>^%cf-"
    "tFcW(MMrwhcb}eGPyd!X`IP0TsY?x<jA_tt88J1vvszBk1F;_5@9w7m|EG$E3M$_o3dul|EK?&2D=hjk8$~Bb;7dc)7|nZSe"
    "=<pmRpXhCYkP(wBWOoXgUh8Jh7N#<`zn88llNDlji+#nvbLj`PI)Rv$LF@i>jVK6RT&hN}5R}9}lwWd9ge-HOmG&_Caw7lf2"
    "z=4qh`e(RCGNF@OD4ObdSaSZ+UN!c0^vrEfPBMPX4TnX2@dl1Xcq>YA2`Jj;YbPwA;@uJVLRR2v1kDJKb{>P&5&p2b(i`g@A"
    "4gq|8>)#6V$31uxlswVn%9_;+~bxn+pE*^KX+h3}4_J1+=2EB13OSfQ>U<quliUMiKnhniqH`rXwc6KbID9BzF4YHu}Y-GdL"
    "u>C72LNeG~xedv%y`l)WK=ZH7FL=9mP9&>TlHL8?Zw7BLzPD|uicDrkMxHpqjEopQzKN^4s-m9nFc}SLh8^SLnv%U!C7kRyt"
    "ZTce_(sQ!;|`8&)w6s`$+wUZ^Q7vXKRlO5h3vAHH@b}6V^mVr@|@P!X!!Pvqdvybv)}Mh;FJL*_FEIbt<<xjjh@A<sb{zF%;"
    "UcAgD{Lbn=d8I8bfAP;&5Or6#D@QH8IZ^v4Sh>9CVmDyX*s<rXXPC%+RQ)mV<-69FM9ZyDA;skzaptN_OO?4Eg}Ws8so96@L"
    "l%VROS8gFGRn+9<?deKhD3MARa)?CPEoe1krp<)F6#<^gl1FM<aj2bjFRj@3>nb~}XIZ!<+hAI5w+uze>8fyH=68w`9KV47N"
    "6^|PZ`zp=y(0rj_Gq4vIsx6f|cX!~qtv_S`7g>lJ;Pwzau!NZ-#9%{b$yL}<aqn>^5I5ppfvI1OWI&~A;ed`QyIJBL-oP@Z0"
    "TSZtPF;6q0drir5nPA4MEz7D=VaNp0U0)B8u8QM~Iw>#s9DU{xO^8bVWPR*0{m7fIPz|U5_4~8#d(d~#2ZwtI4VG!sF<dubh"
    "!-ANV}PvcI5^xs2zXwt##*gdl?NR)C8SK&<(MVj;k&G=@9a%l4P0z9qX^$tef@Q_5?&8>XjheKo58p|zF?_3xZUX#tbzzD2)"
    "n4O`36Zj9g9MCeV`T7tR%ndAi4QE2(E-?LX3{75B7;>wxed2Op?I`2He1nJ<p-ZVldlZo#x{&7!2c+D|OoSAAhskZ%)&F3o&"
    "6eR&*q3bn2iA9io99RW)PAnEoSRU?sGig)RAtu#wy&JdRdF{I))IYfI_(2%uuh`j8jmB~}Q#(f-*z``F5we2Vqrm?rSz&iZJ"
    "j3{A{UoR~Tq>q6YOYo=zfpuDRDrkI!sEC+s&$c;|T^Op=Kyj9Vv9xA|c$3RO=)~$-xVIN03Dyrl;<Fo&4y75e}S+i0?*Y#$g"
    "pUvy^`ltYBdckmQ)j(c;kSKL$2?l)>*+US=gLB)hu{SM)*q{V8Z3_1$hOQbUf%O2~W-`m6XRvAQgh3ehZQE8($XL134q$8;n"
    "OFfuyRgFJ?Pg!uCTmNV_=Dle`B1xoQpB|=Nh5E28Jin9p}9$sg30Q`iq`yNG`#N2=xx`%hIZ9e%bYxKJ_631_8Ua<r|pC`4`"
    "RY@#Ei=fu#77Uosg&Eh8C`O9aaos4Y&rlry~{dLWyqWdC@^?St&6mRmbPFsv5Jvl&TG?7M%%{`Q~H)@%y$jebv$oKJB6}af#"
    "L4{037N)fKmF90qv@0e5yH<pdGyH$skKY1eIpk5~_;<cr-}HSAB>z}hNWMLkPUv6^RCS-wxY%K|`(FL$|70ziOHR9(+oDrT-"
    "Rxvvp3KT*>~n8K2B<;G0IX$rZS5|vUT7XOPofY{g%)!MZj<7MI+71)?{Jl5<scn+{0AQao&><#FSU`b12@=Zrf1-!w0!7fF8"
    "=a^Wt{IKP2^YE-}!p_7HwE}-1cz9pM3<oC2Yo(T*yNGb^$O?;19(S)H$lg@9`-^43v#4!{N#XJ5;nwU__Rz6zMO-n<P0Yjyt"
    "TiIf4zO6p7t-=y-$${+>bQM&gmpSDTrM7NApX{cKRmn}dOp1Dc!EE+cOKpYH;1-vX%m4VF&BhAlnz!%SJ`1>JI5*vBGQKt1O"
    "z;&;*pBxc%ze+t!kU49fKavRYN7Mx3U|JaX@{`O{OfW<j(pSc2$!0o!o0s&%XB2*V=Tj9-^*vScasnB0O9k$)xOdWIMfb;;z"
    "PwR+1$w78(HzsG$W|sPWFal$APgwO5fTHjY%Wh9!zv9OZT;Jo{~62rN6?zSSRcsluu<(XEXxIlGF9<soYU5^U^{TYoLovJ3;"
    "FW?<HY3V1)jdg|UrGY8R3)3(j6W@6Gi=%CrcYQ+&2N*h5z<a{<XGv<MIz)u@BOwGg)aIAK7Xe!1SD_Nr^|H29xXyzkWL;Mf6"
    "M79e{+9+^7U}jjxv@3xGzvJ4V4sO>+4HlTN8{A)VoVMqh1n>p{mM^-^^%3ax@maWz3u*V<{_pkX8`n%DdP_d0QwoqLMa`D~="
    "npCZ{NeV|4B!U7hrsumdvC+7io)`8eT*tPFbqBx?#E}BTo3x$@?T6Y)`jxycDp_R9NGf$#tIHX^rK<p5@dut*JioXE6|Bx04"
    "d`hUR!3r?0q>-FP3Rx%v`TnE?3VdssGz@wPehVyUv*F#d&;LoaM(Cm)U!F;jjO=dYlz6i!UeZ)s!(tS!Uqc<;wkaUHtLXd-C"
    "-0wKvN@Ot1Xq%2)a7Wc{=#{<?Bk{_7%p;68bs8n3Ue62teh^+j>ApR8YAy)3fX%Fkz$Rgo_*vc1Xc%k!ymdGq#WNE5@eCX4+"
    "1?aEIXHTK$H!mXued%{hlY_cpKzAe&=;_A!Imv@dapQSUy^KaI^HB*+AEE%%3ep|TyvRJ(+@{{7?@509~@1JB>%PciqH$UN^"
    "R+9oF|5OxNHeVKb{_^U{hsARJI6Hp$_#`PVz7(G<w^(xE`;tc|FZ|Ps;@2Wr=dYgn=HtA4kWIaXRV+`|h2pr@X~8q~%h|G6X"
    "9w#=@^Jllo)~kH3P!%Zc)3m!*4J2N`Erd5mfrpo>+iQ;zsJVhn50IEffSyhriofz!I!`K8;?EVcrra6{PJb}_4^IaV0v@q%|"
    "3rB+yrvM!2OrJKF#HN?j#(&D6*Hudhv^K<g=ilwJ2V#uO1gh{^y^?>LcH3tqa4?U;9V))#LP+$JSp(a)r*W{7LrZ1mc#&{qs"
    "D(N*`S=e)%IiIhsFA=I*q(D3;#UMZpb}%d99Kcvr>4GuK<CrEBeFtCv^42jLyPESCO52xD*YdVajJ(xdF<boTb^A4}h|riPl"
    "_tctl>c!sySD9&Y?+4~R0{Hl;?PK&G6%@@fP;2Mk57t7SbnAKwWs8|)R<$~hDHxA=UtH^5V&3!K|US1WS=6?S5<l-^I{yk>M"
    "<T!u1dYwLf=%(pn{orW5DrWg_%k@cCESM1Nbyhrhe3}3HB|F)3FRg5nQmbX9oD`V-lfqps*7@<TGSHdjXD?3H^EAD<Dxd<FX"
    "_j40igh|)S+j@f#cTnM{-c;BN=CY7EM)2?YybI0QG8k!J~i3LIL5AHUROMg0KrT-tFB6waaqhM!ncxsIDNqvL91)lnbDg`ci"
    "y*+(dFoE@h^X_RzLf6xhno!f3B|XeUSh2wd?i0eUW>=9uND&Sq~DdZen$P$fDT?iG0QbTfKAI@0C1iYkwH3cjX`nWSlqs-Z6"
    "ldHMY(7?*QE~c;EZ4?-WxDJQ+;MQ09CddVG1!3Zx%~@iGa-d*6N?lwp2<*6(pk9lZPc{X2LPaZ>VaV84g%m}VE>e0?_^zCTm"
    "rYpL%}&s0n?u1Wg61NKyXkFO5{#vlbec>k!si7oqETrwG36U%4D`+?p6Jd|>!W7osk&7oqu-*7WPx`|Ka!hLD6iw~G~iX$>V"
    "qgOZao8ZH6{*EyopzMQnFr1<P<(YXCpTBEGOf8FsUw<9W7~cBFe=^0{f1wxhy&UlV@BF!^eCa=5`SjlJ={>#pj1e<(g~EnBZ"
    "uBHV?2M{_j3CVF-LM}dm~2XG(5fO@QR;hW4a@%U&0s)WiOt!jBV~Rb+KpP2gTAg+-Mdy=H1}*hD?^1T-8<B>Ha4=3!RUvN?}"
    "k}_^G<EMTE1f>7_LFDPN_!f12lNk@Nj+DeH~8AO;>w#>a>544k)&(rkk#Qm3CuG$#jdVw`?-deU(8CqQlN9*2m58PWmb;3}q"
    "Qt${tj0DiV`+rOC76;oie%H2(g?m}uh<b9HO{G2a(7{;4+pRkkQ-{N3Vh@fjB3lQ#Z-F(D)dH2(gRUts*ReBp`lpWYh(Vl@8"
    "0rpEdb#(x6i|9)%y-5Jc^JiRsk<!JmTF#eM}#=oHP|0M8uu@)OR8vhlI|4bWy7udQn{{B7Vf2EE8rz05u*&N2d5aVC03q5ie"
    "|06N}v(flJU7yUdi$9A`lhOFQ8{-f9@;ImQKNjP^KXdbi<-_=|#Q48tmW4FmHU5w03qw<){W*;PS{wi3*7(n!Oh)5B+Zg}p#"
    "`v$<_u{`a{!?xIeQo^b`N`@B<G=LNdBy_5TjQT?j6aQ{3!}JBe_2~+qwz1q_`l53i5UL{jeq{j9}61)*&KSIjlX~774C-&6K"
    "!2(+W4Ql7Vd@dpSbyQ3FBYD_!kdyG5)iEG5+~^aclf@*p}6Hnv01sg$3Oje`~RH?->8$*7z?x%l8WZ)kX0s-7)?}KBw`2!g0"
    "d*7n8;MHyHmcq48h&cZ~n^OSTf@Z_O|L=PM|THvX?+{2wmXi{sa>_b@%%82?Fnagm**`6W-fSTz2}H2#0h7FVBO{3kU2$vxw"
    "r{)_Pk%@N~o(D;J~`J?e))A;AO>7R^$@&8xje?KVV?#2I!@vlbXUv7>6>CcS+-q!f<|D*Abw#L8Q8h;bU|Lnb(Suy^}#`q8a"
    "x$$>^zTG|J@9Y|X#;a_Nzj5FA2Rp|9=DzVC-rX_&>Oid7UE?3$8vo*do$=597aITKKR5pUzZ?JLzcl`(Rtsg+qw()|jsJ}{{"
    "xqn22ltG>$oj+Z9~=LYf!<>Llag9JcJ=Ek=-|H@|MK6BfAfyUKR*3;<6qty|Nrs7E1e_(iqi0S1~Z{km$`w-_;ZYn8<SmZZh"
    "p`&<s4NrPP*<wzPmM5SK5&o_xolT^6-BUIziwBW)#?V5QeRa@k3<SK@dr{_g0zpsft=OR@Y_C8ioPdP*r6{Q7pOl+99y3^RA"
    "2SSF8&heQ*1&`(8VNynS`bKtAce2SfWN=JsJwvEX?S#kRx4`RG?&sxSzeGGu{6o}>@z%4TX3W<j+3YZcXe#ax$Fzy#}oiurO"
    "+IZ<ocd?#-6ZB`Hjc3hf#BV+1bnfr{QMX%!MS;rS)1JCCxNu*en->R<ZZmPZtZ<t0Se%31nTr+`%3fW><GG{`sq6nR05PQY9"
    "W>r-Ob{$K#Mo2WGOl+R3P^KA|jv2B-BmOa2kTNWtUYXUvcy-(#{mxX8UDWr_VuyJ(Lng-85zil^hS?kKrte~>>FRhtGOIG^O"
    "Qu**%*bD(J8x>UEip4p)>s81w-DWNqM9-40pBGnCIMhg$i6pwZWUK;TLx9hQtD-329Q~RX<;^ip!wFdP1AI3*L-J6`97?|v4"
    "U_t{MyKi@QPdB=y%&#Oj0;t+HBRb{h^El#nha1o|ID#<$%_Er;q!}iQ5K0^F?mM(@CK!2fG}ilGT429$*?A)sM$nN^bebeQO"
    "SwS%&I!E1oY_`=*WUfU8LML)*CJ?R-GnnJhnq|FcJ>$tL(_7k9{|><qiPy%fz3<6E_7?brCM51&OtaM+JWFUsg_=q;?AZ$t1"
    "dlG7aMH4jGF3M+BbYi3c1q}Qf%zt;{U{#m1oS2ku}Y1uSGqe?BD5_d9#E&PX3IK2oo&;u=*j)j}~<3M@*!ii%&Od=H1P@)A)"
    "watwxo=oDEkdwonFado_joXfMz&N3G7*a57KMjU@zYn|p!5OZ9#rl_HB!UuU6cZtWvc$+6Ov58P;D(3lBBl=tp^8`*-I-Zey"
    "r#C{O0iBxKy8Ygw!~_#Lj|m<n3e<+*D7Z$OffiB5L^QZ0<O94S1!$=>E&g(>dh@oL;@3799_+~$Ys#65Grs2D**ZpoCr+_&o"
    "nCuGQj#{jvGF(Yu}r3jnRZ*AV|fy2U9g>)V6jNs4$kapB2EX4Wm-0s4dIEw8Q;48lrIQ*uajp`u!}^y?#VjhnsK+>hA#-M6("
    "~s)=?n13ZQ_*Af4JockvOMwegI=cEXA)vt!xW8Y{C4YDf(@ix~ouu}z!E60)!tR&I-R=?o_8iUxN0J?h7G`K=4OzK=KS(hi1"
    "Oq^O4|YRusnlK{FCh8v{l0pM|D$F0Oxu=s3f0=*S*tPPoe2ptJ<A*UR`9zef%HpXVQjYy`shaN#O22)O#1j9F;dh3F|e-$$U"
    "F(0W{4!R>SQMWbw+f>88oO>C9UN4>wi-p?`AycCEs^#)^Oj!@roy8Mz@tB*%<CuaMQUJ%%%Rw>TsNF%9&Emn8L<_wpHfQAI0"
    "bD(5vwAA-W23Ez>rBZ9KV3fKoB7TfzVFv@z2C(3VSNWChA_S!+CwqEJ@_Yqh7ln=`pAL89-A5u6+?EVBYnw|h3E-0!8)5OJ2"
    "i~R!YGB-WPccpMP$KH`@49kK`zoD7mfqnV4TJY!WLkV4~4P`aEkbGC7PxD8cG|Mb93elV9)>)!e<=kCS|nh&WGv^xb1!~C?V"
    "C$0rLT|%V~HrlE2oa1CvWy67#<%mLD;CTLO$g7+|QQ4r{Yyj7VLE<soba^HV`GU0`<9wu&YWDzOi4QL&Irs2U}Qg>0t`Ap|I"
    "K*-JqluoGp+Ro9JGePD%-8R-z-bV1X7bSfqy@5k*vtUj*Y8jQ(lZo1ZKnsL{sV-h2?i+F~KR<i|?IZUuavl^8=s$_DjwsoBD"
    "Bl>~I+I7R-H8U{L1J;;!YJv&-OQ<PJKuUGnE20^D)pqT#jqa5_rZ^7b<JiVjU>QfRc*w1*&V{sq!T{dTA_Kux2O7~<rmAAtP"
    "V|Ml*)_9v0aIaHx>811GPDVFr{)6Y+1-GUVzyv)EeX`Xk~2_<=wk)V2M9X@z#GpGD=ca5-M4o9XT?*efQh)N+6XKAj63QT50"
    "iyvATmdHnuuo)Oa2=0>=a-M7y>#HwUAfH7%73b01M55p*L&ZYTJw`VJX6}1f`-5OHHBb8HLctcHBo!1x0c8Nrp;EeAILS!$N"
    "|n3Z+NDn?{a=b#?+>R?OxFnx;X8$-w|Bjk0CUAJV|8_=A87b4iEF=)pB4cTqXW>9D9(vecLnZv!erYkntPA*ethWUUcY!hW-"
    "Y!dp<$tF4vnM<zi9#+xw2OKs`QuJy)x8{wm}hHf7~X?0F_7CAdBu#dxMz0>W5T`j4sb+21SU7FJCW~goHHGVO-y>>Re?wYVS"
    "r<!DOzmZ8}dD_;I{@`z5LF2^V04lZ?4t=CfIeMTYb27()Za@V>`As+$Kt&0t5HlG*2^}4AR)dPBSewJM9mffL*vB~cx)D@L4"
    "7-UiY@%m;{JV;z3Xq_LV!#j7h5N=_j<84!pD-nLIXx6+;f6LwLHr9tvslyz)E~={OBG9kXaDePNZuh)C}0WgrX~@tB@%GC#m"
    "+O>G17}h;zI%r6IILzGQtEbXMEg?_kwjII0c7@+4W2`&-~r+U3hpE9mB`uL{NEHm9IAKxT%qfaXq-MtQ?y`W@g3zGa3;{W9n"
    "c?7SaMxTvweFf??B1i8dXR4Dmz}bQSaIG@qNQZ~O4tl!K@MsuK2G14YmPVSB7BxFbXgU<L5B=E`K%b#gf=ziAWP!1urfB%aY"
    "^BoDsqur$wMDkwEjHppUJm*9jU07I`!lSwFn4}H}SKnf-)=&%4RuGoNCF^LpPGU~%Q#L|-*VOSjjxJJ)InkH>A<H^uN0vAY1"
    "2?UNILKAeUV$>R^*@i!ewH0r1qSnBLhXWPb&T6WLx#}SFfiTgqE(8O!`tU4f%vyb+7Y~yc)bvoe8Q<6%AM8?lC};N;PsGIoZ"
    "H`FSh!;GJ>WntF-g5mLM=u_}iMUpd5DL33WlikR@$KpvJrvB#xXzTUGb+}ID7(vNjG2j^wQ+n6`GdXpXVLg+Lzrk|A?}!op5"
    "@6#JnWkgN+Sd9Vooc2pgz!9Ku56T!#<Io0P}e&n2t%zfV2@0>B*bg7ZYT8LMyL@!=NKvt#&~!-VF2><4!dkZaoyZI-#6!H8)"
    "P1P%P>`5oL!>oeyDm&T-bG_2lU5y)GJ2VmUv$NURU8n>}94TrZ!w*2JB;M^9Hz)8Z;O7V|W<cr0=5XEWc=@)ygZn0QaTW$G)"
    "pNW8+!)0yk1Gh8wE)45elUao)RE@tL?sav?YUoijt!ky2P`tbsvC;6$LPo~zi$TK(hT-TcvZkiU^e7-1>leerYJ8`YT#f@3|"
    "S60k2_w_pWvYEBcXQ?-x=j(+xPg${Zk@@pkkxpLD|9Hx?lSh6rlh<Wl?k@`W!)b<=r@p_McwVtceLQMfWciiPqFVl@K-JC*w"
    "p4GyvW}3H8Y`@9Oof-R5>`<_Aii77x7Uxa{jz-XqIZGk<+5Yv`WXk2&NDd@<na_Jet5Wk_|jY9`4&F%Bz3l*{=zi)uU2??rt"
    ")RxE8okWr?cGi{>mWYd|G(!1hVzy@LlE?%(iVX<x##^Ed059`YFXDEw`xgt(vg1*<MDG`Z?>>rf#+<rpxv60p>4F(jt*VMiA"
    "39hjj5H1m$HDZ-H5v;K5SEG%H?Hx^MrQEU(aAA9E+Uv5h>niuo_aftya|N&X?5PSP~xeg3@gSl@KEBVIq1nn;xEm?tmwXL4T"
    "1FXm{_=f`v0l;fUE3+e8}WZT!`Tj@gb5UZpeXVtSj^L%-IKARuA?lj4B*PSg?I!#>9FkX9~9!VE6W0oZtmIal|%A;kT7nZ!b"
    "wH6Q1#-i{hu0NUJpCX&S&U2klF87l($rtFFyM!>Er<}=!$KK)ZEL-@KS(?r=ecL?GFaI_$xWzO{nb*rwi>z4YUg3LJvy@VWe"
    "inZ2<&f=U!h&wa>vPVk#VQcE(_l6$H-(x(*CwLUygld8Cq6#NCga`$>qU)H9)&b<C&o<n<YvaiEhK4s&Wc<tR7Hgy=OWEVh2"
    "=qTnHH@7g(L=?W!^mJXraEWImOD(Q2*@d1?xaV&c2ng2p{w}^{%l(F>qfpKjrLQIumK6-Xu$B(=3}UzgU@QHj|+9u43x1F0m"
    "+#<f)`UQ&|crWQ#oam|x!VCn;|`z+H(-rGVWunc=z5W$DdllicNO-<OFbr1vM5h-8*fO4LFO1c;+?C>PnKyd%?UiGRIq*abQ"
    "_8Kr1hA}Em}^ki3x*(gPg6<WtPQcM?%89Q89UOJoekUhG|>vKRy;rg@U9|JzVe0eMT6Q90(`SO#Us&S(K7{C4Fk3VjHx=pbB"
    "B<HBFzWi)&;mhjFil@}%OP&uauVKdqW3L^`y@Tn{InJB1b52Xci2CaARK3A>2QYa9kN+rK0yER$^X6S?Jb+p2aQ$E&oF?#`%"
    "tKJP!8$lKBEHz;iKOd2wA}9<l(?sy!O!SRo_{j-thP4~csZIcVYcDw%2WHH-8)cU(fS@^L|R)vwH@GB!$R&$&rZ?$^P=Fntn"
    "X}z9U9OP<2pt|hhs<ii75{@cnB#P`w9OVm-7inJu`a0lh3DR7nA7m32w<4cOLILEw7D;{crK#DQQM;KHFT6Z<&P){Rh!U_xM"
    "!iuSd)6cU&%;QY^B~&-==8BIbEC_EcMbAIxX}vJv^mS2@RqDSq+e*BV1NU%vh0%g;AESD(I!8vJbka{b4e$KoE!mz1J&GfvZ"
    "B9-bzcrgmqVHd@d+<D~NAMlQdBa9z=Y$e^^`vZ54Qtpw&UYRw@U7Nv<Pbhy}~(u_jv-?dP{Y9m8Ea~m1<Owyxe*n-PNN*af{"
    "eZ~~!qQs}enVzL`*gHI>634BvQKxb*5@p?M!_AyRgNAC<fjzLk4peL$7C2XgpAAv;n_HzBxJIa~Cm?Ihwt2Yc8zoRqyQ2ioR"
    "te&gIw{NR0K8X}0N0o1dt81*0tOp@OTgw6*B}A=C1qhh60pfgz@GTN>ydz^-jkfwHT;t&KO<moLBN2qGk*$D0+C76<w>&ety"
    "I-(60rGw0+!z+U>*sWR~R`l@-LQ26^f8OB>@AIniraY(f*-lLcrD!j$zp5Bw%?uG7Au}{Gldb4=1p8-j;x+cL~@g_iMTZvD}"
    "^CC17)O@xLNq8;Y<P37CI}fX%lA?D0bu`AJE@QjY~3b1;{5KFwY|q?t;*Wp+gZmI(oKg@9$6fW7rM1k6~?r?8>R$>PKy0h@k"
    ";h4F3I|6DAtrjrCcniTg5*uD@j^eC0`j>1#D!u|CzN1UYI>Mj8*HU#WT3IgV(#Yn(FPhqI$Pm3>E`WPJQLuP=GX#$pS2w3(r"
    "0#^JJ0rNHltoRuL+hnoaC1A6EAYl24>n=(Xuq3x;AYj(ac<q0Dlu4Z!msAe~EWJa(Qjh?T=9x@lOTgwNU=K9`n<w5q0+#Shd"
    "9iRc0ZT^$hF@^ohbt1W=``OEFjz(CfbaR~k)KhtBXuAV5CXQoL|YROFb<LoYEcL&p))cPuyjK<{5u3}JRJXz1T6ap>aZbT{w"
    "@KV-Xma{5U}|@0_OVGf&>gIosR@89SNBKa{`8yjpn@+)Lo`=Bw%i`5&~x2C17(Buwp~NsEZIL2pHx&69R^dS;y>00(MdC5U}"
    "%%sl=h+g%Ggpzb0VWE&=mL0_NTlFz;sstoS(r^Z!EvR{Ti7-v69{75^^@SpMH8VCKINu&+NMVAYm@!JuhdefA#_FlU#5m0JS"
    "V{I>|$p(bGMe@?*mgn-5WO2CXA0(Sn71neJd?=Asr{+WQ~KN7IF|KAd@f!yOC30ON4ux5vV4Z8%ayCq=V4gpge0(P)N!1n$l"
    "0`~3>0UKr5lEmWC3QheJ0Xz5?0@nYWfDO9@%=|e4YyOddz4;jd>wZeW4!OLx1Z)qN|6j3WcIC!|>ib$M`VLNP#v$YGVw1&RS"
    "x#u^<3O<vWgFDC3PU;KRmGJY#j}U;gtb#LNW^Sxv#ohFvZ{kJbmW|})POa|vq@FdqLtQEJ!`-8HChWhCzO1U0kea$?u-=2;q"
    "DMOliMc1HMr5yr<$asjoF&xCcm<yu(oX$<0yL-u~G|j9NJ;fcT8GfR<_ykrLa;V)3sJ6yA^a%7&TE84t?127PBq`vu(`oS;a"
    "jljKDT+Gi-5V8!!&4t?_Tb<f!HlGTk6w)hjs-T2&^`oU!;#Xx3pHhGx{^YB}`G6MT*??-@9XJE0YR3Qaydv@vAXqTm5@)iI9"
    "9E@kv0tN>3BSssPQzk*tJC;N_vNn10v^?C9N5@e!+9%3s)zQFAiuGNFD8KD!&i}|36@U)0SsaUP3zBl%;!`LBdZU+Y2vEzBT"
    "FpklM5R>F|VaZ)q8O`PevOe(UY<?(BNnlae+{vlxI2aQU%6`cvEkGUis&2TQz#IvtDY<u<brF|^r5v>6iEs=hD$TH#qCb*dq"
    "AbUzcq&(6)KJDcQrvuxAoP+O_dylLk^=!9VSp1OIl8tE8x{9mUw6>D)^2KE%@CCmQya?(`8o(32NQ2&=uv0Ou1VBXjU7j!PK"
    "RJ`{<6)TkwB|LXjvNvJia?_OL2Zm{R7h%FlG(2p<>gnxOKuo)MN2n5nsiSxw4jZ#Bw%4aNCZlZ@_?K9we@r06`+#oSwIbZOp"
    "TO959E#N<vi>b#)lr4!8<gq*%sj4plge11_Ve-V7L*HIT~?0RdXOQVcbWrB-w}j6s1+=gqW}uwx7};5+_~NkJtAZ>)2Z_UH^"
    "R4(pg@w+2ZYIt*jtQb}pscg&x_AA4q5jwKR-KX2No7+A-m&`yJur=Ki8wq4JI&d$)Wf4I1J1{Ue%1EWFzX&B8YNi%ARV;pGA"
    "1?W2656S9THM)QCForzp=&VjU5yiFC)E@h%ziGxkvMVqcj??Hq>Fz_|?8)y9gd6vbgwjbh;4&Dv<A|R-tu(gdP!m*R26wPBt"
    "OBhr(U{m-(4yx)7`|?>(Ce_X36-puEXyx$L&=Yg6%*DqV;pJ*Jya}A%<@5vB;7SNo+_rQwF#B&9jFB0F={|yBWP48OUNG4qW"
    "vjaFaa`=l6!>}?+5}yzv6{M%o`l)TUhpy>^U+iEAgSOSjLMRtnCIVRX8|dZ)?me<<!4ot*emRo`kn?>?KgVi<IPcj);_u*KE"
    "`s8xW&MUD(>8&T1;#tsqF%xZbd^2$nMb_&!+Lby?C<1dNEWJK}y>Gc#_Zv9B42uQXWlR4ok~5at#vV{{d|R>4TIKpVt@=@8J"
    "XZu38Lq_<fn+R~x?m_C}do1C5F!?lJ}AY0{>J^Bt?(5NcVwYs$=G#0|Pvf90%<%k|z@ZgsWdeLYZ*bu)H?4V_75B<;4k};NH"
    ")3sscjA(feJcyQ5AE0Aoq7|ZLCs%ipW7yox&L-h7APc4pMr||>(Pp&e7F;C_MbAw~8tx!0W&fF3=mUFm4QuFuI@4Cf7)%*7b"
    "~H*tCy9`xNEA+7+8QqFAi58i%y|^rH8fpD%oPPJYr-z#>3k;djd?zvnN(!R<}O}FxZH^YNE)}$KvY3VsA&WTC0)l|ykrCg3v"
    ")|q;!f~ti0|NKe2bUE&++mu9tl)7`sX$xHr~Zc0VE(1CUeBgLE~i?OHX2*KUf1B5K;Aw6kO*Xbgv;>4}dTV=b`QceAtcy>on"
    "R*U%G}(aFe`=yJpN<ey4jjK!M1x?cJuM>|N{(AmHo_;0()32Z8ksm>#cffF}4+O7cnYKv%VxIv7t`Q=PqY=pAbUlO2MM+GJT"
    "~-vp5qEF1AsX-(3a$%t#BMnJ!U$*mg9YJIy*ZF8%W73Mks=k3uf?RT(I)j)F_t(I6d0W_pSAHx8=)nuX@MP^n33PC@(X24T{"
    "e3f0<LlebS3H=NL<}a$6lDF7xSc1vb0OXidittJ`#f>moT?l#Lrnbh6*pg>QFP^bS5<Vs&WOfg%=xtb-t|qV3!WkDF7+w_u="
    "*+UVqqt<{O~@$<qVg7`N}aDqSLzCzvIP6<1KTcxy4qe8s7<1A1>0mhL4(1@X2paM4JdkRwhlbeHf#mvDnblaf8BB@PRFr_Ka"
    "3p^T1rHIvmJX`LN#z9ICX6^EmKogB@<|EG@uN207pIs5}FKI$2e;z3Olu%6>9^;kQG6u2|(dV-%5tFFs;0%W%5@Gahgu3fOh"
    "amv<S=Xvql(K4h#!Crn0Nc`rM{T2cNBJ;hBpEh6gt{HtciAimGkXc3?PR9g;dS&6|n;RROPtC}C6r2EV}&g8jDO8xqUY_4ry"
    "Cb!qR8q!bz~!|fq3rbP>#-Qk*>!PGUwkK(E}YbUU~k<12nWaG3DER35I)i!+-C0>Ea1aCS&Kh+4D9jK03OUO8CaSerk+Mx`X"
    "L%>u6U0H#o;($XAxB<t-bjmmx)PqjjRmoZxSgv$(WWXVum2kkV_|<0oZ9mivV`qjfm25Qj04Ssa1253f2)XtncJ)%50k~B&w"
    "c8k9+5{Tc2sogU^&p_#5x<Br-$$kwZJ8c~-;DGw(#iMnV?_WBhp4X{_OBb@b2z+{xHdjM*6qeh5K#(^#?q&51Fk%718YN@p!"
    "*k-u=d;jMO}|)HxaK3yRl&b)o!c<;1F5+Cf;=K`!M3YKrB=z<{6VvFAJTf&b~FaF!n8Gg6CX_mG%ZJ$9zln2p2@F5X=dSqj7"
    "?83zeqYvD+I}V;DW)3uLTROt*Jy;l(yfk~UU%1=vJYyaSa4$i8A)D;stiY?qPkw`gH@|Av$p0v%nDxQMCLMzkPDfk)FdEJnE"
    "n2Hj667PzPh)~AtDM$Rn$?5R1vT)-NvSQ>yYK4k3h>1)hMxJ^W4DxH)_L+oe+dWPi_DH&>L?=Dm=1u#9(N{oN72lXRZmZ3P|"
    "d~;C~Gh;v^j}i#>-5oxVFy`?p4u1=l0qi8z*=DKB4ufjN&lHXw(gN1OE;8u#4}h{kFl#RBrjFE3s-;`=3b;c5>K50~4w|NhL"
    "i_e&Mn5aa2k4>X_>e{zTYeasE6@^n#q(6{Em~64chC}q7gQ0}w1edZAE=;HBU;`A527Wsxa&dOu_A?)Rj{tO+rBdnZKpZ6<7"
    "k5powV_{8XXX&Er~=x(v`xR0i=R|v$~8ndF4it#sR|;@q9|uMqxmZ6u&@Xs7Io2|2teVf*p!#atx2)sZ)2HK|FB+AYWSrp%{"
    "pt;U)Nc)Y}cDGT1RCP$`L*@3iCIeA~gxufo`r(9d|#jyupM+5pl9FNc1Emm&GrUA+7{;$=wpn<cBX<Ib<&iQ`^XhfTMGmm5H"
    "$XM6`Q(N4#5$^EV4PW(0lA;)|+dW!zV--lbWIbdm%q*f%e10PcBzLRc-4OwU%a(tn1>D%rx??DyHJA`=9&N_R)>FC(IL*MtU"
    "H1%a_vuy6q(>W^ws$}Y>i@7&T=dS0br>h5#C*H&L^NY#zU$36NSe~p?-}3!0#gZFyzdShdlGWwj?_Lr4%gg84Z1Kojo<GShp"
    "3MBei^=i)c{b0UUR`*LtJz|C^l&*zi=&4Rmg(y>fB4|JpFdrvk&l~Cvctk({Bq%6=lS&_&kmo<HuJ^h%e9vk{-^BWQ_uG^|N"
    "V0DVNyJLJM5+N7uky}{e6CP{yx9x=kve(>s4`ilo{7qF`pOygR9F&=`<@|pA_pNd+cBR?Jn2(<;UON6<)f$T;d^_f1O<ouJf"
    "01{j~57=aUadvg2f&tP7(oPChZs_*yL`>F`2tL#gG<A~`9p3g2JsobO&_#UDq@%zs(10>jnqj?tI&q*#3@a;7z3=i@$tF&13"
    "RyrR&1WO_sU)L;7gakJveSZ*VT(!#)320mF!`QC^5W>-TM#rnZ2EiR>+$5<^P<Nbg9Ra{MU*Ne?_{c#IRHq|6f&03v%`RnYd"
    "dvt6(UmrbvbW!A1dQp5TmOf_q{o}&8${&2gtmK#@e?7ZcoVd^2BJv==BOf=NWtW%5>UcKUx7HWg0TkmZt1i;Xa+0T?PA2{nO"
    "fmGs;}lQw$fKTo;}kE8d2x}we7Kw!i}Za_e9XOKcJ=6J`8x4FejEy4&+yxMalTjl`Rsi5dj4kV|2@l-Lxx2b#e=Kj;WD3Q>*"
    "exc_WE(YI-D2ti}T~5_g&6#arrz?-sIokTt0c7yjh~9^xI5!-DMUbQp}SNX`b$E@cHWGqEM7{x--MMOw$)%Bz;BsZ6_zcTD>"
    "mT1|@w|TxH{C&}7`WTzU)#NH<$h6Etq=8BSOrWB0ksmk$?EEMF#dZ}Zh;k?W~^?e9DnjV-QL=l5pVzuhv;3Mul;xYUK4%@>)"
    "g)Tx{29{#hG`c-55wKk2(^XKj)UA<hcpJsoh`Nd_1)ty$}6K?;WO&+|wc<{GdoIhD*FVflh;^guO3NTNvv;1i>@zUof&-0g8"
    "kJtIbrJp}2-un+Oip6?mJ$YF;+04oOzq8zbbd`Sdvy11s_w}-1x#S1$Co`s|ddltKFAs}{v&kz)_x(M4Lp_Fm_(hf*4=w!gp"
    "!l#S@fI)hD=d@AIzP!>e{NN)B3b-N0enc`EQ(d0al>vsd-(UG;$rE4lWlwV^;I!9mQu`SvvNkUFIQM|T&<Ih#4+U(a^jZ|pW"
    "HJ_b*!toERL31DMZ4I0vIom;w_sQwN`6C!#poVzZN^YirEbF>=BbvqbQD~shR%PI4PLO<o4PH;}85*@vz9&g@4;~M%iYrj`x"
    "&$k!k+ipX946|C8r0Gk3}AMd{V)WA4FUtzG+~_<ipGe#wc*-RG;z<=l6&><v)Se?2XpA9>kw^_<yCpeq*_ZklF~-p&JWiR&+"
    "(<ny;);a%qsE|)TYhXD1o$dA`282n}Sl92@$pEK9ZYszFZf3mOo;4*u2TwE8E>sc|IQ+uCtxBlqC()HcB{YNpMUVUby%4CH_"
    "ewF%{K;ZOhvc7!J3H)1PN_K>aY07stbo19&>s%%<-K-`<&(#EL+S;AJiT(k?T%}i|Xtgxm+pzE=&+}3E)Qt(Co5Eh}re|_Z>"
    "a8x;$r;DuVW8`sJ>#;t`b)3S^mfM6CHg!*@-`&Y-##|gsLXhWl#x6OUm{SZc`-|WmP8^=ta(ySr_RCDHH`0P`ybSvb!6RGd$"
    "#e*8)dl0Bjb_#`EWXQr-5bR!_!mzIQ?*xG_%url3brnKd1-O!!)Ul`TX=1Z!wP9q$y1r=SQc`-t@rz{Nc=al9(^1(^+zCoZ-"
    "^maL*o14+87g_KbHKPpz8+JlvYTE7_0fp*uDAT=&2>tofZ@yVFO>?IRvtTQ{f4>HPGWlEx<1+&Z_c{j={Ad_T1fKKI~YZdul"
    "^?!nmYN7k>UaqU{?r^(#<ZI9zagMoFf_V#qQlg2o6&y0&b-Rm@YW6aR&@96dKhKT1lK}!jqW3c<@hY_TMek4JOE7`xP))mav"
    "BA)?j7E@^V%n)V!Nun1_1x5U*G+cN3;qV!HO~LKUsEqBXF7UK7_Vw5DY$iQ0em~k7RA!wY$e=j-c5IOsV!WR#0}}r2^_z0~p"
    "?qM?-RX-Ya6g~COXjD?r~GhlPYdevs|3SSfA2{*WGXPf!LNEyx7ug80R?PRj+V8Z?R`_vg=i3Z{pZ;pYZFgpwso)1u4T5ZLu"
    "ys>W}eub>?fi@yOTCOG=ASZ!-p~zCrRQN*P?5^Oa(6#{hUrWQ}JzYl-<-8Sq7E?tjedpTL?$BQn#4;`-PNwo`Imcne{-Z>e<"
    "WHB`D10Q~$y7U-@splfq#2c(0c$f0pL!6T3(rXD>iGNMW9(zEBt^^_@v^x%30~ICUSdiwDn>VsEy3xIQVY;^E_ylf_@KPpji"
    "%@%TzuX?~i%UHHiw1ot@zE{Mr-G0DK=p1;R)X8y_1`q3;e=8J<DPiGJEi*Mf#efMqpHue8@AG(Ln{chh)kIsLCWlJaLM~wW3"
    "!Fv84TsymXS^Sl)|4Q;tNAs&}_Uvo#XWmNl+Z5LhN6~zbx4xPB^FvX_$>~)w0cRMw;)xignT8Zn7~>_8C{J#=DDmW{3<eDHB"
    "^gX6)OE{X#_+Y2VQ-TSocRE`lT^v$uqyUWc0g@{uO=S3G0o_DYxRu007nAK5s$NxQW2v;j+e!QlhK~8?nTTCCFXG4z<r*$>F"
    "eU*qsj5r!^aoiUgmoKYV`o-KP?VEffzhr{e@Y1{xW@=UxIVKOrsQz#3FrrPz34m<Y@I|`TEhsKlU#3BTVruJ^JMV7;Z7oSFf"
    "hI4aZ}luh0F(_2L9X=Pyq22|3i>)%w`YX8yxv@id?1M)Ce2^WE(D*#HwT&T!!#=8t2z5)*nMdztYT<~Re#&X@AItJTw&>0ej"
    "H`t3Az{RiQydocG_?u#OOMvvw14!643EB|lb|7%Yh4$dM(N@fRXmb=nX^ad;;i?=hJ$&9R*ENw$$x$y>sNC<_bq#tfb$5=C4"
    "s`@aB&))>u(hG67GkkRCxhF7vRIHq2Wy_`fB-2y*;YTmT#mD*X3~K{RHj{3nBz^juvor-OO&4%SPf1sG9RYPd?oT{@ntI;)V"
    "s-U6ojl0g=SRhCZTzx4#zV4nd2;T(xID^TXPv%<ZGHX{t1Q2s`WHteIl1@r<<soa{{*^nk}jUkA3it%mHSImqtyR>PS3G8&m"
    "a5+Z{!)M(eoTjJ6}C~U=`VA@yL~su6%9zb&Bp^?p;%lsUKhwlh@vxlLE7Rn5UVapJ(u$d=HPx=c(m_<QTKZ3_F}X;9bxvMxc"
    "@6<o=7|QUpBzP%Pca2@6|go0T)l7UTzOZe)`BvqVCE{UTWwsob+Uq#^=MHyno&&h$j^>$$!x-*O7!#iTgYuVg2}F`a<oEXb>"
    "TI-6HJ{E58ke3#?QgbBj~y2o*(&LKm{M{b<^8GP)8g{gX;pRAv*Sjp@`R$X~sZWW(WvdyXgZL!2eWa;rbd!c=d^kSZWNb{!;"
    "vwU^>be&(#K?wZ^N1mTveDlv1Cs#)q$gB%zq&R=RS{$aBzXGJw^(NV)f@z%>M;E^D&nK^rCf?%Fk)FSq%%7<L;^<o31u#$mI"
    ">h&sVXzNZCux4Pc=Q?5m%m!lMSJZZvLNK*khA`PE-V)CrA{G9Va`OD_X+=B#ivZ@BH8QJ2(7{a>0{iPKYhp$V2t*cqi8p=#Q"
    "K#1R}UTcR9p|}2K<*b=k_Yy&|H3zz4kvD;u~^FU+u)N8sfp+^K0m1EXGIf%%6DKlg<2X6%1}VeuZ_OWgE4)f9A<>r?m2sP>i"
    "i@zr%~p=cn(;SIS*pbdNW@@r*}%Q}^sogA`|%wM-Asem@|CeDYq1-Ha4tLe}y(Sxa({7?D^cy}^D6Z8;z@vhES1G&xth#AqM"
    "X3w-kTm(th+5|;hxvGv;ne1EE`^&3sC@vH9kdr<4W^P}ms0*U!N6+ZSv^WIxx1PZn135Akg8x{t5jjrBU!nKSIv)+T8z^q$R"
    "M6`Yep6{}M2_`tVa)|-A@MAK|eb09VShFAV$+^>CTuqbb5b?X{>~~GQ?~dx`0foiBei->Qx&7{--03TYK^@4X?cXKd!XOW(*"
    "T#>``;j;ihX<penqB5CQ!yns=AiBp>++UZPq(xEEI1u$Ff@pBv3EEH0Uc*s_xioe_Vi7w{RQI@Cz}olG-$^kO5RxCgw5)yFw"
    "Q{2Mc4FHh*oi^$I0<H6(6?lLL{;*r`G)c{y$_tBvL>AiQ=;BE4%8=j!EL;&~Dq{d-En3RDU+~OsWtDy^1@#Y1$|V?51NKfc-"
    "k|uFsqDuy%&(*D?-O&@#|OvZ~d!s=9+`Z4lo$j`Kd=?{C!52Mn6#UQegYfU!G#P}Q0@W_Qz^zjN%;l)7EcSmxU{^=?f$#C`W"
    "Wt5)#+b)clG6zgEH&dks>QpLcOG<A+H0mGeXzUb#$Xcml#y1wD-cv|b8^;)DRxzsO;Y+W><Yi>&B5MUxS{oIn-exwRPAH|j4"
    "Xs-BB(~gHWj&;?CjzN9Q{nAOFowhE!s^PK2$YE{j&@9d7yblkL2eUux+xXat!k|N|ZQplQ)z&OH(O5(Gem|}b(KMvVXVk3NQ"
    "-*d~26kvS)wxr}pPi_=rl^9t@6@#FBF3pkW-!!RnB_aCem5LPpG|I=Q<yxL&nTF16O%IzRc~unn`nuiqEj8E8QNpKE2BV^#J"
    "Si~2Zg~WB2C#Hhyz_-r|(!WK|=oQF*^?D3t#gQy`w`nlr5d%jC8s=W+PxUe$e+-qd#h+hV^{9A(CL2<~B^L4jR=*<<OXY-J3"
    "PD@zw9!Dmw1l_vi8OY6wD;b==ILtOGRE*(HQsJ0Iin^mqt{&tX$5D6YwLd5UpHwhG@3;a>dSv{iTD95!*?DLZbt#~nl!cLK|"
    "xJBVLJy=mL8`uEi}lRuc~G|Qr}l6g;MWF;DNEd0Ph>ftf^PNc&WcoF6~+H8GMgP8P%K|S(W+tsz+!;v_iSWA_ynevQE%AByw"
    "nrL^x1eaPJOI-%OiP2i+bfG4orCgxO&Kc@PB4Q-M2!GI6*mY45hN>=`%5=J+W_6lCb$jUHaU9t1zd6IJxDHuzrc$lhMK$!;?"
    ")LV91mBt<+K=n_x4yN5ma%DNWJ_?i3fuSbtM=3hRe3O6pE9i3EL$eO2+TUF7{F>)^{c49Zk<5Y*M|<P0xIeV4`<qaFI!TS8{"
    "@Qxn6;fuijUH)7&lk4E*gf~VyMBmc^Jr+zKpe(;g?Mq#!V=DQw^4;sY`^IGB>Qz9y2|QtYz+WIVE90CQPQMmqJb@mU7*UTh6"
    "kdWvaMu8!3Dz)!hLoF(U}-K7t%8uC>6id*Vhk#wwY^oj*F6mj0_5x6gVV|H_TQb{l9m^uuuf)>y({$Dp(AKMbs`oxa<-v&Pd"
    "|q|jvfB6OrvLD+CVxxU+EACED_+r}iyqLFP##>41Nj{n^K)4kK(*>*LSC_BCD$8ofq-t2Dkj_FN8yQ?cTI6!~X=JA9wypFrG"
    "-YE}z0LypoKv#VeMnr2YL(>d_ja~C5`fhiEo@O69OxI)DW>YeBAOCiiQ#Ieq>eX=Eel>#zm=iZJF)b4nV#x?J_NQ?$LSxGn)"
    "-th?V740V49&+IM`xr1n2p=TEfobu1rX2WB$4D|1@79JFyzi{&AhFmb<7GG4<*63XK^}R>W{|fE0aA@vVq>+rmARY?6%P8Y@"
    "u<`$RW_!FbF=<!QCyOiZN+J&~&9)g^b_`&tPYs^;<gwQ&cxF!dP06R8=acfkoGLrth7PtRoe$Y#S3U+IHoXw&U!__5e|B>`c"
    "TZ2feBrEcjput2&AfVmrDi<D15EZpv|3yM`t*?-`nYV`x~n?fzJ8S;YKk#I=B1+uG2`P-P`<4GsPP{;Oce&_sjO=F$^pZmjm"
    "Owc0XYj@mIa4eM8hBnP6><~AOL<(onqb_UbUT9MF=cXnLE`UVI4ao>E$1uc}*i~@(@g0K;L;1iX`Mtk@iR6xwAfsN{z39`Zu"
    "W&L%i&#Lb*Ox>&K4ZtzN)RvOOud}PT3Lxe^XUEcTPV5mI)qQMaUPI{gsE|-0rWDd_sH~h=$`1YmICdek1MONGh>D5^7!+(Aj"
    "|VYoDpu82!8JDW6dTV!h4C1<SZmoys#9AB!V^lmZp22XuI<`vn6Z`_+!`@7q4UwPt4H6f;d8@d0a0g`PRv}R`1tS`6M6$!K9"
    "249)C`?~r%iY!#qK2j@~fB`Tun0rwSy$1G75P-sVUovX{PGxI(T2jG&Ap_8vp^1=&+D%T$X~Rat0<4p_y8g!^X@oZ?HBqI~J"
    "7+*>5FjZ_SK0sa+(*k`w?>A!%ePPf<oDS7ser+MfSsW`>omh8WN4T1K)+GB4KuVgPwa9$c39(0M%eu`xDX)5Igx?;`uK6ZST"
    "21LT-yy4yrc$6I9YHpsqXXC!4?$)i4wVn}yX@to1mtc;xR*qD=8f6B0szTAdo|Ff0pe`;mAoxXH+tA6U%*b&{DGJ;!EnRXbO"
    "RU6T*>FxR~2KYHng`Wr3V(cPYj7F(Kx;0qr<pGeP`$iT9vd&tBwT+4CnI`wR4Wb*<Y4+m%_(stZk?h1&7qesFe%D5SHmyUqr"
    "uqh_Y6M6}VE>+5qnV_jmo53=WFgyarwiK(W@@*lq;(E%-5Q2Lg1}*v5;7)kO(kwk-)!RCBuLYg54)K89JLRF)!pE+u%sFwm3"
    "C_g7_p<>8cuQzU0@nofF<0TstpI4h={Poe3goBO?=#|n&#$N4AjTSo3dl3Rv7Z2G;3>UVNl>CiZodoukM0Y5^0vLgC?q9V{>"
    "$CzP+Nk;i;330sWK{03S`BH7%UOSMf0bawAObUI2^k4V7TY%#1n_r!8*HeQ7q#QH#H|Wu>LyP(@)Gre=<AO>CEqHq#>$80Sl"
    "J(n50dYzVTI9NC0n-q<r;Y8q-UsgEH~25(`au$&_(@s3+l!mWY!HZ}-1)T4n^?DuU0x29{pIo+$@0+_e5hRe)Cv8shPSdVT^"
    "f84{Z!TlyA%1Cp@cLo5{@Le11IgJ^b-B;&upj+eE0gv`zLhPO)p512{n;2KTvfo#K4$j8q5XwD7&c>7m+N}v>$gy^7Ah1xoH"
    "E~~U+!`~YiLF6_1ILL+GSz6eCK{yXpcYI?BePL>@d344Q&ECUQK!TC9PQSiwPwTh>qxsbRUB#mpKeXBY5wTeFf%HE*#t7eTr"
    "ltQUI$qY;4bG*cgoVSOmbg#X4gUe01A6>XCUY>-bd$u1CpRO(7=jEO~NKL!xm<_1!CCcLG%3-V2+hun<1vdp(5L$t7Q#`>3X"
    "mmr+ySUztOFsRzQ-$E$r)p!{XL({7h4C>iGYt7kksUPSa`?wUy-ehYiA5b!;fse#kR%T#8Ls3tutyGa$Hzi(8IVF?yA5joFg"
    "VYkLD5)Utd4ngcHx4-3?#wl`7VR(k!^po&n?(XDwGGw&p0j-|S*(hevu>wj=-SQ&SOci6R1BK!omHGKbvZq0CeD6oU(h+ETW"
    "g9ZiOXUR<t5ZF=LBpVE7RUdDg`#KsNp()!oH*O8Jv+sA@n)q&KzUu3D+?sB*fpUOIzuVdL=7%ur#uT>(NJx+!c;q&wThoT+0"
    "T_Jnz2#}a-i}+LY*A&KxYp{bKKQPxGd$~=)5m7OY{l?*N@x~~6jZ-DW~JSl{<8_riY45bZQV6epCM`qjXgl(oj{|lMz`jkou"
    "T>YWBNL=_#Ap^i(3=YsMM7{HzQV{8|{qRx;2f+GNjf8Vi}rPmh0ANjc(2O+Ky^3DNDJC(V~fk-9(yQ?LuR87aAq^ICyni2c7"
    "CoCIAmrr5PCAn$gZcQomzObnu0OkgpjT6s)vGr=79+!qV*Ql2g&c^>J+5F<B@6V{iB3)`&@loe88=fjuyZE5=*L(IIB&rnGM"
    "=%aH`eTSL?T+|ckn&S+@N-LZ~GUo`!`wW(V}Lk14By?uWsbF*V;)W*>0l;E0|+TzyGYI6~nBZ1(-T0C=OXt)|{acdy_=GASi"
    "HM|zPh3V!27sUgqX7CD%TAjy1{1Gn07gl-zd+EXuovq=+g?k{t)i);q%dz9n%)bv6tf0K~O{B(peGt`W9W&#1ui`hYkny&}q"
    ";!B`GcG~?qxa4$u;ETy8mSO&Z(hd?cd?Of4fzW*^NU*(@bHU%$qOK?w3fn#ZNM?wfFq-eH4)!h8gXl?4e=R|g=x3Orh*USOH"
    "N`V-I~$?&(PBZh}mFcIbvf#SnD(<)O}312Cf9%nh>ri*QK~MF~oOWMW3st=1W;sJ29N@mg&8ZhakQ&>-Knna}BqK`Q3xkG2v"
    "u&Q3$tYYi6qJ(~gof+p>pa2$!!7%#vmX4&?hLtYK{0hz4FWL;SzmsE>Y~V2fMB!Sns?Sn7Vq%#0Ql^C@R^elRoIq|&V!DL_l"
    "=+AyYDlu=|vw?^BZ9Wx_uJpL;)(~swBWYz?tVD%FoDYnJnz_aE_k00HdZana<-=Wnz_`F5-&B5@UKi_xU8XbbZi|o3=TRY=?"
    "kW*DHb0@>CPSlj=q_=JDSQ%KT?L+VMrQUIC{##b2zhh-22+&tj!02kC|1}iDE0%^z7Rs1CNxhkxCYj16-rO~~i#JUyD=D&KW"
    "y}}KGq^45s!UDONy_9~vtnUQ=AL?DSe7wc7}Gq<-P|bB>CCWvHJeRUGR;*o^NN|W=E}FGg>~wo0hP@XFSVIuX@X}c=0wU1OL"
    "=N>r|pHZCP^~2W>&J8W$9uuFZ^_3d1%|Rrg%nT8JS8|=Fa9tqI@G&=>FWd63@zV^evfK?qtEjdCcvaPBG94p5o4}B%h*RlMF"
    "&xC>I|l*&<C6cd=L`XsSr23SV26wJ_Y%T)Bpu&!#S}bX8iov+Zrl^&pd(l`Z^vktsESFqM(t2Cb&d2r3Dj{CA9New%08*b-~"
    "Z^ycQpi^57Tmf1{ipr?7dkeH^Mcg5`F>n8k}DL)xJuRh%rlb2tAQOQnJDC;L)N$6;v?G*0HBuJ^y`9|GE@f|(M{~W`3^>;c`"
    "oxx71^v~s(d(}_#;<gi?ZzTG`mjF%fj<Z|-dHfr6Dc?j}<Pb|DKS+zY?|YVo?kF`ia?buyYA6??pSnyXSL`cHac;@pE##Tt`"
    "T|m)6f@VGW|;gb=AMeR$X#!e`)+0!lc{GJ%9>47zRIDNQ)4zupbQ6S8j6*w)KzTHm`)5ONe1x+F3y<yt4J0p6)RVkktDj6MU"
    "Dru4_dJ%Q!4G$f}Sp{DW-X57^&qMNlwLD%+URWS}~g&^NnH^_Z2I@RV*vXyu!fnJ#RWUX1U=e_}z7(n#!Nf6Kg)1&6PA&uqm"
    "hzhMpMH85W^GPuP|}5xp`-y^;#eOj0Ky6|<seEYjb%(HD{e&XX)-#oyGqT2vyJIsHMgd}xNBW3F=sV{a$*Hk5<asU`d2HpZS"
    "UXf2^)u~XJogSX1fTy+zP<uBeAhWGfzrb#cO4sG=6k0nEN<`QO%B?P^G`=Xc*pOqTb_(#3k#A+B?{{dvu-PG_CIql&sj76eS"
    "UqRV&Yk~hwpj?S>xM_k}S*ST~Fw{)VteLx*PAC3khN-t8V9cUBO^jqdp97+%zz$BV<t<bOg#wD<SuO@@VcjH{@rgT44Z{O)8"
    "kk(FK$1){7x<PZUNW5|QzMx!&>+EWKF_fpCUYYNsu_5imtf|hw%#l=JS*|1tah194B(xYx-PV1>MiCIji*=uDmNyXM1m%BBc"
    "FIax-d=H!X(84LJRn|unf-!^kz`Fq*zR?ETO6<nX$-~uhPUNrUDkB;Qqoga^O`qv8MSpG$x1c<RV%(`Hml_kC%&WAxEW;3ov"
    "={#S-61=16LWwV)Oh#k$8#e|jhCGGU72V!`RT`ulBBeE(YH^L&#MQ!rvKKggLNsW)3}Gha@m3-jp}+Cvx8O~qhuF%}L^Cs_@"
    "Jxn4<<La4Bt6j~L&4Cu$Z<#<NHpgq9{zoVhyBOVEpwpC_d6rcG-WgHf!JyFS=b3B32mF2rrS_7($F@qjX)ocQ_N$$+>f)&3x"
    "!*dThlBvnv8D1PH3yu0SH$%&qoEfxkVnBm|ao!Zl2&(}MNavV*+>R+?%TS#8B!Nze;!qs{Tu`>@`1usj0AxufQ>9?sTw|eT8"
    "SD`d%JqP2P#h044#n||6dI0MpUSLzGV606R^IjSCDsPaZ|=?kc?m3GVoY+_@3|p2XiZC8=+Sfv6$2a<z(lNvDMVu=n;=<906"
    "x)aqO*6Lo>!^Z8DIrt>U5x7HuGNKugg`cGj8J1hD_SSVF@jH!FZm0A+yGNiccUff5)p-M}ws!{?Tge>dofwi5M~-fSCgkC)p"
    "px?x`_}X7~O1pZM$i4}O|ywV8^p0g$Mo{us`6M{RtqWTRn&272S+i7_B>aX;@~CTGpAyenBa8Ds0$#R#51RKUDF^pGzY&z$M"
    "_xRi}t{bRk=#ZG<Bu@L9--%EEc?^kG5NiaQACrNo~!{`OUnQG^OGWS6A4I4j=-%NufP%(b5&S1>>#Ucp~KxwCCIki>n+U04$"
    "-|(e+j>{gwG6z#LNY0dbrWTX!__Euf&S)N<Gt^gG=j`eSscekN?O+%#=oKq}Ow{R1R9|{0@wk6q2HB>5?bRLO{g|R!-*KDT5"
    "QuNOwwhS>dj-m1+h?lWKU4OB&EM3SIyT0kCU$8~OnWQ0g~%;QN?g=yxk0>WuGGKi?-gZzru5`0{jab81xbfsR`>_#Z#@LJH0"
    "CPBn$7l8D*<HBV5!J-QcwkBVM)|0c*9Rg6o`&y&>&GW%b${1&k_Z0r50JvOJ<8{k~16(UJ5`c^NfX<T|9&7TQe~Kk)ZjTwr9"
    "o^*3p<+E)X&GXET>;OWJldi8`<n!!zcoa$zJ3kSGh^7hq{qcmwDg_z&#T)L1MS$Tv$2fE!?Tsu^`oI)D+)`62WJJS@ROa+0W"
    "-$`;-fKscF}3uA807x!4yc-wq|PbV(u#WYQc&@({p?aT{{@^@KOwpAs5E~`ByfpI<m1*>DrnW@a5QOAtWgQhE5$7mk^okSf8"
    "WTiX$s?j9(B?dK3iocisEPK4nwp4B+>b}FG(ows~qHa6!^~K2KCO>0QI+ri?L+KwpZTn95-8`Fs@mdSeTK53JZqYY`=(dVw$"
    "YDPN)(p@D56=f7O&2r;-mYur@%%9ubOOR5uGwOe;cf-K1ID{J^(Is--|$jJq5<n=VGRJT#mFw`^i2xbS5aC+IKH$p%kaP~9~"
    "BD>k4g*62%Cj2D~qh%h1JTSOVEZCN(|+r+c%|R<v&v_?W$p^cnWqCb`ryf`cEeooJU2+5$dU6-=`CI;alM0XeyJY4CRw=O|a"
    "g`^bKjtyQ5c{SKtXklPpXrysE3^?Qu%-Z8>wGimN4b?vZ$0*$;E76-yU{0XW{7)Z&&yVaYE1P0fZ>^spES5)~`cZr`ZETjdt"
    "L$_wo|OcvixHvI!Zne6D*iiZGP9bi4h<>#Prv;LK-7U@6e)dqUUw+sX_vASR(qU;%{gkgY#TWX%Wi95?Cq)LS~_YADt8F_XN"
    "MFdz_Sn!DlN(C5mp-LVYRsv_vbzMLd=vO9mXhV}0tfr1OJ!o~I09aG<XoW`MQ%yt#l;Lhkmgf9WjtShnOikS^n}Upi><H(#M"
    "$VsLt|to@6Auyy4TRgKG7r-a&vTKueggQ+)q+mP#Di{FF8Lcs7TI>9AP49=77*N0Ya$#A-89k+j%9JnvG9n@AWy^EgZtqnDR"
    ">pAIuP0-Pg@jYYIB~hDKa^mmrkKuU{WWu4R=nBA6VANNWgJiesOgTj<Xur5YtXWIwQ-v0n2)~WF~WcQd8@(tIyAmNx-+@2uS"
    "p`gD}g{9v<Uw9fV{o_zs%&XjzbE@f`=aP)esuJOmQGVPj=2`rq^q-hg~PLl4qoeXGn2x2Ixh)SL2s54<`kv!wD@(|iu#nvH5"
    "h^--cWP>-D%p3(nWj57@X%kwrf?8*$EQZwk*fhtcEc;L`F4|WfpS+aoRFHYKG>bkzTZ<r#syipt_%`T{p#*~hx(x1b%FGO+X"
    ";?|{51}n|rxIqUONk+wij(9#4hi@A!?bdPDEzUZqHF}v-=L)C|798LhN;jF|xeF-JbRsv5nl`7?kmP6{dOq=7x(xtB2<4V~<"
    "%OqbZT?+YuoN!JMxSatnKa4X@UK7oQQa^->aJTS#d+{C?<rOd=km2Lmv4_tWNv;(Z#I8J)wF+*Pl1U3{L83PT5~gP^5E;?ud"
    "ni{R-4(@se_7+RQR6S(5bsMY@<`RdGchJRAw8(oo?7?v1Omx4tMl-tJ!RR$!7ApOdnVGrIF=7aqV4Ny3*Rd`Wg4%$*p~#q#E"
    "ihu}r`vNG7Q^=;KH~70Be7Iu-h<S!M(tPyQ){J~7TnFK5aGZy)*R_}eiqdr$tE-~v!qw0}Fk^!7(7wD44pucfym^?y?1Cr|I"
    "N>I{BPu5l`-%d>k=zU#=`*2nn4c`0T;bzagt&Wo=-5wLG~B6MCXQ$4fH0G^2E+5v_qLsgHI<JrMf<R;>wL_uCn%WU^WZuDLD"
    "Z8iR)zo$ge=KuD8D&<H-X4tnKL&}*tn*sMa32!Tr?2$8sLof_wH*|H=*Im^QF>B14ZHwQTrZM0?N6F;&=FfJq$DDljPNb{JT"
    "J>dXvX*OW_soZE<CkrY!fl!=DVA9>9d*<wyJ=YxnlWC=zP*k=MvWR1riOA;r^+zcNhGJ3zNqBqt<EG>s?w~6#%}v<hG#~*MN"
    "v>SO#^v2x(B8N4mzqtSM4!TpX_>+rfH5T?aG#^k(k4&RbAWLk*eC(W{^)<JC5D=b%-`^gRZ!HR#r`2NBS{(A6W-FFpu3BX32"
    "<YlZhM0ym)wuX;(IyjiR`USY9%0BeSX7O{&)LPSU82j4LMjjv!<6Ue>(ZIVqWhHC9n5IrAdO*bd9h6{DzG>r)S2Kc`k@73?P"
    "55)qrXB34?&5mafLU>cuCZE44G*p;%;$?}yV68zt>?RHG}7D$3@4n7=%uh6A3sG%&S9mS>-j3N%hzA{Z#UGDpBxPeTW>BM2M"
    "eac3{W?PnOv)=~^+YHcCV-8y_VM^6$n!wT1C=$LG2N=t?bIjVzo7VY%$c$UE3@|Sx(U?wzy-5~Z;d+dN0q2an)+vSq$`Fdz$"
    "t<8t8?D_=lqdw_@wIAmSwNf0Cfa6?<tY|uA!83HYE!SAM$`!xL{dJs#Qzu($;fxc;+vInbl7SXR$a}rOEQGUX4dV&LC2xXDh"
    "Qo1;FYI<O2#iZ%H*oCbw2k<>NT@f*0^R>c?=q=p@Woc+l=&604TK$K?dVP0<-He<K~!<RBwgafk`pdEPxtD+x4rD58F&3Mh("
    "H#gsK53nCdncWX**Py(!z<Os883ZIYU8MToVjho&1xH`;J3L7fF1SBp+^yLESHxJE*-ZifZ|h8R;Msq<R?(l!GdfdFj`Mgki"
    "cux?VtFnBG%Q8OYzBkHD13v)9o3eaY-3Tw%>GL(A)jGW4@t1ze=r`sI*3M!qv%vKV(QewJg4|=#6DyL^**0>!ShtUC&{noZc"
    "ubIqVM{%&8FoObkK*8kknz(1t`YIa3EGk>7LbLiQkN32jTxDJSeQ4#wAs*w;L)j6A`1(!QQYT%K3Dv0zJJ^u1>*Hm1CDr2x)"
    ";!+yoYi9o_P>Lrsl>W4Q>di6v~}RlV0LoyNADI($A{MGIWubftX6uY_5F_HN~Lx?Zpycgsr1(KciCz-x1Ii<<h|RDoYwX}N}"
    "(bmTon<tl66H;9I<$cB7*F6uE2uYE?>n<F3a&#5EL(Au3{@?rG3RhD;D9I_T_$%{e5Fjs;KUE4(qr6H^1FV++7FeWX?Gb-x!"
    "QTtwK(2J+z*J3vF|%u{s8<qiu##V=@?2X>Id95!{#%)=+kKz)jFqxOMTxS%h?<mZ4`YH;dr<UM)vW(@!B27C)@zY~f@_2oXv"
    "x(iJCdsk%-2*Voz|8%LbATzwM3TFVXhX*qk=aw<bZ7UQslv0}}d;e;T1rZvh|bd*#r2X3G~u@e-)At*oYE_N)K_pyVdiohc#"
    "GhynWt51b6^@*M9UOGWN8W;+U0tREjUOSjSZRbU*;C`c5%MNv!%yTem$hC3C#TE}?7sau;&~klk#$yZKk5#*oy1t|3WbwVyN"
    "Ugq02LFnV$CA0lXB{tF%m~`>T=iB0xW~3W&0+)^M{vyG54D{6C$*fddUWfpVxMt_(F_cHv=`LJZ?NsQ$y)cK<$7p2(Z;o6e6"
    "|a}Ps?fHDCi<QZR4euqgv|$vmn0==_sHG=A`B9TUzccq!lp4xpyIiC~={!gsJ4kh&DBJv1ME7iiqLhI0~}Otmb(3wP-Zz50T"
    "R0LQ31co<`{cMgdW$MwHUAVqp73NFbuH4y1WN%Rb*HGL^(T#w&}SGnAg2>$U1S#&R5uFsOd-6m3}#TJE%}!ZUO~sFE5;Z*?Q"
    "x8Ae9KGgdFqTJb}APNHvrPtOHP&v8J`qQj7tp6f$L?VzqxYO3noWPMv76tRgQ1!59j#uFp}F$h3FKoBYr2B6LcQ$%ypnP?&W"
    "W^;0f!H2z}N*Mn}wWYKLgES?z6bRI4L<_KzuLKCTlI)_5l^Qw`qtr1&s+Bq#aXMnTn1LvSdXAZ5tahU`!xX7p>rS*s90W?Is"
    "7@oIFHEiK>gYZ_CplgY&zrGhQd+-eSy3!t9I<B6FpQT~dP~JwP9PZj^3I{5W8o=%=MvXCwM<ElXH_Lpm{T07g|HR5tWG{{)S"
    "KhC%5pm^XmU5c7sl~0j5zcTd)=F39J2LBG_n?W*TW8Ea%ES?F-W10qmIaDzyb6lQ-8(=#Ma?3V}O)!y62}hPYCZEE*wah8+A"
    "j^`r=aQck#KsFk_@9JbA%3g|S%%T#0V`q&K5R!@($&0`Q@FyLQf|i=p&pUAJ?S3#cwT9LGfwWUxUf9qRkgob6L(9rh|$%2s8"
    "~VH!$HpibchW+4gh^mYeqX4lTt+w9U4LO(hX-)5t;9RgL1xUbt<P2<e%C~D~=6tTC1Dv8e|5hdbV0l%EZw8yq<T9}8x5*$Am"
    "Y^SS(;GWDM0(%KTW(z2V@14*v?o^!D#k6fP31v2x=5|8J2TAlk?O<eTT@!?}K4^@&9)F-j(!9l5Z}!;YD7dx7fG}|!araN%3"
    "aB?}1!Gr<kfF1&Je8alNzr@AD%POy+9+zcdb8(7w-J;a2*`}X(=4YWqs_=!h<O$}%>4g8oDY&cTx_v)=N)FL=3sz%h^yo<L+"
    "<c};v7$UlUdHjIgdrqjMTvgahMm~Rd`Ec9R_FXa0w0rtv9vEuT@C7sez-mc}?9{#UwR#k*0B}UmmeEe{9n7z?sRY4zsXj4`b"
    "DnMfI@irAvz#rK%8i7)Fr7HEe0V=qI*kz=mQepi-y~=j73;Wf^SDAlBhpifl&`<<3zZl^Y=rm0tT)Y|*PSO9w><z6#YOBSn9"
    "2>&0qBT7v>@(W__cQ0CNBN}W1ehmCDsq#r20#_l&4XioRG(OVeKTiD>Q#nPk~O+D{mtt-M)V^N*nSsI%UESDC6`TI^xU3-l2"
    "f+~)o_3S0q&J8YzwtM5efdX*n4W!-esAEw$+LSnEp1Fe5kgbai#AJ;qXjq4>tyGUH+%YvPLtBSjmDpGm*GfqDUFR^RmeyfUo"
    "dxU1{79FjAVN?^R;P@tQCWv(q(&YF`5jBag-I(Jjzz<7)JB$FYa@#jJGF6P9iDpOaGAqwv`xLzwDG4L`F+pGca<_a{X?w7PF"
    "aVdr$;tXbd+`2&eoySfH+x)+mm$|D<IK;C8m?2pKn~>)9J>Ig>~2%+B#IZJEpNvo8vu7PGeOi%NMoj2~z12GM$jQAME6z`*h"
    "s;QB7Z{5ZQ8$6%<;fIPFFHLa6bht+d>XDch47c}E0CBPhm!!2Ph66UZi}Mo^oo#)j0RHz`5bPa#tGAy{>(<+@3W;6J71gwaU"
    "KO3=qrEkgPw1!9_os)L9_%-zlE(-2)3b}(S<%UwI!7p)|829n7_FIwH`T$IH*sK0EPi54^`f^5Q9Bl)a9f3q`gYq@$hW9nIg"
    "sNxxVi|zZi*zR%tIQE7kcDeHY+|qKg_(3*YEH?f@YXS0?-92QB&pICW3VB&8OM7mj1tPI!78*CUOnugJ^`(}pms&3VYg$frs"
    "6G{;acWT&Bo2E{Iu7;X#X4;2S<3~>t^_A7=QwlQqx#(N!C8uE9_OW&qZVh&h<3D<&0z+=ujLj(TAYWy{at8Il0j;llhQ_XI-"
    "4yhB09C=p?86cVn-3N4%e4bn)58Bv~eM&+c8q&zm>EPw(;uc)@SBvDWLgKBZW?^!wctrp!8g?^_-^UvvqE3ucCdo(TUb`vvp"
    "Vp5vJ~ybtrqtwL!0UMz5^H-`8`BP5z9YYedg!kF3^n^A1Wvx6C4~1H}~*YG;NKtBh}D3-hZ?=1~BIjon&0%J72LVc4klGC?g"
    "8_&X8B4%2lvrm_x4u?}Z#VJhp;iK2RBONjbol^MuPI8)hJ!!7I3RG!fvMR`q<m^Nvzp%lu()q|-NK%i>dI7~^S^61&jVU$dm"
    "ewrP^s+Pumdd{5QF&AE^!%ovLyp!>bvJQ12iwR7xDk6m1Iux9Jwhn)yb?D&EdsE-JG2eMF=J17e2$9Qsbd-jh)H-yzf>Dx!+"
    "J%DVOs_2Wqs=ev?&EZRl>BP_Z_C|ZfAUc0VI05z;>OL&pNgt_U1iyWcm6Nm_?CZ=+S^58?Z4k2kJ;;N_4N4b{>kxW_V8-^^y"
    "ck>4_V!x561_7nU(2w+3Mi%>tVm&d)IqIu6g~^e`}T3Zx8#VDibSxTfMFFj1PI$<68;c`F{OFvVL^)#i{h+x8C=w;`-%}Pd9"
    "qh2ao-mPm?rb<N1A6mM^~g;nlWE%PlKCvVbG*bho>z-ui0RqxJAAKkVNgR#}l*#T(38`h~kvp>^_rpH;`-`B(c#xYeJkU-!r"
    "CYFB<#;sz})$~f!~60W_~)l&<WF@O0y{kOj<KYx(v2hhFSS01C4j#482m*UygmMz|&7JRP$rFs32^|nY^nEa4evY|WHY+V_v"
    "{o(uF6PCSBzStiRg;#AK><`yPo@ePC)4=EZ2dw7@2Ct^u-SL@!RhE^1e0u#hONu0ad)!}HiSL%#TvWaC|5ktPWry`c9b5YP>"
    ")^4QeySpX@lWw4efH4s65KT(n`d8|j~;CCvN%-7#P_SGIKLklX<%%Au716K$>s{acT?@J@YWGWj)}AM{3O0q+sModb%P`wtY"
    "q(bo?E<qdHs-4xH>S5yU&0o<8}>8rYrdj0>d4o4FAYjb(*o)DWh--zL&V!W$<jlI7((GvC@8}E-K_AR@E<4SK=+a#7K;_l^3"
    "_JWo=I;8}W*wa=pUCT^78yl54S7xc2sKx)Lwv<0DR;r!Fr7nIx=|>`UHA>ZbqLerJ65`CG4)ycOKgx9jh%V*ljY<ZIr^`{c`"
    "yl67&#_yXTQzVpBQs{GLdnMfei4yRD<uCkq_$vJ!Yk&tsja!&TU{jR9eY+V+ozy?s&_uuax?aPN(21)DD(<j+s%WJHv$h@4_"
    "fZ7;}o~f95Y|g7q`gQuyy#6H9QC2TMSwA)o**9+($Ran|?jRGqA}8lna;M*gxwk4-5;c+?kH@!%!=ZS(Uuk}~W`6g}BK!I2@"
    "qknJ{XAPlZ=9ux@wEDWSM47apYaB-a`Nc$aCl2euqt#^4{y#NtUlXR`#_U*_P5nzEBhKdo~huDFRh!;R;kAx4h4z%#(w(1T$"
    "5t<AZ)CetoNuS>m@VmRmlUgUghW4yZuAYgFx|5@ge20di%^0!p@hR_a;jc*FEfSo+i>*V8MAmUS)^5(a7Q7-ugxAUVFX@?<s"
    "HUS0ArH=Q!ifs=~XmAAe*dd5JqZd{xbS$AZH@3EMGRHG5W(&kgeVL(izvd|5`8hn%y&3it54;u=JVWn5WSmHvEqa%6DtT%nY"
    "qaMosRq~3pn4Zv}!O6t<w<`wDum!B0-D3lomV`&+peTRko1*iM0FJB2;X-=0&v0I!z&p6)_I9+(Y<lO6w5v=4hw<sSQPxD6~"
    "Uw`82psOdVA3j-q_cDDgoZ^$7tuG(?23AzEUh&QTmuu#yJoPbTCS0_KH1kR;hg_>3?W_Fb4XGr<<|l{!)9V#DJ<qb!NxTLFS"
    "i38$vPdvK(+W%|kK<D-g?^$;UnN<x61}EFl78J}56i3FPg{KmKP3I?NAHtIbDY?C2%q}NR?-ZhX}|pF*~9h5`bkSsYS<^QaR"
    "*!KhL=Z(TktvWFvVMtyxSZqN=4pf5{dhB#arC@rI!jNV<$g0sOkJP%eS&999(j0x_~)fT|I{Ma#e<izyCHjHzXpEh@ahj_rN"
    "N@Q#Vrp9=!VXfoqi9PuY^)W3um~YR%hAvMfv1-u3Rme&epQ<I~rNRZ^7MA{1-4$M+#53Sl#jiCueh$V$U|z5nG<ZBz=5X0zu"
    "ncPWovA)0^gR$m(Hmj$C#J$8Wl&cE{3rONRsv*XR?%{pCg@yV44wDR~f1tMnipxt<PmAgJZ-M`ITE6=a5_E*qa%Q!jS9DcGq"
    "-&gOXkh)PmdwodqwfA8E=ujn_B|{}%vbju|VbpA)DuF{BLj20Dmf$%ME&r)prXyeSh{`xBi&Fgq8RvQ`5wgf!o@hxqo^96FH"
    "obEtxP<Z7GCrnDMYJzQW0KRQ_9eTPC8O=+pOlJ?l*4H}-nrxy`L93Se!ahTAI?)g+B{!-yX&W)=-Bg@&s}hqCCN*;=j(qwdF"
    "H#>W?!<rd!-l)FRW5CR%t@)9`>%AS0em3)hbaULZy+)-ap!V<&|bEO||>owp?53{%Zfw0Jhs^=Y9#*^L)Sk=JWguh1e?VBk%"
    "e8$1h&$P|4!S+gEPkCj_88h2yKwKfhX4!9j(9l5(phC;O#&Jb+6Im#j}luJWzIkE*4YC^8VigDt3of$iP{Vx$9Q#CE@XcAb="
    "2zVXlGbbP*g?8(+r937r#uZ=w4NELCsY`m|H%_GSX%*w0k%d58=cLfoDlt@yg!dMAB6AhN*4%VyV)9Q`oCOL%E(|zvEA=K59"
    "v+|U;r-}FaE%ONTH!t@OeMk&RVaz0|{%`+U&2h1~wdxmR?d#C%%s+hf=)uMU+o{OR;=z{>K6i~=n4X(=EHz(|i@)?GVEp<mn"
    "7%N)Be)nkv(Wiu5}ixXh;JoZf=0P;RldpIT5Dj-H!riDyQb`!1*VrJo^dD06(CRe1VmeULhpAuE4zJBp@^JFm}vAw=@{cg>0"
    "si`?@m@NC#ya%8BfulSr%6l&UlP__Mt2b;ZoTrNr<@kv8uoPgOf_L(#|vYYbaRR>dy+_|EMZI%`-2%8`zrv^*K1C>zguUsi("
    "-WQ+VwcUh?JD`qS-q;o}FckT*8t!6&b;(!+ym`-FO5fARG?$(WEt)cgGENr=t-NkmYV&8YV(`w9H_vfAygKQmq*9>2xjXITz"
    "?RSG~nb(139Dfs!tVI|kVhI^z8KcZfLBd8bBjX0^AY46v~`Xl%A!<(|yshLsHXT}5He3R(j4aeuzlW_eRv@Zx8B=Os|^~|i?"
    "#M%ptDECj5mAl{RS+BnNY)dubmw>(L^$DLV`&NujU!(E|2QieYt4q`iYx=N6y_rJ2Zhf`RU%r$8bH6(L@O8Z_zBsjOd9u5CW"
    "Dw`Q&KRK#%=>C(uv~-2yu3{|&#(+CV`a=i-2qi%B4x}a?2V&z)CK5u4a$s1#Ea#d2Y{7gcRbsBfS0-AOS$B^@p$VU-AJFu*M"
    "IxrdFFne%6=0pT$?x7t9)G*Pv!NE9lkaI1ZZJ?gdqeydDRZqqX>>G3dZ~?^g@}fc;ud??oj&*3bl>+mZffxiL|sbU^u7H3A="
    "9!A2xuxw^FKBB!+RjZ36IO33ex;5=CYLd(*!Td)EppXG_@Yt=3FZ%kEs82~Jh^B1Cclk(Ek^2e}q|1IT>)HaQO<v9f@DSis("
    "FA471JDYq0V_SNc#tcImsNbU-D{_n-Vt@QBn!Dp$)GB;N@pRV0>UrGm>^2H~=*p*v&dzA^e$0<}KXJ3)?PRJQtWYKh6D^G~)"
    "yMVoO8Uv{6SL(iE;pjQ8<Qj-bcl%U%PngLghrwJr$OGdu_xj^6uGiWK^_|Ug_gH;?{Z*lF^z+B%lMs8g*IClfcJ<A+Sf|!gB"
    "~o|L(c+S_X3hh@KT!N``MEfHfLXR$a|l_#7HM*Ig<E|M&{rLv2x10MCXc3XUw*&CTvmFjO@cdVKdL_|yazw1+<@%r`}Dc*eT"
    "D<`3nA;9_0wnTO|fM=7Ffa6)9|P2n~k544YQB5J@=$ovL58RV!heZ1A9gHG!&gnmAD{m#d(Ko7<3s8x;MV+5mL?Gq34^&-pg"
    "6%9AED?<0kt8ql%xWI+$NPTSE@uj1QpLL-^f(V{Hq%c`WiBO#<Qb<Ye5YHwWQ!K`zCnbdyEGg&Z;+2x~gaeyARR2$h?sq?@O"
    "DSgsDs{8DlA6nEJm(`=CbX*O7TUHpaDMU=OvJTdgTFo$@Zly_O^%;~si7o%VLh&cIuexAiGX#=;Axjk|u`7BF|?^i!1pFjBG"
    "T6NUOs+ZRK+x1J|%)YJ^-1+?R>gJouTZ^TXRflI!zARF2`x6aVU%2Q{J$hQ?{#Kk4f+c?jmH60v>v(wmz@mw^OnsqwC8${8X"
    "uR{W@$;d2<8Rz2K!e8zmgifR=rwK7y?p5Hi$`{5&hX;vA3oZA_05yn0s|_34J65`7*KZA&8NTYH(Rf`Qc{!}7JTN<sCefe4M"
    "D}OTdf4_0u|>975k$03!!AOoRx?sELIR7B1{&AgR_d+a)MBK@c4O=SIP?rTKjwQ@m63m3F*+h^o^Ce8Q5{zm%F#6K~$_fFW2"
    "HyeNy>9Q*{AUT5kRY%<m-KcoiX~$NM^G=!0hQ{nAT{85FPRPqmU&o<4i>7B*a=n^W@lum0a$Ap!yHpFIXD-q2G)(E@$kfKNA"
    "ob_Yq%uAY7M%_o};Q;qkzTG&Hk0?a0`n7t;m4VZd=m3iAl5PP1M3&c($z|`JqMW+rH>8<jcjEKEB9-bVlb+R=0EcZ6OE1)V^"
    ";S4mj{g<BYzw(y-Cl+H?sDIcQ^IlZ!dAA+6rRdl~S+^<mqI*KUdNkISx@8jI0?xFXNjbolfFXjiiEYw<c%L0U&uopv4^NVQw"
    "f*$L>qIZqAJShGXH`es^MhAE-ehT-JT1hHGc#7<=bEvKkF}R%tGy(pwLYcUm6|ZV1CA(i%~+t?5}IXCYi^^xB<aeZ_Zb)cYx"
    "TqmUT$A2#8&yA=DojpqcX;@ikJH@zfRM2vMZFT{_>y4M@H)Yti4Ax=b&{<f9B-;8s_cwZkwgnYcle>(taadeuND8@(4yW4xk"
    "P&O!D)ld<*h`j4%%S8(Lrql%{v;M>hD+3s1l|_VxHLKQWC&+=2wTAMZX*l3aOKihX%={moYkUx`;eAbKpU%C)p7r*hY#k+St"
    "R`T6PV1LrEw$19wL*%S95#9R3wUO-3YQ(s^0uB(k(X~UVj{{4?1tzGSSKK?8F&dke`llbTBzaO{W_T*GL{`~WgTVt!4o;X1B"
    "6-?pkojA2KqJS)2<t4b-x1<GIF}nsp15k0LwOT1R4#f|>JsZ!hu7M1)P0AW8T3{BwRT$;}+_NGAOi?<|kfmFM(yQ4<Rg}I?L"
    "<oFnGVvj;|AHH*oZUE;uyL8<rLUeuh>iN6n0~i^QXky<`PR>93(8g>QW%0|@nj1KeAj|a{)0J|LyAA=DL_L~Vp>Sx_5Zu&Gw"
    "r4i+Sah^ag4_<bcVWbrLH~GYz$+JLspDrppnf-sqysN`*8}MPq8xwLDx%^W8?%z9S?)UqJ~`*KObTzw%-kH<2ZdMk@|7t*et"
    "3)4I#c0vr4mJvV9N(mV&?@+5U!wQf-6n9zuy_?qjJNKfHP$O?CaANttHb{lp+=mOD3CZ@8c0VXE8l?^84e&$~B$KbXxB1z3>"
    "8W{f@S-QtTX+D#q?N0S)_tqKB*?V#?YdU0bK<1jV-G!9=(=Fk{J{8bYMQP=d55i&Eg?_#W}>pK>r?c&if&0+Y$9*nwmI<p>Z"
    "+iv2i9pbn(CuRb$TJ<n=12axo>@{K_agEyv_~4uo%)!(--wxRM2t$3`)kf1cb!#xwqpdlXgK5UWp2Cm2rtZ2o0mBT~XQ3a1I"
    "+&Vn<X8G`Fzo&^DOFe2mgv#>k+up^4~*e53qrycdWoh84GHOR4Eq#3INUR?q&(=@S2NJT&4F=Q`d>$IIvlW70|xr}I`6|~S@"
    "~{iVxzI^X>3_bx4|}cEeng|dtEP8GM`U>?_!%IH}p7FhwZjNn>>GZMw!~Ui^Ata*Er4lXy`+y2_<17maI_*=nbsF+qZ@})Kl"
    "1Xj3PHcayUlTMvd5pY3Rn7y$o0sc2Fc2^uKk{7}fDtCS%C$n0Wx9kX*y+ukY9&1Z4h2G*0yxIks8%LUVe`VQ5KnZ6q`on|%-"
    "r;}msc#8^AfUn8;h0l3NrE07GDpcx~OK_3i35b~fE)s4M5He(1fa6kq@{B09BjJ09bFvwtRB9ehnU4T`Nao5FN$gqo8S`Lv_"
    "x_+EuhE4>N6GyM6KDNWQ`_jhRKywl9-Dza520|e2`uI&B+2d%x3Ob`@FzPt6wEAQZZ9D~?Ghz1j_Ic~LEYd`vL!5-3YL(A+4"
    "{0#QJ5aH4^(m(P^2^S0-1*Cf4m~n%lYOmYW^EM_W~(rEMWap-I1^jwOkKw?T!^CBaU^h*^^;Ahkjto;cVlNxG2}^PN6p0G`@"
    "V0&n*DvGZATQonL0Ls`TJLpT<r+i#LO(7eHceL$vWz=S>Q>QN*|@u9O!C{STMO`S^L<jYiY~T#lJyzjU*(;gk&IrM-e6)*@U"
    "8-a3)>*@3Cvzu#f*S3<0RN=b=*wbkWd+U?GSW0}_k9L|B2D#oz}r5zcFBa9$k*OT@zaozo35gUW{R-;Uux;2SKG4H}4<#Swx"
    "5pbB1buZQpph7-4r9Y~wEA@0MtW@bdk#1)8AaH<p7gH*U3ofhOUu-0z_ss*K+PzcS~GT5yL8JV>ca)%gz8?Y6FIYMs50oH``"
    ">LW&XHg;?`9T}~|y?|wdz8P;d(dy<zutgx`BBuXRw3(M5o>KJZb^^B~)*|U%rv#spzwVWU%jmw~*4RPKWYQLgKQa}!W>Nhyj"
    "z&z$SmZHg;J>sn8A(fB-2eSsHWQf0YkhBb2HPyf(gUHh-%$M7B!ISV!McuVH`wu+0GxJc1KXi8glsfL$$-kK!b9o4!thKrTl"
    "8jfoXM%*N3TK?BGz^!Nus4}Yn_-i+@tB=&xc@Wr}ovvPER04yK4dwxC2*&;|2TR1;oW<Fv*sUYMc-R&`_{J<+LC_hN2DQnE*"
    "_-8Zj7|267um<3s?GuWU0Rs_mIj!w^&l@+Jlc#E@w$ii{a*+k`3{SUTDe2`bdaqS%vz&2=EeM=1;NhN>>?n6p$f5Kjo#nZ{-"
    "aLE28o=(@HZaWfq&yGNw@kU2i}Wps0FE+P--Tt4;tu9z|}>0$me(8OBX#_!PDIsa`Y%{yZ+0)XeSO?_cId^cS-Sh(9uXX?U^"
    "JsbZH(uf#L$2Je_=+Vh3vTu|zcN0`8OH`s-y8bqt+XF3HEvP&(ma*sW7sNiI`@&8&my+Mk9KSjLDfujB06hpf)kJk*0@<`gV"
    "+^!!Sy`Li8*SCFNC0OK85ubCK;c*q0;s08i=_Z}8#Z5p(wqM8kWIaD*8V5NISAqeSIpWUG&YPR<gR8fD>ipvXUu!Fe-FF~3h"
    "4%-oR}$Xz#CNl8gG2;KsH7l5Q5zaDB_G@d0g3wZWp|1*k&lnbrA(=d@tS%n&}(jP2v}ms~|)HnjQ^kY`b~iHoyd}LV(aQj?s"
    "nG0$>m@9qyAw<|AxA@g`s#&XpN$(p1sr<V<#NAt?lI1{!YG0ynv3Y-+{*TcXXM0=CYxSrQ?(XS6wd7;P?4A%FEc4E-;m&GsI"
    "g@R!l19@kchbPD|T((??GBM9w5ESzql*y&V~pk0%Q+bMqcq8l9Z-PAUb(-MFg3L_Y7J*O<3CEBF5VZ+*p#M&56)&^_?&@yM_"
    "ieXw2_f3FgMl|sJJH`Q%0^6wr`Hl?@oPIDS`(q5J(I&12#2snifB|}ZXZ#pKzUzjXdH2qV-g*T#A(y4c7t0)g7nQ+bfTW{#d"
    "ciG;NdrUoW^@4Ig7{r;+ff_YtxbqmYl5pma1p5y>PQ(l_!QuXiRkteID$1BC?()!QrsjhRr`sPvyBBNX$B^-h=DVW{l76?1M"
    "Z7HZX(>H-BI0}3T<{8ZSq#S$$nMGrh>gaaL3REG`6rbqRkH(B7x3S)ZmdM*Z&2QtM5aQQn_TdS|UAeU>F|&rh&{p8#pRtoxR"
    "#1pO`S)v7H1?8dM^Qth4?ntzgsMLwrpjr&moKj$%{;p_^l8pU~zvXZ7C(19o4bO`O-*w^I+b$n-^xHrXF5rs3W(IfV=rvM<X"
    "8+UROMUCfwy2Nq>L)+fB#{d?5<ztj4^2K=Rw4@(z^3AAC_u*G9ac!yo#S}p~0l>mTn(`JtoW+X9FQFQWGgF&+f!i0J^01d^s"
    "OVCo={X(tXM_;j%Ogq*JZZ>g0U;r8$Mo2PZer`aMn?jX|?e#c?Y+ealnb?*+c5okpHon1R0L+Z;2HL=w%(zyQeF>u}q6KY-B"
    "Tl#hqmk`eCmQTA1Z2KA;_$zKHcwjm7Fn9h@0>0SR7WVI9&gd`#n{0N1ax*C%RNlgbOSXRwhgD`U@zExi=Arj$C?9)O|a%b@C"
    "R-rzzhC94InR^e&~b^@TeWwF_iS;^lj2J)EwZf(XhEG<UnWEqli#8rlL}X8T#+3X+~uw)g(_7N5#Yh(k=85O!w|Rpk}Y2W(f"
    "Ub_YKT^k+vPz!`7n;YQk6p^yRcbYarLSBRYYuSEmoI=$HUtKyO6=vx9AltwE^SE^Q6t!q$*1Y{I{RY0D8?)cs>%##{@SO+sT"
    "e23j-p6~)Bk0k$9<!Y_FwZATl)q+w%9wU+Q?Bst(Bg*AEdP$@V8APF1y(YJBWOx5vEk%Ms$IXJgUv6#2WA-o(rTwulpHQTju"
    "zqx&pS7Y9?YdZ5b#;orFoAI9mo4x*%RVVD}gCO?(yh$=1f4{*vj_5w=+81@|_X)X<;!M=*hWRtawiu}RDuj^T0QH9hu4b(S9"
    "H&5~z>uaZQ~YKW{T>f>XLh#36YP4Cw=q<0O#R+bXg7oS9St#}3=l516CyFjY5}*yu&;rWK<T3-jT%q^;1KW$JF~GH4X<M64l"
    "saBX+Q5E=N)h)Q)2)-u#ic0gqf7bsc|}j&M*u_aKkKP*(hn5C5;Owv#H7Em>%l~2<Rl4wKh8Gx<${I@;5o(GTWCvgD;q!6h%"
    "(m40gm;#n_D67^n@H)C8#&e+9T6^kZ*2c3V4UPt6^Gj=LDLtyLXLLF-UTz&Z3cu|u3K1tx51xHE$1SaoBJ-wBOI;A)43b|B6"
    "hh<kznu;)8S)OrL0s%zMTkj#w}_eRHVIz8<-^Og;zE9NL=t&Iy)YxY}I9V%XOPBn*ATH>kt+kHNUNEaP3F2=3zvaLDiqSiWN"
    "+f)|^tWSjv9V6zT1@)xNoF1Z}r7IEJLnk*Vq4|R31bjy)cPzvfunHUnq1ZXoAT$RF`Me8H=Pxve!|G^+k>)yfqZ(n5MJzBvk"
    "|W%VnRPjdofAtfHnv?-RBqCep|629RX}orpl=k?1=tYWIShaQs%cug6>MU|7&4k3#}-MOF3_A!A37~RmdpvrinN$muwV+Q5?"
    "D-U0wyFGkm$zljcl63T3w{NTI6$B(-K!?fIIqvMN_)YVLwdlnM1r0bfKcUh!|>wsnY_#4N{6rhz@{@S!RU64NVs|c>9J4iln"
    ")og@<ZVc-*qChXX4JchPn~h0;wN`wcu0^@bhsQ`~PC8s^>eo=Hv%NBi{Wa1Uwpr<#y+xrkbSaK|5DerVj_KJv6rRYhiq>L{9"
    "vAzyF=P?b!yiwE^AN8`>2eA-MRpm4U(T>rLTQPnp1iUa%9uIY6Vb8whm!E%tJuqWul(1DtSXrkAt3n?cCW?Tm`<Qi-er?$E8"
    "4T(s4EW_Y3Oocnbcl2OJLHtz%1GB+owFv_jgwuvGtWJW8Z@YJq6PXiCjxYp51JT09ap+SWqQ+rUWJjI~ji5OI5_aT^#Sj>#7"
    "dFI@-5Y{B2PpEvwA%&>p9PEt%u~~;1i=<!IdL!myuLA5%PEGn-KbB&43O~bt39@?0|bU;_cTnys&QD&NY|u|eRW`5k+wRBm8"
    "qv2gDy0?>q8p=)n?N~+B+e11xz_-6e$axGlXM=#ZNU;7HvpFmSyT%likzK)Ibb!H@Eddd7oRNjbr!8Qd653N#Z(#d#2!bG0<"
    "~o-2ZcDY_N0e7<XM%7j@u9+Ypa>$Ci6i{0B<P6euVz^}tYW?r8wEu`6Ks1yElA&<<+rdRQv3j44b&0HFX+g9I?P0B2CA!3a^"
    "vCZZ$&Txio=3n6!$*px1$5hNY+>BR?0!qc<8ntJuPFwpb{4LDB+l|yv-ZTBV3^6pLFwh@RCLXEnf<OReGtCNKw8#cmhCg?Uc"
    "3l3?GU|O3504xdEYYb5wkpLnPz!;DKKyE<{)!nhI5X@d%5kNqbi7k<VARz~05<uNL{a{Ya2{uXCY=+J!lC<3kJpoxdhh2!(T"
    "!2zN%xLE6H<0xWL_h0*#5PQKb}=6(R)34%u#9XBMhwiB5EzQP2G|(PD0Ifa3C>Oy^5reZrE%-XPlO4uK1It9?Ymz-eI5M2q_"
    "x{6A2ey6MeFUcjk})I$hc@6JF2AQaR!K^ZbjSCqa%&^*k_qCk2SK0A%>F&QsKiud-iAP`a=Hw*QASvOp6xj^EfdKB}g*Wolh"
    "!Qb?W!bY6{RQOOS<frC}k|KTBecE$pPpbO;0m{mp>W(W)5OaOnHCujx8$SPu@%Z0I9^b;>88aYS`(oBY(i4{-)KU}}GX@g@N"
    "$Zk08E<PoP-3gI(=3++GE3cn5!G%YNr8E=U4C*F9|2cbF8kg5BK`TzJ1EI}L@%>P=}ApCC{gSb1W`lE1xH(SA*ky8C%N{x<w"
    "GNM2<F7*Upivzt5bIPdc{Za_9aiSnFVWK&cI37(10+@RP860>sq<gA`T){21lvb?1GEM(faFg{$`uNQZH)~7}6M!19iG~x*&"
    "}b8q2=E`DK=n_xLYt8p+>17ssBnJ1`KQrlq+Z^E6#o(040M?Tt@(-GvC&}DP$nMZP_UnZo7^2t+(=AC@QQXz59<Y{C{()5$9"
    "+BV2RCS%Eu33u^K5Ml%Gv<A8SIu0N?<K#P#*Cui;C1zu~=*{SSIvKy<k*GL<1)_vE5vSMw<g~3d7OBd1c1&^X?}QTqBSAS=W"
    "kQZql1Wun9yF@|kx0f@EFu8G{%cK{z>tHBdeMz-m4$)y5Kh)9^7(*R~nVz9zv1bOhBi!GRiyO2ohcXmA3^#|WTQ9&!`o5QFl"
    "0t)e&xL2i%Drm|rq?a&2m!Y(5?hTYx$Bn7F!1dbU3(n~ks1=^%eVkI0gwm@tV$WM%|cmUe0KWK=UCp!9Fk~0@1*Dp!#&bWbo"
    "q<$v3d5Yl<FtwKkj;#!wUX>i}9s0Qy*o6KcMgNP_U+I6dA6XYd#MfYd)BPl-3eL6%gR^c%Bxn<xO+UC+{}W5}L<Z5OO}`T?B"
    "AA>Vi=#M`pv@*Wo1Szq(FaxY3Fk1d#`H=518s=@2XyFJ&a|afeTg@<{tux4S)|0Y<0zt26(7dHBpr)|P|k;}CPn=}j&xoQ0s"
    "!#8Nu><of#DchU^ZcFH~53+>)3WpZ;;c+P8ioCwRXctEkM0C0f2^^@l->@hitIkObTrVd=fQ4qVfSnJxS?7k}w2!9gog5!_5"
    "%@pq65l6R5Yd#}Q{i<T`%C3cI5n^8r6U4@@Xer*0$hb2SU85_6~i8))<7SDM{J<NFR@4?lo5wKr+uIvN!cS;B+c&(<l_BH*p"
    "Ki&-pFo-+1y&M3>K)~6p|Volc3j80fHaQJAai{1>RN1lEV4pLgT?xAw!^liE}SQK!iYX%z92wG8Wj617EgffUil<G7+AL5gh"
    "6q!vEf&0Tq(QQ2Pp;`OQ8EV4hVgv*vQBP?**pm~F?GS3HIZRS5Wn?^^)DnwWM!a!&`WO<DZN%TLgzE%B0AsfqYs&o^#>ok4+"
    "Knx?hN)}~7JHuIA0ICEd@RM9o+d1*kf@dhBp@4~*qf$I1-mAWzvYw2dTePU8DiM<4dnd7NE*LsPFOP#zr9VY*^abpVt~<e-("
    "+IV@B>)$4mm{H2%0|(?tXdsbsSG*-txPD2*+~m!=14%fogtXol9Mt{tnn|7>n@7VAEDlzO^T}T|Pg5F)qiQ79duQ%W-<K2*+"
    "*)pVJw+)~Cmwm}qN!gg;jNV5^p37@O0p)7pBqnes`!OFcg+3(sdXYMK^lk)(OKNw(?Qs5b5<^)_X0tc?dNW4&Fw#rB)k+TC~"
    "wKHOSs-%8yr`)j6{B42OWnR2so*X7nojaA0RtL(v(Znl-5un*>D<F2+vzVa<2DcMeGyIJMid}VFc?mD;D?BSVhG9y{xul34E"
    "IaisitaMYX*6BxEH(jk)_%L6uQm@#!Y3U`~eC_ASc5C_k-(TlOo~LZ5%IXP*w2WF|SZlRq2^w$ZT1K&EyP(a+DzUoF)^&}_S"
    "{Io#-(mXMD#H|8<Eep3w+~iqShU@G8-Kgn<Q~6lRq|ylpY4bZE9WkiZeAIy3WKi=u06?BzbDB}t}1E9D{;NkKVQ7NdGXu(n}"
    "?+eC6-oB5>_nD$9{c0z59Op?cL4ysxg<OER-tEVVbHN{I4Rjx2I%R)*@0L9sD%2PAwO8zb6^>#W>vj_V&fQ?<@D5+a)p3(t7"
    "i^w=rjZ{Op-3@guWt)Zo8OyTdfSQOQ!LlnGAr+w{1a#>YDg)bnIhlvxIna#MCnO172ddOY%Uz0Qin_lzVbC2bOqEe@0Q8l=I"
    "l-`lObIQ6Y-;M7+<^?bETS3Gt3kX>&p_KWk3)o1R?$PzDqXly(oao1o!FDu0exEA}LuZuOP6I7QNIPrD1sfz8&O@H2QU$5{X"
    "dnBfy((Sge+$>GpwUvQ1w;*4(`6?2_+~Cg3YmB|!NQ<#8JFO>1>Ery_2oX2ETAk@ATjzLVrXypsUTxTBIK}$5DamMU;2mq@g"
    "IF{jsV`%Vn+@p5^{_|lvY6>e4YOJMetGUts@hE6qNDO0ByP=r9bf!5+`NA`-Q4WtV~LTsRHEQ<dQrWf;w2qr`r2RBM~7<rAv"
    "*fkbTcjKXnQIkuvOE(=d@3r>1l<+be5fr{bJ`=%jT%;&v>FE3ak~|_0B)+_P1V&XnBF}fIGFkdsL;qpKh|uOIhS)m25131&M"
    ")gRFFuU*C4vW<)FTik)S|0)`}gnKD9P0QWu-O8UDudtgV}SB+A0bT~d}ub}lwP220szkz*K11-{=Hr2(QaGSE`BH9X%a(-nq"
    "G*rnWCZ!uG4WEiMi@x$E0a4Cx^rJ(<0yQy+^b!Hd5t-DS<@Qaayx)Wow+LNL;_%bNh0~Z+O2C@*6Z(CwjTihY`h0XX3A5z)k"
    "y@CEI8jDS`_S5fHY+MY1h5NVk_3LcQ#=qP#PdX2CYw=McQoC5^irLTE^gP$>IQ{zVvwyyr4$mrGTq2)OTcp-+?;k&VJAuYr-"
    "F#PN7b!yew)*YGV?`xax#;rxujzYy`h98TiuBIe4N4NddvSBaDRuFL>_pa*QT8o90jWH@Qt3zAMTW#U?TYE$PSISl$g;w0)o"
    ";U#(x=*hnsY5TsnV^L<e(H6+p*b}P!`Z~INUNJJ6;?vJ4ixekg+#B#C%oYV7*ng!eu%3aXlaI#(I=&*H9Ovm7EReKE|=Ed4X"
    "qmE*pTeqxUxB7m5vs!|^~yu*bL0UU&swuQoDVfq#52ff&ixBo8RoZILD^X(eSB&(&tlZq&T#C9Ry#dV4-=Xfe0q`xyoTndSK"
    "=Pji+va=}z&m+Ung>|s~Zd=0Gz2}J%Q-Ddm`1EeKYqPHr2-NSv^-?#eh@$~fB^xNATomwNAfFd-`v=UFxo_)<ya9ZoBOOKF6"
    "KTq$qsyqo4{QnZ~9^>h2Or<VRvamc!BT~aXw8HMyXIgpWmP?XY(#rbuK_QuRkgM-@m~mHaOMezphkdnsR_$L`)&AL>8-|w$y"
    "gaa=$FnQR<txhLVgGD*EMFfUt7dA|gX;Co@lZYe^;Gb!I`T67vr~iVS|d;Q)!Y4k$IQD-@-4mUaLAtR-d3+GX%m}a<qxW-?{"
    "Vc%$6caYy}v#jZ>nbp|7P#2Zq3Id-Z}28*T)Qc%1x_>)nRw2Sa!t9+-fhcs-0@<S!Mg(&Hg6ay}rTzvI*SrSRJsW^7Ziw=a;"
    "6q$s1M-+z~INN34{c+;&wtm!x15O5Et~hBXs(SNZZ{J;$5VdiHN+FOEB&bCFcX#pdYTwfzpG>~W7Ateg|$s?**`wlmK5_%qh"
    "L-(|b+<^23gHhsUd_TN_<)$0Cd*_+qZ)3;oluexnxL$m7Xfi;0P)pd2;AFGVnr&-2IVmqvmJ6Wnj$5!liuen=Nl?Q+GcC+1M"
    "tX=kI-deZd-W+6avU0W5S}U!sw#FSLRzp10^CyqpqGCQ@S*B&Vakp+}xkUjM2Rtp4bPI5mC*b!Zb&#8GDYnur;Z6e0m3xAqf"
    "G$>opn!JpnII@gF)#6mlLQM@P#Nrc`5iERmRNXuog};=NUc?3d0UUDYy;V|!euK!cnChsnE_}QK45&3;-b$m14IWz7?c-oEd"
    "fN&(^cYnTgz~Pa0-ATpzN*TuJV_XTE3DloX}MslxdYEKsc#jXo@MIyCNY@PXVtssh_b!C!zEjx@o&w<*PNUhvORe$S&GjKs^"
    "9Ae%UMK%UI<KYc)0r#@XcAwpy)ApsS67Vo9dOje;ZjNo4(P`u^GU>$_*)7CKu$Kgk1)W?sDi?fr{q?^T5l_tcAWM#ZYVp^}9"
    "DES4tu2y{0?HyPD9L9^*!-Lv<Pr|;iasw6>H%tFo57Ql1P`pb<1U+xKa7f@x7kH1ad?)<Z9p=S1p+@R$4fTmdn#pQc0cy{9^"
    "Af;8s?xi?#P?Lwf00d2hlGX*gLR;>Jq#>uCZEv5trA~cKeMrk@Egx>GWJ49TKBP2witRP<31AC=x#7X8^Johys}2y}y=B#9V"
    "%3?e%p$&r1qtw#7;fgLYuCy)p2sGt8`_4|*0NTg;nZDP4=HG6o6`gUv9P)m&z}ugantKF9r<qVLsfw^i2k9q*SH2NfKFVoA8"
    "g?pRMK03{f(xhbf%+(*e<0_2RceL9c^Wp?WWW=TXBbuo+~<1pZL~^9)vQcU%O}TUO@LfmXD>F6FYvNZMvu0x|$0W_-C8$=MU"
    "4-%jwy)q@$BU=9kKfcZ6yGd9yE0)H~~4HTGT!*|{#s1szc=v6KBtYMp!v^N)Ig?+_}8Ov^Dzp0m!%#x32%2eK_K7|-}dhK=2"
    "(AAuV)4hn$f3cv!~&Vi4gfI3KBE5IV7#6fz3o<Wq^YMW6=D!7!CFo`xk<^~)laxoOZ%4dMJBEZUBnrqgI=p8WGwaOLYTK<ti"
    "^yQOKEkJ+JEumEj^ACh?L40PLb&*;a64VVK4`4+3gf9b;6<bKRJONjL)>Z|fRl?53`I=-8-~}wrg#tQ?bcLiPqS^>P1335e^"
    "{&V9iRFzM%jdvd#@ZFB?QRtimYTWM8E8#!<D1U}Un$E>mEFiregoj<{X~3KsusZKhOop}#K1x&O2p|B#)7Y=_XVWg>auv2b;"
    "ehi($|B{WG(%Nk1;+0sod-pzFI9j1OJ*HXJ`1osON{-s$aXQsB%KtRYsQ2HekxcDxnduu}~h^n$4DG8&ATxI9%FokQh8x!tK"
    "=-S|wvMW-AAH1(QPi@O@fgF!LaIGNBb1dD{m(H(mhqF5Or;4LyPOn;E@>a6oego0>z9XLxOa=rpZVIgm9hh_#ylCBxR+ST4;"
    "j9O)XG55_&unj~|k6*+6M+knsKv(8srKxw@1VO)?&nk2AFS@R{O;YU4|nFJ9~)(L3JgZw0OdASVWK_9Y5xi;L4YRT6#F#he$"
    "4H36SQN>BGEofzYck@|t)_Uqvf11j(6}6g4jHN{Q?lk@lQ|Sv%#-Nf$q=xApTB(+_@<f@C)+MbdQ}N{65N`zj;ky9vm2t+Kg"
    "wHqCfhD1DPE{}u8Bi#}SykQaSzL|Hq2C^EfZMaT-}6eC2FFt2>EmuLr6=I^2LJ5&Yc2?&a6W<k@u-3QExhSr<p7*F7%ka7ws"
    "d3nw?LOS$Li^`YOBPx;LT?Mi~^=F@TQlQ2YE%jDctT0-n`o59tCe^)dk+%%;24PGb>!6&toN*7n#(~p5gOxf7m@GU_R-og`u"
    "*$FjSOnkt&0IcitRbaq&P1f8af0u(>Yp@w_)XDf5F}d$@awxBUID>OjltAvPV~0kGG0N+Ej#Lt`(CE2XzKHuQ>y3efkqd_db"
    "`=d+Er$AU1hVQ|6_OSw99S~dG@Cw2~A@Aq=M{{H(yc4L3q+B8*r!-e~m_5b`|OctYS-Wj`&!KmF3J9R8ii5o`T#LhH~P8=|r"
    "agywFW-b^*-0)FPANNySPa{LLTDs0_hZ*`yr@Hj)F{MFKz-Ob)<?{!J?>2Lj12f>CQ7!F6>N&6J^jO5a=n7#hGXKnA*&nQFZ"
    "F}M)7_)OC$1&|F>ch_NY&-tk?z*t=jizY=)A=Uq&9-*fbc3;xxRtOC<G41bksW$s_Bmj;qi71ukWZGHsB7&gu7^IT+0`U6na"
    "<R;{n*tF=W*E8%7|-w4A})^vP~wd*U`XS-Nm4c)o?<i4}zLW8m7H?KC{>qZduSQpWW09I}U8!4WiaL-E5R)w$g_1c6d;5>Y-"
    "TM=Ld$D4}xTET@;03KN?-r7^Y*7ZOHh)&Thg93#<D+Xql$U^wy4Tn8uJzU}}44JEyMW7%S~Nxhvb`;^Y`&Y)xAaCXS)O*8Hm"
    "t`IMLa7-i798L*F?97Bv_usK4@7J(7_*>$6BgeD)ehwM^<L7A8)tuO1|a0c55gIj_7{h2HR-7IcSCuRQ*6&vbAJw`O`x!E0i"
    "lc;umtOzmpeF;@}x`?}7cTHsUvC|oL)8k0(He!I|z|W>SGTCB=tyjaYcFeJ_O($0EE3rdkXfj3KaU#`58~?ZM<bY=w`#goc4"
    "H7e%e!-NXdW!hCZor_RJ^W@2^E_zONw`5^Hsf>}G%#!3{$paUfW(iO*c&rgJmRxe_YM8m9HA4;okvWa(`{pCNN}bKdf?WmwA"
    "+B3EeuIA8WaJwq|zXE1{Q(fCNyTKmtjaRV(yItYOmScd<^@>h_Uze(3*<lgQ;U9qP8&|wK66zw=u3`QZ;x5`)x)6+tChVtjB"
    "CkcFHx(fnyH68Dao#jm|}DB5sY0DfcX6_RjohbsSh)L!#>D_OFr&%Ww(Z&54l)@1?COD*)(@H^v;oH@1?)F<%|XP`D&k=^?c"
    "=TV}T3DL`P5&~p6E$TmKt=GS73!|*jes*O+CB@$pXsF6m7>-F8Fzuxep_#7D+tEappAE%y!0vHw-T`cc(gAnB6PT`aEfATg="
    "m6yq2f%Ed_t<d4E^?7+JUV)GGC7Dru%EC8lCI&}ic~PwIH<X9NjE2zxgK9elb-$d<VNQO`2u^AaRoq4jlc)_*`_ajhU%nYio"
    "6r&T7taE})~#(oi1i2M<%Nc+*)^*-!LC7XHcCdE)W{+hU7BgleZ7p!j!_p1rjH^!=<B+RDA~p~VB8CIff9H_?XXu31XUk5Lh"
    "(&BKpgg62Yww{2`6BAim|cV0OHmePC__f>nN}>)E2w6$Lwv^_Yvmm%{ZVoF+ysSmVH$_C?(3^g@WOjSSdE9F*~zAt7IzZaMm"
    "H<@me(!t4|pt;ZngUD&hN(c{b(aITU3P!6)(i!KH#Z$EMg}$mp?K%CqUAcAyaShILRo?NSwpMm8C2d~0o3Z`|rZn_)hMu&;j"
    "%p^Kr+LKcL9z@$coh&-P{gAoGCr~y*hwuexkg3>QtDBQ+i4tBr|>qb>dS!$7JenW4PeGd0==AKrNaqOV9Xy4taxSiGvasR59"
    "8bqoZ%HjS?9t`DM9oXz%XI?58XI3ynLtOwFYIdrHJ%wm{ONa(W7)rZ34mzF`4As+kOTjQUJD4JHRg7(tK`CPE06U=vT}n}|k"
    "@?qQZ~o5K)W)o7=H9J=?wp9dVd#2||K`hTH4apS(m0YG-<n!Q-BB>Z9R*`vDwuh1)H0@fmhmSP43)mwG%Q5ZI4u=z)JKD&b3"
    "26ea~$BMzOOY5rS3H^C2$;{WGJ&S2B~)y%XTn6_{G@8^Y<z5=5zw}UB<ZSz-bZ65|yMyI<weRu+u5fXVkif0jy0t%VUUO2HV"
    "J>ClOrhux+`R$_#>6!gohp$WkKCIe5stkifGHl#phLN}IJ}JKte6DViQ7k^f#5Gv3jli}l&3^>y?57+cusCG~$*#b_<tPIB@"
    "w+Z8Ka-k)|M=#|RFx@$%Pa;=U8vBzWF1S|{`GuL&Bdj|7%Hs1$DHq7mxLPwITM+sIk&4|IkQ5*uHLI4bg!+_A>EDyo{rm33t"
    "3Ta;i3Ysc9UUgQh6$*=$IRtWK7U-hkV|~hkjZ_}BZ7<(Yq!ED|K;m^6bTtbGPz;$4mIS8hOtT3aTaqfkoxRyXJhTu2(GZ7VQ"
    "gCGtk=z^jVg#A0`tib~VIi6ZG9`kB>SD787Go}oGeIiXA@m;r8E~`-vk&H%3CRlxSch@g7)~t%n0?z}i|}utFlEmuzKAUsnc"
    "e4TJge1lt2V`6ZkZCgR8_UY^lX~i=w5mzreUwlAPCO!bail|U#7ws;Uew#+~lz_dgv3Z&4luvaM#?L+QiYz+UmXynvVJhDu1"
    "k57ov|O3ll<w6}ZL*>w--K4FDBH08w*sc8p!=*mJK3&&V-I(v~rBmL`-zgPMb4Ff0lqz+?>t!=HDo$1XOil0t7c-JoiO8BEk"
    "}M&l%Q@5K6DYG$dobBghUU<B#d(lS?TZXkX!oQ7ppok0!2HiwXu9m}Htg+YN+ol$DG5%g#fhb({+NHa<7PXqHLsvAxsh%IP="
    "03bE_PBeG!4MHkl&`*sq%s|>lN{2#I-UZjQ(RUz&)_TxDhETO7IB5LSa?p^2@?&;8>}p!6!E#I5MZ9EC-<Q%YR0g%v20?Is-"
    "wqsZja`qrRk>_Us4Y$gTerYz&{r_TwjnQuh0lUY+#9_N*4cn5X?HzY5Zf~+K?2TjWiVZ8)gc-;Z8jwA0hH3x05v018ll>Q>^"
    "Ga%vdL*pwgND;VJBW}jVb#bEXKsyhT-X4CrJ_Sn9w@6t?Z=iN(<?X)z*}_l(Ba;6~pESmIPu=qgl4IzDYPqVN7LnGJ><aUsE"
    "|}O$9@s=L@!lp41%Va4|fj;VyNEIYE5K>g$vA_7zh>nP(p><)9UnaWeIog>zn>eZIj+D<7JALwtInY&D&KFIy2~E5@^CpO>e"
    "^`K+jFmEI(Ct>lAFmiNxl_gnMkl_EaPQFHEbQmSc$JfN+oE}$l^r7TUYH-YxJXi3_Ab;rEnhS~yC*UgMN)qNAS8un7foNPl4"
    "sAdggEBfsz?0d?~`YbPPvssEqGgyd^{sRieAQXeOGMW=pmtnYcHg!Rx1Rg7Q2A%1!q(!840R#uIJJ2ai17^I?uhaw$&{YjF+"
    "}Q*aB80IgZAi5hH@)5VkTPs1%e-aaIxrFhBvcfoM;*5;BxElY3``AnDetLZZ0QGkmW?7Cv<@-tQ>uq*Rb124a8fX}+Qle>d;"
    "x_vi(vfvEPAD>YGCTV<Ch91G{%0kMH!rxXHVtXV!h#M!$KfW(a53-2B-oa5_Cy;T3f5uhV|ka*4K1sPl3w5kW*lm25hH(#Gn"
    "B8A(M5C2Bs%_j&j3lZkVlhocg%~R_R9ioEG{;b!>$Umd4WcMaF@-Y^825`zqTD|1T6H8(5#bPNI7oA*uM>#NDP(jTf?SZb<%"
    "8x}dYU>vc0L7!jf{XBG;^u|>Sq9}uEYt8C+|6b!AbpuSWv##zCH0BjMk4U7dfs4Wgv8T5-wDQbp*a%{+L_qL+k#nuEDTN5mk"
    "L4u3gB|wNquz+>2W0XzZo9BVdK<7L&%MfaJp<wXMpMFQdESK>C1=F1r%(ov_Fb%0hbT6O~AR29ISs7FhtZnKW$BFt`_lDu61"
    "eRjO0(%3cbNJstvB^wtR^yy>^J*nfUzl22tM4+WE<O(^`bn8JEZx9D!ttc`|0h+3&s27XInCZPC4wFCww**UuK123c$y@YyN"
    ";C-l8bpEo9`OhwCJXHQl(^;z{W!1v8EmVb<PgBS%dzbiV?{%Y7N?*H0Y=bMz&I^Of;xoU!XE`2j)MBis_+ZUi^`Y8I_7LmRe"
    "SE9qk-!(8uZm)y~_nm9LLGnE&?k=jut9Dt7Mc$DHzCx_h|ytIybBv|MeCbhXNhWA(PG_Fv1RL&gSMUUF2i*Ouz8P?le-u5VI"
    ")`*5gAe!I*o!&v#2msk7alYOy!$X*ZDI#0Z<TdH~4w1Xw_Sx0^ENsp4Ov@Cq;@zJGKRO?NV;x+qqN@epjbGIelkw>iV{E!xx"
    "aln+_15y=N<R@jh+EgmQDPu=MKlh7OvGMa#2X0$@!d-fdNRgOFH!(Kr-16kXsXXvpF@$CgQ!1)#jW@RbM!FQ?E4ixHo~hOe^"
    "5#=4-#dKzn$`C$W93@jwknTLs$%!Gn$mC!Bg38OCyUum^%uhuq&rr1JpPPL{8YuYtkcxXx0vL!xBlTJdljZD+>p0jaRadqY_"
    "3EVRz+Eqs&Om>P<^>)t0>lLrb4wa!wsk0y`4PVWp|xYMaCCpawybuP4!T<#HL`K+`S^Jq&F8Y^pet8Y>vmx+1%QkGSk~xtc?"
    "V3lsX7n?XQ*Nu2jHkmP>oBj7^Hz{6XFQCzX55c7^Y+%C)u1S9!K$9OhHr$12S{2DGU2P_1{QNWGl0Gy{H6u-7vm;q$w=yn5*"
    "G`5CsMSmkbpBiHvsGGM<rF9n_L(n1~y7loCB__l^?qz1;72`mN+Z#G*-3bE-GsnO4+I~&W`bCcNdqRK3T*%C(XThfs#Tcx-R"
    "C+>nQB{IOnbf=eW72_vaiWe@6@JqS>EVV$$n1-EAtF?YQ?@G*-6!lj@DAFwLn6lFtKi+0J<}s=_{!xc5RI=C%l%ft)XiORl_"
    "&WBk%wDq_iF7W&QLpoLQfAz&YncVtdr7`cRCB+=(=CLGG?NYBDXTWM{$|UVx>BMhiqgj`@KMTV;<;*4SV&h<_BG2a>1`=g$6"
    "zL7<8B!C!!!+Jv)Zm#8yB0AO0SQsfGkMUER*fQ$k}4I_yF8r%RZiV%TwepZGNPyOsZp|g~Lnfrk6|ekYZEd(0$95_<z5!ia9"
    "KU-($c~#!e%}`8w`886?3gwmm9I8c8bQY+0EoNw_*imH8?vyO1UX85_QqyR7)9#88W1wQ~Q!$c>$Fs>RqD$OUT-NRjv^X&2~"
    "MS}q*5TqvqpE>zV&583{j4Vf%(T47jPu3~!*YSY=7mp8-E-%P|RV=BR1Y``%047I?#pn#P`s52f#r>bDXa}f#BYnPoUz*d#N"
    "^>x@Nxo4;4!uC=wq;4W&7L&V>14gwid>wz1xyBlA=zb$qIva!eOEM^E!zeX>;v5dSn(4J#eL<45jCJYdhF<-i!k9f~(v_D~s"
    "TQU>?uvV-n@I1j@y&lqTo$ty3Jy>n9_{koby_9ZyH)90c$58WC8b0449TS5V^vrcNldr^n#EhCN;Z-Y)|JRrh>=X>>YVXb2}"
    "x$f%c4AHzDT{o$|#gYu!8GUVv+@pf=0Bw^ZumVpX}BK=Kd^c)duDlddb`RsqQbIX{oWJkY6jw3Q2K|k9Lx;Ldm+pY46IbO0`"
    "eX0>Bbwnyoc6Fl0p?6D1R*L#2R0;bx5cV;gsMguZX!`XbL2qev<O1M@u!Q0k*X`m!aULu<WZJga2c;r<x<WvtgZ=O}f*d0$$"
    "Uh+@mjV*xe6s~M4KthQ8nTo7c1;jXu7nU=2fIPuwqXnrYOpR@cVYDHRDm(pUb^JLc235I=(*uzVR60Z`yTa^Jhin}b25~af)"
    "fR$S9CRbgGbl_LwR;sHhnQT`+WMn*!c`Z8&*d$F*DOwBe*49r}7R60j=#)h6)<!Um#VD|hIZ4H8wcc{kD#rS_q8>6*i9gEtU"
    "BV=AICKr5&b3$R){(NU+ihN2BCGjwvs!J=yWxqZ`3sVDj($v~=eCH#StQO9Hc3QKDw(PTEN^jh%09_-GrGH?)l;Gs(v)3>E<"
    "~#*a)f&fMt&$8ZfV{w<)p|KkfZ;Ee7F{}T{F@Z)cv}8TlhZ;{DHXetgW$?4y1mj<Hj^HA;)9~VzfQS&pl(6Fg6k&?Z2*mJP2"
    "-Mgui8^Yw4FGl&O1kdZ4o;6PQp*02}llzKjzo)qSqYt>?)(6iRPGqO;KuFLfo`G$Tc`Nz^96YS`?D8(SD46K`G4QgZD=Wc!<"
    "HMpM|KJXM{~<#UUl^L3^^PvrBg(i~pSK%dy9VjuhJurI5(Dui{#{gJN0hcbI~MSOsl*fK*mZ_E{nlwM2%*~=rgJY%QOiXoZV"
    "Dwp<Z4~pv1j^BfVTWz<S^b@@``aYB{hE~^c;_NJBr3QluU5_n=@pW98g1eLm#>6G5oH)b>M_0NR6et$kyjfMeP|{;6?6Q&OU"
    "U{)2zHaA)cf52Ba`NWaRg$`X;T8H*Oy#;b%~TA8Oc@tK^_55l$QST;?kl4MumsA+HK4B&fjHD-W$J+xR1>JO)Ja>uR<nf)4o"
    "#^~eRlWtvu*XT5P?FOE&|qqQqO&z-b`-XavG0>#okVk9V%8<w++Ut4HNj(G^A(R1DWrEZpy+{SO9mvGThZ>yCufVp#5Q(V3f"
    "6M`F;vGiX~beC1=k39(GAg(j;SkFq@+0u)u&x@q*nDRVTAtD;n~o(vKdy@ReL0I|9l?TLF5wDbhohf)-0-*-4n%fP2awTJlv"
    "<cp2po&Sh1RM!a0uyo7=RCv7=)B}4-LfWiO{;DrKp@SE}IYLy^}VnbYNsEBWFASWmj%g+nTpWBI5D=HCVJ-6@#AGj+cKdm3P"
    "zfIEYwEo0Py|UaC(hGJaU*V?Fep!PGJ<w2QNl!2jzugLdlcI_ebO+%EY3kyuYz^sV8T1j`OtLQ_Sg&MjNPa(uC6)oWVH-URg"
    "Kfi0H)R`FUPxOulirdE=v8!Y$vpcLY@5S_ONAY=($B84;;mQ!VCc&54E7cNtV$kH>ygnR@(i8!u6v*=)ak13zGU=kIcH-9tR"
    "?N<AX}d>CRdBb?MBZ(w|0}(WnLy7y!}l5UxMtw+?AE6%zhsXY%zPoQrNp7W=J5zQr(KIR4vSf)01jjtutxV3W65dc*)6GIpZ"
    "PAV*1Y}n_pKT;Y{#Usd&AlB&f>bR{u0%cJA2jvz>o@An$=sG5~fqmHVu6-->?EnH6em&!OCzQX`55v+QT?&XKJ$3(K2D<Kep"
    "W--_bevbKV2sMYyuuS-#-UM6k0ExjyA#ys~$C5Y`;0ylUTAh>uQxZepli`s`)j}kB<8)0UziX6<7C`X06qGa5ZcXWk*oo^`l"
    "@}(}xFLX&pUE%`7i$zkX6Q#e!S16Y<IjKZmfNx3E8NQ1*J(=HkU5x1Zs;9E2l=(?5@y^*3Q2MO`qX1<WR!LNo3Bn@#18f?(A"
    "jVugS73kee!k6gzCIzKL4IGQGiPrp4mO(q3+@%glMj(vDBDL6$!eQ2DXP@{Dh=kaK;-3+fv!u(L{8Y0Wb&d)EhRLwOUa0p>J"
    ";&^Qc0K9EEvm5b$Di5OA-69<&R}qDqaEAx*3ICsVfm!%I5HCEO4VT?v8R$QN0wdpR-7XN_oPlYi>-U=F4Oh914WuHq(sEyS9"
    "k`C>UKLT;FGYp>*Y>rjZLX_W4W_Xq!@-P;_5WxvY7oq%f$N3(<(JxfG3?lL{$7_EapgYgj9mi2p!w2{!>E4x-V&5REVnawQu"
    "5`$S`MAsXGKXsqsv#*%}r+5g=#Dp)F2_E(!17S;cbAM1b3O8(N%o@6m6$=vdAXY_Dq;^D6D@o?wb!>uz9H4okOaDVo-fEXrL"
    "{;r3c9z5}IR|^lfpIvykEA8P{y*o?g;odDg+<v7%l1>Ashr66T-2U%*xHIM9cK=fkcc#o+@c|yS%lejwoBAIga{1g6?|<UqK"
    "7QE4y+3=nvk!W>y^|+KtWqWqFFf3t_HZlO@c1a<UJv*7zvkgi@9}W^%EMjF9&UH`a0^h;9&Y7_sh(Ea!B9xQTjk;YLVLJN<>"
    "5~5@o-z}emrG4YY#VRM|-%-3lFz{;o(+A4i+BnYU$yw{wp5tOD~M7dEw@T@^Isri}b@D?$_dm5$~$@a9bbra6i=^?qccT_GS"
    "+^u3wef!|mVW;kK3@ZsX+PuC#~SSa`Uz+a7M!A>Nl=g?YNF79MWnf8ycx7as27Kk#t-f5yXY{aFup_CXK#_T=F%E<M~DmWYR"
    "2JvF<>!=3%Uhnss)77y-vxT}+g+oOlOyyM}PHsX~#!!K?)|G(|wR^DCZ1UPxPjX&~m=YP(_t*Tk6Cr}xY@*jG*Gx2cyOAoh("
    "DR(^FZx<f!^~uAXojlyz*~4v>cRk$MeID-YwugIGN!r8x^QDK|UwF8^4|}*}f3oWLJ>1)SJ=`2%U7bDL>4!bs89m%;ot7a2z"
    "`x(a?JqpsU^nq_SF?xv>suaf?w*3{cRbvL>w>P=_jtHD*=-Lub+z(vSIWcf{=SDh{YxJ1?Dss}*MHi>U0r&(={`PrxU+jb+%"
    "BD$$;w*a@^F*%&K_>+b16S{@^DuxmsJ(+@o@W)sp8@Gv%l=&_Wn?^LRB%j`+wl!mQPL|ZvS^Z+}WS<a96X3n;I><^l<0a(!="
    "fF_Hb8A4|nw^Jlwu^<7{RRx4ZCg(~YA&+{zoOJ=_~5x)vVpOg!Aa_HeJ&d20`M@qfz0?JqpsnR0xIcOk3xhkaGf9&W&T<Bo@"
    "WMTgkZ!<}7txZhUU;n5#?xLv(9+9j%VvGlk9^B!*h<l%;ad&|R}iHE!V(;n`kT>8bl4|%wua%MFmySDUjXJ-%hcJ^>rcRbu`"
    "ff+r&vVuZTZl#_pi-)_Shg*QCJUggn54WYfX4=C|=NuE}mmcozy&i7CcXvG8;>KBcxLE_tNd8j~w{hv=F3%ord9a*P@}4~0+"
    "JFBwSGVwR6GG>*>kAKeb=SkK>>I(`#q8nMo}5aSx%6;X%EP_+fQLK#FL}5(^t}9O54ZmT5BHyN<NR3<cXsx03v4T@S;GBA4|"
    "lmbdAPG%9`2X3hr9fchkKQ5iu|^R8>&BBxrMG>^dS$ob?M>GlGmw_#2<UOt^Xq)?)>E8_J7aA4VA8fFT6V*?n-&MDQODJGyc"
    "HCU8=qQ0}r=2HR$2?Ek<~Whg+Uh`WGH<PpQhYhr3*Oxbr{oa2Kc7*#|t_hA_U?<rg0AN_n{5#RIO{!@Xa4xT{+p?xHL|;Ni~"
    "idbqcj9&TS8xyqLy9`4oI!|l!<Ze!`;&dwh0>_Z;z{J-Jh_W!bnd#<&+R`Dcf4|n!gJlxfVhg;jUux^cXz3_0mcRk$I!o#gY"
    "M74+8NI&S|t{@uEs-gHVd${wmth8vX{=A1fU3j>Y|JcJ_{V(x|TmQdYww3+gI;(&UUn6G>>o#&)!*Q59($_&~+LPI{eM`g?h"
    "A8S|vu4?ox;5H{H5G!+u!AAMA5jp6Mm!l~XNF95<2QzheTyXSKaK*Y3&OrJnfK#3O@seC_IYAPrmCmVGG)e=u2Ow#+KnCcb<"
    "Y|wjomY!l--6^%V>k?H9@Eg2YskZ#(h6*>{+uVduI%F>zFMwnQFUlCu16z7QuXT#~HX}$@nmak-xAvW>?qvd@zF67_nQOp(?"
    "9{hDye6q+d+$#7$tc5mgg5eIGb+WcMLHHQ6YlX8NS8)K*y+4b$qw&~&0;w8ws|gNU8{j9`#-UdhuknUZSTAL#$Ee6zmT0A^o"
    "=O&bS8I|gA8)UD~5V;3>TUs_<ctl%_AmZMRRF*c=*%`OT}Y`^K)A(lH0VZ+AI%(FGZX|$s-wpA`5n`~f4$2irFs97#Rs%9|%"
    "Mdk9;O;g*aB!2l;%&bLb-blXj{VTcu_{`3+hoI?f-eeu%CP9f#ICi-4*pO5#w$JNZNx)=!Wf-tAdk{KUOyICUg&msX5VJ>)^"
    "fWhy7;7FIX1&U!>@&^^1B<NB9+b<R;gC7RrpfJ+q9QC5qUIrmV;1gdT{9oXxSujVuq@+uepJy2VUb!lD*nSC*=?1#Hs?e0*2"
    "v;UO%}&K24;XG4(ouu?*^l0)eBI53o4gIh6Wf9oZNSY)8kYFqjl`gt~-{UFeKZYy`)(dp${Zs2+TbMEwl6Ry{2iRu@6Z4y-q"
    "PEdo$TKkS<8V<dI_X7))-4to9Vz5I;H<C}{qO$?f~!hN!ZGhQg^+!U^KWu0t%e8|*q3mhF4ox2@9h0?4e^#6qLqvF%PO!eF6"
    "|IfX{3%2Y6qm8s{N#hsuHMLMxk7^G7G!O-_wIx)4qW)&`B*&4)JhpaFm9NuG(yRegzB7tONL$U;cKB@YT=;NYoP|(?J6h_#{"
    "aDYs)ZIEe0mL0&dk~S8wL{P}0Cel02q$seX0lV5oK~H9gm|Pf3-HDc!8io+uBb8Oi4=hK(9JEuzLfalg%!K=33N;s7Q;0KVe"
    "4J^GSzMA2h^0vqq;21~fcw`P^b_Qet>jP*ZVG2Pq!)#In?`mWZ}cFs8FnpXLf8dn%gQQt(AvFbaZ=hab??Kt*QH2mO<?V!>9"
    "M+98`_5{YmzIg*2I!nI>kG*8%I)OnHYPyCgTs*Wd8xXnwqy|m+jz>`CGoJszC%N0i;9~BzJ80P`r)_Vy&gJN*%XkYuk`Aa7;"
    "f7Wov4DuK|mMY^u(tY7sfVc7`DglsIgiaEd8pB~1~`3I2iLXaZdh0BR+avL|L+NBVHF6wcY2p)Jb_q_=Ks%SFs;izq_vTe8s"
    "n(0*MqKU<hK!4L-#t7kxJsXK0aESEX8m~m`-cKZ_fjP*HY(~MBorcG`K(U1Rv#5YH!T)Qxi9YYH0fRb1>j5G!)6UYhIkx)Bj"
    "W6RoQW<A%d0iBrG#Xu)MGZWubDS42P5L&f)>)6dd2UMnU#QkE72uca-Y`X>!q8<%NBDbX|%{L=iQ!+toC+>Q%OcR3rq0F0l3"
    "`QU|qjBoFPR0PXH`T!yc1Y4@iHjzfvr<iysnHO5X8&<5RfwoL*c0qrJ&#|BWZCheoML@@5vMnBUsE59P1s?gIGS)@(HI1ffl"
    "98B`bJyb7heReGe*tO$HN##b~_9Xa7NrjPCc5s$P`Z2u*Z24n+OJHAhjv<4im`sl(=<VQwiWi8Wt3?MTna$?$w5@ThRcyImW"
    "4e<UM>F-2PMNoCXRliH4=3ls{(vQ#Y#N(Of7@QZoasl$F$|2M011RBVung-aC`k3eY)B5q_-fHbzL?Z!F|ZE`4&z6VV+#a&J"
    "(ZpSfFBHLtDE)2qRjE1?bVOzJhBUC)}rs{ajO{W-(f~Kww-3zN0bvsir>pR?{+xkyx;%;jDu<c_g6RIVH`M_9U2*Dy{)<9nE"
    "I7KYjhV23#h02Lrr?XWdD9GrR1%E)^G9{GKFerqEH*nDq=_-V3M{U5|TFLi;Rn648TOK^~@NHQX*}11EQw(f`G4rFN%UiGio"
    "IMdLHf_4Fk8s-)i%`Xoy)9Klz~W$75$p?N?o1k!x;rO|*mrPj9kMA_0X8)py~X&p8P78{t;r_Zw2L&iu>zTtJOzzA6tDuqLc"
    "rBPs$p^UCh42~xLaeALZE-hr+w4KQ9HrD0<w>y3;8i8?hgw-t%I>2?9PPQ0s}6JCh#~;8Z@_%N%(V|i%K>sfj_EsJv3dLRm2"
    "I7Qp5?X$3!fV<J8Ke!f}N*ZOfQl@r>?N&h<WJdK(>Sz&zKel*E6b5~);qs-zm|#<E%nC@H6KdreDX-YVD!5JYj;4lo0Tsbxv"
    "SVVK4?YC0gnX&PCfjwQSPKjPl5M{*;}5;PK|mf{nsr3sb$#3m$w>)5}r04b0{Yo17f3}p0^G{`7y?XO@Fr2*TYq(MdjJx^@M"
    "^uWh|-ahZco^!8}?j9MLO7-kwvs9T8{z1~ruATc~_nr%p#iU;r*m>*|e1xBK5eh1HIxbG-IXbQEgg)~sQd3<7#U*EjIDTB$;"
    "#gdu$N1*4WFdD{!rNI7P<eoc<9T6cP~hniduL|lJKJfW*x+uN`MndVN6Mlgp;d7_oQmSK;Fa?^KFuYGP@pMJ?8N+^@eZzcIK"
    "i1?vu><=aRFkpb{!JUzIiaRPFUD8?8O7DBl2S5@`n>VtwP3e*~fvm3PXAg412u}o6L>Hk<$k8U`NjKC@=FlmgTTuh$KqEW;i"
    "W}^E~0>mtv8gp}_s<j8U9%rTuf|GEW>TNmPzGr)Mdni%idYS+)_Ki$lQ?Vf4Tg9nncfw49fvl$j|`n2*zfg*_e5G9#z*t3ym"
    "ynT62-Sj9(rBXA0ckIQ0aSk9NDPeEiDBzIvD`be`#_yxQ3SklK)AL*dfe0v<k+{Hnr1+G$b%;D=tj1NF;f>@-{pIjg$5--!7"
    "VsRcOc;iREgd^)SJfM*fg|vcxxu56xr>x6YEmb&zXL3wLYmAx1#)AO?zu+9Nhoe6og~lR|FC4Y=CEx^N!}^<-6pNR1nl6!gN"
    "%%Y#IfgqZTr+3JcjltZNsEQ$^JBPAKG{(ghI|+saPFXJ*E31<CUFOgb)NlsUCUFXe8JMWnIvYh)3yHZ=%DD%8-zBYn>4{qf}"
    "S8F6Js*u>Tx5(mOd|=L2!W=K~Ccnmce;RIlIRe=d&n(24{{(aX=>LBS9-G+t@bYzW?8ZlFhkEVqV6gq9;Fp8400}6!{;s7C*"
    "~P!c!KIsP%wBodvsmGO@<k;70NE94+iUzAQ5qgMpx#T7sjZrqTAA41`P@TXMAC1w!O6`hL{5zHlnywK%`}Nt4n8EmOWIWlR2"
    "vK*%5Pp3I$b^)jeoKK-57T&w(4!q<;rL-^%E=*%MjHVy)5#x}k1M~Q<hSm{OLASFrhsHnNePmF^s;*wJEFQljwWp`flc!t6C"
    "A`G%e07bp|>KVf%IULJXqY3fK03hUkjj#cQW-ZcKC*zVI5B&Hau~-(er!fq&<R@DDxCN==1e{<*Fn&{(=L30}xM7cFyyVa$7"
    "{!6%T(Z|-D&jrVnHMA!hD04D4uTENC~b_-VvnDRO%kQu;vh!jAdyNyj{QBImf0s)I5zlnD9dB%-$Z?d)7`D>AK2g$2Vq#SD6"
    "nTsOf6UKWgrAw+-(MIO9ny!bS0*NTb%u?i}*Yr80ws4m!5B<f|CmPs=?T8&KWd_=t>kqO;3_6p^ls4jUNiT?yNyUcqT6cA-@"
    "+CTrj!NzObN46(0$oqV90Tq3aHJ`;)OwwyB;M=mcOXq#9^<6XMOWcx=?Jz6=%I6m2x-Y7puECWWrV01YE`v7%PA+fGHk{C*%"
    "L|6N%A+^FU6Z}5)=LJAFpz%yP&3*bo)c>&+Qkmz_0OW|-74`(__pg?^rBK|6TPv@MGf<-=Y&e<e=iFO~Wpk*4(_bwJA9?=G<"
    "j&^e?g(%s%Soso7F8Xme3K)E*1M=dH%K?6JaUlsmb{~}s?siyUnrIvZPfQO>!@3#=fzP<Yh42Y1QE4CyhuMhzP1@ii?3+TFF"
    "Bu0pGJK=_ynMc8_pmS%zIaU%kcbxo{k-#wLMRH=17w|I=Y-F8AwTr6{P+a($fsF+j_)EN+_8*=XrNzg_FES#hs^sq>~`2Ja7"
    "@<irVw1g0QCtN3fWyON5CqP5a`A;*WYX|mUslw76~ad;AMnX{WD#xh(X$XUDU-Y&#<hfRct)*s!BH!=`(QhA(kcVq05?2Fx>"
    "NtbFnV`xaj5_mdj;#r{>MYnyxoz0G#6n*o#|?6~FPY$d;M2F98F;a$YxGANcb;tZDzt`AyE%@^^~NXp5DYt+RwiO?0N6KR8`"
    "t{{TVup-e~-c69snqybB|I4EW)+JnH*77B6kJQ)Za)>T3w8n3*G=aIl}k%c^#dSbzV<rdI8O&SW}7)0^NvFAo)7!~qGUjmi{"
    "`uK%_=AWmH8N)kAu(H@c9(EH<d3okSk%jIxyh=e9Op1$yL@p8{J1nBkoqe}aUq(U-KDCNLtdWq(MY`dqN0YM4O%k=uxzrouc"
    "oZ-G7TSVqB$1Hi^G>Di@#;J=f^dMXegwXpV{<yKzJD?&PF*1qy%a7KBGwp;@tH)+C2W8an|z7qSodk}rhb#|n?T>n(EK&fN4"
    "v(?Pzd0fOzBfjDnW*Nv~dM@@<}2gq^Y|KxBqf``gajaMpEHSm9IonKa7MhN*kZoHHJ$GlV*+QBk=dbNJzd#Lh{>f8r?)fw!k"
    "Wb=rM_q{d`ds!l30UhZ4(+KuG?3=Fv?!@?(+6+YfD%bo)tiCKn$BLQY#Cq&O8C2+8jQAs3!F9SQ~z=Hp!e;lqf)Ng@LIzb_C"
    "HeSRS1i0`>T$YBeFoL&Y(F1LY@f0aPUbcPjwT(QI$;DXPRF#Np04m-*?Fb$E8gKu4jec6W1r&vmST&8Ju({v_pD<<>uK_G-7"
    "5*G-G|5za8^m-s<AJHp;kmD8zSzREckU)r7)e(6f*CP*opuE^RgOrw#jPn83zVM$e=CsoP7yfOA2-u21Lj<OjGo(q5oe#9h$"
    "%BdgaVY@GqAh&5nD79m;y@K#%E?Pq!cKv|Bhiv$!9<8nIZysE2b=>h7I+=;DIy0f51J-%yz?~@ZK`CVAF-kG*LDkiq!Jp14}"
    "Ri(B1KK060M?1fb3GjT#^`#;dB68<`r+2b3~rXa>4-NR~~5QOP8C4BV87;u_sf)5+jRhH0L}qW{iYq!0;p`R>DV@^O!;*X=V"
    "JwkJt-=pFi>gGSpR{yCi$Kkh6YF5BVPf^68QnF|_3Q41}YufY}?bFx1wIQ4i%17f@K*^THIT`B0wY!x0M}`z3*T_Rps&IvkY"
    "Nnv+(XNN2CdtGNVe%B%T~e_)2;ai^J~v|O8h#nHOC9vTrYBIz|U=SBHZ!+&~pd{I$A(&LK{03dm51RH^4ntgam>P-48-NQN8"
    "crdljJfE<LXLyUzTIS1XDo@8*`l%R6Yay&@;=x2>T^I-Sg*29(ixtMhB(}GL2Rv)n7x<D)gvf7&Y-WTD-z$o<?|($6PM={^y"
    "l69{>LuT8-{|*!B{e6e&7j`}=d{3jT4amM5t`g(F5~hLv!8|pL)L?w)6nUUj)q=8j4YnL#t|)XsN<u5KEh(*-pkpL>Js@UJt"
    "5BHlAnYCMZO+F%@BH+F0cxG5q;dFaC(gl@(>dk`~D33FODVX$|i9oEkhati*E9d`;z&`Y?xED92A@)f|I;E3ph=Z%|a4&Ja="
    "paoQ@^12?NCgGY-t2G$odn(GUtdsdpFX8V*ef^Wk_vm~PN%rt`I-Q$(@GV@nqTh)=ot^BK42D$e{Q$+3+RUlaM*d&NiuIl2*"
    "$=`-Bw6ZYeJKCkeFeApi)<{MiU7t<_{iG<NPbP@G@BneYz2B}IOX64g~n*pPUubam}_h7MB7a5#ndzV+2n`G!G*lf)Hniuur"
    "89MaWTkB(zC<uOnuHR3GKKxU>HY_-m#at>5l@mbIe}O|76nVjqa-=DN7dTxoFv^9US$L2Jd+M}cWe&5(l&3Q^@-#VPm@e&gg"
    "R8pH$DN7T0#p*}EY`hKo??%h)KlRzDE^T#`G3^;bzT(zQiJXOiyw*i<!)~~59>y1Fb_EZmQipfgv`uNG#6O8a7kpD^4O0r%<"
    "tgYvt-vT5aXP=eLQE484y1nIesn?Rzdw^sy?v<rrG!Rz&yPTHxZYa=d>DL76-+jBp~KHM8Y=G_(#t6OCL;7^jR(lJh~&p-}3"
    "?kmCtXa!3IsDg<&(X+{<-6ibJPKQxIra6I}I(?YZ*xxI)|)agJ}sXP9P4g_SQ?bw+4%@PPp?@>34YBedDRvbk%h`Rvb;bCOT"
    "X^vXhiMu>}Hi!&GHLI?FcNuR)&&Wd*6$n|K`c_xaYhZ0u93PWx^1MQ$x@x$pf$$6?yF}yA&vnriCV*?Oxe?GZRXzH3UKurC}"
    "CNog}1ye>Mz?RFJ<04-qJFJjc_WV)t+&va~u1gWG{_$|u=UPwLXRGfR^5K=^H@UG6WMu=9Wo8c@AA^n$<%N%N+}z0t!^T@sJ"
    "Pdn5#EP6QF#BQUTf(G-W$};<g!qLXD9z<=B^EM_Qqm1+^hNpSc)-)O?}s#il!($65z)3j`QA0g#YnC{DPQ+wT>MWy$-ZX`J="
    "Q{`m_Ba|4<av*3qKz-Qm_dzF&Gn9#BdQ{Ok(&m^OFzri7n(}k(u&zVxEA6IvFXzz<g&~X+j%xk)zzdFeajMOgmhSxJ^2Jjl@"
    "i9ES!y*%x9)H-T#55RA7L!0t+L|RH?-!J{}{dBTsl{0cC*H!s9v&5q1gN!LiQ{7AgW}O@g@-l+y8_K$#znd+fap0pT!mN!DW"
    "Ys?Uv=%2Ikh6z<V|p7_m?`*}H;y~V>v2KaHQfJn<WJx`2Vu8j7b*CLii1{$|xFTaBewnOvc^YP5!<_tmi4~%nSL5()B@?8^z"
    "=)!hI5}ffV-Z0t^dv7`BVGF6g#1C-&3HpkT+qD5yw8?itLjGu;es`a)alG&->UdbodENHuh99%yN5Or{<Q0iE!`O}%eCZIu3"
    "tdmsJjW%#Wyd7$Q+^>*yf1(zQ|?FSNn7T)fQSr5-~=nRFg}TmyX>t-7|>%h2O8@jIx+fPyV)5do98#1ZI^D@T>f;E2bM>Bv*"
    "7JJx?SaN`8AHT0Lsb>>GR<qE%P~M9>nojEQk20@6fE0)&&bp%3?laK4*r#;&UEf4(H2yI2_=;pXKEv4`ykwT-M`x(H>|evn3"
    "$x*d4gExm-#Oo?MP_Ulu00`_hi{#9uCp;nD8_%f(FP6Tf~rvWq0PS4pjLmYz7vbof6eHgaCc<p1AJu94f}@?QWRXTEcqalhF"
    "=$jA=TnN4~aNaF;!JAB&scsU%_nR!EOGzZi1e0njC6ULDrZeHiGFXs!xHTd`i*o2v4&isL?F!SM5`0R<tA+n3w%BU~!;&M1%"
    "77p?P?3WRq_Nln&=T7(>u3h4zoF4pej-bvVHaep9cr&6x`mJ(A|D7W$*!AG_-w$wyr=nbEJb`PU%6N%<HiiohpNF*#J}{S}v"
    "uY~Q=|G!-$b1t9Q6Gt6kR0ZzfA+;kGU_8ON2Yv#Iu1fxmGJ>+XP8!{oU|G?swsRY#A3C;bC}PtO0ehF(qAKugsh^xU=I1bqd"
    "%L^FrcOvD1C}^DR+Tk9p^6Z5#|#NZ?P`fB?T_fPipzYOX3c`l=oiJk)v~7(sYI)1{d75J&BLZm0#%Qtt*sq$w$vmMjzeq(S3"
    "n#-MKIs7W&@whF}2Do64_&kX1wW{`64`IscfAeU7hgQp`Ry%<_OHTIIZiG5T^@3-JqiP6Ihzr;<uF-@POZdw~FMhsp)aN~YH"
    "OuHWe_{)9Ws6o30XNsH$fZc^#WW7Ij{A|dc2*DpW1e!uG`LFG>;bLOCk=G#+BH=rnA+z|oI$h9m_(IKA1J)fieC<A9&5smZH"
    "WebEz-%u>V%RtCFOW)cB>nX!1SVr~2PlCKk@C61y{_#La{`-b;{^ElY{`fGc@yTQ6=vCKhDUS5zi;2Y<@ryW!&uq%`zfO>9*"
    "DVj9S~L!V!E%pJH*pXV{D=)l5A&kuDiJduW+nu1o+B3qF^6jeFp_RdldJQBZIGAD?9>3D%DpLKJw(tj$Yi3=a*^&PB|lDQ`2"
    "89NStdCOlTasv*9=eOSaUr0q~~7@{ze1@rp(J}QoJ&RCNUuib;{}S1&<%=ddEi$v1FD$pB&hf-$rRQ4zhWO5&Id=XLDR-6=R"
    "=~PM8VTs4opNUm70e_bsJ<cY~jN2Ed_t&L<vo!_tyK$a)(yfTS;i$5H|JVIV}Kf(MsqOyvwOY1`qzBwsf}r0?g_r#I$oGSn#"
    "v$C79tZ<fR4HiHBO=T8MfrdMlbfI|fy@&d1k!JV~aCUiL+UhMFHjWjI7Y5@-a5XUF>K#v$?k8^kp*AVY=DNd1#A4XebcDd<7"
    "m2-bX7^4|_CDMaN_)6v7gkyj2fso_9Smu8y(D|8B%TLyLMq7o<D}j(m10ge`Sw7Yhd+a=~=S8+3PvWEUTtwGE$dap%H8JHaU"
    "#G%F3h1)tr<1g~^miW%(-&VmK#PmzOzH#gpoXL*3gw!Y6uG1c(Uek?c{uszlhrXFe**?M8>KNl_-u4%$Ln(b2Mmwpta{kIxs"
    "cH!aS(V+%)*KRaV#zXWZ}cbA`aGnfYOuM^kMsmL*c?V3XZoPRxab?bz#Yr>m<IIt5lLU%(?H9kd7`)_U~~a#ltEunBtfX?EE"
    ";sjf6NmUm_u{Gy9E;b!6w~<8pv`2sh}oSKEn;b)?Ou--3j|ep_99Am1Y)JcpI|&aCmR=xp{#2pe&++u<K|u`ZK;nP72kE*2J"
    "m&ifV$iFkOtDiSWSRBA-=WnK@fxLBvFizR}-=xOt;?Zcy(E><Crxw%-9bibHMvlgR8nx)@*SWFs;S?0vZvEsoW^RQG(?)|26"
    "FNfJa8SNg{9yKv~Ozxs41@|dORGjs&-R;u@!+etHF;6p(<Jj!4&``)0&s%htE)oif?&FnA5TJAEFVnTH9t(!HfZjC};%mS%("
    "o$)izBQI(P6}{-d@W!(eIBUgGt>?%lA&a1sYfigha<zica)v7oLq2&RUh+G%(Fy7);$v9HmV%ke;5ggjMi9x7zsIVkr1|Zp4"
    "n?YKW~SigsG@-Fa?Xi|GmKL$74M{#rtrA`F`O(JudT%zkF%+s=x<P^Q9Cw+5&yCzlB2BT=IB0ZTmF8=2F}R`dlPr5A+egBNq"
    "zsX9xmhWy<4irKj6Sh|!G9k64>~U6@2HPyPYh^!Py}WV(rj5I-am!YFNCU~@)?BMmnIRK5-5J`&=xdl^^t8CNZ*e9L*EX&7&"
    "j5Wm1$u!fC6oqP*gy0C0<9|)N~S!5b%I=owhk47TzVwQ@4{N(C{L<;h@9KYWWge=!Uh*=^SRL=EZVQay^b`gQo{7OXNWgz78"
    "(Ll)YWgz5q8wfe^d(lS%A&Uk=4yR89LN0fKkpB~o%py;Vi{ry5hC$-X>2$go-px3mF>YR;Ia&C4!OoQ!(aUMVFh3m#nPHIL1"
    "wz>Lau0;CgS`eq&RZbF|70NK{9zzux(kH-FD?*bzPn13NAB8BRy0?}1X*Q*Hb|4O4NOxtrebFeo7np2FOtr9X*(p3-*-u7s_"
    "*|P%aX1(kKY>4tEw@v{l9p1m?T}$rho5;B&({2huZV3`LE9=2uy0nDjNcF7kM2Xrn60({n>c7s;V?=AHPrQt}>5*;bpx<E}K"
    "+cVw-0#8SwmV7yR~fW&<0%dq3bdUiD9pStE~4-c3GghaZwKOta?QvmJ*lX_Ftm?Xsk)pS`s2gP(sP|8Za8{olqR8LPB@KYTU"
    "TNjSU>6MW$9n3$kqe>y&9myva;@%s9=@%z5b!k|gMeQw62sh)$TY15xZ8+5o_@Z0lKr<WVQO#7q>p2v#sYg;g-EPEa|ddBhD"
    "u_*0ieAY1&DX$mVIol^kL=#s0&l=w9`JYLC`aKCy$A|BFyvTP+Iods^_}1f_ar}EfK7Fg?$?hiomC^iRaIZh!_6ylQ+Db<y`"
    "Qr&aQL2~zMem9!?H_&|!m1Dbf!u6$H9ow>cfK9RKY#!5{0s?!_#|nYiTorUW)f2vuyfciZ>lOxswTA!R~n1;?%!IGj^9Q<!K"
    "`OtUk`t-xP)1q{tYV)LHPA~?C?GFmnUHd3|mN$@z~#i7xu<_Xr3ULUI3{Z-#<Y*!r<ML6$$zaBq-b^2-gkUE@}Q#-$81thaY"
    ";8pr3o=#0SfbAMq;&5GFQzd}^)bia&kZXF=LMRn3sqZy#-tv>uiivRw~e8}wg)+cb5Oc8?-Ke;TVwWD@^jm-L$iH4ksvu+O?"
    "pg3Rz3h{QdRsXYnncTaD!CQYyj9(chtZ63VTwo@<N*Q^o=KJ2TeLb6HI=$NnH>;%F5=Yz$h2>r5)Q2Y3Uh!9@qVw&;sXR<Lv"
    "e*Qd+k6$_&>31@uXGf^NF-kvO`Q?=K-fGjMXZJLeS^S4vhu--3cC=4VxNdJLFD4sv73^Sm`h|k^9d7;G<MZ?HS!dq%L#2PWL"
    "Z90hFY^dqqp4D3TF*<9B<+W<JC9uHO*7a4t7fY4i?&l<!3qG=HqE0+6BCY2FxU(WYR0rmgV4NV&sH;dp~-?FAt@eLv#R)={t"
    "LNkX1&qY6}~h4Oqyf!Zmhxp@|vc7n0TICHTxNo=~ZLU1s=e1OduXru%U5NL83ilADRr`=$f&w>aOb{n|=S-0$P%)$9sJR2ps"
    "z^%esdKFC`<t?Rk}(hZH#6oBrpvNxjVUZCm#pRy1MXmbA;NfL9^4bTE!tX2bp=%{m(>fgBgEbJXg#65@X4rR{r1Mk}k%x1|^"
    "FXzi1b*9irt(jxZVRWKo1p*F`={!DGnpfK~Wcg6~Dcxp4(&R3bUhbuJgH+-jE12!f&B@Gk_mpeWR*Pw9J4Yrl5yx$P7ZBs9x"
    "fP~oiSQKl3CtS%O$kOo1vxym!w&^fkNeB@5rPif1mK<?enm$34OxLwdHP&eZ*=bD+!1@&%he8*ckb+l*q<Bxl0Gg@Eo;-*bF"
    "I$nt&6>`7WD>6)LcE?Oxa#Pxnt0=ztS0|pnt382vappZ>j1Jc1Wj6XZ_^$_s2Y)iA=@Ryq^5m@ZrdfKdT2UoV^1*1lZzyE=m"
    "p-uYj|O$pL=g9A4%V0E+`)rgv%sv`>q?Z<}s`Zt}^S7x2uIEu#ZknDOKObHEEs1T;-#6zmKhwH)Ao}nuNn>UoK>Gg|baI3U8"
    "rPQgX?$-X)SE>Y6a~?e|L0{fgY}mlcT}wKWm`eF)uK<k0KfkZfk{9eF0dVTW5H&6{^TB_y@O?N{2Gth0CAoBG!cbiMi~+5e("
    "C;?FR+ASw-3CWSIh0VvdY)eumbdI4~ue)p!Xp|>9Y(o;`X@5It_dNF{g!?LR1e&6FW-s58!27~$a;R{G_Ge9XrCjyEBvGLS?"
    "!}|cZE_;Hqf^vTMZ=!xHG2ki#g_n$9Y${q*>5%-||5(?eqI>DoNpZvThumff9=#co-$>XFEUUkHhOi~!_yvupzu5;*bYt>cy"
    "Xn#&e`vxw>wdOsJ=JWtMKQ)>R!%iHVXLY%Nu2TKjbA0ylurOxRn32QmwQmvJnWj(I&CFLv@Peu=vqf8^tq-hx0=*$a;YkfME"
    "*%Ne(fx-#~#|U#f#Qy(rWykW)Za=tfuGgdE8-dxA8{#-Ybf9e5pvsK~2C`FTLGW^f&I;+NdLZP{;n<j_;pw*Ef$a4{IvMipm"
    "3q6lbtDVs?j{*==N{|I`Lv82tMDwMa+v@FlUQW9tx_^M>Yp@}K&lqtS!~6LVg!oMn`tfJ<XK7;r<_r_XBTK^v+Iuo-Y7L77U"
    ">;}^8(vaGI?H{VlqyvJ|b8Upi|Us^Ar_z3Rt*#W2+Ks9vEoX3hg^IOdMpSa>#h$W_M_aXMm<9mom-BeFbg7Cmb#j>MS;3O#h"
    ";hnWjznlMF=RW_q+4JvV&$m?*)Q`{j2Gql22nFhWZ^y@Bbo}g(*Dd~d-T%%+g9tqhw`jImY1hTP6CqedDngkqCafZ7b^pr;2"
    "K{cz?}YE_UD$DB79Muh?o=+X&Hn<mxM1kLr=izEJO>(wwG-^_*;25+<gNcaKKNH;x{ZzQj%2X^tk?#li7$Dub_OypW6og)!-"
    "}q|rs*GH9#tVsTX+>gQyVk>NmSp12gMwyu5F+nhcxZRF6hHu*J55EWMKwDt7^(dFE(BX72dv)tM+8DheU?Z;9i?p=x3<*%Bx"
    "}GS?GGb>a!?!wloL=@7)MF_SE{9QF+$u@j<A`j6E2j;M%%|F;%tgldW55XR2DN(2ng=y6Q0%HOYRdCeSJHVAE0AHow@k4LZ}"
    "XX++&W1o*OW2j42}z87WNQeoe)w>xb*8mDYq)uy6s?X9vMoa&Rte0w{jw!T$Yu#M~o%C^7iMxpT?w)U#h$=yNGa6^P@$LkG$"
    "Rb4BWwF;No$VKn?q$c6LvTfb7*ftPfFRQTe18z#|taVsT?`a*;uCB)rb~PLNinWfV6tf9t{QD3BQq?x~#;}DMEQS@V<Of^^L"
    "YKkkq8n#Tif?BLLks=;P|WrHJ7SCj9p75MUeP&lSFN!%)Ld`7z)1-8sT$e|4ec~(uZFfrLDx4bAs)LTWlwF>ZW7XO5~5L$Kr"
    "T`RHcWz!*9iA(h<va?d+Sj?fUK2Q{RHuYFYpAfcF;aP_UU%DU`9!=C=q~gP?qmq!EC0{vlE!zcHT{+M%P4`=*4EUDj?6B?X2"
    "H)YO8Ixw%7f$-tor#lcpX{Ao^aun7tx*`(?G2B!srvgwz>`waULpUN;P`$IaH9l&xp)bm-Mr2nTHi(d~2KEJC~6Z{x84^?&{"
    "ESFRCXXe*g}llxOnKEi2=@`<&WWWJmjjnAXf*Am^*ka&+(*-ZQJ$zH%TWMxp0vwm`xk#$6Pv>5EoCth-rvmE9XFgiO=D_`~}"
    "E$$|}?7}LAh*cAkz#J)$p&Z-Z#JDBu8^zl>tG@^KZ*w$q;Xfdc%2tM=Nl>e!S8}zyKHnB5P**2lwzA^ccZ4U?O%3sV<v(t~q"
    ">JsIi_|8NNr6?J%v9!x$!j)YrXuEzW76V@`G+#2bHS^yB!x$i%rlHgVn}+AQaD;9e4T4*(L8gq7G(tFj83yuWtP641{tB}^;"
    "zMwa`JehmYeM}{s$A9-%cpsC?(a@Y-DOL&lt8GvS>@dl>w80QOl_(Eqm4Va5K6uie%$RF1=QBygH*yOz?%e=DOTIkM@1ZKhh"
    "Zg#M1q>VA23{Ru;~tVKt0jZYO_{Ulfa33Oz64VMPq7jd9&+=21~359&`+qhpk`NKV7^Xp(brRs^w3U^bG&#q1Zpy=absinLC"
    "rRPUV)Dc{KYx1A4i$vDUU>htvGEIeuZi8tOkU=PGRw!A6rEn<I?0(%h<m*m4NS~;!6ix-mj=9)*#qp|%&8V_*bGo1D^c2?y?"
    "xQl<_Ti4PLzmzBC9WFdL-R2ZK@=T5wjx?Wjx;UlF;!dH?5qXo0OmpPt1%AhD@(?R$x;v}UOJO*`&yg@Q=E4j$7n1hnPjcp^Q"
    "yi0lB*)UR641@q-B?$jr(xTyN%f+Cod%vS^8oxRJ34db#aNk;gNsCX?d;MJB}2-s4KJc=Q@l2#%Ym!3#Mje-eMZgAT}UM^cR"
    "6Ds9GmEtob@65wWGz;3`%3}OW>6AXaCN$l@#XdR^G!>R%T%tnPor>3k|Sz3M++!l__UV8<Cl%n1bFD^I-_h#8-tCk_|9fY+|"
    "NdF$td{S@;a86<@##K!k+Y@yBsmc$DNpZz@Le4OaYHNYKGVpMaGOS>>nPo$IYPSidD-3z%tQ%Eo9peFV4eV1>!~zQESR#0g="
    "t6jisHTbw?K7-OfdQc55=J@fyB)<{x}W?zo)g^Bl0sVz>a<x#%6$ub)S2saIZiF~~*pCATBk(*G*;-^R)@5z4thSTOVaoXP|"
    "R4I-9y9r%4V(v|OI%X7E#(hGg=w40S++aifUD-w~MUzu_1!~R##N<rX#p;xq+fXnjT9sXlf^{eacZkz~gJn8yz_U<e=FIY-R"
    "+wJkbQw*0DlDo{L1o!++Lt7;jXLobrw<M~E{Zmjd&?+<%f3GO(+#Q+Q+<Hy*}q{*nU<LsISWiFDTuj4mBnFKv}4z{eg`5xzI"
    "EQ|>^AJ0^j=q>P$l6jc4-na=d|z(bK)fCOk2hiEDnX^LXnztNLnS%>6{BtPgkJUd!CeHIcJ4Y&U_iM8wyR|b2?1kXIdEd#w?"
    "l5#m2&5?k0{2M%%>coNi{6K=qAU5>B4i)Dld}TeV~y9Fxy!k~4o?Up4HMYnJ$q<~xc@!O9N&xk9ozUu9J2ojLow%ke%bZ~34"
    "&HJWbH^6puhZcR}gS?nZDwv%8Ii_1vpZelIUXWqvmFucMHl5DG3VQ!VODN5^{b6+vJT7Y`a*Oltl6syTyiTxy32hhOUE~FIE"
    "NH&bm#1xqlrHPU%`y~>_XMK1sHW9&BBWZ_99p6@7GG9%$V#}9M!uRQ_%7718*GL*{Yzs(*J!vb7ou5O}1GO$m4DQ@r+hs48%"
    "6FqTaJ4NiWn0)57oo0nny;joEiCNL)plp{=0u+Z_8d8r7q};7PCVBcrL|E+8_S_Ef??LznU#|)kR_R&R?>0~WwKb>Pjipur9"
    "y}6yQFJhXlO9uIqmyM<)4g<@|oQ1wNWo8bl(h;_OB(oxiV(zBv1SFm6CQ_?B#hf;9TZ7-xES5k<0N)>!Rp>bXmshD>Le3HRh"
    "(5_1SQ&B&r>RH%;^Mi&^vok;Rv;2U7XAFxhF|>I*5j<Q`<gU`!~V<TDWyEsM$7SF(3GXJUmgX=&w5&q4<%4v{c#%~FN0Z*xV"
    "pUT@k^eoOz^ciy~J;O-mKce%A!HRYNxY(;=CvTGe{!<G(o<AV4*^TSp&peyR%I4M`ov-~!pKf0!sMf;~V#O9nb_bU?hG%-`3"
    "(<M{tGS$k6(91-5I3)z~Tz=Qa6T;~cIae+h2R#x2U5r$2Gh<(h5~E3{m=ftv?n{MvWvtUq%6OCT>F<Mzt~=eo8Q%wEown>dq"
    "n`9+?yaw@EB@MyZlAlG(P*<8caP{c7dp>x9w6WI>V1dS^wu~#N6Dg#+%oKDx4(;o>~`M-Q6UveWQGx$JE-K6AF!CoD-Q#3HG"
    "q{!sOkh(WTptzx%QaIWy`V2LQGg$CV>?vg^^@UFJg*`YZcwXN+D@%QU%05EmxeLZg4s>dwu#gL7M%hriCihKL{)54Oydo%Kc"
    "(XiFLg(oI~bxWb8yq+M(pPK^DEiEv!WJQdgm0oVECn`HZoq``zL6Bt$W?UpAaBB^y!<YX+BMlCmyt>0c_fTzW)oO3l^fJ7pM"
    "&GW4|~mN~i64(3;^&>0j8%>MzLj^d9^s7qPQ6>xl~`P_tR#f-W=FDCThQ2(lISMmId$XNl<dct<)OKmhenUF{zXZkzzT6Bxk"
    "KHbEaMnt8+Ba%}%LLf({{}QK#;Vl>R5yRw))49OAdhAnv1G`Gb<!+tdx`3Ju?55VgBZY~~9iW?OUzKUU<_lE$0J|I$<utt{5"
    "HmO4b@URuZop>tx7t{SKqA&l%o6yJqJ%;+uN{9X%xUrvMiL>NwJ8?O@mrwg>|Q68TR!)dwPg|8d6v#OEGI5>QnlMi<SeBZbL"
    "w)0?=jJTP5<N{)R|qGA8yr><j_XOznLtvnPuB|=FQlMZpjn#I})Fp!XWn<b@8u8@pPkGu1}P!s~yFp&SDT(Q=zXpP0<wH3^r"
    "o+vjmFNR$GDb)6|<L361ISzjUn9p1G8@$6SGQVCs(vysq{7rW!iWrjp^2rfJ<ZwXIE>wO&<OlNg?P_NGn4z+@)H{R6M*IwSq"
    "HyFRt`(D`HP)m4w*>eObqK+9v3G-TuMx@v>4POC9#+NRBLbG+81-WRp)#-Oi9V{8>9X@{}(9=|M^f%ta#i>=zE37dh52T7Hr"
    "SrUwmO{;M1aTzc1DvStkvQMHNI0igkhXFQ?*EXJ4rBxm9w8x}2tXe$28TzcnUBjWNlPnyDCP}@Z&4$J_Rh3mETZVg0g~4NjF"
    "kwMz*m1q`!mhFWev{Zb%LWX%%bK)KFy6Ed(>_UBD@S`l-FjXfvhQfs)Sj1BLEYdv*`^UwZG+nTN0X#Uodm6y^$q4VOsXJEf9"
    "eKr$S?_GXuJ%U!gYhL9a>D#m{vg(c3x}J)N2Cie#)-#c+|eC!p7p$naBp)^LkjRCgeeWR+%seEl>1u->OaJAT~%dW+Eja=a4"
    "U0FW?C%zJxh2SuUAuOsS}wz>E-tfQyaQF<~|Y?|A1l=-J~t%(@P;(()KSZ8Lm5@!GaGL4zm#DeNi_lNG+pI5$ZW;3flJOPV0"
    "-Gt2_!D8)DN=xnjxCga$Ktw=TGDXB1N5aLwF#k4xF8kpu0=9TA#2^%^my$3mxjlmT)8QXAoDUaaVy0Qr#bnuxnmtas?5@viO"
    "G-GN4PG)7R8sqA4J6t5q8c2`TLG_KPzUm>96fvw<h~-MWteq^j4dwwq;!(YdgUYg=7ppO)7!<B=EUwpd7!w=WdTl)n8M_l>J"
    ")4%TWixBTv>E%c=^LiuS=%;2-*z@-bL}*<V~g3r-&xyqN!!$E9i;sbB-o}l?YpjPdoK;V78k%;Sv*UHK{Qz!*0l|76Vz2|M;"
    "j(%(vARtv1+i5N1lSp30+$o?7*yV$E4;<wn}*l#{SGrGKOQC_T!M%{c!V~30p1W(rj3br^7`Oj0qbGpKY2H)7Q6kUt>dAuVO"
    "pxCJVzcYwjM@CT-GXDTah`Ve4So*uUCf&#>?P_Be(OS1}j8JSIjJriKYv*ofo!wdW0PueY{qu&7~@c(Qi^R@Df(?(ihotOM`"
    "|TUB>DP{pQ9G01Q?e%++_cs2(3e#L&UkkB3?$|lWSkD1HfcRYrM{A4Mit?%k414McPZFO6x14IcJ^=*iKjy>IH3EQm`*b?B*"
    "KLRlUgAE@VqT&(QJO#F7#I1Q>!<PcU1Az@#$fol_fPX7WK{x`a8+kNBScm5`%<kjn50jdknz%GV7!&)xYMTnXzyj5qFce$^{"
    "A87+^9b%YmMI4wXA5s7z3&Z}VtlM^u&%`ZDu8?jO%M4<ha?Tz?piQ8u!6}LoR?aHBX(e~z-9n!VeP%eg|NCoZP<HOupZzr)m"
    "=CM`zrP$W=rC9sBmondE50tl_VH+1{Hw+ATyBJ)FE5a5dhLgvM$EtPd$^xdXHFCn=lNaMgm|Nb3d5$&2=_ig}=g-um<?=0?c"
    "@YFBxWUC;(JU7b4Po0GFVH+ykcSwj$JHLIXfOWFWM4&6<HPsX78I9A0TTZEYg}0Eh@Xfi=k}u0kL{-Ix%Qm8OBUp6OC-Np^("
    "}*ul9ABtI=NOkhgc4_jcZOA{Mp0=$GZ6MD933`T`9avqpHMdX7f3W13UbCc2z+7dwZC1ix{-V<o^%BzzhWLAxrRv1+X6^*SI"
    "q|9XMDi%R7t2edWb0!6>0pGI@0sySUS2B!RP%YR{4QdIfR(&5B7zrk68hnRRf*po2aY$Goq83nUXr<$E(DvBu37c(0gj%*Kh"
    "X6I~ip}=O8>j&?`Ygrtj#-vsTjGXE2yuYQ2Uu9_qHX}}h3Npit3t0$0c!!?8j>D3G7KXG8s8SM=mAm0F6sY0_E?C4&jb+an6"
    ")e@k_|hk^{;^%z<2w-A!gPcJ_RslhOj&*3=D->E?ol%#ud8_)VdwiuxeLO>l(l#^lCNQJ{)VPOFmBKl3YCiG9D%w5^qO4C@U"
    "sIW<Ym4giQIs@<PKA6UG*Xf+s0dLlQ#y)dV~I-X&SxVA&xDK|5457y_(UCsqr_V}>B50u##-3W~pJCRPZ9@1Q|>mp1DGBu!W"
    "MDL-4`RZEiqCQAw{2iiAl+R8K#C~8t{rn(!LraU%P-3I~iHiQ*pgR%3Vz%iLn&`^;f?}jbggm!4UbYyOPjeDh#?gsK$v2rJ|"
    "Nm@anU_LcfAF>QUs5NH{#v@jaSurp!s{o(tVFXYmS5Sm7EP?(tGoiQf33@O|2ly8-cM;pE#&-cZcnMcBm@4B9KqWjPwi@2Ww"
    "UexAD)XJKA(8x2ZD1929>66Kvj&3%nDpt>&<%lT6ORdo30`f&!2@bR7HDl}#Mz2A7%N&#2Y6^QJYQV{c3~`pNyuA-l_e@=7C"
    "4WG!Z&K>tyTc}AcbYd@&UtqOj=$Eo7a2HKZJH1#vY4Pr&$IipE6V54k<vlVpfyXl;DD17h;qhE`v9c9<pCEQ7Pzv*+KPwtot"
    "_MxB++&I*-O5S008OlbkE;Ek1PBGxv;ZnPie0iTm(%TnNtySRDX8!9U`k#sXLY6|{yhcUjX3Fk0vjEHlP{*{xDodQgItPcL8"
    "#_J)sUF)moI0fqwux8Z(Gvl_!msHZBXHp`=7U}1wBo0`LckO28$7I&BwcD83RSCA1#AsQYlC-5C8hji><he2(Ru-IERUhjv@"
    "W-Ycguwdw#kYJTG*mO|w7FGirwr4%e8<>0}UTZR&wn^L5Q5vz;VQ?~w4*L$e7y1`q1#pC}wroSs_U~!k^w~(qiP+PP#@cacJ"
    "E*v}Z>t(s2kbwn`=M{cq_1%&+jboc5v&TpG#&6v1SKePD~~$xQL`Sa1zVfH16_e*K?wV;<EXHp*a{)=sU@fl*0Lf3&jVqE(b"
    "nJ*L*N=76nDm?4_H|E8<YlMXoj0+@~ne}<-i{FwZRCQ9^O&fdw8R@J>CI&@$ox&Q4Mg?_8p}YHYzr|!z_rLSL4DR0M2VPMcu"
    ";P0#0(5a%Tc5M+zJaG7HhBJuCTm0f3*%D-BbZ+MW?po!^^PP~0Pv<6vZAe&CD+HXCm?G{k#MVMsv5)wm^u1sfWI782zECAJA"
    "=KX)yhg@)GR(7YLFHNd(KgQ~U=1L7aVx`wF;<i>auSiP~QbI`%0F;r+3fwfBXIRRoDuuhPD*zkf_xPC%}Y9KlEnR@Ih*jo*Z"
    "jGL(lT^@hN1m(dCSf&Uyf&q3Zr`jV(!W(n&3Ly)6JO=F8jxG@90%k7e048Er!A|yIIdp_9K!!jTM95+%0=ugrgc|`&2Vwy|2"
    "Ow5P>lPkEC$6Gy^1$Qn#_GV4^Q<Bk5D3CsDPq;0VNNs+l%S)DNSN!ee{1~inHCBpgWK9seR(|-jguj0@jXmoP<70<!{cNBvh"
    "EJ!?daow342@+3-$<$l3;%G7l0*3`5S&uvDd4vV=^e5Q3qI9ymqX;al~?CLi-Tg1I7{ni#g!{vLyK#lf<l1Sark&h#c%EIuH"
    "pK0E^TSHHQXY2w`&mtrk%P6teCI#v_0<fn&-1;shgXm}g%@X(Sv@=D}_1yS58LPrwv_D_{z<DuZup6|rhybQshQv0%40@Zj-"
    "zs!u}`3m=tI9+;6tETAHW4H%%~IKq@{`<jj-JhvL64@jV*5*V<Afq@CMFAyu;5et?8oKN`H>6pPUv9Pj;STNinOzl{;DQwjg"
    "4wG%@J>woDoFF_zuZWdpo<Q7?w7@Y~k+>MXlw~yM(g1fPxZ(+6?ZcxapaMd&Flz@mEOY}EYf}L%TYK;_2YdtgfhmCZnDsC_L"
    "wQsIS6qWnpBgK_U7;3MmprOR2Q{qdHUnhjQG1xKJ?91DZz}>W;D{;But=&F7N-L&=9+4?t>!>$s(i|%R!wDYwaix2NVDGdV>"
    "{meahJf~jsD^;VYiI>R_fxmOYkH8i%a}T)F%x-D1Z?DEnV15ojUj#Bm7Y~b%fc_LSDQ~Eaa52Dy#{NQWnb+_%KIsL}0Q2s8V"
    "_uRS?312`T7lkDdN4<^%Q=)MJVz^28}@;d84`2eS+^41pf1p~20u-5Ojifki`D3DXW3PA8UbS_<2Q9xE=?b#J{Pz_(hcSy}{"
    "X4bW<b)T1kyFy|R|SAs1`SCE^R1tA!(2j?{tmmOB46lJp-7Tb^UJglbr>@ffO3aSo!K;nt;M*wD_)SU-#W0R2{nfmNr^S(1w"
    "XfR;|jJU2j;I__Ec&gs!#16z;z!CIj;+%H;RC&<+&=2CYL%qSYpBUzZQ3wQ0Tc(*4Arb~GA@YfZGRL=^7mM`={tX$t)xlV}Q"
    "!q#ym>clgX}rR(g=b%}I;j?S4-j6vFcu)9PJ^z4t;K1=+T$|nBi23c5R8ns$_s!)Ry|a-0i}utE-l<%Odq{O#@YaVmN82Dv2"
    ">T=qSP8{+x*yXk{+%bmZ=-Euwum3dw_sdK&I;ZUT$2A9}DyZD$#FDF-LeLs59rs_Ugw{-vx{yHgt_8>{x|Z9#8yOqO;GkY8c"
    "|Uoi$@Cda=WbV&w3T@kp$|&mh1M_Uc>1N(T?{=h4#ipbI+d=_3waM%0Fj+^Tb4i*wGRGEDF{&}>x-5d#PVODgD%K6vYm8Ro%"
    "OJ#*>RIj?~Puss8aBm`<O>YE4L?$AY6?83Bf)lr3+1xFUXnG3&VL@sq81Br^!<pkVr4kRFLxOHU5*Bx2IK{ToQj==6fqh39}"
    "4KrhaG`3KBsd%z<al;Nf5SD1DFM0GF)#1iE5aJ|E2s3nl&JdtVs1yf0#X!cOX5M@P*8~Qd^SEu(0dWniBRK8Y#@HwBK|^^^k"
    "3M!%)8p>pabqKB7!iABYzPRAJPxC9#5TG<tva$-hZ}~5+v}Z1;z<ahdl#<ipaH8b5YMeDI~|w=J4|+ZGSVi(j)sKY1mYo~VF"
    "oQgYztw}LhaLt?6H$lKpVrJ4IxsXjXT}N;fEh9q8Otg60Rb!)h3+e+@Z$4g4#$JEC)tzVfc`-l#WGa*y!-pEVk2#t6-m3jBf"
    "=Z1<+QECMKrt2w`C=r7E%o6I>0OdeB(pfWdwVgB81=V|Z=o1lJ7UR&Y&mzZz08ovKts7g_;O$k-5cXp;!`H&C=gm0iyr7#w6"
    "YvQtdP;1YOkChV|*1=xU|JTbw>!@Tt{Lgd5*pvQ1zAN(m8D`MXe8dlusu>&**X2J512>KNRPWfL=kxymA698;u;g2>F#|r-n"
    "8>usi<*|bmT!R_`ma(E;VJ!frz&i6_wF>7!3v-s?c^aT%iU|N<N-$h{#2(<Shuq7d1Ff_B_&ls=^D9&bG!_=FgG&V=gAGam0"
    "A@fEd)}v}N7_}K3OK(|ttn>8y9v-IgC08YV8jC|!D7KwC32c#y}lN-ZdexRlMn(>i%|unD<G_KMKCPbkUads6l9+DU}ZwtHJ"
    "nU{C*IEBo{t9iO%jf3G*HpldcXD}ssXeV^eFV8hdl?OB&-1|2`9XZ*Fa1K)mlL{>|UrPqS`wsfD99l?M)T}%o0(JzF!+=63f"
    "qA_zl1T|FW$mc29e&fw2T=+M;)@M7;oGtwitkP(IHbj2sQVdgd@}q5SSX>eV=~XcfD7<dD)h9jcMRJlkAj`L|~uuYnpsX#?Y"
    "in3)FrR07otPaUQ%RP6?_Si1cH<kO(Gg%LeKF3=Qvi;u%25ONe`T?nVt^30*y(axg?z#C3O>=zyr$ifBmafh)PglB=85L>c?"
    "KN`rPR9FLuVdudG=wNXeK6wV44=O95uUoZ5SQn9l(SzUA*_GXE>FkC9$EnUPYxQwyI9WAJ0swqg<3g4Cx)nJBQgH+m({8?Q2"
    "4~EqjQ(eJ7k=HrcY^rB@~JI0A|uGQ8ahCcb9QkrIO-#d7vX2)0eT)eLZQ^o*EI|^)lzQF9g#sJa(qbw)dN2xwShRaUWT9P>_"
    "TGrKr%jzR`@L7!V~{U#{$16$+F%PUzhAXyRVBMVBysXc0|VLSrB|Pz$CGRDPS0^0xJPXuay`V+$T8f--j)%{eTsn>gxjDE6b"
    "zlR^}Z5Q1c+K;=W|W3h=-%Qv#pK&}L#l3(pNL#b8DcTLa5iGXU0bukzp+SW15~Ajb#nA*izo7~O>dG)z-7p4BmcCEg+YnX$H"
    "vXu|)M8bP{viFsl?%ZjK3kh;#&J+2s(ZB6rNvoT0HZrl_L#<(6<Du9y>EgXgeR=44aCfqkXrVfTN+q&jpq?VD!y?E{uj5<<}"
    "V0(y$<J@7(@bsrke}<x<x^m8L3MH5TPdM*{PCi<1VcVzl-Qjvy1NUo<XA4N&<H-V2C}|fC6?}Rx$v7N%%6O=T2ivA6F+w8FE"
    "=>XWg*+$XaA5KGu$ADuzvAl-@Iym*kkEHQ9pE{fg9-l>4(9lQ0|`foaV^**9phivcQCw%0hh|Gz6GfFEKMPX!yrE5K!$)JhT"
    "sAXd11$R_NBAi!EvQ)0*h+YNFp$aihQ_t%b{1BijUp^JYmqmL&pd(DmcS~bA~es7t%6=QDtkmxxGXS>6Zt$ez~ne=a&<~J#l"
    "u&-Puh(aCY&|IPmfLsFnETVF>BO6E>28A<-M6LldS9SX-&cXV^RoV7df}1fsZ0d#Z8l2|Nq8G=Q5YSEl8G!bs;r1NDG`T5KJ"
    "vZ=spsc>+{kwx1`2#3Q$%A)wYvWkbV)VYodXaD{;=2i4oT0|gJh9TptcV$;5d1n?lT=~?aV)sS1p+hM?A(bJL4Ndl}%XInT2"
    "080qq4y;BVhsg>%utpVinj%((3lX7+DfA<;t1_M^Gzm{jx2Z6mo20(NN)msQ1X2wf!on|xO9+t6+<}7aIv{8gGM0!PLKmo_<"
    "rgG!q7V$p08Ngs!RYfg$f8(xu=}<H1<Xig6KLTErXSfXpur63f;!O?wg%MFzJ;c%c&<mp`ih5~*@jr$<5{W!Fx$gXmMz{e`U"
    "H9Cn8L$D<`COAO<IX(v5Z**@PWj$D#o*5c6dZA;IMfQbDoHW@p?haa8`{U;o_zkWy;#|8UyC(4-myN055>$!AFLzIuft~#ty"
    "mZ;g@Rc5K7HUzs8m6B}l~5z;R4MO~v7fEyEe46ahle6Azm|F}&8|s+Hn&FKiVs@d!8&ZRldoA|zUmNBRc|Hg<`CDbEu!p;by"
    "Ms3M4OLd0UUv0`wq##JrDk0G|KoF@R>U}6!uc^;DT*d~PI1NZjB1BES04@gL9(TsorAXZmFC42(00>S`RA?bf7NY68wkoUL`"
    "(qnVO3Ihym=LxKFh637SUV5Ieoox_MZ_f*c4QrW}(hq4yFY_jn*h?glumhRl`37!@$7!vHN0pNdLaj$v$GS)D0872WCdIq%Q"
    "DM6BJb|dRohKMPDMY^uhCPrNvRu8jTA)2zB^|)ez0ejo+6qR~lyac$C2;p5w&pI;%R7DVm<#yPK|^_ZiE+DxyYS7Q@PGQ>q%"
    "4&Qy8dyhq$>}bWK3o~U4+_G3G$^<Ex#P3n$sK(he&!Elb)BI9muvj<x$K`#yMY2tf`nwVOB}1*7^=93f0Wp)8)WK%ISDKvR|"
    "^415Z+|fqRgq{B)8|K4y(dwn8JP_mR1O-!bvMDA_-S1z+rF!3WuUEtIU~i}GcXq*cipjhW^e<t&VxPf~*?9S)^c^FJ`NnjF0"
    "OeDeKuy5@^cktt^uVzXRiUZz!BC`dY|bPZi6X6PHUtSf1^*%nZ;RQ-~PvP;3nV^TGBOEP>{_i64r#7BE_XLMIrF#R!pX_H@v"
    "u;0&Ii~sifTr(^4*Smjzx&c8fWuAU6r6-gbY2JRhNIg=-^=8Ve!5fsI<I&aA9%b-HPD{*cQ1%F1upp}|3qM7|C!lRMTq?G7b"
    "X-(o%$Ys?j?=v5?(?QB4D#72Ub3OJ{~)ufnK!+xT1(8v;aa`MHd*-3Q9VzEBr;3KgUM$p{3JD3e21y}^TG!%%2K%UW0SDsB5"
    "Pl9<wZ+pS;e(6Lm#9Rl8=?=tXa%i_sd<gN;Z9gJ;Ex|Qa<OhVfAwPNm^;JsH41*j{JVrrmZjAiv^DEge3YyT+Sc6<fmjNx)s"
    "sSqr!Lnq{$Soof2dT$lEOiKU{Zde5duzB!9+M_=4H>5Fv6*lK`ImC?{Eptyo=Bt=avJt<r^4KsqFyC8^wBB;}aZ^^(NS;@&k"
    "7Oqo|1;v^eX3b{5S0;0v4?G4yC(P(YK%$6FnRM}0_X*vnktTTS_Pu~<$+K!)DlQ*;OJ0}tSb;TAeE^ufCMzRc%Me|w{$f=Lk"
    "k_EX_>>rtHK9eeA%JCv5V=c=VgN@4aZhifo+IU}`+tl#<gHoN_dPe_qg<^UkQ2BlLVdKBNTK<xy@-yXcWfnL~)FMgnmi&7ov"
    "<p(EYoywrNGUwu{^S}mentE-(ae3l>OxLZ+`Nf~GEo@WkGbHpRDlR-_RR8NS(}*rCFK04giX>Y-7f@P$im^X?WR=hxB>=<QA"
    "xcP71ExM8f|7tYcXl=ez}%%&qKrpO65OCN|qu;FvpoPvP|<0&jS!?X7>WTJWWzD8P7s?F2ygAV-euhC{{6R2398>Wqf2QZ**"
    "Sw1@QNRmTM>UmmOE5SNYHVKiJm7&+k=7ek+o%Nyke8{9JJQ|LqSsSg_j*rLLIH7n%dp5sFCdqTK1Y)1@#k%py^BViw^ew1E6"
    "q?4n3zUz@gxfKTUBER~bEls^@#_N$N*oy&#FMC>BAM3|&|)I=@Eax35?%icCEhkdlntPxs-J%FWc(6Ou$cWO?yN+~^qSC-~a"
    "BDCzl$l84|jKq?m>N=KU#4J0+u)K*##R`A&)09#mw&;CJc4Kv>5lkx@Rlcj@*z_Fhu0Jr1Ug)_yrIham&2*zmK3`_1PwKfF+"
    "h{Y)uKM)fq32?0JejZVb_;AGHFbsUUMdB}I)$lgc2jrJ2I@3;F=Ju|M1Q5Jo4+u1)o>9?nH$6WA|?ke#U{+sBGYGKoU`I5(y"
    "U|Q3kbpF=f0CcBYYKX7rL5qvyI5!qDA5C8hvJMrL?MKu?>x4)&o(V@Wf@V#*tXSEYK6N!PRo1M>(-=hLACAjR}=_gH%$q^#$"
    "`OLxp35Szr#b%wLToH9`1na<y4ph`;*l$8Dqhb#wZKGWvr!cja^1r6alpx~pvdkH`$BL8}rYDKK}dtd`8Gg>9m(q|NMR98F$"
    "C1lnw)Xw_NSyVkqTeB8#QM_L?F$mC2T;fHei4;$(zCKy|X<M+ZSDTy}l)IxYy&gYA5<VS@_2^IDPLs+`Yh_OWd#~w^)QBu%<"
    "+_iVc5iQ@FRq*Fr01?-m2_Iyt;Lt_xm7>U~b;K@ytaC0!wfejMTi3fqkFNWB+We{LDgv)}+4KLP$(-NR$mLssvWY%N|3$ykA"
    "nrp6q(orPEaDEW(kGVMV<C5j^b_GEPtG`+iWf$%lod)TrBaezi>C7%!&?n=A#W4gTo6X2!|c|PY;x(JBz@k5!$HcH{i~&W)X"
    "%Xa83nV1u>>o;_`o)TvBL^fF?G$2F;iZ>AId8`JC!u!{pc7;9W?bR8xE>aMbdJO1|6GMy%3Gu9Da>HFpbP>rqL%vBmZNFp?C"
    "7{?5+G|1NG@nExnMv{Qn*E<^MCo2(lCB%D^D->c=z#=-oz+Ye#^L9k36pYqLnmD&jN62D`kZB~r{HlGyre8U;g(ya;(wY~tj"
    "T%K-1?(o%Poel?V^NPAMk%Ajv;=2*f<ej(ku;)8^HRtO6IN9dDk?s#QAGZYM;w8(>{m>iz5R3EomeBo4(Qu^6vp}xRsejy0c"
    "`{Oo{20g1VyTR;RgjwjDcv~-NkG5h+M=8TM>e(K}-#u%^@>woXo+Lm*)l#zaHI;9^Kw$l1<4n0_l*y;7BFkU2%QQEgo}+)C^"
    "!WEQU9M*Rem6|FHrgwSE&2=;W0;IIh8px>$cNF!ob*}ZM6oRtC*mx9>9Ef5yXJDG?#X>f4BdBHq<O3w1Ui!a7>j&a0@wX(RW"
    "pM#4jnbc2iF_Ri7K0f2?;?i?ah{n%rERf#HQ1**WqqOEb<nDj)_!i$LK`52YT}-t$>bvM}<Jy%C+>JT8}o&B6F7?#i$~18R@"
    "=NLWX0BmzBI)Vg75mD<t9lz?((k>$hX!TAGycg)?-bel~)GlSCk4Pp{I(Fk1C;Q*ou$*wvrEOULwLv7#GJlzUc=&sKobi~91"
    "<mYL{}h>RnfkVbDLr;21e!jd^D8CgzVH4+`L85ZnNEj*W~Af!prU0S8n^UCvNV+n}VIE#yTA#@bNg)q79ae@PrFeM1{m@o7`"
    "G|(cF0pKlBJ1e)k`9{99Xh4zHD(Ug269ZYo>mjX@O>`+{ay&wJ9q~gMiSu{j&k%sq<%H#2mhT)jfq$eZ`5OE5g&+=#9Fs4Km"
    "eQ18mNh1)%nUaXXnCfe2-lIENOV)#8`Ug+{&G3}TPmE_8d>_EY?Zc)){7VXk7%6RI{%N`TQB79E`&7QzkM6X5cqWdTp@8j(w"
    "PWuyBGaZ8i>xTl0S(PF8nxLCLvcV8OBr5FqJw&;?OI1*COm8B?CKpMaM-HInlsAjD=++Qbr8r5LGHMl?|m$fR@V(<?|z9ghY"
    "^}V;pI~qHQ_JhZJ4TXJwnfH816v>=Dc5c%UCtZf*wo<_br;Mj2R0zC_PziROI13Wv{*TtLv3{6f2Q<d?%mNNb|$)fM(%nfgx"
    "z4*mPrr`Js0yLa;!%l)Ev?8l98{{!L3?`7>aG8x=FjmM2xZJZL5@h0u;^{Z2y_|$h_O!=Ske=zG;Riz+M>BSnksOP>L`Hc#k"
    "S9u$HR#5;i>~H@FkPrUEo$5OsCt5s`z^)N~Omh-KTwi!_^3^}=W>KVOQ7%f3W>H+qf~#E=&zoKJ)y^*`%ptKb3Yq9U$L><D2"
    "VR*g4@z{1v^k&JMQ7<Ns#-1=(kVJ~vmcW@YMza#Ja$Qq9PI~V?C~Vdh7k7%zYTqmMHKjQ;arIkv>Im^m2~*cQjlENuTJ~g7K"
    "CMZX-i2h=X9p@QHI!`mD)s2qm|c-8FQV4N;7tP?iJJM_w<}{!Q4UI^jV!B|Dc}BZ}n;P@6mHBZ6h&Uc+eHG0lhPIbKw%6V7x"
    "|Z>K0}<btj*uZd6QESy)oi@ltEh)P*o?rmp7<7aHc#jbW~=lYSAYu;zjZ`DVov^=KT$lQ@`H+gu3YeEL{rA+`|@*cNTbnTt^"
    "!LwJwA#vy&}rpu_tN!EkL5yW@1fG26xDxHjhQS!*<f8EI#g}(?gwJfCH;YY+J<Q@{^$dFu<2<(ibq~t^%R|z?|t4;CkdPlbw"
    "um2Hqdb$&qKPofP9gc47IrmY;EBV~(%J#EtBMFQN^%=YQN~mTogndsh9-V~I>Bcw`Lac&ECTbh`<#Cc`qWIvKn<)E{Yk|&C5"
    "ZSHNc^A_t7g9gbe{AaN3x6MjnG<n>40L*2Q4qOwuh2{`#5Pj>ny(ZfnPw~{&GuRJANF^CKAnX6oMU-m98Kllwo{$LCq<Z8`U"
    "DdgSoHTN-esX5btuk0gI$|-L<ZVTovQwWoX69rO_u0GdpQ4H5Br6!^FmEUub4a0=jy)~6owykpZ0gUOlKVl^`8ccg-^;EN3J"
    "(9LuTZP-i)KkI3w4nkxMeia=VZ(R<87zXQ=6Fcss+~zu{wy@2w*t-}Hm1D8=m(>6m;+E)6+c#L^W~T!}~Jj1@6(eZsoFw2iQ"
    "samg#*8Z+i<>O!H!{^Iy|DQuGva53t<Fx9|BB2++?<#4#*CPxaDh{mL%;S1s4XPZW!5RLr9kl)K=xBMekbo7d4G=0=Nd%<x1"
    "ie;4FT*q@EQ6~Bc2+<`Hw<t<p8aMdo8?2P~6|mg<B2Wkm)I9dMTGe)ZWv0NPX}3SdSHAxf1WmupJAP~5B<(N+hKX2BUoqLd4"
    "*H??nlZz_KjgM)*eulqVOn?DPg$3BETHOsW5>AGbPcN|z1D;*DgAYL?kZOP*ruyfR{pU7DyXW?``&B4f5^;GSz9;#7>wNz*5"
    "3~GZ(Tj6Z5WRB4GY1^n3YO5PRsg6()<h@6e|q8f&JH*Mit`fY=hGOme|a;mF?QJtI2MXh2v9I)gvqJs#XZNTIt`{4>n^PoiQ"
    "UF&9k-+9BUIaNtc-JM~-Kd@w91MdsRAS?XP2){WJ!ghrlLjom44vijzd<p(0^M-G1F>&s|WZ)~4;3t;wn}4C{yS#|~c{hPnx"
    "|7N1T!%tMk4Q(yJTcOEHQm<UW(E|P40XR|NuVEeA`#^#G~>{FQt>7>?5GFp#Ws%|DidfYsl77v_!IS$`66()74ZJTxDuXUY{"
    "PsuO{E!dE4vmhC0%tcMQfoZSXWk#=J`L@)`<NH`SV}~XUhau}&0%>hRh7gw8R!z!M?IFp!G_CNMU6NH{%`Sr3P?0ccXc~U8s"
    "_d8zBkQe`A+!)Il3-!sx~d6MR@x^_Q#XbM7g+t!4rA8TZC{VJt|1?`@y5PRLK3;OO^BCGIJPw_*dQ{k7q;wd*Mwu5jR|I`51"
    "3h3j|uqzy1pHHJT^PGcwOBzo*fe09Pd?a>($})*~pBLVN$}{lTmr5ZS~>U<;S)bYa*kn`NeUl6A1b^a!{Cn+D(9$Hl}YHV}r"
    "JXJaI9a8j`?Kbsc6Aa@^T^th4dS)|l3jIna=B6GAXC#ceHFpWPs&Etr7RjjG2ttD$B(<2a-&`oxMgt+cIS-#6R4-b*7yyZWL"
    "1qDicU{7RusN79!JH|<Pszr?>^F|RwozD%S<Ap8?{4D*e%;T>+(ruaNF!pUMWj9v20_-)p)IwwrubxqL7Mkno$2yzvL23xO9"
    "u(@iRjeYm!*nNYsHa(`Ob#m+tfs^B2<=C=1wPj}W_(*;lyygv*V~=tiU;}pHfaUD^Uu&<e#y3gV*^yGq0uFCTT`FeC4N=+fR"
    "+1Bz1!RF6&$x}JgLvCEeK&exXFbkC9kvaGp5@F;>XvyRu=T86XA7@}WES5++PU7pw$IrB{IFw^dTokN2iVhI5ZIrBB>NjV0o"
    "nm#-KPK~l4*5#xN!UdFfly;hRGP10X|5{v9v$pf;A~~y|;;w?zCaWuQ%UW`(+AI@J0YzIE?Q);PM+LM{_0>0^V4Kuu&?LB~{"
    "$pE;E`0Yn(_$5We5F5K-G>6WB1bS>LrGt`#;T<~->GR&cO+6ZRyY5Sz5F6CgoK(dQS_o?paHu|ZEHz?W+Po!#~fkg-Ww;<|}"
    "G<arc%4*MI?57~Y-fe1lz)4s-afYaRj8TKn%%J!oZ{gxY}&9J@sO<X%n2Z;XA;*lZGhDphIt_D(r_qx8Xy4HrHd$yG7Ebyut"
    "+m@rMZXRxs`5bgq@<l$<*x~ye6eeItsUWQ~Qsqd!iNRvv`P*7Xg$KsIPA#y51b2@upoN=|?XR-RlX16w$NdlZ!iQRJqFP3Uo"
    "y^o`;0L);#s)xFvnnp_TPC*Sx-4Q<8Mop8{Xc)o4R&cHxiXZJu~+)VC}k}J<~#;ml)TiRnBe3q>9M1A)_wp++U?MUfEgG2o8"
    "7}V84{S3!JJ0t>@2NVqHCHKyKF45bXhe~%rA3kG2vKW8NjDcDHmoQ-MVgp!%3;b#Y&!hO%9U-m^|N4%=4`q(X4@miJpd<ZnT"
    "}9UnOkNdVVSqMP5_RCyjs7ELI~uD)^YbYmdQmSqY@%?hql@-a#bnjgMr7y=?C>u|_8*HtQ76c*0|@q~DQb*to0D?!ddye8^b"
    "(b%=Xrl=+zF_N5*~m5!rV^Cl*Z9>T8nk4(>yGj-o}aL6T$$>7Uc@X6;$LhQbue?&4O9ckpaYfH&d(IzF49MbZwBEMUZNHe9c"
    "lCiqzD#P%!!Sfr*&|E;ZPGR=v&UTI?_Zr(iZIYo8^GN8<DH)}D1AI22E6%kM0mc~n_ktng+XPSKV!EaaMb6U}He>(hIp|}|?"
    "to7668E)_)beHuF-6yR)b)`Qn@RiHNNz(Ur$mvzv)nq`-KZ>QEI}zJ5Jo#)NSvEicYJ1lh)9BdA4rBKJ}xR55}lJNiL_UOdh"
    "D~fWQ*`wZ<3)+J(y?{lLkG`+0tig!z9<`o0J&;440p4%ccG3N%Q%_KWBETx|}YT(_yE8c6phym*=geTjc8&)kG2*5l?5gCL|"
    ")@F4`7fyDMn=>+B}Yc}}h;kR&CElah;2>n5074q24%T_)tTc6Qy$lz%<fQ~Ss<V@IWnG5c--C(ZJbFr@Z&nT)%^?u&0U`tEb"
    "FFA}h5^y2Ej&BnbDNwTq-u6cpZ=bRjGb}lc*w<&Csn@mUl?r(m-i!<%sY^3KJYkrD~VwrDPo88G~<XrIB-10r^#?(l;<m~yk"
    "{;fZ4`e6}*ce&=`+6Qf(sLLM8qjD+dyj+U&`BW5_<K+@xmJ|NEFsJfnLF9t7*(8HMYljCS_1%JO{L@#-D6a(hDw(@vOy=6dK"
    "~jgcDkYx;AkBP}s2=UfA=GA)s~vC6A)Mf<!dZ<n&tC<@Nu>*dsFLw_PI;HYIBjI)?m3)boD@rM;+31o=GuvbbK~#B$aQ(5jX"
    "*u}C;v7lO_#@QHEs8&f#Cc$E-<-On{Omz@9Ch6zx`dBO~N-xR37(IvPG{X;;Qv^FHxoVlN*;Fi$>eM{jHxzRK%w|nv3&%Ivy"
    "8-#(XF)2jWLJJlaPVu65D~6ZTO5Pfz17_O~}3474X{yV=0QqPyPz3iB#^v=75WJN$XHB$r~TYvMJqL3{R59e;rDWII^tPoz&"
    "Jwa)nM_}sG7IUK)EIF0^8-#$OuKUZWw(i^~kAKTvknEi9z{$+e*f6gDir;YVh->{U-8-563Vm)``+aD9S+f|+RPhODn2Jn=A"
    "f$5dN0EO`tjr3Lr68UvMk(BDO{<?<`|2V=e7=ECAm?c>zmg_J+hV?gfjh6zid9uO-WQMnFSUWUb*TW_Hxo5Z8zmIV3-}W|3e"
    ";&Uki@~>J@6~#>x~jjnPXpZY_m4Ipacr7pxZLPkiH|>w@A{Di<uZP_GXDmH@L~LO)sAlbtPO@Ak$oNh(1*|CQ~TRk4}Wgx9m"
    "3<0@jtc}R_XZux2$aj)<=$Clc<S=Ch*2E#Gb?{6<vn#A2QoxmAVHZqoIS$`Te>b|1tgM3pc-{xk|_JTR89|E3$vXL)63L@bm"
    "+@1}aSZ*PL5ifB4D%f|bC0G~oc(9FB)LD;ejbe|SpmbM{Po-F^j^K5T>b`?j@dJ3jYy^;Krmx=yR%!3%_81eWsGtR`%9buhh"
    "{|EIS@I{X!$bNdsP1=IW7z_IxjhW6M6UI>@)p~nRO@DO@I8^Zn%l98<PL1OZ3q=3E~Y6!~E)<fOa<8M;1XA`(2VHz}K*dmh{"
    "EBXeQ==F$?2SNI)g)`oCmgI*ue4UU4)E<0fQ<Ej8VpNHQt08HgM%%zmsI@CCMIWYp%38p8thsC%$)Mv7p@M+oFWW+X;P3J4U"
    "dl_8qk&W?>=g`uy8QwE;}BqiNP^QoHnz=r_+}}*A9zq+7(R?PB{y%-zae>3oj|Y|BY+3q1W5<47p|wN@kSSFppoG*Dd`T#``"
    "d@_;j0g0mInBSB{84`8QR8p<g*@eY0}AA+=;92k!llH9o-vM=pb7-Gr}YtY}>N&dHsO#U_|&a<&->#6OSnw8_o;oe@xtTza8"
    ";w9n^q`z6D(LEot-HEU`^9kfE#fbV|CRPlDdyLZqXFkJ!5vvpU<!KHDi~+mec8_>QHXNsYJLEUVje;Czo53Z#KVB15oE_t^d"
    "wZf~D-5128|2}?dn9>JhYUuRf?Ul_?DElYxx-RBz;4QI~H_qfe>Am`u}(X8u%lyE&8GlavBf@w{HRUNx*U~A#9x2ea#l-Gyu"
    "+x<^m1ojC}c$<Oqoh87aP|w!MwlV|>JxMa7cVt+qdq%}FuVTyghxTjIBS6OK&W`Q-hsW{f_UQ|35;lw{84BL&DfHiDaJV0Sv"
    "Cm`r{APsX-2|ca@FYaQtbtG4{FtRZTw#C=X?T(bl3x@0fmt2<97AM&{c-49T&1(4c(%1A^&VjIm#qDdUH?zx!}t)6zv7eWbC"
    "acGK$emRAZ!0L*uQ5C6aqhnM^guetke&ff;MTgrUs^bM-U{a)B-A9|L|)&JZHm?8A)ISRl)!d(~b?+>7h;lym+ZK{bSh3Lg0"
    "}A@HWMQg<1a=?)>olj?tTkENq*%fKCY8m*Y@%icv}T>j-bZxAqB`l3-^9aybVoo&Ay1$clOyKepLl#_^ZO=Qk{;9=8c*VDgu"
    "?{*OZqOzoe>1QTo-0La|<I|$i#<I^{7np&u=`Z*-eK`nv<oj5{fxq|G$9$~35zwa6T6J|?HNB2yf82n3(`5iF7K?}7672BlP"
    "8kyI<!$Ty)*W;rAB8#^}EFNivvbXKim|{M%(X-@`ZCdOcEc?R{w(rNsrv0}47C=(}5<vUl$$snm9=fLg^O#J4Sdw%k&!WK$>"
    "$9KRHo=C{)p<K&E&D%xJqBY=_4F3_3pxF^7nPW(N_>RCWo<hCXJBaE*P;@~P+D7<2x<v4@&<^AYxH<@{O_F*mW2Uq0caf{0O"
    "Ka4y--HPjvx2x0JAI{m6-azvtf^oZhP|aRSC&iJM1Nv{qyX@>xDF%(IIYjiau-z{$(GrPEE>S)d>Bb0ow!IrK!_lXzUv-0qM"
    "SY=>{;FQWpds%$279jsYF-sbyJy+kf4+9w3at>ukiWtNO3FPe1~Kdib9F6bUxlNYwt0JT^punjq6viBjG{6sR?ten`W5Xan3"
    "8#z#1khXVVP<@4S6L^3oW69LUCgjDTcNzjyxB<TKyyioQ=6Y%_LOp_6aPA-tK1|R~2q1PeQxC5r-H>r#NYXiNOa!NS=Hqhx#"
    "ANVW#5R5fx?8f0Y?)Nkl4T%TcrUXbdkctrVRSA=2Ke!cZ$Sp%gCO6wXl&74?WY4N=aZ|YxtVYgvh-FQnONg=FHr->NTk5j+n"
    "6V$jrw|5%g$b4j+tQGbM)+r$?}T4#b-q2B@1C0fmH9TNBSwu`g6sCS_s05pz&EHP8_|)p#4t%tM^>Y!-yXBKq{Qk2Ks9e;Ip"
    "5Hc=F!vZl8c@E6oXKM;vr39y9}UZTd!}8pQ^v29ZDm!_^b3$i*CbKOud%+c4=uB#q4Yp?Vf76r91c%;i4<1E#~sgnOT`hD}~"
    "+?h+zUiq0Wsu=yIaGGR)zsH*?nj(3d*kiD?CktFt$8Bwi3>JlgPX@^j~1v6_n4bIHbc4|Y<gOS@Fb75IFs&$0rofnXL^<QM+"
    "t?D)=YlhR;#=5wxbO-<8b<~l2Tw*Vo2mz+FTP|Qxra+Q@a20wDe@fwKa&%ESh9DP76$$5JLJ<B}kO3J4TSNEk|$;GXl)>$&K"
    "PSIsP`Q;>wHR1PsJ(QOza?USPGQ<m0uQ7I2F&F<hPnY$~E`yxui5D@K)0y$iNULR~=e1UuNhmcc)D10Sb?Xah<>;srB+)*X`"
    "uoYXO3U*_D+ZS>>xKP#r9zE=F?q>sz1Oyb?=!#8L7n4cTxussb3T*@H>%0CCXUQWT5#%<P0sH>$7{)N9@a^k#_Fif$5Xsadn"
    "iHzJHBfLC>b&QXDzh}?v%SQS~<A@_6qTfb2qF>B73|@A&u8G9dmU(mG$GB3qE}$b!W>z%2|o$U*%CZ6CNgZ^5{z)SP@;tF~5"
    "~&=4j>GOf}aq8iOW&98H^JA4#6gvV}FGg%T|BWflwNF61T;db`bLEnJBtsJ_Xg%vtQR?zk@Oa=mWN0rz3?pkVRM?7JrB^R!_"
    "E^U0*nLL&C8w^)p}KHU1o=_e`W<(#`La$jE~dPFYz!cEHzpsn>B6Fnr?TAKVuGOTrrzZF_txk?O>c)&zoZ5Qsle)5y{3Y4-("
    "3689jhLm})150z`^0;pnzH^z6u@Bjbmn}q%nLAHgSX%1WraOV8D04|J5Ni?0Tuu#S%}?4WFp~Q-Yip95pP136kj&)a^8ab?T"
    "6*NRkuW8w1Dd%=LCaX@#1LbE)~}ETEhE0Q0`(!ccwrCV{0f@b7>xEZ0UX2QlOU`ITK&qcDpK9*d3YTgi@h{49`~rlS5@&<tg"
    "26XHJ6DyrURwDo=1{-6GDZ0M_qF?%z9~#gF4`i0H?NT>O@Svl5^XjvC`|>uma~j5xlpLH%)}@Ge3Et6(aeuB5lktOkNuuG)>"
    "eg82}``O%IBgn(rgfxSa+Wr+L>NEagm?{mB8}dA|#?wAW@<r0H3Ob@wQf2k%cqBVB2aN$z!X9EKH&gAtqz$fUQS3sW<juK|2"
    "+PS&V$5unA%m<&=qOQiSHjsv|>YmPX%H0Z475#C?L$`4?)_AKVnPI@&(@@Nn=)cDm!#$M}b=*G(kDff8W<Tw<%C7DI*U9!M6"
    "!3_!Rnb6CQ)P;U__8Rq|wG7=t3iN&snI~tM*U6nk2Sq4dVT`jvoNmM<@6htx?(t&-f+T&mIQ%>?JyoZC%bX+^XG8wt@vIdmQ"
    "&f777VP-oU?BbUYZmyNq}Ww-^XQ@8xeVxod=aXG2POHy_Be*pFGE4G?u?(MvAfFprHrOz?}Y4v8vqprOC9<f&Oq}j)_dXLN_"
    "mwzYzAfr;6X~hUt|5lWv8%_G&bD~??@%k^$iayS?R}u*WG$d;CXq(rj2IbE82qvoqepl=#r{lD(@ZVH$sjUIJ#%#b2}wa(S{"
    "2HTG?qM<z-QMr(R2-*j@%SVqtpA&!r99-g0c#=!VNhB=M0vDijql%cCHV@OYLF=11f_%<#=H%mSg6^Pty)&(s2W6DBNJ*k6p"
    "~0ecW51FC4O%#2I9A7(rVGkM}4<WYKgoJX0VC4e6sP5jyxx@BU*v?k<V=E0m1=Cvp7Hf_;d7-m81?>C@mZApsx;4AF+Inw&s"
    "BiQcy+#(oolLdT?8wx^qHNIPJ#-+yp;y(7GNEfr#_uRttN?5fxp@|s=6)$l8%c!Zh3t)2YCC2zWmVjB$=(aZw2<(Ix%fmhG4"
    "S@`zYz~hC5HC@+54&_f%uF!E7J8ogWst`h<~%gi4A(7^{4{5TQ8W-G5Ank=LwQv5&2NxVCBuyfpND;z0?fkn+L_R54Cci>l)"
    "LdmeoqrxZ;ao@9q1QGK%JVew{S9u!+i_3(r=;WK?eO$(p${3aQ!OiPrCSV&L1*3(ZF9Aig2xD?q16nMR7xo3;}DAHO{VCFJi"
    "f^kB}Sax7P$8hmG5|A#@x;JNRsKShz)exO}$@q2m^y5KZp?Y{LuTtA-FJLJYc3Bx?1(iV&f0{}C0OzEp38xC<?4clVUqAiU$"
    "Dw7e#WijZ?P7f#?5WV6<WqU(^M-Q5Db2qoRBX?{}IbDPj!?yl^OFSedrk00vh(2F@BAI1Hvv*WD(i<<7a_Qct>E8nAhw<LQg"
    "Jolmfj)cHR4cz6+`sNziCUg<MSb0>Bqt4&zPkui`>*mnvxdZv`ZnExEd)#G`nPx$NB{fLc+U6)zduN&1ji%;{0%p$b_CXZur"
    "J!d=BK|E-CqwUIUBI5WkXotE#x@>o&+Q1SqEfwfaBzknUW`3#j-8r#0UPyxR6<GZ#$E|IGTl4)5EoiFZhDxuI>`&$!*mCK3>"
    "v<sLRDd%(?S^CYfZV~*raiy9AUEy8}Wfd-VtU|4QCInCugC7T6Xq$qL2k-9pJ}IN@-_xk1dBoN<6u)({38gG)-OC!7r=3$xa"
    "3Qt=u$mQRo{c9D^Jz<P~C6UGFUPNR9A!-xq^Y&UGW7x^Wtnou)zzdg>-oSZLW;bp6=h<u>YFF8#v6!wDqp-D3=RMGv)^ccSD"
    "@!u0;W9G5VG-bS_;a9Zi%<ZspB1|a92im-XH63#R5qXHE>q+)FB03VRH2BvM~j0D;m;taA@!b#I}CUAB%BXA443WU}`jKCP!"
    "8~3o6R<_fu(1jz$7_CGBeE>$u9vJBcdEEcOIsu2OLie5HVvq$8Q;SIeak~*DYII@*Rt!TIh$*IGL^h98*Y{T4ASST+z#1h6Q"
    "7BuC1(d9cj;oG%gI+Uw1lA&_2M_{aoGgmY4!6pq&8-fb=h-M^FAlnwvyn$ULw0-K%y8@!3=??+^bo4IAjh2%Ak#oKJ#sBD9t"
    ";RO93mAw8>JqQTC$huSj0OaV%NLQs#v%lgcU{@Jm?Kbd0z-%DV{T>DB=Qr^Q{HmLZO3$BZvZ?X)E9v=GNMpL1L^CJ;HexMFO"
    "63ZQ}`A1y2h&lEJaLn3f5SI~c5l^8!t|l(ZPf20ivi@~Kn{|39f?87PDVlD)aLR6EpfYK+n&1)MeoMdac@9oR!-*c7`DLuF7"
    "w8OV(rT(1&c@<rIrjJWNIi38Bnj`gt(It`<MHBJK8O<}`c#b_V|zGJ*04XP&4tFx0zqpZ4k;v@Qga<QOd=YWF}#<qnSiKu8j"
    "6${O!^_=0OMb6k5sfe5zwc}l^1#(6efwOS|W2xiLIpEX4fiZ!t1-yxF)OLWQ0k9RHTGyL`7}W`=T`>^aWnvn&s&Jx&z3|X;k"
    "SW+2p<{KA`eQ{jJ0fQ94@Ri#jRog74HeNL9K@Me<9gU+I*iW-CBm*<p*5ek9;1^Kahm%eJ9yZo_>xD(X%2lAb~gBNKu%Uj3g"
    "3hZ9-Pw#r;2z~!SD*0ao`O`*)@`QQ$)#&)r+gRWM?e>F@E;=yh7NE<Z-l4{*kVeO`0G|?b+kYx7XX0J!92%`Jh(lCKIvkcS#"
    "iSs78P+jI00etLJZC{qXVP-Otw<`;)PMUA%d8{oD59{l&Xi8@he^C25%4R%M!`2oD#99B*E|fBAh>Zq8H40-4XRo_~P<FdX#"
    "emvp-^C5w_(S+2HedYNB-e3B;RckJ@X+wIwThWFR(PbiR`Z<92tT7;f{SN`;5jquJd#CHAr#zQMt2pF-Bk~G;wC7bKMe);ZI"
    "Qf}hx^24Kx_fPrDH?J<Po+f3<%H*4>PIyb9)v>)HPk4hR6=u15%KU>BbZZ0eCVYkQyvtP?wa=r~&(Mr5nqj}LlcYr)DQFBKo"
    "ur$Vtv9TB&ekt7#C@--b!F-e!unu<?^T0vj48tYrCEkhgl)P>5$QD9vK4}UA+`hB1XLTe9@!w$#I{T`gtrEMtjqN#YEpztPq"
    ")9Vpc2HZsj7POONNkph<~$9Js!oHtuw?dGk8se4axrAWO!LtBal5JVzCOSmQ@?%WQ8(P0ZAi-C5Td}XoVHBI?eEkJj$ZTtP("
    "`{TCpf<*e*p-)U-zYHQ?Y&kwlkKdG_G!Paqb;RlLQo&*2|1Daz8zx8+YCKo-xU<SJgRe=j5QtA7T?NMvD&z=P3860o-)enuv"
    "=F(VE>+)Gcz%GcQ@Gv$h+z+*^rFOqK`T|Y;WOds6fAh0=oU6omM4pOpa2trhrKb7yUOO*ZcdVBr{uThd&`yB`fuQH%Rlcg+r"
    "7C-xlNayU2CuMVnmQqbxCKdWUpx^<OqfqzvA5g?u_Fz-~dI56(1GMJq<@Xt4Rc3!n@=T^c+2}@l>5Vk0e!YNCk$;dgC>Y+&<"
    "a(2)2$8W0Y|hFkZ#T)qjBO)=$c%{1AWP9Ujq2Z`68OBu;Pg!rJ<K8u@gK1@@R=?63^L!Kxkp5N#t8iBs#+ly(iVMd7zK96TU"
    "Eqi-1B*ZNZQc+{G071dWk_LdG)$RJRT6H5<&G4`2wYSi+(N-(Ut@nvT=BS$q=V#)21uLHA^w1K0*ywAWAUFR6tUOf$FzFU8o"
    "X-JE;-`Elv=H^kIq^1uf1RQ46F2=B+E3k{_^BI;B(knpE#TeNz9N^lAM}dwjaiKPOl7S@qV(FXp?iP3`V~km|c@XhS!f<rht"
    "Tqx<zzr?G!l&uX7ppXSk0@1a2Z8KiBSTW{CLM9uD{PcuWl=ErKT2A|GZn)Onl^m!@2kDy<{>CmX=RxODC``Mh#Z@t^*i#LK_"
    "<KfHoL2Gy)W9s7%du<%)7@I|74;s#Vw@}I5JB0I_Mc)>OrOq-xR-)b^Hg~WQ^<WFNY5o^RMEzG~q5Z;H>I(#}{q#)K-pW+pp"
    "ijR0g5G_>_y3LDtABobTIx>eluqfCPU)0R>6A|Cl>SfYKefG#n*"
)


def load_tree():
    import base64, zlib

    encoded = zlib.decompress(base64.b85decode(TREE.encode("ascii")))
    chunks = []
    while encoded:
        require(len(encoded) >= 4, "tree block header")
        size = int.from_bytes(encoded[:4], "little")
        require(0 < size <= len(encoded) - 4, "tree block size")
        chunks.append(encoded[4 : 4 + size])
        encoded = encoded[4 + size :]
    return chunks


def geometry(i, dk, j, dr):
    # K = 31/32 + (i+1/2) h, r = (j+1/2) v.
    h = np.ldexp(1.0, -6 - dk)
    v = np.ldexp(1.0, 2 - dr)
    k = 31 / 32 + (i + 0.5) * h
    r = (j + 0.5) * v
    d = h * 0.5
    w = v * 0.5
    slope = 3952 / 32768
    s, lo = two_prod(slope, k - 1.0)
    pc, err = two_sum(r, s)
    pc, pcl = two_sum(pc, err + lo)
    return k, d, pc, w, slope * d, pcl


def terminal_cells():
    target = K_LO
    kbase = Fraction(31, 32)
    span = Fraction(1, 64)
    require(kbase < target < kbase + span == Fraction(63, 64), "parameter range")
    require(
        Fraction(22, 7) + Fraction(3952, 32768) * (1 - kbase) < Fraction(63, 20),
        "section range",
    )
    cut = (target - kbase) / span
    panels = []

    def visit(index, level):
        left = Fraction(index, 1 << level)
        right = Fraction(index + 1, 1 << level)
        if right <= cut:
            return
        if left >= cut and level >= 4:
            panels.append((index, level))
        else:
            visit(index * 2, level + 1)
            visit(index * 2 + 1, level + 1)

    visit(0, 0)
    require(
        sum((Fraction(1, 1 << j) for _, j in panels), Fraction()) == 1 - cut,
        "complete K partition",
    )
    i = np.repeat(np.array([a for a, _ in panels], dtype=np.int64), 4096)
    dk = np.repeat(np.array([b for _, b in panels], dtype=np.int64), 4096)
    j = np.tile(np.arange(4096, dtype=np.int64), len(panels))
    dr = np.full_like(j, 12)
    ends = []
    hints = iter(load_tree())
    while i.size:
        require(dk.max() <= 45 and dr.max() <= 51, "exact dyadic indices")
        # 3.15 as a binary64 rounds to the nearest float; use the same decision
        # as the search. The physical r range is strictly below 3.147.
        step = np.ldexp(1.0, 2 - dr)
        keep = j * step <= 3.15
        i, dk, j, dr = (v[keep] for v in (i, dk, j, dr))
        if not i.size:
            break
        leaf, ksplit = unpack_topology(next(hints), len(i))
        ends.append(np.stack([v[leaf] for v in (i, dk, j, dr)]))
        fk = ~leaf & ksplit
        fr = ~leaf & ~ksplit
        i, dk, j, dr = (
            np.concatenate(parts)
            for parts in (
                (2 * i[fk], 2 * i[fk] + 1, i[fr], i[fr]),
                (dk[fk] + 1, dk[fk] + 1, dk[fr], dk[fr]),
                (j[fk], j[fk], 2 * j[fr], 2 * j[fr] + 1),
                (dr[fk], dr[fk], dr[fr] + 1, dr[fr] + 1),
            )
        )
    require(next(hints, None) is None, "tree exhaustion")
    return np.concatenate(ends, axis=1)


def estimated_time_order(k, pc):
    """Ordinary double estimates only sort the rectangles; every one is replayed."""
    times = np.full(len(k), NMAX, dtype=np.int32)
    for start in range(0, len(k), 65536):
        ids = np.arange(start, min(start + 65536, len(k)))
        kk = k[ids]
        x = pc[ids].copy()
        p = x.copy()
        u0 = np.ones(len(ids))
        u1 = 1 - 0.5 * kk
        mask = np.ones(len(ids), dtype=bool)
        for n in range(1, NMAX + 1):
            u2 = (2 - kk * np.cos(x)) * u1 - u0
            hit = (u2 < 0) & mask
            times[ids[hit]] = n
            mask &= ~hit
            p = p - kk * np.sin(x)
            x = x + p
            x -= TWO_PI * np.rint(x * INV_2PI)
            u0, u1 = u1, u2
            if n % 32 == 0:
                if not mask.any():
                    break
                if not mask.all():
                    ids, kk, x, p, u0, u1 = (a[mask] for a in (ids, kk, x, p, u0, u1))
                    mask = np.ones(len(ids), dtype=bool)
    return np.argsort(times, kind="stable")


def main():
    start = time.monotonic()
    check_arithmetic()
    ends = terminal_cells()
    k, d, p, w, ell, pcl = geometry(*ends)
    order = estimated_time_order(k, p)
    checked = iterations = longest = 0
    for start_at in range(0, len(order), CHUNK):
        here = order[start_at : start_at + CHUNK]
        passed, steps, times = prove_rectangles(
            k[here], d[here], p[here], w[here], ell[here], pc_low=pcl[here]
        )
        require(np.all(passed), "strict Jacobi obstruction on every terminal rectangle")
        checked += len(here)
        iterations += int(steps)
        longest = max(longest, int(times.max()))
    require(checked == ends.shape[1], "every leaf replayed")
    print(
        "rectangles",
        checked,
        "box-iterations",
        iterations,
        "longest witness",
        longest,
        "seconds",
        round(time.monotonic() - start, 2),
        flush=True,
    )
    print(json.dumps({"interval": ["0.9716", str(K_LO)]}))


if __name__ == "__main__":
    main()

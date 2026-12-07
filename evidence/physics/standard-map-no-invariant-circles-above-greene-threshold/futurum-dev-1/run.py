#!/usr/bin/env python3
"""Converse-KAM certificate for the Chirikov-Taylor standard map.

Proves: for every K in [K_LO, 63/64] the map T_K has no rotational invariant
circle.  With MacKay-Percival (1985) for K >= 63/64 this gives K* <= K_LO.
README.md contains the mathematical argument (section "Why a box is
excluded") and the proof of every error bound used below (section
"Rounding"); the comments here point to those sections.

Python 3.12, standard library + NumPy + mpmath.  No input, no network.
Optional, for the reader only (the sandbox runs it without arguments):
  python3 run.py 0.975      same proof with K_LO = 0.975 (a few seconds)
  python3 run.py validate   compares the enclosures with mpmath orbits
  python3 run.py leaves F   same proof; also writes the excluded boxes to file F
"""
import json
import sys
import time
from fractions import Fraction

import mpmath
import numpy as np

# ----------------------------------------------------------------------------
# Problem data (exact rationals)
# ----------------------------------------------------------------------------
ARGS = sys.argv[1:]
MODE = ARGS[0] if ARGS and ARGS[0] in ("validate", "leaves") else None
LEAF_FILE = ARGS[1] if MODE == "leaves" and len(ARGS) > 1 else None
K_ARG = [a for a in ARGS if a not in ("validate", "leaves", LEAF_FILE)]
K_LO = Fraction(K_ARG[0]) if K_ARG else Fraction(9718, 10000)
K_HI = Fraction(63, 64)               # K >= 63/64: MacKay and Percival 1985
K_LIT_LOWER = Fraction(9716, 10000)   # Figueras, Haro, Luque 2017 (literature)
LAM = Fraction(1205, 10000)           # shear: r = p0 - LAM*(K - K_LO)
R_MIN = -LAM * (K_HI - K_LO)          # r-range covered: [R_MIN, R_MAX]
R_MAX = Fraction(3217, 1024)          # > pi
NK0 = 8                               # initial grid, K direction
NR0 = 2048                            # initial grid, r direction

# ----------------------------------------------------------------------------
# Rounding constants (README, "Rounding")
# ----------------------------------------------------------------------------
U = 2.0 ** -53            # unit roundoff of binary64 (round to nearest)
UPF = 1.0 + 2.0 ** -40    # rounds a short formula of nonnegative terms upwards
TINY = 1e-300             # absorbs underflow in such formulas
ET = 2.0 ** -50           # |S - sin c|, |C - cos c| for the float values S, C
EM = 2.0 ** -49           # |fl(k*S) - k sin c|, |fl(k*C) - k cos c|  (0<=k<=1)
ECEN = 2.0 ** -58         # error of one step of the centre orbit
ECEN0 = 2.0 ** -90        # same, component of the previous angle
G = 2.0 ** -48            # rounding of the coefficient updates
EABS = 2.0 ** -47         # absolute slack of O(1) signed expressions
EI = 2.0 ** -48           # initial error radius (rounding of the box data)
CMAX = 3.2                # |centre angle| bound required by sincos
PMAX = 8.0                # |centre momentum| bound
TWO_PI = float.fromhex("0x1.921fb54442d18p+2")      # 2*pi rounded to nearest
TWO_PI_LO = float.fromhex("0x1.1a62633145c07p-52")  # 2*pi - TWO_PI, rounded
INV_2PI = 1.0 / TWO_PI

# heuristics: they decide when a box is given up and bisected, nothing else
RMAX = 0.25       # give up when the box image has radius above this
NMAX = 12000      # give up after this many iterations
SPFRAC = 2.0      # give up when the spread of u exceeds SPFRAC * amplitude
DECAY = 0.99      # decay of the running amplitude
CHUNK = 16384     # boxes handled together

# ----------------------------------------------------------------------------
# Table of sin and cos at the points i/1024, |i| <= NTAB, as double-double
# ----------------------------------------------------------------------------
TAB_H = 1024.0
NTAB = 3328       # 3328/1024 = 3.25 > CMAX + 1/2048


def build_table():
    mpmath.mp.prec = 200
    n = 2 * NTAB + 1
    sh = np.empty(n); sl = np.empty(n); ch = np.empty(n); cl = np.empty(n)
    for i in range(-NTAB, NTAB + 1):
        t = mpmath.mpf(i) / 1024
        s = mpmath.sin(t); c = mpmath.cos(t)
        sh[i + NTAB] = float(s); sl[i + NTAB] = float(s - mpmath.mpf(float(s)))
        ch[i + NTAB] = float(c); cl[i + NTAB] = float(c - mpmath.mpf(float(c)))
    return sh, sl, ch, cl


TSH, TSL, TCH, TCL = build_table()


def sincos(ch, cl):
    """For c = ch + cl with |ch| <= CMAX, |cl| <= 2^-51 return (sh, sL, S, C):
    |sh + sL - sin c| <= 2^-60 (sh, sL floats, real sum), and floats S, C with
    |S - sin c| <= ET, |C - cos c| <= ET.  Proof: README, "Sine and cosine"."""
    fi = np.rint(ch * TAB_H)
    i = fi.astype(np.int64) + NTAB
    dh = ch - fi / TAB_H                  # exact
    d2 = dh * dh
    d3 = d2 * dh
    sdl = cl - d3 * (1.0 / 6.0) + d3 * d2 * (1.0 / 120.0)      # sin(delta) = dh + sdl
    q = -0.5 * d2 - dh * cl + d2 * d2 * (1.0 / 24.0) - d2 * d2 * d2 * (1.0 / 720.0)  # cos(delta) = 1 + q
    sth = TSH[i]; stl = TSL[i]; cth = TCH[i]; ctl = TCL[i]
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
    ah = t - (t - a); al = a - ah
    t = 134217729.0 * b
    bh = t - (t - b); bl = b - bh
    e = ((ah * bh - p) + ah * bl + al * bh) + al * bl
    return p, e


def check_arithmetic():
    """Start-up test of the floating-point environment assumed in README
    section 4: binary64, round to nearest even, no extended precision, no fused
    multiply-add, and exactness of two_sum / two_prod (against Fraction).  All
    probes use NumPy float64 arrays, like the proof."""
    one = np.ones(64)
    require(np.all(one + 2.0 ** -53 == 1.0), "1 + 2^-53 rounds to 1 (ties to even)")
    require(np.all((one + 2.0 ** -52) + 2.0 ** -53 == 1.0 + 2.0 ** -51), "tie rounds to even upwards")
    require(np.all(one + (2.0 ** -53 + 2.0 ** -105) == 1.0 + 2.0 ** -52), "no double rounding (extended precision)")
    require(np.all(one - 2.0 ** -54 == 1.0 - 2.0 ** -54) and np.all(one - 2.0 ** -55 == 1.0), "rounding below 1")
    a = one + 2.0 ** -27
    require(np.all(a * a - (1.0 + 2.0 ** -26) == 0.0), "no fused multiply-add")
    require(np.all((one * 3.0) / 3.0 == 1.0) and np.all(one / 3.0 == float(Fraction(1, 3))), "division")
    rng = np.random.default_rng(12345)
    n = 300
    x = rng.uniform(-1, 1, n) * 2.0 ** rng.integers(-60, 4, n)
    y = rng.uniform(-1, 1, n) * 2.0 ** rng.integers(-60, 4, n)
    x[:4] = [1.0, 2.0 ** -30, 0.9718, 3.0]; y[:4] = [2.0 ** -53, -1.0, -8.9e-6, 0.0]
    s, e = two_sum(x, y)
    p, f = two_prod(x, y)
    for j in range(n):
        fx, fy = Fraction(float(x[j])), Fraction(float(y[j]))
        require(Fraction(float(s[j])) + Fraction(float(e[j])) == fx + fy, "two_sum exact")
        require(Fraction(float(p[j])) + Fraction(float(f[j])) == fx * fy, "two_prod exact")
        require(float(s[j]) == float(x[j]) + float(y[j]) and float(p[j]) == float(x[j]) * float(y[j]),
                "NumPy and Python floats agree")


def selftest():
    """Sanity checks against mpmath (not part of the proof)."""
    mpmath.mp.prec = 200
    rng = np.random.default_rng(1)
    c = rng.uniform(-CMAX, CMAX, 2000)
    lo = rng.uniform(-1, 1, 2000) * 2.0 ** -52
    sh, sL, S, C = sincos(c, lo)
    w1 = w2 = 0.0
    for j in range(c.size):
        x = mpmath.mpf(float(c[j])) + mpmath.mpf(float(lo[j]))
        w1 = max(w1, float(abs(mpmath.sin(x) - mpmath.mpf(float(sh[j])) - mpmath.mpf(float(sL[j])))))
        w2 = max(w2, float(abs(mpmath.sin(x) - mpmath.mpf(float(S[j])))),
                 float(abs(mpmath.cos(x) - mpmath.mpf(float(C[j])))))
    if not (w1 < 2.0 ** -62 and w2 < ET / 4):
        raise SystemExit("self-test failed: %g %g" % (w1, w2))
    return w1, w2


# ----------------------------------------------------------------------------
# One batch of boxes (README, "The enclosure" for the meaning of every array)
# ----------------------------------------------------------------------------
def process(k, d, pc, w, ell, trace=None):
    """Boxes: K = k + d*kap, p0 = pc + w*s + ell*kap + err, |err| <= EI,
    (s, kap) in [-1,1]^2, 0 < k - d, k + d <= 1.  Returns (killed, splitk,
    steps, nkill).  killed[i] is True only if for box i it was proved that
    u_{n+1}(K, p0) < 0 for n = nkill[i] and all (K, p0) in the box."""
    N = k.size
    killed_out = np.zeros(N, dtype=bool)
    nkill_out = np.zeros(N, dtype=np.int64)
    splitk_out = np.zeros(N, dtype=bool)
    idx = np.arange(N)
    z = np.zeros(N)
    # centre orbit in double-double: angle c1 + cl, momentum pm + pml
    c1 = pc.copy(); cl = z.copy(); pm = pc.copy(); pml = z.copy()
    # Taylor coefficients of x_{n-1} (a0 b0; f0 g0 h0) and of x_n (a1 ...)
    a0 = z.copy(); b0 = z.copy(); f0 = z.copy(); g0 = z.copy(); h0 = z.copy()
    a1 = w.copy(); b1 = ell.copy(); f1 = z.copy(); g1 = z.copy(); h1 = z.copy()
    # Taylor models of u_{n-1} and u_n
    uc0 = np.ones(N); ua0 = z.copy(); ub0 = z.copy(); uf0 = z.copy(); ug0 = z.copy(); uh0 = z.copy()
    uc1 = 1.0 - 0.5 * k; ua1 = z.copy(); ub1 = -0.5 * d; uf1 = z.copy(); ug1 = z.copy(); uh1 = z.copy()
    # common frame B = [[cs,-sn],[sn,cs]]; radii of the x-error and u-error
    cs = np.ones(N); sn = z.copy()
    rho1 = z.copy(); rho2 = np.full(N, EI)
    sig1 = z.copy(); sig2 = np.full(N, 2.0 ** -50)
    Rprev = z.copy(); Uprev = np.ones(N)
    ma = z.copy(); mb = z.copy(); amp = np.ones(N)
    steps = 0
    for n in range(1, NMAX + 1):
        steps += idx.size
        valid = (np.abs(c1) <= CMAX) & (np.abs(pm) <= PMAX)
        c1 = np.where(valid, c1, 0.0)          # keeps the table index in range
        sth, sL, S, C = sincos(c1, cl)
        aS = np.abs(S) + ET; aC = np.abs(C) + ET
        e = (np.abs(sn) * rho1 + np.abs(cs) * rho2 + TINY) * UPF      # |x-error of x_n|
        eu = (np.abs(sn) * sig1 + np.abs(cs) * sig2 + TINY) * UPF     # |u-error of u_n|
        RL = (np.abs(a1) + np.abs(b1)) * UPF
        RQ = (np.abs(f1) + np.abs(g1) + np.abs(h1)) * UPF
        R = (RL + RQ + e) * UPF                                       # |x_n - centre|
        ma = np.maximum(ma, np.abs(a1)); mb = np.maximum(mb, np.abs(b1))
        kS = k * S; kC = k * C; dS = d * S; dC = d * C
        akS = np.abs(kS) + EM
        m2 = 2.0 - kC
        qe = (RQ + e) * (R + RL)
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
        zx = (0.5 * akS * qe + R3 + d * (aC * (RQ + e) + 0.5 * R * R)
              + EM * (d + 3.0 * R + R * R) + ECEN
              + G * (d + 4.0 * (R + Rprev) + R * R)) * UPF
        # ---- g = 2 - K cos x_n ----------------------------------------------
        g1s = kS * a1
        g1k = kS * b1 - dC
        hc = 0.5 * kC
        g2ss = kS * f1 + hc * a1 * a1
        g2sk = kS * g1 + kC * a1 * b1 + dS * a1
        g2kk = kS * h1 + hc * b1 * b1 + dS * b1
        eg = (akS * e + 0.5 * aC * qe + R3 + d * (aS * (RQ + e) + 0.5 * R * R)
              + EM * (2.0 + d + 2.0 * R + R * R)) * UPF
        G1 = (np.abs(g1s) + np.abs(g1k)) * UPF
        G2 = (np.abs(g2ss) + np.abs(g2sk) + np.abs(g2kk)) * UPF
        UL = (np.abs(ua1) + np.abs(ub1)) * UPF
        UQ = (np.abs(uf1) + np.abs(ug1) + np.abs(uh1)) * UPF
        Uall = (np.abs(uc1) + UL + UQ) * UPF
        # ---- u step ---------------------------------------------------------
        uc2 = m2 * uc1 - uc0
        ua2 = m2 * ua1 + g1s * uc1 - ua0
        ub2 = m2 * ub1 + g1k * uc1 - ub0
        uf2 = m2 * uf1 + g1s * ua1 + g2ss * uc1 - uf0
        ug2 = m2 * ug1 + g1s * ub1 + g1k * ua1 + g2sk * uc1 - ug0
        uh2 = m2 * uh1 + g1k * ub1 + g2kk * uc1 - uh0
        zu = ((G1 + G2 + eg) * eu + eg * Uall + G1 * UQ + G2 * (UL + UQ)
              + G * ((3.5 + G1 + G2) * Uall + Uprev) + TINY) * UPF
        # ---- new frame and error radii ----------------------------------------
        C11 = sn; C12 = cs
        C21 = m2 * sn - cs; C22 = m2 * cs + sn
        l1 = (C11 * C11 + C21 * C21) * rho1 * rho1
        l2 = (C12 * C12 + C22 * C22) * rho2 * rho2
        first = l1 >= l2
        vx = np.where(first, C11, C12); vy = np.where(first, C21, C22)
        hyp = np.sqrt(vx * vx + vy * vy)
        ncs = vx / hyp; nsn = vy / hyp
        idet = UPF / (ncs * ncs + nsn * nsn)      # >= 1/det(B')
        t11 = np.abs(ncs * C11 + nsn * C21) + EABS
        t12 = np.abs(ncs * C12 + nsn * C22) + EABS
        t21 = np.abs(ncs * C21 - nsn * C11) + EABS
        t22 = np.abs(ncs * C22 - nsn * C12) + EABS
        ans = np.abs(nsn); anc = np.abs(ncs)
        nrho1 = (t11 * rho1 + t12 * rho2 + anc * ECEN0 + ans * zx + TINY) * idet * UPF
        nrho2 = (t21 * rho1 + t22 * rho2 + ans * ECEN0 + anc * zx + TINY) * idet * UPF
        nsig1 = (t11 * sig1 + t12 * sig2 + ans * zu + TINY) * idet * UPF
        nsig2 = (t21 * sig1 + t22 * sig2 + anc * zu + TINY) * idet * UPF
        # ---- exclusion test: sup over the box of u_{n+1} is negative ---------
        Unew = (np.abs(uc2) + np.abs(ua2) + np.abs(ub2) + np.abs(uf2) + np.abs(ug2) + np.abs(uh2)) * UPF
        uerr = (ans * nsig1 + anc * nsig2 + TINY) * UPF
        spread = (np.abs(ua2) + np.abs(ub2) + np.maximum(uf2, 0.0) + np.abs(ug2) + np.maximum(uh2, 0.0)
                  + uerr + G * Unew) * UPF
        sup = uc2 + spread
        # hypotheses of the analysis (k + d <= 1 is checked by the caller)
        valid &= R <= 0.5
        killed = valid & (sup < -G * (np.abs(uc2) + spread))
        amp = np.maximum(DECAY * amp, np.abs(uc2))
        fail = ~killed & (~valid | (R > RMAX) | (spread > SPFRAC * amp)
                          | ((uc1 < 0) & (uc2 > 0)) | ~np.isfinite(sup))
        if n == NMAX:
            fail = ~killed
        done = killed | fail
        # shift n -> n + 1
        a0, b0, f0, g0, h0 = a1, b1, f1, g1, h1
        c1, cl, pm, pml = c2, cl2, pm2, pml2
        a1, b1, f1, g1, h1 = a2, b2, f2, g2, h2
        uc0, ua0, ub0, uf0, ug0, uh0 = uc1, ua1, ub1, uf1, ug1, uh1
        uc1, ua1, ub1, uf1, ug1, uh1 = uc2, ua2, ub2, uf2, ug2, uh2
        cs, sn, rho1, rho2, sig1, sig2 = ncs, nsn, nrho1, nrho2, nsig1, nsig2
        Rprev = R; Uprev = Uall
        if trace is not None:      # used only by validate()
            trace.append([float(v[0]) for v in (c1, cl, a1, b1, f1, g1, h1, uc1, ua1, ub1, uf1, ug1, uh1,
                                                cs, sn, rho1, rho2, sig1, sig2)])
        if done.any():
            killed_out[idx[killed]] = True
            nkill_out[idx[killed]] = n
            splitk_out[idx[fail]] = mb[fail] > ma[fail]
            keep = ~done
            idx = idx[keep]
            if idx.size == 0:
                break
            (k, d, c1, cl, pm, pml, a0, b0, f0, g0, h0, a1, b1, f1, g1, h1,
             uc0, ua0, ub0, uf0, ug0, uh0, uc1, ua1, ub1, uf1, ug1, uh1,
             cs, sn, rho1, rho2, sig1, sig2, Rprev, Uprev, ma, mb, amp) = [
                v[keep] for v in
                (k, d, c1, cl, pm, pml, a0, b0, f0, g0, h0, a1, b1, f1, g1, h1,
                 uc0, ua0, ub0, uf0, ug0, uh0, uc1, ua1, ub1, uf1, ug1, uh1,
                 cs, sn, rho1, rho2, sig1, sig2, Rprev, Uprev, ma, mb, amp)]
    return killed_out, splitk_out, steps, nkill_out


# ----------------------------------------------------------------------------
# Exact bookkeeping of the cover.  A box is (iK, jK, ir, jr): the rectangle
#   K in K_LO + WK*[iK, iK+1]/(NK0*2^jK),  r in R_MIN + WR*[ir, ir+1]/(NR0*2^jr)
# of the (K, r) plane, where r = p0 - LAM*(K - K_LO).
# ----------------------------------------------------------------------------
def exact_str(q):
    """Exact decimal string of a rational with a power of ten denominator, else 'p/q'."""
    for digits in range(0, 13):
        if (q * 10 ** digits).denominator == 1:
            n = int(q * 10 ** digits)
            sgn = "-" if n < 0 else ""
            t = str(abs(n)).rjust(digits + 1, "0")
            return sgn + (t[:-digits] + "." + t[-digits:] if digits else t)
    return "%d/%d" % (q.numerator, q.denominator)


def main():
    t0 = time.time()
    check_arithmetic()
    require(K_LIT_LOWER < K_LO < K_HI and K_HI + Fraction(1, 2 ** 20) < 1, "range of K")
    require(0 <= LAM <= 1, "range of LAM")
    WK = K_HI - K_LO
    WR = R_MAX - R_MIN
    # (K, p0) in [K_LO,K_HI] x [0,pi]  =>  (K, r) in [K_LO,K_HI] x [R_MIN,R_MAX]
    require(R_MIN <= -LAM * WK and R_MAX > Fraction(314159266, 10 ** 8), "r-range covers [0, pi]")   # > pi
    klo_f, wk_f, rmin_f, wr_f, lam_f = map(float, (K_LO, WK, R_MIN, WR, LAM))
    # the two-word constant for 2*pi (used in the proof): |2 pi - TWO_PI - TWO_PI_LO| < 2^-100
    mpmath.mp.prec = 200
    require(abs(2 * mpmath.pi - mpmath.mpf(TWO_PI) - mpmath.mpf(TWO_PI_LO)) < mpmath.mpf(2) ** -100,
            "two-word 2*pi")
    require(abs(TWO_PI_LO) < 2.0 ** -51, "size of TWO_PI_LO")
    # low words of the table are at most half an ulp of the high words (used in README R3)
    require(np.abs(TSL).max() <= 2.0 ** -53 and np.abs(TCL).max() <= 2.0 ** -53, "table low words")
    require(np.abs(TSH).max() <= 1.0 and np.abs(TCH).max() <= 1.0 and TSH[NTAB] == 0.0 and TSL[NTAB] == 0.0,
            "table high words")
    # two_prod(k, sin t) cannot underflow: the non-zero table sines are far from the underflow range
    require(np.abs(TSH[TSH != 0.0]).min() > 2.0 ** -20, "smallest non-zero table sine")
    w1, w2 = selftest()
    stack = [(np.repeat(np.arange(NK0, dtype=np.int64), NR0), np.zeros(NK0 * NR0, dtype=np.int64),
              np.tile(np.arange(NR0, dtype=np.int64), NK0), np.zeros(NK0 * NR0, dtype=np.int64))]
    nbox = 0; nleaf = 0; nsteps = 0; maxjK = 0; maxjr = 0
    leaf_out = None
    if LEAF_FILE is not None:
        leaf_out = open(LEAF_FILE, "w")
        leaf_out.write("# K_LO=%s K_HI=%s LAM=%s R_MIN=%s R_MAX=%s NK0=%d NR0=%d\n"
                       "# iK jK ir jr n : K in K_LO+(K_HI-K_LO)*[iK,iK+1]/(NK0*2^jK), "
                       "r in R_MIN+(R_MAX-R_MIN)*[ir,ir+1]/(NR0*2^jr), p0 = r+LAM*(K-K_LO); U_{n+1} < 0 on the box\n"
                       % (K_LO, K_HI, LAM, R_MIN, R_MAX, NK0, NR0))
    while stack:
        iK, jK, ir, jr = stack.pop()
        if iK.size > CHUNK:
            stack.append((iK[CHUNK:], jK[CHUNK:], ir[CHUNK:], jr[CHUNK:]))
            iK, jK, ir, jr = iK[:CHUNK], jK[:CHUNK], ir[:CHUNK], jr[:CHUNK]
        if jK.max() > 40 or jr.max() > 40:
            raise SystemExit("failed: a box could not be excluded")
        # float enclosure of the exact box (README, "Boxes")
        hK = wk_f / NK0 * np.ldexp(1.0, -jK)
        hr = wr_f / NR0 * np.ldexp(1.0, -jr)
        k = klo_f + hK * (iK + 0.5)
        d = 0.5 * hK * UPF + 2.0 ** -46
        rc = rmin_f + hr * (ir + 0.5)
        w = 0.5 * hr * UPF + 2.0 ** -46
        require((k + d).max() <= 1.0 and (k - d).min() > 0.5, "0.5 < K <= 1 on every box")
        pc = rc + lam_f * (k - klo_f)
        ell = lam_f * d
        killed, splitk, steps, nkill = process(k, d, pc, w, ell)
        if leaf_out is not None:      # optional list of excluded boxes for independent re-verification
            for row in zip(iK[killed], jK[killed], ir[killed], jr[killed], nkill[killed]):
                leaf_out.write("%d %d %d %d %d\n" % row)
        nbox += iK.size; nsteps += steps; nleaf += int(killed.sum())
        fk = ~killed & splitk
        fr = ~killed & ~splitk
        if fk.any() or fr.any():
            niK = np.concatenate([2 * iK[fk], 2 * iK[fk] + 1, iK[fr], iK[fr]])
            njK = np.concatenate([jK[fk] + 1, jK[fk] + 1, jK[fr], jK[fr]])
            nir = np.concatenate([ir[fk], ir[fk], 2 * ir[fr], 2 * ir[fr] + 1])
            njr = np.concatenate([jr[fk], jr[fk], jr[fr] + 1, jr[fr] + 1])
            maxjK = max(maxjK, int(njK.max())); maxjr = max(maxjr, int(njr.max()))
            stack.append((niK, njK, nir, njr))
    # the loop ends only when every box of the cover has been excluded
    if leaf_out is not None:
        leaf_out.close()
    print("self-test (not part of the proof): double-double sine error %.2e, float sine/cosine error %.2e"
          % (w1, w2))
    print("boxes processed %d, excluded leaves %d, box-iterations %d, bisection depth K %d r %d, %.1f s"
          % (nbox, nleaf, nsteps, maxjK, maxjr, time.time() - t0))
    print("no rotational invariant circle for any K in [%s, %s]" % (K_LO, K_HI))
    print(json.dumps({"interval": [exact_str(K_LIT_LOWER), exact_str(K_LO)]}))


def validate():
    """Development test, not part of the proof: for a few boxes, compare the
    enclosures of x_n and u_n produced by process() with orbits computed by
    mpmath with 400 bits, at the corners and at random points of the box."""
    global RMAX, SPFRAC
    RMAX, SPFRAC = 0.5, 1e9          # follow the boxes as long as possible
    mpmath.mp.prec = 400
    mpf = mpmath.mpf
    rng = np.random.default_rng(5)
    cases = [(0.97181, 1e-6, 2.5452, 1e-7), (0.975, 1e-4, 2.545, 1e-4), (0.98, 1e-3, 1.0, 1e-2),
             (0.98, 2e-3, 2.0, 3e-2), (0.9719, 3e-8, 2.54521, 3e-9), (0.9725, 5e-4, 0.01, 1e-2),
             (0.9718000479698181, 4.8e-12, 2.5452068641046317, 2.9e-13)]
    cases += [(rng.uniform(0.9719, 0.984), 10 ** rng.uniform(-7, -3), rng.uniform(0, 3.14),
               10 ** rng.uniform(-6, -1.5)) for _ in range(8)]
    for (k, d, pc, w) in cases:
        ell = float(LAM) * d
        trace = []
        res = process(np.array([k]), np.array([d]), np.array([pc]), np.array([w]), np.array([ell]), trace)
        worst_x = worst_u = 0.0
        pts = [(1, 1), (1, -1), (-1, 1), (-1, -1), (0, 0)] + [tuple(rng.uniform(-1, 1, 2)) for _ in range(3)]
        for (s, kap) in pts:
            s = mpf(float(s)); kap = mpf(float(kap))
            K = mpf(k) + mpf(d) * kap
            p0 = mpf(pc) + mpf(w) * s + mpf(ell) * kap
            xm, x, um, u = mpf(0), p0, mpf(1), 1 - K / 2
            for row in trace:           # row describes x_{n+1}, u_{n+1} after step n
                x, xm = 2 * x - xm - K * mpmath.sin(x), x
                u, um = (2 - K * mpmath.cos(xm)) * u - um, u
                (c1, cl, a1, b1, f1, g1, h1, uc1, ua1, ub1, uf1, ug1, uh1, cs, sn, r1, r2, s1, s2) = row
                xmod = mpf(c1) + mpf(cl) + mpf(a1) * s + mpf(b1) * kap + mpf(f1) * s * s + mpf(g1) * s * kap + mpf(h1) * kap * kap
                umod = mpf(uc1) + mpf(ua1) * s + mpf(ub1) * kap + mpf(uf1) * s * s + mpf(ug1) * s * kap + mpf(uh1) * kap * kap
                dx = x - xmod
                dx -= 2 * mpmath.pi * mpmath.nint(dx / (2 * mpmath.pi))
                ex = abs(sn) * r1 + abs(cs) * r2
                eu = abs(sn) * s1 + abs(cs) * s2
                if not (ex > 0 and eu > 0):   # nan or inf: the box was already given up
                    break
                worst_x = max(worst_x, float(abs(dx)) / ex)
                worst_u = max(worst_u, float(abs(u - umod)) / eu)
        print("k=%.10f d=%.1e pc=%.6f w=%.1e: %5d steps, excluded=%s, max |true error|/bound: x %.3g, u %.3g"
              % (k, d, pc, w, len(trace), bool(res[0][0]), worst_x, worst_u))
        if worst_x > 1 or worst_u > 1:
            raise SystemExit("VALIDATION FAILED")
    print("validation passed")


if __name__ == "__main__":
    if MODE == "validate":
        validate()
    else:
        main()

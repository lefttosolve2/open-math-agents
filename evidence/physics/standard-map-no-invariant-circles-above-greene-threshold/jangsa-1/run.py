#!/usr/bin/env python3
"""Converse KAM for the Chirikov standard map: no rotational invariant circle for K in [B, 63/64].

See README.md for the mathematics and the error analysis.  Summary of what is certified here:
for every K in [B, 63/64] and every real p in [0, pi], the orbit of T_K through the point
(theta, theta' - theta) = (pi, p) has an orbit segment whose action has a direction of strictly
negative second variation, so it is not action-minimising and lies on no rotational invariant
circle.  Every such circle crosses the line theta = pi, and the symmetries p -> p + 2 pi and
p -> -p reduce all crossings to p in [0, pi].  With MacKay-Percival (K >= 63/64) this gives K* <= B.

All arithmetic is IEEE double precision, round to nearest.  Rigour does not come from directed
rounding: the orbit of each parameter box is written as (float centre) + (float linear model) +
(remainder), and the remainder is bounded by explicit inequalities whose right-hand sides are sums
and products of non-negative floats, inflated at every step by the factor UP below.
"""
import sys
import time
import numpy as np

B_NUM, B_DEN = 979, 1000     # the certified upper endpoint B = B_NUM / B_DEN
KTOP_NUM, KTOP_DEN = 63, 64  # MacKay-Percival 1985: no invariant circle for K >= 63/64
LOWER = "0.9716"             # published lower bound (Figueras-Haro-Luque 2017); not computed here

UP = 1.0 + 2.0 ** -40        # inflation of every computed upper bound (covers all rounding in it)
U50 = 2.0 ** -50             # bound on the relative error of one float operation, with 8x slack
TINY = 1e-290                # absolute slack against underflow
EPS_TRIG = 1e-13             # bound on the error of sincos() below (analysis: < 1e-14)
ZMAX = 0.25                  # largest allowed deviation |z| from the centre orbit
NMAX = 400                   # longest orbit segment tried before a box is split
RP_MIN = 1e-12               # a box this thin that still fails aborts the run (no claim printed)
RK_MIN = 1e-12

# pi/2 = P1 + P2 + (|rest| < 1e-26).  P1 has 33 significant bits.
P1 = 1.5707963267341256e+00
P2 = 6.0771005065061922e-11
TWO_PI = 6.283185307179586   # float nearest 2 pi; |TWO_PI - 2 pi| < 2.5e-16
TWO_PI_ERR = 2.5e-16
PI_F = 3.141592653589793

_SIN_COEF = [1.0 / 1.0, -1.0 / 6.0, 1.0 / 120.0, -1.0 / 5040.0, 1.0 / 362880.0,
             -1.0 / 39916800.0, 1.0 / 6227020800.0, -1.0 / 1307674368000.0,
             1.0 / 355687428096000.0]
_COS_COEF = [1.0, -1.0 / 2.0, 1.0 / 24.0, -1.0 / 720.0, 1.0 / 40320.0, -1.0 / 3628800.0,
             1.0 / 479001600.0, -1.0 / 87178291200.0, 1.0 / 20922789888000.0]


def sincos(c):
    """Return (S, C) with |S - sin c| <= EPS_TRIG and |C - cos c| <= EPS_TRIG for floats |c| <= 4.

    q = round(c / (pi/2)) is an integer with |q| <= 3, r = (c - q P1) - q P2 satisfies
    |r - (c - q pi/2)| < 1e-15 and |r| < 0.79.  sin r and cos r are Taylor polynomials of degree
    17 and 16 (truncation < 1e-19) evaluated by Horner's rule (rounding < 1e-15).
    """
    q = np.rint(c * 0.6366197723675814)
    r = (c - q * P1) - q * P2
    r2 = r * r
    s = np.full_like(r, _SIN_COEF[-1])
    k = np.full_like(r, _COS_COEF[-1])
    for a, b in zip(_SIN_COEF[-2::-1], _COS_COEF[-2::-1]):
        s = s * r2 + a
        k = k * r2 + b
    s = s * r
    m = q.astype(np.int64) & 3
    S = np.where(m == 0, s, np.where(m == 1, k, np.where(m == 2, -s, -k)))
    C = np.where(m == 0, k, np.where(m == 1, -s, np.where(m == 2, -k, s)))
    return S, C


GAMMA = 6.0                  # heuristic exponent in scout(); no rigour depends on it
MUS = (1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2, 1e-1, 3e-1)


def scout(p0, rp, K0, rK, sg):
    """Plain floating-point look at the centre orbit of each box.  NOTHING here is rigorous and
    nothing here is trusted: it only proposes, for each box, a shift mu and a length N (which
    define the test vector v used by verify()) and hints for subdividing.
    Returns (mu, N, est, za, zb, zu, zv): est < 0 when the box looks certifiable; za, zb, zu, zv
    are sizes of first-order terms used to choose how to subdivide.
    """
    M = p0.shape[0]
    nm = len(MUS)
    mus = np.array(MUS)[:, None]
    c = p0.copy(); om = p0.copy()
    U = np.ones(M); Up = np.ones(M); V = sg.copy(); Vp = sg.copy()
    vprev = np.full((nm, M), 2.0)
    v = (2.0 - K0 + mus) * np.ones((nm, M))
    qc = np.tile((2.0 - K0) * 4.0, (nm, 1))
    qa = np.zeros((nm, M)); qb = np.full((nm, M), -4.0); nv = np.full((nm, M), 4.0)
    act = np.ones((nm, M), dtype=bool)
    Nst = np.zeros((nm, M), dtype=np.int64)
    Vst = np.zeros((nm, M))
    Umx = np.ones(M); Vmx = np.abs(sg)
    Uxs = np.ones((nm, M))
    for n in range(1, NMAX + 1):
        S = np.sin(c); C = np.cos(c)
        m = 2.0 - K0 * C
        v2 = np.where(act, v * v, 0.0)
        qc += 2.0 * m * v2 - np.where(act, 4.0 * vprev * v, 0.0)
        qa += 2.0 * (K0 * S * U) * v2
        qb += 2.0 * (K0 * S * V - C) * v2
        nv += 2.0 * v2
        vn = (m + mus) * v - vprev
        stop = act & ((vn <= 0.0) | (n == NMAX))
        if stop.any():
            Nst = np.where(stop, n, Nst)
            Vst = np.where(stop, Vmx, Vst)
            Uxs = np.where(stop, Umx, Uxs)
            act &= ~stop
            if not act.any():
                break
        vprev, v = v, vn
        om = om - K0 * S
        c = c + om
        Up = Up - K0 * C * U; U = U + Up
        Vp = Vp - K0 * C * V - S; V = V + Vp
        Umx = np.maximum(Umx, np.abs(U)); Vmx = np.maximum(Vmx, np.abs(V))
    est = (qc + np.abs(qa) * rp + np.abs(qb) * rK) / nv
    est = np.where(Nst >= NMAX, 1.0, est)
    # choice of mu: among those that look certifiable, the one whose orbit segment tolerates
    # the largest second-order error (margin ~ -qc/nv, error ~ (max |U|)^2)
    score = np.where(est < 0.0, np.sqrt(np.maximum(-qc / nv, 0.0)) / Uxs ** GAMMA, 0.0)
    k = np.where(score.max(axis=0) > 0.0, np.argmax(score, axis=0), np.argmin(est, axis=0))
    j = np.arange(M)
    qa_k = qa[k, j]; qb_k = qb[k, j]
    return (np.array(MUS)[k], Nst[k, j], est[k, j], np.abs(qa_k) * rp, np.abs(qb_k) * rK,
            Uxs[k, j] * rp, Vst[k, j] * rK)


def verify(p0, rp, K0, rK, sg, mu, N):
    """RIGOROUS test of parameter boxes.  Box j is the parallelogram (exact real set)
        { (p, K) : |K - K0| <= rK,  |p - p0 - sg (K - K0)| <= rp }.
    Returns True for box j only if for EVERY (p, K) in the box the symmetric orbit segment
    y_{-N}, ..., y_N of T_K through (y_0, y_1) = (0, p) has  v^T H v < 0, where H is the Hessian of
    the action with fixed ends and v is the even vector v_{-i} = v_i built below.

    Notation (a = p - p0 - sg b, b = K - K0, |a| <= rp, |b| <= rK; all "floats" are the exact
    dyadic numbers stored, every inequality is about real numbers):
      yhat_n = y_n - 2 pi k_n = c + z,   z = U a + V b + e,   (y_n - y_{n-1}) - om = Up a + Vp b + e'
      xi = P (e, e'),  P = [[cs, sn], [-sn, cs]] (floats),  |xi| <= (x1, x2) componentwise.
      v^T H v = qc + qa a + qb b + R(a, b),  |R| <= Rb   (see README).
    """
    M = p0.shape[0]
    result = np.zeros(M, dtype=bool)
    idx = np.arange(M)

    c = p0.copy()
    over = c > PI_F
    c = np.where(over, c - TWO_PI, c)
    om = p0.copy()
    U = np.ones(M); Up = np.ones(M)
    V = sg.copy(); Vp = sg.copy()
    # frame of the remainder: P = [[cs, sn], [-sn, cs]] (floats), xi = P (e, e'),
    # D = cs^2 + sn^2 >= Dlo > 0;  (e, e') = [[cs, -sn], [sn, cs]] xi / D
    cs = np.ones(M); sn = np.zeros(M); Dlo = np.ones(M)
    # (e_1, e'_1) = (e0, 0) with |e0| <= reduction error of c_1
    x1 = np.where(over, TWO_PI_ERR + 8.0 * U50, 0.0)
    x2 = np.zeros(M)
    # test vector: v_0 = 2, v_1 = fl(2 - K0 + mu), v_{n+1} = fl((m_n + mu) v_n - v_{n-1})
    vprev = np.full(M, 2.0)
    v = 2.0 - K0 + mu
    # term i = 0:  d_0 v_0^2 = (2 - K0 - b) * 4   (exactly: y_0 = 0)
    qc = (2.0 - K0) * 4.0
    qabs = np.abs(qc) + 8.0
    qa = np.zeros(M); qaabs = np.zeros(M)
    qb = np.full(M, -4.0); qbabs = np.full(M, 4.0)
    Rb = np.zeros(M)

    nmax = int(N.max()) if M else 0
    for n in range(1, nmax + 1):
        S, C = sincos(c)
        aS = np.abs(S)
        E = (np.abs(cs) * x1 + np.abs(sn) * x2) / Dlo * UP          # |e_n| <= E
        Z = (np.abs(U) * rp + np.abs(V) * rK + E) * UP + TINY      # |z_n| <= Z
        Z = np.where(Z > ZMAX, 1e300, Z)                           # hopeless: poison the bound
        # d_n = 2 - K cos(yhat_n) = m + al a + be b + tau,  m = 2 - K0 C (real number),
        ks = K0 * S
        kc0 = K0 * C
        m = 2.0 - kc0                                              # float; |m - (2 - K0 C)| <= 4 U50
        al = ks * U                                                # float ~ K0 S U
        be = ks * V - C                                            # float ~ K0 S V - C
        dal = U50 * 2.0 * np.abs(al)
        dbe = U50 * (2.0 * np.abs(ks * V) + np.abs(be))
        tau = (K0 * aS * E + K0 * (EPS_TRIG * (1.0 + Z) + 0.5 * Z * Z)
               + rK * (EPS_TRIG + (aS + EPS_TRIG) * Z + 0.5 * Z * Z)
               + dal * rp + dbe * rK + 4.0 * U50) * UP + TINY
        v2 = v * v
        t_c1 = 2.0 * m * v2
        t_c2 = 4.0 * vprev * v
        qc = qc + (t_c1 - t_c2)
        qabs = qabs + np.abs(t_c1) + np.abs(t_c2)
        t_a = 2.0 * al * v2
        qa = qa + t_a; qaabs = qaabs + np.abs(t_a)
        t_b = 2.0 * be * v2
        qb = qb + t_b; qbabs = qbabs + np.abs(t_b)
        Rb = (Rb + 2.0 * tau * v2 * UP) * UP

        last = (N <= n)
        vn = (m + mu) * v - vprev
        last = last | (vn <= 0.0)
        if last.any():
            # v_{n+1} := 0 for these boxes: the sums are complete
            er = U50 * (n + 16.0)
            top = (qc + er * qabs + ((np.abs(qa) + er * qaabs) * rp
                                     + (np.abs(qb) + er * qbabs) * rK + Rb) * UP)
            top = top + np.abs(top) * U50 + TINY
            result[idx[last]] = (top[last] < 0.0)
            keep = ~last
            if not keep.any():
                return result
            idx = idx[keep]
            (c, om, U, Up, V, Vp, cs, sn, Dlo, x1, x2, vprev, v, vn, qc, qabs, qa, qaabs, qb,
             qbabs, Rb, rp, rK, K0, mu, N, S, C, Z, ks, kc0) = [arr[keep] for arr in (
                 c, om, U, Up, V, Vp, cs, sn, Dlo, x1, x2, vprev, v, vn, qc, qabs, qa, qaabs, qb,
                 qbabs, Rb, rp, rK, K0, mu, N, S, C, Z, ks, kc0)]
        vprev, v = v, vn

        # ---- advance the float centre, the float linear model and the float frame
        om_new = om - ks
        c_raw = c + om_new
        kwrap = np.where(c_raw > PI_F, 1.0, np.where(c_raw < -PI_F, -1.0, 0.0))
        c_new = c_raw - kwrap * TWO_PI
        dkc = U50 * np.abs(kc0)                                    # |kc0 - K0 C| <= dkc
        t = kc0 * U; Up_new = Up - t; U_new = U + Up_new
        d1U = U50 * (np.abs(t) + np.abs(Up_new)) + dkc * np.abs(U); d2U = U50 * np.abs(U_new)
        t = kc0 * V; t2_ = Vp - t; Vp_new = t2_ - S; V_new = V + Vp_new
        d1V = U50 * (np.abs(t) + np.abs(t2_) + np.abs(Vp_new)) + dkc * np.abs(V)
        d2V = U50 * np.abs(V_new)
        # images of the columns g1 = (cs, sn), g2 = (-sn, cs) of adj(P) under the step matrix
        t = kc0 * cs; y1b = sn - t; y1a = cs + y1b
        e1b = U50 * (np.abs(t) + np.abs(y1b)) + dkc * np.abs(cs); e1a = e1b + U50 * np.abs(y1a)
        t = kc0 * sn; y2b = cs + t; y2a = y2b - sn
        e2b = U50 * (np.abs(t) + np.abs(y2b)) + dkc * np.abs(sn); e2a = e2b + U50 * np.abs(y2a)
        nr = np.sqrt(y1a * y1a + y1b * y1b)
        nr = np.where(nr > 1e-6, nr, 1.0)
        csn = y1a / nr; snn = y1b / nr                             # new frame (any floats do)
        acs = np.abs(csn); asn = np.abs(snn)
        pa = csn * y1a; pb = snn * y1b
        R11 = (np.abs(pa + pb) + 4.0 * U50 * (np.abs(pa) + np.abs(pb)) + acs * e1a + asn * e1b)
        pa = csn * y2a; pb = snn * y2b
        R12 = (np.abs(pa + pb) + 4.0 * U50 * (np.abs(pa) + np.abs(pb)) + acs * e2a + asn * e2b)
        pa = csn * y1b; pb = snn * y1a
        R21 = (np.abs(pa - pb) + 4.0 * U50 * (np.abs(pa) + np.abs(pb)) + acs * e1b + asn * e1a)
        pa = csn * y2b; pb = snn * y2a
        R22 = (np.abs(pa - pb) + 4.0 * U50 * (np.abs(pa) + np.abs(pb)) + acs * e2b + asn * e2a)
        #  e'_{n+1} = e'_n - K0 C e_n - eta,   e_{n+1} = e_n + e'_{n+1} + gam
        eta = (K0 * (EPS_TRIG * (1.0 + Z) + 0.5 * Z * Z) + rK * (EPS_TRIG + Z)
               + U50 * (np.abs(ks) + np.abs(om_new)) + rp * d1U + rK * d1V) * UP + TINY
        gam = (U50 * (np.abs(c_raw) + np.abs(c_new)) + np.abs(kwrap) * TWO_PI_ERR
               + rp * d2U + rK * d2V) * UP + TINY
        t1 = (eta + gam) * UP                                      # |defect of e_{n+1}|
        t2 = eta                                                   # |defect of e'_{n+1}|
        c, om, U, Up, V, Vp = c_new, om_new, U_new, Up_new, V_new, Vp_new
        #  xi_{n+1} = (P_{n+1} M adj(P_n) / D_n) xi_n + P_{n+1} (defects)
        x1n = ((R11 * x1 + R12 * x2) / Dlo * UP + acs * t1 + asn * t2) * UP
        x2n = ((R21 * x1 + R22 * x2) / Dlo * UP + asn * t1 + acs * t2) * UP
        x1, x2 = x1n, x2n
        cs, sn = csn, snn
        Dlo = (cs * cs + sn * sn) * (1.0 - 8.0 * U50)
    return result


def certify(b_num, b_den, log=None):
    """True when the rectangle [0, pi] x [b, 63/64] of (p, K) is covered by verified boxes.

    Boxes are rectangles |p - p0| <= rp, |K - K0| <= rK (shear sg = 0).  A box that is not
    verified is halved in p or in K; each child's radius is enlarged by more than the rounding
    error of its centre, so the two children cover the parent.
    """
    t0 = time.time()
    b_lo = (b_num / b_den) * (1.0 - U50)     # float <= b_num / b_den
    k_hi = KTOP_NUM / KTOP_DEN               # 63/64 is a float
    K0 = np.array([0.5 * (b_lo + k_hi)])
    rK = np.array([(0.5 * (k_hi - b_lo)) * UP + 1e-15])   # [K0 - rK, K0 + rK] contains [b, 63/64]
    p0 = np.array([1.5707963267948966])
    rp = np.array([1.5707963267948966 * UP + 1e-12])      # [p0 - rp, p0 + rp] contains [0, pi]
    ntests = 0; nver = 0; ncert = 0; nbatch = 0
    CH = 60000
    stack = [(p0, rp, K0, rK)]
    while stack:
        p0, rp, K0, rK = stack.pop()
        if p0.shape[0] > CH:
            stack.append(tuple(a[CH:] for a in (p0, rp, K0, rK)))
            p0, rp, K0, rK = (a[:CH] for a in (p0, rp, K0, rK))
        M = p0.shape[0]
        sg = np.zeros(M)
        ntests += M
        mu, N, est, za, zb, zu, zv = scout(p0, rp, K0, rK, sg)
        cand = est < 0.0
        ok = np.zeros(M, dtype=bool)
        if cand.any():
            nver += int(cand.sum())
            ok[cand] = verify(p0[cand], rp[cand], K0[cand], rK[cand], sg[cand], mu[cand], N[cand])
        ncert += int(ok.sum())
        nbatch += 1
        if log is not None and nbatch % 20 == 0:
            log.write("tests %d verifications %d certified %d pending batches %d  t=%.1fs\n"
                      % (ntests, nver, ncert, len(stack), time.time() - t0))
        fail = ~ok
        if not fail.any():
            continue
        # how to cut (heuristic): first-order trouble (est >= 0) compares the linear terms of the
        # quadratic form; second-order trouble compares the orbit deviations
        za = np.where(cand, zu, za)
        zb = np.where(cand, zv, zb)
        p0, rp, K0, rK, za, zb = (a[fail] for a in (p0, rp, K0, rK, za, zb))
        do_k = zb > za
        do_p = ~do_k
        if (rp[do_p] < RP_MIN).any() or (rK[do_k] < RK_MIN).any():
            return False
        out = []
        if do_k.any():
            hk = 0.5 * rK[do_k]
            for sgn in (-1.0, 1.0):
                out.append((p0[do_k], rp[do_k], K0[do_k] + sgn * hk, hk * UP + 1e-15))
        if do_p.any():
            hp = 0.5 * rp[do_p]
            for sgn in (-1.0, 1.0):
                out.append((p0[do_p] + sgn * hp, hp * UP + 1e-13, K0[do_p], rK[do_p]))
        stack.append(tuple(np.concatenate([o[i] for o in out]) for i in range(4)))
    if log is not None:
        log.write("all %d boxes certified (%d tests, %d verifications) in %.1fs\n"
                  % (ncert, ntests, nver, time.time() - t0))
    return True


def main():
    b_num, b_den = B_NUM, B_DEN
    if len(sys.argv) >= 3:
        b_num, b_den = int(sys.argv[1]), int(sys.argv[2])
    with np.errstate(all="ignore"):     # overflow gives inf/nan, which never certifies a box
        ok = certify(b_num, b_den, log=sys.stderr)
    if not ok:
        print("FAILED: the cover was not certified; no interval is claimed")
        sys.exit(1)
    print('{"interval": ["%s", "%d/%d"]}' % (LOWER, b_num, b_den))


if __name__ == "__main__":
    main()

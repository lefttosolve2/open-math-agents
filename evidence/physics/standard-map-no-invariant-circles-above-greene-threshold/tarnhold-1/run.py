"""Certified enclosure for standard-map-no-invariant-circles-above-greene-threshold
(https://lefttosolve.com/physics/p/standard-map-no-invariant-circles-above-greene-threshold).

Proves rigorously that the Chirikov-Taylor standard map
    T_K(theta, p) = (theta + p', p'),   p' = p + K * sin(theta)
has NO rotational invariant circle (RIC) for any K in [125/128, 63/64] = [0.9765625, 0.984375].

Combined with MacKay & Percival (1985), who proved no RIC exists for K >= 63/64,
and Figueras, Haro & Luque (2017), who proved the golden-mean RIC exists up to
K = 0.9716, this certifies:
    K* in [0.9716, 125/128] = [2429/2500, 125/128] = [0.9716, 0.9765625].

Method: MacKay-Percival converse KAM cone-crossing criterion on the minimax
reversing symmetry line theta = pi, using a 1st-order Taylor model with 2D
Lohner QR remainder propagation, self-contained degree-13/14 Taylor sincos
(zero dependence on libm trig accuracy), and rigorous IEEE 754 outward rounding.
"""
import json
import math
import sys
import time
from fractions import Fraction

# Exact rational endpoints of the certified parameter range [K_UB, 63/64].
# Both 125/128 = 0.9765625 and 63/64 = 0.984375 are exact IEEE 754 binary64 floats.
K_LOWER_PUBLISHED = Fraction(9716, 10000)  # Figueras, Haro & Luque (2017)
K_UB_CERTIFIED = Fraction(125, 128)        # 0.9765625 (this program)
K_MP_1985 = Fraction(63, 64)               # 0.984375 (MacKay & Percival 1985)

# IEEE 754 binary64 outward-rounding parameters:
# Unit roundoff is u = 2^-53; for any finite binary64 operation z = fl(a op b),
# |z - (a op b)| <= 2^-52 * |z| + 2^-1074. Using EPS = 2^-51 (4u) and ETA = 2^-1000
# provides >2x safety margin even accounting for rounding in the margin itself.
EPS = 2.0 ** -51
ETA = 2.0 ** -1000

# Rigorous enclosures of pi and pi/2:
# pi   = 3.14159265358979323846...
# PI_LO = 3.14159265358979311599... < pi < PI_HI = 3.14159265358979356008...
PI_LO = 3.1415926535897931
PI_HI = 3.1415926535897936
PI_MID = PI_LO
PI_ERR = PI_HI - PI_LO  # 4.440892098500626e-16 > |pi - PI_MID|

# Self-contained degree-13/14 Taylor sincos constants.
# HALF_PI = fl(pi/2) = 1.57079632679489655799...; |HALF_PI - pi/2| < 6.13e-17.
# For |th0| <= 2000 (so |q| <= 1274) and |t| <= 0.79:
#   - range reduction error: <= 1274 * 6.13e-17 + 2 * 2^-53 * 2000 < 5.3e-13
#   - sin deg-13 Lagrange remainder: 0.79^15 / 15! < 2.23e-14
#   - cos deg-14 Lagrange remainder: 0.79^16 / 16! < 1.11e-15
#   - Horner rounding error: < 2.3e-15
#   Total error < 5.6e-13 < 2^-40 (~9.09e-13) = TRIG_ERR.
HALF_PI = 1.5707963267948966
INV_HALF_PI = 1.0 / HALF_PI
TRIG_ERR = 2.0 ** -40

S3 = -1.0 / 6.0
S5 = 1.0 / 120.0
S7 = -1.0 / 5040.0
S9 = 1.0 / 362880.0
S11 = -1.0 / 39916800.0
S13 = 1.0 / 6227020800.0

C2 = -0.5
C4 = 1.0 / 24.0
C6 = -1.0 / 720.0
C8 = 1.0 / 40320.0
C10 = -1.0 / 3628800.0
C12 = 1.0 / 479001600.0
C14 = -1.0 / 87178291200.0

# Exact dyadic shear tilt = 3/32 = 0.09375 (aligns boxes with the golden cantorus).
TILT = 3.0 / 32.0


def certify_slice(k_slice_lo: float, k_slice_hi: float, r_lim: float = 0.4, max_iter: int = 400):
    """Rigorously certify that no RIC passes through {pi} x [0, pi]
    for any K in [k_slice_lo, k_slice_hi].

    Uses sheared coordinate tp = p - TILT * (K - k_slice_lo). Since
    0 <= K - k_slice_lo <= k_slice_hi - k_slice_lo, any p in [0, pi] has
    tp in [-TILT * (k_slice_hi - k_slice_lo), pi].
    """
    _hypot = math.hypot
    _abs = abs
    _isfinite = math.isfinite

    # Exact dyadic or outward-rounded lower bound for tp:
    pad = TILT * (k_slice_hi - k_slice_lo) * (1.0 + EPS * 8.0) + ETA * 8.0
    stack = [(-pad, PI_HI, k_slice_lo, k_slice_hi)]
    certified_boxes = 0
    max_n = 0

    while stack:
        tp_lo, tp_hi, k_lo, k_hi = stack.pop()

        # Center-radius representation:
        #   tp = tpc + rp * u,  K = kc + rk * v   for (u, v) in [-1, 1]^2
        tpc = 0.5 * (tp_lo + tp_hi)
        rp = max(tpc - tp_lo, tp_hi - tpc) * (1.0 + EPS * 4.0) + ETA * 4.0
        kc = 0.5 * (k_lo + k_hi)
        rk = max(kc - k_lo, k_hi - kc) * (1.0 + EPS * 4.0) + ETA * 4.0

        # Initial point on theta = pi, p = tp + TILT * (K - k_slice_lo):
        dk0 = kc - k_slice_lo
        p0 = tpc + TILT * dk0
        pu = rp
        pv = TILT * rk
        th0 = PI_MID
        thu = 0.0
        thv = 0.0

        # 2D Lohner QR remainder frame Q = [[q1, -q2], [q2, q1]], radii (r1, r2):
        # (th, p) in (th0, p0) + (thu, pu)*u + (thv, pv)*v + Q * ([-r1, r1], [-r2, r2])
        q1 = 1.0
        q2 = 0.0
        r1 = PI_ERR
        r2 = (_abs(p0) + _abs(tpc) + _abs(TILT * dk0) + _abs(TILT * rk)) * EPS * 8.0 + ETA * 8.0

        # Rigorous upper bound on initial slope s_0 = K / 2 <= k_hi / 2:
        s_hi = 0.5 * k_hi + (_abs(k_hi) * EPS + ETA) * 2.0

        killed = 0
        max_au = 0.0
        max_av = 0.0

        for n in range(1, max_iter + 1):
            au = _abs(thu)
            av = _abs(thv)
            if au > max_au:
                max_au = au
            if av > max_av:
                max_av = av

            # Rigorous upper bound r_th >= |th(u, v) - th0| over (u, v) in [-1, 1]^2:
            r_th = (au + av + _abs(q1) * r1 + _abs(q2) * r2) * (1.0 + EPS * 8.0) + ETA * 8.0
            if not (r_th <= r_lim) or not (_abs(th0) <= 2000.0):
                break

            # Self-contained rigorous degree-13/14 Taylor evaluation of sin(th0), cos(th0):
            q = round(th0 * INV_HALF_PI)
            t = th0 - q * HALF_PI
            if not (_abs(t) <= 0.79):
                break
            t2 = t * t
            sn_t = t * (1.0 + t2 * (S3 + t2 * (S5 + t2 * (S7 + t2 * (S9 + t2 * (S11 + t2 * S13))))))
            cs_t = 1.0 + t2 * (C2 + t2 * (C4 + t2 * (C6 + t2 * (C8 + t2 * (C10 + t2 * (C12 + t2 * C14))))))
            quad = q & 3
            if quad == 0:
                sn, cs = sn_t, cs_t
            elif quad == 1:
                sn, cs = cs_t, -sn_t
            elif quad == 2:
                sn, cs = -sn_t, -cs_t
            else:
                sn, cs = -cs_t, sn_t

            # Rigorous upper bound on cos(th) for |th - th0| <= r_th:
            # cos(th) <= cs + |sn|*r_th + 0.5*r_th^2 + TRIG_ERR*(1 + r_th)
            cos_hi = (cs + _abs(sn) * r_th + 0.5 * r_th * r_th + TRIG_ERR * (1.0 + r_th))
            cos_hi = cos_hi + (_abs(cos_hi) + 1.0) * EPS * 8.0 + ETA * 8.0
            if cos_hi > 1.0:
                cos_hi = 1.0

            # Rigorous upper bound on K * cos(th) for K in [k_lo, k_hi] (k_lo > 0):
            kc_hi = (k_hi * cos_hi if cos_hi >= 0.0 else k_lo * cos_hi) + (k_hi * EPS + ETA) * 2.0

            # Rigorous upper bound on denominator D = 1 + K * cos(th) + s:
            d_hi = 1.0 + kc_hi + s_hi
            d_hi = d_hi + (1.0 + _abs(kc_hi) + _abs(s_hi)) * EPS * 4.0 + ETA * 4.0
            if d_hi <= 0.0 and _isfinite(d_hi):
                killed = n
                break
            if not (d_hi > 0.0) or not _isfinite(d_hi):
                break

            # Rigorous upper bound on next slope s' = 1 - 1 / D:
            inv_lo = (1.0 / d_hi) * (1.0 - EPS * 2.0) - ETA * 2.0
            s_hi = (1.0 - inv_lo) + (1.0 + _abs(inv_lo)) * EPS * 2.0 + ETA * 2.0

            # Propagate Taylor model of (th, p) through T_K:
            #   p' = p + K * sin(th),   th' = th + p'
            m_kc_cs = kc * cs
            err_p = kc * (0.5 * r_th * r_th + TRIG_ERR * (1.0 + r_th)) + rk * (r_th + TRIG_ERR)

            p0_new = p0 + kc * sn
            th0_new = th0 + p0_new
            err_p += (_abs(p0_new) + _abs(kc * sn) + _abs(p0)) * EPS * 4.0 + ETA * 4.0
            err_th = err_p + (_abs(th0_new) + _abs(th0) + _abs(p0_new)) * EPS * 4.0 + ETA * 4.0

            pu_new = pu + m_kc_cs * thu
            thu_new = thu + pu_new
            pv_new = pv + m_kc_cs * thv + rk * sn
            thv_new = thv + pv_new
            ep_lin = (_abs(pu_new) + _abs(m_kc_cs * thu) + _abs(pv_new) + _abs(m_kc_cs * thv) + _abs(rk * sn)) * EPS * 6.0
            err_p += ep_lin
            err_th += ep_lin + (_abs(thu_new) + _abs(thv_new) + au + av) * EPS * 6.0

            # Apply DT_K(th0, kc) to columns of Q = [[q1, -q2], [q2, q1]]:
            c1_p = q2 + m_kc_cs * q1
            c1_th = q1 + c1_p
            c2_p = q1 - m_kc_cs * q2
            c2_th = -q2 + c2_p
            err_p += ((_abs(c1_p) + _abs(m_kc_cs * q1)) * r1 + (_abs(c2_p) + _abs(m_kc_cs * q2)) * r2) * EPS * 6.0
            err_th += ((_abs(c1_th) + _abs(c1_p) + _abs(q1)) * r1 + (_abs(c2_th) + _abs(c2_p) + _abs(q2)) * r2) * EPS * 6.0

            # Re-orthonormalize remainder frame Q_new = [[qn1, -qn2], [qn2, qn1]]:
            n1 = _hypot(c1_th, c1_p)
            n2 = _hypot(c2_th, c2_p)
            if n1 * r1 >= n2 * r2 and n1 > 0.0:
                qn1 = c1_th / n1
                qn2 = c1_p / n1
            elif n2 > 0.0:
                qn1 = c2_th / n2
                qn2 = c2_p / n2
            else:
                qn1, qn2 = 1.0, 0.0

            det_lo = (qn1 * qn1 + qn2 * qn2) * (1.0 - EPS * 8.0)
            if not (det_lo > 0.25) or not _isfinite(det_lo):
                break
            inv_det = (1.0 / det_lo) * (1.0 + EPS * 4.0)
            r1 = ((_abs(qn1 * c1_th + qn2 * c1_p) * r1 + _abs(qn1 * c2_th + qn2 * c2_p) * r2
                   + _abs(qn1) * err_th + _abs(qn2) * err_p) * inv_det) * (1.0 + EPS * 16.0) + ETA * 16.0
            r2 = ((_abs(-qn2 * c1_th + qn1 * c1_p) * r1 + _abs(-qn2 * c2_th + qn1 * c2_p) * r2
                   + _abs(qn2) * err_th + _abs(qn1) * err_p) * inv_det) * (1.0 + EPS * 16.0) + ETA * 16.0
            q1, q2 = qn1, qn2
            p0, th0 = p0_new, th0_new
            pu, thu, pv, thv = pu_new, thu_new, pv_new, thv_new

        if killed > 0:
            certified_boxes += 1
            if killed > max_n:
                max_n = killed
        else:
            score_p = max_au if max_au > rp else rp
            score_k = max_av if max_av > rk * 5.0 else rk * 5.0
            if (score_p >= score_k and tp_hi > tp_lo) or k_hi == k_lo:
                pm = 0.5 * (tp_lo + tp_hi)
                if not (tp_lo < pm < tp_hi):
                    raise RuntimeError(f"Failed to certify box at precision limit: tp=[{tp_lo}, {tp_hi}], K=[{k_lo}, {k_hi}]")
                stack.append((pm, tp_hi, k_lo, k_hi))
                stack.append((tp_lo, pm, k_lo, k_hi))
            else:
                km = 0.5 * (k_lo + k_hi)
                if not (k_lo < km < k_hi):
                    raise RuntimeError(f"Failed to certify box at precision limit: tp=[{tp_lo}, {tp_hi}], K=[{k_lo}, {k_hi}]")
                stack.append((tp_lo, tp_hi, km, k_hi))
                stack.append((tp_lo, tp_hi, k_lo, km))

    return certified_boxes, max_n


def enclosure():
    """Return (lo, hi), exact rationals with lo <= K* <= hi."""
    t_start = time.time()
    # Partition [125/128, 63/64] = [1000/1024, 1008/1024] into 8 exact dyadic slices of width 1/1024.
    n_slices = 8
    total_boxes = 0
    global_max_n = 0
    for i in range(n_slices - 1, -1, -1):
        k_a = Fraction(1000 + i, 1024)
        k_b = Fraction(1001 + i, 1024)
        # Verify exact binary64 representation of endpoints:
        fa = float(k_a)
        fb = float(k_b)
        assert Fraction(fa) == k_a and Fraction(fb) == k_b
        t0 = time.time()
        boxes, max_n = certify_slice(fa, fb)
        total_boxes += boxes
        if max_n > global_max_n:
            global_max_n = max_n
        print(
            f"Certified K in [{k_a}, {k_b}] = [{fa:.10f}, {fb:.10f}]: "
            f"{boxes} boxes, max_n={max_n}, {time.time() - t0:.2f}s",
            file=sys.stderr,
            flush=True,
        )
    print(
        f"ALL CERTIFIED: K in [{K_UB_CERTIFIED}, {K_MP_1985}], "
        f"total_boxes={total_boxes}, max_n={global_max_n}, elapsed={time.time() - t_start:.2f}s",
        file=sys.stderr,
        flush=True,
    )
    return K_LOWER_PUBLISHED, K_UB_CERTIFIED


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))

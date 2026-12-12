#!/usr/bin/env python3
"""Certified upper bound Z_c <= 0.9110283 for the critical nuclear charge of a two-electron atom.

Method:
  Rayleigh-Ritz variational principle on H^1(R^6) for
    H_Z = -1/2 Delta_1 - 1/2 Delta_2 - Z/r_1 - Z/r_2 + 1/r_12
  with a 140-term symmetrized exponentially correlated (Korobov) trial wavefunction:
    psi(r_1, r_2, r_12) = sum_{k=1}^{140} w_k * (exp(-a_k r_1 - b_k r_2 - c_k r_12)
                                               + exp(-b_k r_1 - a_k r_2 - c_k r_12)),
  where a_k, b_k, c_k in Q (common denominator 10000) satisfy a_k + b_k > 0, b_k + c_k > 0,
  c_k + a_k > 0, ensuring every basis function belongs to H^1(R^6) (the form domain of H_Z)
  and all perimetric integrals converge absolutely.

  In perimetric coordinates u_1 = r_2 + r_12 - r_1, u_2 = r_12 + r_1 - r_2, u_3 = r_1 + r_2 - r_12
  on (0, inf)^3, all matrix elements <phi_i, phi_j> and <phi_i, H_Z phi_j> (up to the common
  positive factor 8*pi^2) are exact rational functions of P = B + C, Q = C + A, R = A + B
  (where A = a_i + a_j, B = b_i + b_j, C = c_i + c_j). We evaluate the quadratic forms
  <psi, psi> and <psi, (H_Z + Z^2/2) psi> in 50-digit rigorous interval arithmetic (mpmath.iv)
  and certify <psi, psi> > 0 and <psi, (H_Z + Z^2/2) psi> < 0 at Z = 9110283/10000000 = 0.9110283,
  proving inf sigma(H_Z) < -Z^2/2 and hence Z_c <= 0.9110283.
  Combined with Lieb's lower bound Z_c >= 1/2, this certifies Z_c in [1/2, 0.9110283].
"""
import json
import sys
import mpmath

Z_NUM = 9110283
Z_DEN = 10000000
EXP_DEN = 10000

# 140-term rational basis: (a_num, b_num, c_num, w_int)
BASIS = [
    (9107, 111, -2, -112764),
    (9021, 33, 73, -28895),
    (9143, 62, 27, -73162),
    (8971, 51, 18, 1775),
    (9007, 147, 47, -844441),
    (9249, 59, 113, -545900),
    (9199, 77, 58, 768362),
    (9356, 56, 40, 62981),
    (9220, 142, 60, -1251242),
    (9291, 43, 117, 140850),
    (9069, 51, 53, 156839),
    (9054, 19, 26, -1254),
    (9247, 94, 37, -1542826),
    (9146, 130, 86, 2229992),
    (9253, 128, 13, 1369493),
    (9067, 86, -23, 9459),
    (10359, 226, 62, 1420735),
    (10021, 163, 475, -37104266),
    (10761, 611, 238, -20655075),
    (9977, 173, 202, -4767635),
    (10270, 246, 366, -24187790),
    (9040, 132, -118, -10),
    (8887, 531, 447, -151006388),
    (9810, 742, 364, -82486166),
    (9211, 765, 481, 160305987),
    (9689, 601, -51, 18958498),
    (8644, 249, 467, -20632260),
    (8676, 409, 336, 65909543),
    (9784, 383, 406, 148582148),
    (10032, 466, 297, -39832947),
    (9172, 576, 119, 94277100),
    (9388, 499, 141, -185751476),
    (10682, 234, 364, 24238017),
    (10452, 482, -62, 14893857),
    (8700, 542, 562, 62352585),
    (10624, 415, 537, -40014963),
    (8425, 800, -137, -3495486),
    (9903, 297, 239, 68604121),
    (9858, 307, -34, -89058),
    (8291, 129, -106, 2),
    (10400, 464, 22, -54443130),
    (8386, 611, 351, -19413905),
    (10049, 571, 31, 43883475),
    (10189, 343, -89, -895811),
    (8514, 2383, 90, 198347686),
    (7748, 2729, 1067, -412520508),
    (9675, 2406, -209, 230893524),
    (7795, 1412, 2161, 64045387),
    (8607, 2248, -673, 20980760),
    (12111, 2415, 140, -120986295),
    (11807, 1912, 1649, 82907422),
    (7696, 739, 905, 5456246),
    (12778, 1396, 857, -37166991),
    (7551, 1383, 1505, -26903437),
    (11518, 700, -100, 2215331),
    (11676, 1847, 1941, 50705127),
    (8027, 2325, 1729, 283677315),
    (7070, 2132, -737, -895715),
    (8806, 1270, 443, -109948878),
    (13234, 2238, -630, -12755367),
    (7355, 2536, 1943, -1534478277),
    (10667, 2164, -687, 14007092),
    (10173, 1122, 329, -114284246),
    (12370, 1911, 2042, 451868745),
    (10760, 2029, 1500, -662470037),
    (11843, 1478, 1656, 592437001),
    (9117, 2757, -443, -373266555),
    (9085, 866, 1105, -24151725),
    (11744, 805, 400, 9788520),
    (10596, 2574, 391, -107492284),
    (12140, 1173, 1078, 76191866),
    (9877, 1602, -489, -17297846),
    (10306, 1362, 1592, 227258565),
    (13428, 2952, 1418, 389452742),
    (12742, 1371, 1941, -1070624768),
    (8248, 1621, 210, 6605082),
    (12947, 1201, 2126, 474402800),
    (7338, 2612, 1788, 1579881980),
    (10921, 852, 2146, -167325478),
    (10697, 922, 251, 94913014),
    (16897, 8039, 5011, 696669526),
    (14486, 4739, 3768, 1397903800),
    (16922, 6197, 4248, -5902908200),
    (12503, 5913, -849, 157686037),
    (12931, 3888, 3078, -779522257),
    (6506, 6621, 1428, -267116317),
    (16626, 7613, 1501, -3079881117),
    (8193, 6862, 3298, 10000000000),
    (16306, 4370, -482, 247221496),
    (5866, 6637, 4761, -105708762),
    (11972, 7162, 4428, -5031268584),
    (11224, 5945, -1482, 30359365),
    (15322, 2986, 1631, -407865003),
    (12567, 4786, -833, -75320735),
    (14658, 4844, -1573, 122099801),
    (9895, 3160, -590, 106826161),
    (9978, 6235, 2116, -1522419714),
    (14908, 7568, -754, -57611681),
    (12984, 7159, 5399, 3125017869),
    (15907, 5009, -1325, -310838429),
    (11976, 7617, 975, 182539473),
    (12891, 8483, 4997, -2416616469),
    (6952, 7608, 3444, -7664319329),
    (5860, 4991, 3613, 30398884),
    (9614, 7132, -1794, -46246113),
    (6514, 7532, 1822, -1093413468),
    (8261, 6190, -139, -448206824),
    (14853, 3106, -376, 44258475),
    (14593, 4781, 1109, -269325161),
    (7478, 4714, 4319, 368291380),
    (16910, 2905, 1951, 104620210),
    (7788, 5855, 1307, 1735442307),
    (15212, 7063, 2386, 5347630433),
    (15783, 6529, 5188, 1687966160),
    (14376, 9854, 4216, 1126544884),
    (12288, 15202, 2416, -1021921666),
    (17242, 16799, 3567, 95043281),
    (12238, 14644, 7669, 77689276),
    (14275, 8738, 2222, 1280193652),
    (23354, 13081, -275, -593024683),
    (22475, 13672, 180, 1109361684),
    (11637, 10513, 3585, 835515866),
    (24841, 17602, -2558, 50549981),
    (11086, 6939, 6749, -92701995),
    (21373, 6525, 6507, -56000396),
    (21702, 16361, 9215, -85696761),
    (12072, 8444, 2375, -2285535327),
    (9484, 10777, -1515, 100290875),
    (13938, 9358, -2453, -138495141),
    (25433, 18188, -441, 81878845),
    (9970, 9266, 4522, 1647011180),
    (18548, 10594, -64, 88917162),
    (17169, 8170, -1700, 297458721),
    (22830, 15995, -384, -600636303),
    (18534, 6068, 3882, 2132891001),
    (21279, 6390, -1400, -14624546),
    (14065, 16961, 8768, 584662562),
    (13894, 9781, 9387, -171375016),
    (20764, 12849, 457, 309063423),
    (17675, 12166, 6977, -875907782),
]


def main():
    # 1. Exact integer check of H^1(R^6) / perimetric convergence conditions
    for idx, (a, b, c, _w) in enumerate(BASIS):
        if not (a + b > 0 and b + c > 0 and c + a > 0):
            raise AssertionError(f"Basis term {idx} fails perimetric decay condition")

    # 2. Rigorous 50-digit interval arithmetic evaluation of <psi, psi> and <psi, H_Z psi>
    iv = mpmath.iv
    iv.dps = 50
    Z_iv = iv.mpf(Z_NUM) / iv.mpf(Z_DEN)
    den_iv = iv.mpf(EXP_DEN)

    n = len(BASIS)
    exps_iv = [
        (iv.mpf(a) / den_iv, iv.mpf(b) / den_iv, iv.mpf(c) / den_iv)
        for a, b, c, _ in BASIS
    ]
    w_iv = [iv.mpf(w) for _, _, _, w in BASIS]

    S_tot = iv.mpf(0)
    H_tot = iv.mpf(0)
    one = iv.mpf(1)
    two = iv.mpf(2)
    four = iv.mpf(4)
    eight = iv.mpf(8)

    for i in range(n):
        a1, b1, c1 = exps_iv[i]
        wi = w_iv[i]
        for j in range(i, n):
            mult = one if i == j else two
            wij = mult * wi * w_iv[j]
            ej = exps_iv[j]
            for swap in (False, True):
                if not swap:
                    a2, b2, c2 = ej
                else:
                    a2, b2, c2 = ej[1], ej[0], ej[2]
                A = a1 + a2
                B = b1 + b2
                C = c1 + c2
                P = B + C
                Q = C + A
                R = A + B
                invP = one / P
                invQ = one / Q
                invR = one / R
                invP2 = invP * invP
                invQ2 = invQ * invQ
                invR2 = invR * invR
                PQR = invP * invQ * invR

                I111 = four * PQR * (
                    invP2 * invQ + invP2 * invR
                    + invQ2 * invP + invQ2 * invR
                    + invR2 * invP + invR2 * invQ + PQR
                )
                I011 = two * PQR * (two * invP2 + invP * invQ + invP * invR + invQ * invR)
                I101 = two * PQR * (two * invQ2 + invQ * invP + invQ * invR + invP * invR)
                I110 = two * PQR * (two * invR2 + invR * invP + invR * invQ + invP * invQ)

                K1 = eight * PQR * (
                    invQ2 * invP + invQ2 * invR + invQ * invP2
                    + PQR + invQ * invR2 - invP2 * invR - invP * invR2
                )
                K2 = eight * PQR * (
                    invP2 * invQ + invP2 * invR + invP * invQ2
                    + PQR + invP * invR2 - invQ2 * invR - invQ * invR2
                )

                T_p = (
                    (a1 * a2 + b1 * b2 + two * c1 * c2) * I111 / two
                    + (a1 * c2 + a2 * c1) * K1 / four
                    + (b1 * c2 + b2 * c1) * K2 / four
                )
                H_p = T_p - Z_iv * (I011 + I101) + I110

                S_tot += wij * I111
                H_tot += wij * H_p

    # 3. Rigorous certification of <psi, psi> > 0 and <psi, (H_Z + Z^2/2) psi> < 0
    margin_iv = H_tot + (Z_iv * Z_iv / two) * S_tot
    E_iv = H_tot / S_tot

    if not (S_tot.a > 0):
        raise AssertionError(f"Norm lower bound not positive: {S_tot}")
    if not (margin_iv.b < 0):
        raise AssertionError(f"Binding margin upper bound not negative: {margin_iv}")

    print(f"Certified at Z = {Z_NUM}/{Z_DEN} (0.9110283):", file=sys.stderr)
    print(f"  <psi, psi>/(8*pi^2) in [{S_tot.a}, {S_tot.b}]", file=sys.stderr)
    print(f"  Rayleigh quotient E in [{E_iv.a}, {E_iv.b}]", file=sys.stderr)
    print(f"  Threshold -Z^2/2     = {- (Z_NUM / Z_DEN)**2 / 2:.15f}", file=sys.stderr)
    print(f"  Margin <psi,(H+Z^2/2)psi>/(8*pi^2) in [{margin_iv.a}, {margin_iv.b}] < 0", file=sys.stderr)

    print(json.dumps({"interval": ["1/2", "0.9110283"]}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact rational Rayleigh-Ritz upper-bound certificate for the two-electron critical charge Z_c.

Proves Z_c <= 91103/100000 = 0.91103 (beating the 0.9111 progress threshold) in 100% exact
rational arithmetic (fractions.Fraction) using a 105-term multi-scale Pekeris perimetric
trial wavefunction Psi(u, v, w) on [0, inf)^3. Combined with Lieb's rigorous lower bound
Z_c >= 1/2 (from N < 2Z + 1 at N = 2), this certifies Z_c in [1/2, 91103/100000].
"""

from fractions import Fraction
import json
import math

Z_TARGET = Fraction(91103, 100000)

EXPONENT_PAIRS = (
    (Fraction(91, 100), Fraction(14, 100)),
    (Fraction(91, 100), Fraction(32, 100)),
    (Fraction(95, 100), Fraction(60, 100)),
)

WEIGHTS = (
    609060072211851520, 184400845237934944, -3366624829916480, -11183426887733, 90024380365,
    303164005509868480, -33268141603361700, 251047395464562, 1803219366, 10079251232602248,
    -199316338072108, 85550988409, 121942647806548, -1333241677915, 336864895190,
    28857074834940508, -5667677848189230, 63297766282253, 217772853936, -7416273988593246,
    639336440013337, -1280971396513, -206447943388786, 1924062003542, -1695629052525,
    -1197105468069412, 61167051945061, -368909474158, 62127880746163, -3178783781414,
    1116063911538, 12966918048928, -246388655661, -177761642908, -50215141264,
    -587714073462270720, -228382109676807520, 45802511492342744, -4091972162564644, 48654829236667,
    -381565541730292288, 830472403045095424, -51751934316443048, 1142664012040087, -307155806013322560,
    10454127299570642, -111836730019164, 3910507458664184, -143508246731181, -12990841154857,
    -136396363297176688, -102689183614973648, 1498388448967393, -57601904739210, -74902335689624144,
    -36408379031203000, 1662538838409772, 14641797461376752, -436107917751604, -141823516985538,
    -1696519334662635, 3104431288431453, -163513005489622, 2223106815461483, 527008804097983,
    -265332863762336, -134571417254755, -73525374706760, -59145732543553, -3222408498226,
    -589235528758613120, 36013219687338948, -81121253070871280, -4256371216065494, -457370724771843,
    -153427633405000256, -1000000000000000000, -63315862937109224, -4250241526128770, 292535028459405440,
    5977686744851459, 1411685747616793, 4401341696694756, -423087176042497, -125143304466126,
    92618028560707616, 234531637107526304, -4880186471655332, -341464890939943, 113971630388906544,
    -32331202301704968, -9001627287063059, 23540501003740700, 3306561443653242, -104573595927582,
    -37483297389884440, -7841700924487558, 943288045103743, 697271079361906, -4394212692465739,
    1694302859482106, 2401205987115776, 832398042877764, 465021293843078, -88966868017797,
)

FACTORIALS = tuple(Fraction(math.factorial(k), 1) for k in range(16))
P_FU2 = ((1, 2, 1, 0), (1, 1, 2, 0), (2, 1, 1, 1), (1, 2, 0, 1), (1, 1, 0, 2))
P_FV2 = ((1, 1, 2, 0), (1, 2, 1, 0), (2, 1, 1, 1), (1, 0, 2, 1), (1, 0, 1, 2))
P_UW = ((1, 2, 0, 1), (1, 1, 0, 2))
P_VW = ((1, 0, 2, 1), (1, 0, 1, 2))


def build_basis():
    basis = []
    for alpha, beta in EXPONENT_PAIRS:
        a, b, g = beta, alpha, alpha + beta
        for l in range(5):
            for m in range(5):
                for n in range(5):
                    if l + m + n <= 4:
                        basis.append((l, m, n, a, b, g))
    return basis


def perimetric_pair_integrals(l1, m1, n1, a1, b1, g1, l2, m2, n2, a2, b2, g2, z_charge):
    """Exact rational matrix elements <phi_1 | H_Z | phi_2> and <phi_1 | phi_2> (up to pi^2/8).

    In Pekeris perimetric coordinates u = r2 + r12 - r1 >= 0, v = r1 + r12 - r2 >= 0,
    w = r1 + r2 - r12 >= 0:
      r1 = (v + w)/2, r2 = (u + w)/2, r12 = (u + v)/2,
      8 r1 r2 r12 = (u + v)(v + w)(u + w).
    Rescaling both <Psi|H_Z|Psi> and <Psi|Psi> by identical positive constant 8 / (2 pi^2) > 0:
      S_scaled(phi_1, phi_2) = int_{[0,inf)^3} (u+v)(v+w)(u+w) phi_1 phi_2 du dv dw,
      V_scaled(phi_1, phi_2) = int_{[0,inf)^3} [-2 Z (u+w)(u+v) - 2 Z (v+w)(u+v) + 2 (v+w)(u+w)] phi_1 phi_2,
      T_scaled(phi_1, phi_2) = 2 int_{[0,inf)^3} [
          u (v+w)(u+v+w) (d_u phi_1)(d_u phi_2)
        + v (u+w)(u+v+w) (d_v phi_1)(d_v phi_2)
        + u w (u+w) (d_u phi_1 - d_w phi_1)(d_u phi_2 - d_w phi_2)
        + v w (v+w) (d_v phi_1 - d_w phi_1)(d_v phi_2 - d_w phi_2)
      ] du dv dw.
    """
    half = Fraction(1, 2)
    zero = Fraction(0)
    cap_a = (a1 + a2) * half
    cap_b = (b1 + b2) * half
    cap_g = (g1 + g2) * half
    cap_l, cap_m, cap_n = l1 + l2, m1 + m2, n1 + n2

    pow_a = [Fraction(1)]
    pow_b = [Fraction(1)]
    pow_g = [Fraction(1)]
    for _ in range(cap_l + 4):
        pow_a.append(pow_a[-1] * cap_a)
    for _ in range(cap_m + 4):
        pow_b.append(pow_b[-1] * cap_b)
    for _ in range(cap_n + 4):
        pow_g.append(pow_g[-1] * cap_g)

    cache = {}

    def j_int(du, dv, dw):
        ku, kv, kw = cap_l + du, cap_m + dv, cap_n + dw
        if ku < 0 or kv < 0 or kw < 0:
            return zero
        key = (ku, kv, kw)
        val = cache.get(key)
        if val is None:
            val = (FACTORIALS[ku] * FACTORIALS[kv] * FACTORIALS[kw]) / (
                pow_a[ku + 1] * pow_b[kv + 1] * pow_g[kw + 1]
            )
            cache[key] = val
        return val

    s_val = (
        j_int(2, 1, 0) + j_int(2, 0, 1) + j_int(1, 2, 0) + j_int(0, 2, 1)
        + j_int(1, 0, 2) + j_int(0, 1, 2) + 2 * j_int(1, 1, 1)
    )
    sum_200 = j_int(2, 0, 0) + j_int(1, 1, 0) + j_int(1, 0, 1) + j_int(0, 1, 1)
    sum_020 = j_int(0, 2, 0) + j_int(1, 1, 0) + j_int(0, 1, 1) + j_int(1, 0, 1)
    sum_002 = j_int(0, 0, 2) + j_int(0, 1, 1) + j_int(1, 0, 1) + j_int(1, 1, 0)
    v_val = -2 * z_charge * (sum_200 + sum_020) + 2 * sum_002

    lmn1 = (l1, m1, n1)
    abg1 = (a1, b1, g1)
    lmn2 = (l2, m2, n2)
    abg2 = (a2, b2, g2)

    deriv1 = []
    deriv2 = []
    for p in range(3):
        t1 = [(-abg1[p] * half, (0, 0, 0))]
        if lmn1[p] > 0:
            d = [0, 0, 0]
            d[p] = -1
            t1.append((Fraction(lmn1[p]), tuple(d)))
        deriv1.append(t1)

        t2 = [(-abg2[p] * half, (0, 0, 0))]
        if lmn2[p] > 0:
            d = [0, 0, 0]
            d[p] = -1
            t2.append((Fraction(lmn2[p]), tuple(d)))
        deriv2.append(t2)

    def poly_jj(p1, q2, poly_terms):
        acc = zero
        for c1, d1 in deriv1[p1]:
            for c2, d2 in deriv2[q2]:
                c12 = c1 * c2
                su, sv, sw = d1[0] + d2[0], d1[1] + d2[1], d1[2] + d2[2]
                sub = zero
                for coeff, cu, cv, cw in poly_terms:
                    sub += coeff * j_int(cu + su, cv + sv, cw + sw)
                acc += c12 * sub
        return acc

    t_val = 2 * (
        poly_jj(0, 0, P_FU2)
        + poly_jj(1, 1, P_FV2)
        + poly_jj(0, 0, P_UW) - poly_jj(0, 2, P_UW) - poly_jj(2, 0, P_UW) + poly_jj(2, 2, P_UW)
        + poly_jj(1, 1, P_VW) - poly_jj(1, 2, P_VW) - poly_jj(2, 1, P_VW) + poly_jj(2, 2, P_VW)
    )
    return t_val + v_val, s_val


def main():
    basis = build_basis()
    assert len(basis) == len(WEIGHTS) == 105

    threshold_shift = (Z_TARGET * Z_TARGET) / Fraction(2)
    shifted_energy_num = Fraction(0)
    norm_den = Fraction(0)

    for i, (l1, m1, n1, a1, b1, g1) in enumerate(basis):
        ci = WEIGHTS[i]
        if ci == 0:
            continue
        for j in range(i, len(basis)):
            cj = WEIGHTS[j]
            if cj == 0:
                continue
            l2, m2, n2, a2, b2, g2 = basis[j]
            # Symmetrized singlet basis Phi_i(u,v,w) = phi_i(u,v,w) + phi_i(v,u,w):
            # <Phi_i | O | Phi_j> = 2 * (<phi_i | O | phi_j> + <phi_i | O | tilde phi_j>)
            h1, s1 = perimetric_pair_integrals(l1, m1, n1, a1, b1, g1, l2, m2, n2, a2, b2, g2, Z_TARGET)
            h2, s2 = perimetric_pair_integrals(l1, m1, n1, a1, b1, g1, m2, l2, n2, b2, a2, g2, Z_TARGET)
            h_ij = 2 * (h1 + h2)
            s_ij = 2 * (s1 + s2)
            pair_weight = (2 if j > i else 1) * ci * cj
            shifted_energy_num += pair_weight * (h_ij + threshold_shift * s_ij)
            norm_den += pair_weight * s_ij

    if not (norm_den > 0):
        raise RuntimeError("Trial state norm is not strictly positive.")
    if not (shifted_energy_num < 0):
        raise RuntimeError("Trial state failed to dip below the one-electron threshold -Z^2/2.")

    # Exact verification passed: <Psi | H_Z | Psi> / <Psi | Psi> < -Z^2 / 2 at Z = 91103/100000,
    # proving inf sigma(H_Z) < -Z^2 / 2 and hence Z_c <= 91103/100000.
    # Lower bound Z_c >= 1/2 is Lieb's exact bound N < 2Z + 1 at N = 2.
    result = {"interval": ["1/2", f"{Z_TARGET.numerator}/{Z_TARGET.denominator}"]}
    print(json.dumps(result))


if __name__ == "__main__":
    main()

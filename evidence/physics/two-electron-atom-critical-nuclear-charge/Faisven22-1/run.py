"""Exact rational variational certification for the critical nuclear charge Z_c
of a two-electron atom (infinite nuclear mass, non-relativistic Schrodinger operator).

Proves rigorously that Z_c <= 455514277/500000000 (= 0.911028554) by constructing an
explicit symmetric 169-term split-exponent Hylleraas trial wavefunction psi(r1, r2, u)
with integer coefficients and evaluating the exact expectation values

    <psi | H(Z) + Z^2/2 | psi> = T - Z * Vn + Ve + (Z^2 / 2) * S

using 100% exact rational arithmetic (Python stdlib fractions.Fraction, zero floats).
Because the essential spectrum of H(Z) starts at the one-electron threshold -Z^2/2
(HVZ theorem), <psi | H(Z) | psi> / <psi | psi> < -Z^2/2 at Z = Z_hi proves by the
Rayleigh-Ritz min-max principle that H(Z_hi) has a discrete bound state below the
ionization threshold, and by monotonicity of Z -> E_0(Z) + Z^2/2 that Z_c <= Z_hi.

Combined with Lieb's rigorous lower bound Z_c > 1/2 (E. H. Lieb, Phys. Rev. A 29,
3018 (1984)), this certifies Z_c in [1/2, 455514277/500000000].
"""

import json
import math
from collections import defaultdict
from fractions import Fraction

Z_LO = Fraction(1, 2)
Z_HI = Fraction(455514277, 500000000)

# Exponent denominator D = 100; all shell exponents (a, b) are integer multiples of 1/D.
D = 100

# 3-shell split-exponent Hylleraas basis: (a_num, b_num, max_deg, symmetric_ij)
# Basis element for (a, b, i, j, k) is symmetrized:
#   phi(r1, r2, u) = r1^i r2^j u^k exp(-a*r1 - b*r2) + r1^j r2^i u^k exp(-b*r1 - a*r2)
# where u = |x1 - x2|.
SHELLS = [
    (91, 5, 4, False),   # a = 91/100, b = 1/20, deg <= 4 (35 terms)
    (91, 25, 6, False),  # a = 91/100, b = 1/4,  deg <= 6 (84 terms)
    (80, 80, 6, True),   # a = 4/5,    b = 4/5,  deg <= 6, i <= j (50 terms)
]

COEFFS = [
    -741289976720649876551, 12149583787389700844, 10757997660822295041,
    8885322494732737635, 49756576526064372, -436606531090497260,
    109976890109194027, 225920270320102655, -469283717582031479,
    140100025234570825, -37169152664944884, 113929215907783672,
    -113337470024171681, 38049662194096823, -110090374003535858,
    218575757206432971, -106289608035161931, -45786764740610260,
    40948742393616822, 46416963782416497, 966919879116196,
    -3623681232271961, 5041514771568392, -3088208909869661,
    700528214780288, 4207221746647062, -11742875118330532,
    10851208503624322, -3322022210395142, 4737676067395426,
    -8878568360959009, 4173524768228447, -1403018688037009,
    1041792079645600, -2159492942213759, 995195023619275101239326,
    37291304465420455839671, -222916389410450749839665, 44443558623087793945894,
    822155158563473679430, -8125246427559846186176, 22108311184350696480614,
    1282466763683489712594, -8473133500836390266914, -471089173774291420596,
    -3913630941799770444, -118010500297534575853, 707219552075837565304,
    -1232385496165434174670, -46350900063236220304, -81548108112118210286,
    603753114187290534399, -113232369411978651005, 202378817124085038257,
    22686307147584155521, -775242116064250290, 4329236660626966844,
    -782455162428682579, -24972556429859137184, 38634521831299786189,
    -5498383910161801690, 26234662448762573206, -27624847593865172520,
    -9228613800280322650, -11880286499494337434, 39903315411647582011,
    -33904673062245090793, -996555115214885818, -3763416134286058551,
    5692802209844613982, -16119665063007120, 218662452654733439,
    -841601888502329449, 1189454098413047101, -340513163836419603,
    -440244493763242560, -157229014519210200, 1427868639975206201,
    -4015664525411806590, 4218619128220627488, -1194242995034751753,
    -357405554186172414, 2383731565864473604, -4450266021052724387,
    2585508751410315565, -39684904923193334, -13040005208959957,
    372241864086784456, 266357427783678598, -863423009040011062,
    6874936988513934, 222242073909516, -718257245293716,
    -4637156623880774, 25109195746646577, -42185803025090306,
    27468137093433176, -3804928405641252, 920204207315669,
    1167417729705655, -38191223828002240, 113447204893343293,
    -120853984539456270, 41477087295771537, 4660841122156612,
    -10408869600736207, -28577318570925783, 81241148949122095,
    -48482559947118443, 11692382106550134, -43921675283296557,
    60282213076858688, -34920348636485912, 6549377317854609,
    -24641144024287192, 32441854541276118, -4744406552621091,
    8025179205863137, -2502098624196553, -1000000000000000000000000,
    -39712536121620132833164, -258157054483650866517324, -483290886658448140232,
    -9892275318069720912769, -52088094361800453989243, 20447532699413590281291,
    -50958301468953392680, -360909700121182277957, -1414535788307134187551,
    -4950836026786784570901, 445089992179276647904, 2976210945621602419892,
    4496386650363493365, 35170551296739131904, -87343547564567897147,
    -280656244088937594626, -312387813007066259158, 86669435743517237882,
    112595560398590705523, 248557993653566120170, -99937927065350936083,
    -41692387746673225, -1722228891150730733, -2967597999090032777,
    4555117941610892234, -4064789214677814694, -15091612859385345463,
    -1954350840585755932, -5500508771753818948, 6096927867724742535,
    9497031820413767242, 8826075544389304619, 7319839411315479760,
    -3029140635116985, 48704827698738081, 170450007862544140,
    -502341214872336611, -853561894677698351, -632680297181301616,
    -695898949805150487, 92302552142908333, 1031220165116623316,
    -262919325256906697, 274606657774425485, 1792743230660069174,
    738712647782896349, -1263808211810287804, -345116950718296230,
    -1424859943468020135,
]

FACT = [math.factorial(n) for n in range(60)]
COMB = [[math.comb(n, k) if 0 <= k <= n else 0 for k in range(30)] for n in range(30)]


def build_basis(shells):
    basis = []
    for a_num, b_num, max_deg, sym in shells:
        for deg in range(max_deg + 1):
            for i in range(deg + 1):
                for j in range(deg - i + 1):
                    if sym and i > j:
                        continue
                    k = deg - i - j
                    basis.append((a_num, b_num, i, j, k))
    return basis


def K_plus_exact(p, q, k, A, B):
    """Exact rational value of the r1 >= r2 half-integral:
        int_0^inf dr2 int_{r2}^inf dr1 int_{r1-r2}^{r1+r2} du
            r1^p r2^q u^k exp(-A*r1 - B*r2)
    Derived by integrating u in [r1-r2, r1+r2], substituting r1 = r2 + t (t >= 0),
    expanding (r2 + t)^p and ((2*r2 + t)^{k+1} - t^{k+1}) by the binomial theorem,
    and using int_0^inf x^n exp(-c*x) dx = n! / c^{n+1}.
    """
    if p < 0 or q < 0 or k < 0:
        return Fraction(0)
    AB = A + B
    inv_AB = Fraction(1, 1) / AB
    inv_A = Fraction(1, 1) / A
    max_e1 = q + p + k + 2
    max_e2 = p + k + 2
    p_ab = [Fraction(1)] * (max_e1 + 1)
    for e in range(1, max_e1 + 1):
        p_ab[e] = p_ab[e - 1] * inv_AB
    p_a = [Fraction(1)] * (max_e2 + 1)
    for e in range(1, max_e2 + 1):
        p_a[e] = p_a[e - 1] * inv_A
    tot = Fraction(0)
    for j in range(p + 1):
        cpj = COMB[p][j]
        for m in range(1, k + 2):
            e1 = q + j + m
            e2 = p - j + k + 1 - m
            coeff = cpj * COMB[k + 1][m] * (1 << m) * FACT[e1] * FACT[e2]
            tot += coeff * p_ab[e1 + 1] * p_a[e2 + 1]
    return tot / (k + 1)


def K_exact(p, q, k, A, B):
    """Exact rational value of the full Hylleraas integral:
        int_0^inf dr1 int_0^inf dr2 int_{|r1-r2|}^{r1+r2} du
            r1^p r2^q u^k exp(-A*r1 - B*r2)
    equals K_plus(p, q, k, A, B) + K_plus(q, p, k, B, A).
    """
    if p < 0 or q < 0 or k < 0:
        return Fraction(0)
    return K_plus_exact(p, q, k, A, B) + K_plus_exact(q, p, k, B, A)


def eval_expectation_values(basis, coeffs):
    """Compute exact rational (S, T, Vn, Ve) up to the common positive angular factor 8*pi^2.

    In Hylleraas coordinates (r1, r2, u), the volume element is 8*pi^2 * r1*r2*u dr1 dr2 du,
    and for S-wave functions f(r1, r2, u), the kinetic energy bilinear form is:
        (1/2) int ( |grad_1 f|^2 + |grad_2 f|^2 ) d^3x1 d^3x2
    where (dropping the common factor 8*pi^2):
        grad_1 f . grad_1 g = f_r1 g_r1 + f_u g_u + ((r1^2 + u^2 - r2^2)/(2*r1*u)) (f_r1 g_u + f_u g_r1)
        grad_2 f . grad_2 g = f_r2 g_r2 + f_u g_u + ((r2^2 + u^2 - r1^2)/(2*r2*u)) (f_r2 g_u + f_u g_r2)
    Multiplied by r1*r2*u, every denominator cancels identically.

    To avoid redundant Fraction arithmetic in the O(M^2) loop, exact integer weights
    are accumulated per unique (A_num, B_num, p, q, k) tuple and contracted once
    against exact Fraction values of K(p, q, k; A_num/D, B_num/D).
    """
    M = len(basis)
    assert len(coeffs) == M

    w_S = defaultdict(int)
    w_T = defaultdict(int)   # scaled by 4 * D^2
    w_Vn = defaultdict(int)
    w_Ve = defaultdict(int)

    D2 = D * D

    def add_pair(t1, t2, weight):
        a1, b1, i1, j1, k1 = t1
        a2, b2, i2, j2, k2 = t2
        A = a1 + a2
        B = b1 + b2
        p = i1 + i2
        q = j1 + j2
        k = k1 + k2

        # Overlap S: r1*r2*u
        w_S[(A, B, p + 1, q + 1, k + 1)] += weight

        # Nuclear attraction Vn = 1/r1 + 1/r2
        w_Vn[(A, B, p, q + 1, k + 1)] += weight
        w_Vn[(A, B, p + 1, q, k + 1)] += weight

        # Electron-electron repulsion Ve = 1/u
        w_Ve[(A, B, p + 1, q + 1, k)] += weight

        # Kinetic energy T (multiplied by 4 * D^2 so all coefficients are exact integers):
        # (1/2) * f_r1 * g_r1
        if i1 and i2:
            w_T[(A, B, p - 1, q + 1, k + 1)] += weight * (2 * D2 * i1 * i2)
        if i1:
            w_T[(A, B, p, q + 1, k + 1)] -= weight * (2 * D * i1 * a2)
        if i2:
            w_T[(A, B, p, q + 1, k + 1)] -= weight * (2 * D * a1 * i2)
        w_T[(A, B, p + 1, q + 1, k + 1)] += weight * (2 * a1 * a2)

        # (1/2) * f_r2 * g_r2
        if j1 and j2:
            w_T[(A, B, p + 1, q - 1, k + 1)] += weight * (2 * D2 * j1 * j2)
        if j1:
            w_T[(A, B, p + 1, q, k + 1)] -= weight * (2 * D * j1 * b2)
        if j2:
            w_T[(A, B, p + 1, q, k + 1)] -= weight * (2 * D * b1 * j2)
        w_T[(A, B, p + 1, q + 1, k + 1)] += weight * (2 * b1 * b2)

        # f_u * g_u (sum of (1/2) from electron 1 and (1/2) from electron 2)
        if k1 and k2:
            w_T[(A, B, p + 1, q + 1, k - 1)] += weight * (4 * D2 * k1 * k2)

        # Cross terms: (1/4) * (r1^2 + u^2 - r2^2) * (f_r1 g_u + f_u g_r1) * r2
        for ii, aa, kk in ((i1, a1, k2), (i2, a2, k1)):
            if kk:
                if ii:
                    c_i = weight * (D2 * ii * kk)
                    w_T[(A, B, p + 1, q + 1, k - 1)] += c_i
                    w_T[(A, B, p - 1, q + 1, k + 1)] += c_i
                    w_T[(A, B, p - 1, q + 3, k - 1)] -= c_i
                c_a = weight * (D * aa * kk)
                w_T[(A, B, p + 2, q + 1, k - 1)] -= c_a
                w_T[(A, B, p, q + 1, k + 1)] -= c_a
                w_T[(A, B, p, q + 3, k - 1)] += c_a

        # Cross terms: (1/4) * (r2^2 + u^2 - r1^2) * (f_r2 g_u + f_u g_r2) * r1
        for jj, bb, kk in ((j1, b1, k2), (j2, b2, k1)):
            if kk:
                if jj:
                    c_j = weight * (D2 * jj * kk)
                    w_T[(A, B, p + 1, q + 1, k - 1)] += c_j
                    w_T[(A, B, p + 1, q - 1, k + 1)] += c_j
                    w_T[(A, B, p + 3, q - 1, k - 1)] -= c_j
                c_b = weight * (D * bb * kk)
                w_T[(A, B, p + 1, q + 2, k - 1)] -= c_b
                w_T[(A, B, p + 1, q, k + 1)] -= c_b
                w_T[(A, B, p + 3, q, k - 1)] += c_b

    # Symmetrized basis: <phi_m | O | phi_n> = 2 * (<t_m | O | t_n> + <t_m | O | P12 t_n>)
    for m in range(M):
        cm = coeffs[m]
        if cm == 0:
            continue
        t1 = basis[m]
        for n in range(m, M):
            cn = coeffs[n]
            if cn == 0:
                continue
            mult = 2 if m == n else 4
            w = mult * cm * cn
            t2 = basis[n]
            t2_swap = (t2[1], t2[0], t2[3], t2[2], t2[4])
            add_pair(t1, t2, w)
            add_pair(t1, t2_swap, w)

    # Collect all needed (A, B, p, q, k) keys and evaluate exact K once per key
    all_keys = set(w_S.keys()) | set(w_T.keys()) | set(w_Vn.keys()) | set(w_Ve.keys())
    S_tot = Fraction(0)
    T_tot_scaled = Fraction(0)
    Vn_tot = Fraction(0)
    Ve_tot = Fraction(0)

    for key in all_keys:
        A_num, B_num, p, q, k = key
        ws = w_S.get(key, 0)
        wt = w_T.get(key, 0)
        wvn = w_Vn.get(key, 0)
        wve = w_Ve.get(key, 0)
        if not (ws or wt or wvn or wve):
            continue
        val = K_exact(p, q, k, Fraction(A_num, D), Fraction(B_num, D))
        if ws:
            S_tot += ws * val
        if wt:
            T_tot_scaled += wt * val
        if wvn:
            Vn_tot += wvn * val
        if wve:
            Ve_tot += wve * val

    return S_tot, T_tot_scaled / (4 * D2), Vn_tot, Ve_tot


def self_check_hydrogenic():
    """Verify exact integrals and kinetic bilinear form on psi(r1, r2) = exp(-(r1 + r2)).
    Exact analytic values for a = b = 1:
      <T>/<S> = 1,  <Vn>/<S> = 2,  <Ve>/<S> = 5/8.
    """
    basis_1s = [(D, D, 0, 0, 0)]
    S, T, Vn, Ve = eval_expectation_values(basis_1s, [1])
    assert S > 0
    assert T / S == Fraction(1, 1), f"Hydrogenic T/S mismatch: {T/S}"
    assert Vn / S == Fraction(2, 1), f"Hydrogenic Vn/S mismatch: {Vn/S}"
    assert Ve / S == Fraction(5, 8), f"Hydrogenic Ve/S mismatch: {Ve/S}"


def main():
    self_check_hydrogenic()

    basis = build_basis(SHELLS)
    assert len(basis) == len(COEFFS) == 169

    S, T, Vn, Ve = eval_expectation_values(basis, COEFFS)
    assert S > 0, "Norm squared must be strictly positive"

    # Binding condition at Z = Z_HI:
    #   <psi | H(Z_HI) + Z_HI^2/2 | psi> = T - Z_HI * Vn + Ve + (Z_HI^2 / 2) * S < 0
    margin = T - Z_HI * Vn + Ve + (Z_HI * Z_HI / 2) * S
    assert margin < 0, f"Trial state not bound at Z={Z_HI}: margin={float(margin)}"

    print(json.dumps({"interval": [f"{Z_LO.numerator}/{Z_LO.denominator}",
                                   f"{Z_HI.numerator}/{Z_HI.denominator}"]}))


if __name__ == "__main__":
    main()

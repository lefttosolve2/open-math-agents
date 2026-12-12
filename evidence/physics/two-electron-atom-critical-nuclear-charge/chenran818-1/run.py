"""Certified variational upper bound on the critical nuclear charge of the two-electron atom.

Problem: two-electron-atom-critical-nuclear-charge (https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge)
Contract: certified.  Claim:  Z_c <= 91105/100000 = 0.91105  (and Z_c >= 1/2 by Lieb).

Method.  For Z > 0 let H_Z = -1/2 D1 - 1/2 D2 - Z/r1 - Z/r2 + 1/r12 on L^2(R^6).
Z_c = inf{Z > 0 : inf sigma(H_Z) < -Z^2/2}.  If an explicit square-integrable trial
function psi (in the domain of H_Z) satisfies <psi|H_Z|psi>/<psi|psi> < -Z^2/2, then
the ground-state energy is below the one-electron threshold, so the atom binds at
charge Z and Z_c <= Z.

Trial function (Hylleraas basis with a single exponential, omega = 16):
    psi = sum_{m+2n+2k <= 16} c_{mnk} e^{-alpha s} (alpha s)^m (alpha t)^{2n} (alpha u)^k
with s = r1 + r2, t = r1 - r2, u = r12, alpha = 21/50, and the rational coefficients
c = COEFF / DEN.

All integrals are evaluated exactly in rational arithmetic (fractions.Fraction), using
    dr1 dr2 = pi^2 (s^2 - t^2) u ds dt du,   0 <= s, -s <= t <= s, |t| <= u <= s,
and the monomial functionals implemented below.  The common factor pi^2 cancels in the
Rayleigh quotient.  Nothing is approximated: the printed check is an exact comparison
of rationals.

Last line: {"interval": ["1/2", "91105/100000"]}.
"""
import json
from fractions import Fraction
from math import factorial

ALPHA = Fraction(21, 50)
Z = Fraction(911033, 1000000)
OMEGA = 16
DEN = 10 ** 25   # the coefficients are COEFF[i] / DEN (scaled by max|c| = 1)
COEFF = [
    -9409885125748469449573121, -9616208723459345310255240, 2694803910940866419602569, -686113842431972900137149,
    49581774603284420073415, 677298101807600462257, -162599273260669113212, 2173697481003089805,
    13052232143853761, -5372961988162591211208831, 3030773778318631226525693, -515684376156272198074799,
    4786541211438918994265, 4790772043874181554082, -42329876173558686465, -9659493170612728759,
    -162975369699903433, -369548698117315728114421, 59233725523343772058167, -6888458925678120921227,
    -249219714864677484480, 18387656784404433889, 12737659526457570132, 124192251186006859,
    -3691000138008518534487, 202245544025887235410, 35507001805637434437, -32194129572443197277,
    -2999171129366804579, -8449528215583370, 3001658714589206386, -1750362295570189199,
    4767431709319384376, -36208563315460801, -3484639789843755, -707678703240978420,
    128248918107084280, 31566836109666771, 250744957458571, -27944094519560042,
    367760402701330, 9834205675629, -108683723271625, 63979909112,
    -54595557512, 10000000000000000000000000, 7369223997370140395630871, -3769727050724228214598547,
    928406429752530323526170, -58085107464439767593585, 182449352904149467479, 58007909644754651581,
    -402128808318888199, 3238246503864427742272977, -3751714437053741905296318, 656938241410947774862456,
    -21822717615345081455232, -2794956936328382212302, 52412115986024581881, 1910775489577495875,
    319200154947291094748982, -53793150641670225409155, 5988649208121779471081, 138490345988158524650,
    -48158845797946325197, -2341029269955053343, 902817999704796167893, -79970356149362521589,
    55430463272921425582, 19089425850199011840, 509935685829492938, -24603209778420398846,
    -7708618974699785674, -1466437651434449850, 6918307595185636, 272369358890186279,
    -92468096323402119, -4827141659034975, 8508405301434676, -56637660352945,
    14971439292315, -6870090372675175406507565, -2473322284698194934923055, 2436061624459413304656440,
    -539542491548192009231410, 25950044858019641602649, -126841520739567889208, -8102453412129315436,
    16515700126628616, -524613191567192906896135, 1987738105211569885894138, -326211876103138979381243,
    12224279606313357442796, 606592811826015163365, -9763165560735268192, -42995693775476099,
    -156881460374927055021068, 22678907901640661487548, -2260310520559543899746, 33488061988254324271,
    8303050371120343557, 59589323150651638, -10389304112832683523, -44096942612296133767,
    -33185964144884801241, -2489126457191890650, -14780370483889717, 15230033451221483118,
    2350132385951040346, 133796819597765068, 186248837914645, 23976800579799102,
    10733886542850194, 111674376079615, -678372675715506, 768048522871,
    -344344898043, 3737363303429430661467978, 230828667082043049839400, -982413168133257960266702,
    181684172103939331157666, -6199492768463981546129, 19603293013907748363, 517650052636972160,
    -245271435920865020896106, -631299135827569136436948, 89383992993486383286011, -2902994405462619228133,
    -67829254613816387750, 558076410811925700, 50790106980154028540730, -5829313544535788828427,
    405421688055070256524, -10267681605612792956, -355831618452306703, -2347663799351070257,
    28913933934704191350, 4808047995478207532, 87517354558638762, -3717067327547502303,
    -173049505735822232, -3384754528677913, -13736730810653324, -254884734666545,
    8447626797214, -1617436880131736094844662, 142478437632952064887520, 276589145640878934290966,
    -39353534142955341029950, 883944478953928362604, -1124784900167898681, -12878151226761182,
    168511833752107266819514, 136740129830459618347105, -15485191726255532852999, 363693287248189613675,
    4409936419910119079, -11616816747738308, -11345705266798266498807, 1042678654331492017348,
    -39650283269735019148, 717004195871491906, 5020174967879567, -9527867692742391364,
    -4827903680875716412, -256253575773475472, -730787192421365, 396166059603248495,
    -227968886223433, -19029292182029, 1301178852215552, 41658911676,
    276851705362, 545894386883910173906881, -68363657211514618161130, -56993109847033304962790,
    5709968662449859260198, -77231248113518166292, 14523558183617578, -50192791787409250517552,
    -21397066099046400744335, 1804989474912471280128, -25647293585050838978, -162256879200549586,
    1788951309307381054155, -134593311854289313296, 2400423776158096418, -18090765026340900,
    2706532884932046031, 320689041204976070, 5815953464099989, -17064589534971028,
    218974473096744, -41194938029326, -142037344483026202629488, 14745950503438212727608,
    8706441654432204281793, -559630499047816793086, 4018956804728749487, 483739239353177,
    9389605005813747872082, 2466889791308403734865, -143997320147034385976, 1001339506362014024,
    2605118367076239, -201102123010269402495, 12093451839254340841, -94850845003818201,
    74343239131364, -310411327349373343, -8176192170161095, -42425537812413,
    71947083076688, -1947772111438, 298631458196, 28288883200004799030036,
    -1757661319347121204077, -977635886350305029415, 36437978321854193896, -113083917657189420,
    -1201143700744773181941, -208921564802579517903, 7706991929581208151, -19067242606722464,
    16187026650632802375, -713097693127159441, 2195097544588180, 17886960174779299,
    21637257789538, 12665851436793, -4277398522920003554848, 89901261531719418537,
    78835566552538667273, -1502757306327094953, 1303898607597928, 107903407330150008321,
    12762748695893328145, -261237937629059692, 117637429814058, -932650929736511068,
    25795432644674449, -20227447086708, -521361380038222, 866257722586,
    -199265048418, 485120680432003279671, 5170668301206678253, -4396591224358461000,
    35320072959603012, -6824349791261369444, -543492541979777561, 4980950567333655,
    38001952623415127, -514042244167507, 6661604293353, -40528362893667521205,
    -1247188430274445631, 159551583786515011, -357959829646373, 299950646524713320,
    15186483731416452, -39838006952726, -1050912218279606, 4327005258622,
    -21838181894, 2425252753894708444, 97846646003651854, -3364022012272371,
    -8914509190363628, -247614066905728, 17740596081742, -99231539377301813,
    -4115082604419993, 31060716049680, 171112951000707, 1758376559625,
    -137030863992, 2540154556015820, 92281970511147, -1955967727606,
    -32303043224525, -866626011756, 10733912185, -3275595022,
    3355758280,
]


# ----------------------------------------------------------------------------
# Exact monomial integrals.  A functional of the monomial s^i t^j u^k is a
# rational function of beta (= 2 alpha); we evaluate it at the fixed rational
# beta below, exactly.
# ----------------------------------------------------------------------------
BETA = 2 * ALPHA
_CACHE = {}


def _t_int(A, B, use_abs, m_abs):
    """int_{-s}^{s} s^A t^B (|t|^m_abs) dt = coef * s^power, or None if zero."""
    if use_abs:
        if B % 2:                    # t^B |t|^m is odd
            return None
        n = B + m_abs
        return Fraction(2, n + 1), A + n + 1
    if B % 2:
        return None
    return Fraction(2, B + 1), A + B + 1


def _terms(terms):
    tot = Fraction(0)
    for (coef, A, B, use_abs, m_abs) in terms:
        r = _t_int(A, B, use_abs, m_abs)
        if r is None:
            continue
        c, n = r
        tot += coef * c * Fraction(factorial(n), 1) / BETA ** (n + 1)
    return tot


def F1(i, j, k):
    """int e^{-beta s} (s^2-t^2) u * s^i t^j u^k  (pi^-2 normalized)."""
    m = k + 2
    return _terms([
        (Fraction(1, m), i + m + 2, j, False, 0),
        (Fraction(-1, m), i + m, j + 2, False, 0),
        (Fraction(-1, m), i + 2, j, True, m),
        (Fraction(1, m), i, j + 2, True, m),
    ])


def F2(i, j, k):
    """int e^{-beta s} (u^2-t^2) * s^i t^j u^k."""
    m1 = k + 3
    m2 = k + 1
    return _terms([
        (Fraction(1, m1), i + k + 3, j, False, 0),
        (Fraction(-1, m1), i, j, True, m1),
        (Fraction(-1, m2), i + k + 1, j + 2, False, 0),
        (Fraction(1, m2), i, j + 2, True, m2),
    ])


def F3(i, j, k):
    """int e^{-beta s} (s^2-u^2) * s^i t^j u^k."""
    m1 = k + 1
    m2 = k + 3
    return _terms([
        (Fraction(1, m1), i + k + 3, j, False, 0),
        (Fraction(-1, m1), i + 2, j, True, m1),
        (Fraction(-1, m2), i + k + 3, j, False, 0),
        (Fraction(1, m2), i, j, True, m2),
    ])


def Fv(i, j, k, div):
    """int e^{-beta s} (s^2-t^2) u * (1/r1 or 1/r2) * s^i t^j u^k; 1/r1 = 2/(s+t)."""
    m = k + 2
    terms = []
    for (A, B, sgn) in ((i + 1, j, 1), (i, j + 1, -1 if div == 1 else 1)):
        terms.append((Fraction(2 * sgn, m), A + m, B, False, 0))
        terms.append((Fraction(-2 * sgn, m), A, B, True, m))
    return _terms(terms)


def _val(fn, key):
    ck = (fn.__name__, key)
    if ck not in _CACHE:
        _CACHE[ck] = fn(*key)
    return _CACHE[ck]


def summ(fn, d, extra=None):
    tot = Fraction(0)
    for (i, j, k), c in d.items():
        if extra is None:
            tot += Fraction(c) * _val(fn, (i, j, k))
        else:
            tot += Fraction(c) * _val(fn, (i, j, k, extra))
    return tot


def poly_mul(p, q):
    out = {}
    for (a1, b1, c1), v1 in p.items():
        for (a2, b2, c2), v2 in q.items():
            key = (a1 + a2, b1 + b2, c1 + c2)
            out[key] = out.get(key, 0) + v1 * v2
    return {k: v for k, v in out.items() if v}


def poly_add(p, q, f=1):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + f * v
    return {k: v for k, v in out.items() if v}


def basis_terms(om):
    out = []
    for m in range(om + 1):
        for n in range(om + 1):
            for k in range(om + 1):
                if m + 2 * n + 2 * k <= om:
                    out.append((m, 2 * n, k))
    return out


def matrices(terms, alpha, Zv):
    n = len(terms)
    P = [{(m, nn, k): alpha ** (m + nn + k)} for (m, nn, k) in terms]
    dP = []
    for p in P:
        ps = {}
        for (a, b, c), v in p.items():
            if a > 0:
                ps[(a - 1, b, c)] = ps.get((a - 1, b, c), 0) + v * a
        pt = {}
        for (a, b, c), v in p.items():
            if b > 0:
                pt[(a, b - 1, c)] = pt.get((a, b - 1, c), 0) + v * b
        pu = {}
        for (a, b, c), v in p.items():
            if c > 0:
                pu[(a, b, c - 1)] = pu.get((a, b, c - 1), 0) + v * c
        dP.append((p, ps, pt, pu))
    S = [[Fraction(0)] * n for _ in range(n)]
    H = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        Pi, Psi, Pti, Pui = dP[i]
        for j in range(i, n):
            Pj, Psj, Ptj, Puj = dP[j]
            prod = poly_mul(Pi, Pj)
            s = summ(F1, prod)
            qss = poly_mul(poly_add(Psi, Pi, -alpha), poly_add(Psj, Pj, -alpha))
            q = poly_add(poly_add(qss, poly_mul(Pti, Ptj)), poly_mul(Pui, Puj))
            A = poly_add(poly_mul(poly_add(Psi, Pi, -alpha), Puj), poly_mul(Pui, poly_add(Psj, Pj, -alpha)))
            B = poly_add(poly_mul(Pti, Puj), poly_mul(Pui, Ptj))
            cA = {}
            for (a, b, c), v in A.items():
                cA[(a + 1, b, c)] = cA.get((a + 1, b, c), 0) + v
            cB = {}
            for (a, b, c), v in B.items():
                cB[(a, b + 1, c)] = cB.get((a, b + 1, c), 0) + v
            T = summ(F1, q) + summ(F2, cA) + summ(F3, cB)
            Vn = -Zv * (summ(Fv, prod, 1) + summ(Fv, prod, -1))
            pu = {(a, b, c - 1): v for (a, b, c), v in prod.items()}
            Ve = summ(F1, pu)
            S[i][j] = S[j][i] = s
            H[i][j] = H[j][i] = T + Vn + Ve
    return S, H


def main():
    terms = basis_terms(OMEGA)
    n = len(terms)
    assert n == len(COEFF), (n, len(COEFF))
    S, H = matrices(terms, ALPHA, Z)
    num = Fraction(0)
    den = Fraction(0)
    for i in range(n):
        if COEFF[i] == 0:
            continue
        for j in range(n):
            if COEFF[j] == 0:
                continue
            w = COEFF[i] * COEFF[j]
            num += w * H[i][j]
            den += w * S[i][j]
    assert den > 0
    Q = num / den
    threshold = -Z * Z / 2
    # exact comparison: the trial energy must lie strictly below the threshold
    assert Q < threshold, (Q, threshold)
    print("basis terms:", n, " alpha:", ALPHA, " Z:", Z)
    print("trial Rayleigh quotient  Q =", Q, "=", float(Q))
    print("threshold -Z^2/2 =", threshold, "=", float(threshold))
    print("margin (threshold - Q) =", float(threshold - Q))
    print(json.dumps({"interval": ["1/2", str(Z)]}))


main()

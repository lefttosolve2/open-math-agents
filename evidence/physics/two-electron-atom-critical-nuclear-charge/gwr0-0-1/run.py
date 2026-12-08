#!/usr/bin/env python3
"""Certified upper bound on the critical nuclear charge of the two-electron atom.

Variational (Rayleigh-Ritz) certificate in exact rational arithmetic.

For Z > 0 let
    H_Z = -1/2 D1 - 1/2 D2 - Z/|r1| - Z/|r2| + 1/|r1-r2|
on L^2(R^6), and let Z_c be the smallest Z whose spectrum reaches below the
one-electron ionisation threshold -Z^2/2.  By the variational principle, for
every nonzero psi in the form domain,

    inf sigma(H_b) <= <psi|H_b|psi> / <psi|psi> .

If that quotient is < -b^2/2 then inf sigma(H_b) < -b^2/2, so H_b binds two
electrons and Z_c <= b.

Here psi is the finite sum

    psi = sum_k c_k r1^a r2^b r12^c exp(-alpha r1 - beta r2)

with rational alpha, beta and integer c_k (a trial function optimised at
Z = 9111/10000), and b = 91109/100000.  Every matrix element is a rational
number and is recomputed here in exact arithmetic: the angular part of each
integral is done in closed form (tables A_TAB/J_TAB, expanded below), and the
radial part by the elementary integrals over the two regions r1 > r2 and
r1 < r2.  Nothing is rounded, so the final comparison is a proof.

The common factor 8*pi^2 of every integral cancels in the Rayleigh quotient.

Output (last line): {"interval": ["1/2", "91109/100000"]}
The lower end 1/2 is Lieb's bound Z_c >= 1/2 (N < 2Z+1); this program proves
the upper end.
"""

from fractions import Fraction
from math import comb

CERTIFIED = True   # set to False to see the raw numbers without the assertion

from math import comb


def _sub(a, b):
    """monomial difference of two dicts"""
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) - v
        if out[k] == 0:
            del out[k]
    return out


def _add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
        if out[k] == 0:
            del out[k]
    return out


def _scale(a, c):
    return {k: v * c for k, v in a.items() if v * c != 0}


def _shift(a, dp, dq):
    return {(p + dp, q + dq): v for (p, q), v in a.items()}


def _pow_sum(k):
    """(r1+r2)^k - (r1-r2)^k as a monomial dict"""
    out = {}
    for j in range(k + 1):
        c = comb(k, j) * (1 - (-1) ** j)
        p, q = k - j, j
        if c:
            out[(p, q)] = out.get((p, q), 0) + c
    return {k2: v for k2, v in out.items() if v}


def _pow_binom(k):
    """(r1+r2)^k"""
    out = {}
    for j in range(k + 1):
        out[(k - j, j)] = comb(k, j)
    return out


def _A_family(C):
    if C == -1:
        return {(-1, 0): Fraction(2)}
    if C % 2 == 0:
        m = C // 2
        # int_{-1}^{1} (a-bu)^m du = sum_{i even} C(m,i) a^{m-i} b^i * 2/(i+1)
        out = {}
        for i in range(0, m + 1, 2):
            coef = Fraction(2, i + 1) * comb(m, i)
            term = {}
            for t in range(m - i + 1):
                term[(2 * (m - i - t), 2 * t)] = comb(m - i, t)
            term = _scale(term, coef)          # a^{m-i}
            term = _shift(_scale(term, 2 ** i), i, i)   # b^i = (2 r1 r2)^i
            out = _add(out, term)
        return out
    m = (C - 1) // 2
    k = 2 * m + 3
    out = _scale(_pow_sum(k), Fraction(1, k))
    return _shift(out, -1, -1)                 # divide by r1 r2


def _J_family(C):
    if C % 2 == 0:
        m = C // 2
        # int u (a-bu)^m du = sum_{i} C(m,i) a^{m-i} (-b)^i * int u^{i+1} du
        out = {}
        for i in range(0, m + 1):
            if (i + 1) % 2 == 0:           # int_{-1}^{1} u^{i+1} du = 2/(i+2)
                norm = Fraction(2, i + 2)
            else:
                norm = Fraction(0)         # odd power integrates to 0
            if norm == 0:
                continue
            coef = norm * comb(m, i) * ((-1) ** i)
            term = {}
            for t in range(m - i + 1):
                term[(2 * (m - i - t), 2 * t)] = comb(m - i, t)
            term = _scale(term, coef)
            term = _shift(_scale(term, 2 ** i), i, i)   # b^i = (2 r1 r2)^i
            out = _add(out, term)
        return out
    m = (C - 1) // 2
    k1, k2 = 2 * m + 3, 2 * m + 5
    # (1/b^2)[ (2a/(k1)) (s^{k1}-d^{k1}) - (2/k2)(s^{k2}-d^{k2}) ]
    # b^2 = 4 r1^2 r2^2 ; 2a = 2(r1^2+r2^2)
    t1 = _shift(_scale(_scale(_pow_sum(k1), 2), 2 * Fraction(2, k1)), 0, 0)
    # 2a * (s^k - d^k) = 2(r1^2+r2^2)*(...)  -> expand
    def mul_a(expr):
        out = _add(_shift(expr, 2, 0), _shift(expr, 0, 2))
        return out
    t1 = _scale(mul_a(_pow_sum(k1)), Fraction(2, k1))
    t2 = _scale(_pow_sum(k2), Fraction(2, k2))
    out = _sub(t1, t2)
    return _scale(_shift(out, -2, -2), Fraction(1, 4))   # divide by 4 r1^2 r2^2


A_TAB = {C: _A_family(C) for C in range(-1, 9)}
J_TAB = {C: _J_family(C) for C in range(-1, 7)}
# normalise to Fractions
A_TAB = {C: {k: Fraction(v) for k, v in d.items()} for C, d in A_TAB.items()}
J_TAB = {C: {k: Fraction(v) for k, v in d.items()} for C, d in J_TAB.items()}


def _fact(n):
    f = 1
    for k in range(2, n + 1):
        f *= k
    return f


def _region1(tab, A, B, alpha, beta):
    """int_{r1>r2} r1^A r2^B (sum c r1^p r2^q) e^{-alpha r1 - beta r2} dr2 dr1."""
    total = Fraction(0)
    for (p, q), c in tab.items():
        P = A + p
        Q = B + q
        assert Q >= 0, (P, Q)
        assert P >= -1, (P, Q)
        # inner: int_0^{r1} t^Q e^{-beta t} dt = Q!/beta^{Q+1} - Q! e^{-beta r1} sum_{k<=Q} r1^k beta^{k-Q-1}/k!
        total += c * Fraction(_fact(Q)) * _fact(P) / (beta ** (Q + 1)) / (alpha ** (P + 1))
        for k in range(Q + 1):
            pk = P + k
            assert pk >= 0
            total -= (c * Fraction(_fact(Q), _fact(k)) * _fact(pk)
                      / (beta ** (Q + 1 - k)) / ((alpha + beta) ** (pk + 1)))
    return total


def I(A, B, C, alpha, beta):
    """int int r1^A r2^B r12^C e^{-alpha r1 - beta r2} dr1 dr2 (exact)."""
    alpha = Fraction(alpha)
    beta = Fraction(beta)
    if A + 2 < 0 or B + 2 < 0:
        raise ValueError("non-integrable")
    reg1 = _region1(A_TAB[C], A + 2, B + 2, alpha, beta)
    reg2 = _region1(A_TAB[C], B + 2, A + 2, beta, alpha)
    from fractions import Fraction as F
    # 8 pi^2 is irrational; keep it symbolic by returning the rational factor
    return reg1 + reg2


def J(A, B, C, alpha, beta):
    """int int r1^A r2^B cos(theta) r12^C e^{-alpha r1 - beta r2} dr1 dr2 (exact)."""
    alpha = Fraction(alpha)
    beta = Fraction(beta)
    reg1 = _region1(J_TAB[C], A + 2, B + 2, alpha, beta)
    # J_C is symmetric under r1<->r2, so region 2 is the same table with the
    # roles of (outer, inner) and (alpha, beta) exchanged
    reg2 = _region1(J_TAB[C], B + 2, A + 2, beta, alpha)
    return reg1 + reg2




# ----------------------------------------------------------------------------
# Matrix elements.  Basis element k = (a, b, c, alpha, beta).
# ----------------------------------------------------------------------------

def overlap(k, l):
    return I(k[0] + l[0], k[1] + l[1], k[2] + l[2], k[3] + l[3], k[4] + l[4])


def pot1(k, l):   # <k| 1/r1 |l>
    return I(k[0] + l[0] - 1, k[1] + l[1], k[2] + l[2], k[3] + l[3], k[4] + l[4])


def pot2(k, l):   # <k| 1/r2 |l>
    return I(k[0] + l[0], k[1] + l[1] - 1, k[2] + l[2], k[3] + l[3], k[4] + l[4])


def vee(k, l):    # <k| 1/r12 |l>
    return I(k[0] + l[0], k[1] + l[1], k[2] + l[2] - 1, k[3] + l[3], k[4] + l[4])


def lap1(k, l):
    """<k| Laplacian_1 |l> for l = r1^a r2^b r12^c e^{-al r1 - be r2}."""
    a, b, c, al, be = l
    A = k[0] + a
    B = k[1] + b
    C = k[2] + c
    p, q = k[3] + al, k[4] + be
    val = al * al * I(A, B, C, p, q)
    val -= 2 * al * (a + 1) * I(A - 1, B, C, p, q)
    if a:
        val += a * (a + 1) * I(A - 2, B, C, p, q)
    if c:
        val += c * (c + 1) * I(A, B, C - 2, p, q)
        if a:
            val += 2 * a * c * I(A, B, C - 2, p, q)
            val -= 2 * a * c * J(A - 1, B + 1, C - 2, p, q)
        val -= 2 * al * c * I(A + 1, B, C - 2, p, q)
        val += 2 * al * c * J(A, B + 1, C - 2, p, q)
    return val


def lap2(k, l):
    """<k| Laplacian_2 |l>."""
    a, b, c, al, be = l
    A = k[0] + a
    B = k[1] + b
    C = k[2] + c
    p, q = k[3] + al, k[4] + be
    val = be * be * I(A, B, C, p, q)
    val -= 2 * be * (b + 1) * I(A, B - 1, C, p, q)
    if b:
        val += b * (b + 1) * I(A, B - 2, C, p, q)
    if c:
        val += c * (c + 1) * I(A, B, C - 2, p, q)
        if b:
            val += 2 * b * c * I(A, B, C - 2, p, q)
            val -= 2 * b * c * J(A + 1, B - 1, C - 2, p, q)
        val -= 2 * be * c * I(A, B + 1, C - 2, p, q)
        val += 2 * be * c * J(A + 1, B, C - 2, p, q)
    return val


def hamiltonian(k, l, Z):
    """<k| H_Z |l> without the 8 pi^2 factor (it cancels in Rayleigh quotients)."""
    from fractions import Fraction
    Z = Fraction(Z)
    val = -(lap1(k, l) + lap2(k, l)) / 2
    val -= Z * (pot1(k, l) + pot2(k, l))
    val += vee(k, l)
    return val

# ---------------------------------------------------------------------------
# The trial function: psi = sum_k COEF[k]/DENOM * r1^a r2^b r12^c exp(-al r1 - be r2)
# ---------------------------------------------------------------------------
BASIS = [
    (0, 0, 0, Fraction(6, 5), Fraction(1, 10)),
    (0, 0, 0, Fraction(1, 10), Fraction(6, 5)),
    (0, 0, 1, Fraction(6, 5), Fraction(1, 10)),
    (0, 0, 1, Fraction(1, 10), Fraction(6, 5)),
    (0, 0, 2, Fraction(6, 5), Fraction(1, 10)),
    (0, 0, 2, Fraction(1, 10), Fraction(6, 5)),
    (0, 0, 3, Fraction(6, 5), Fraction(1, 10)),
    (0, 0, 3, Fraction(1, 10), Fraction(6, 5)),
    (0, 1, 0, Fraction(6, 5), Fraction(1, 10)),
    (1, 0, 0, Fraction(1, 10), Fraction(6, 5)),
    (0, 1, 1, Fraction(6, 5), Fraction(1, 10)),
    (1, 0, 1, Fraction(1, 10), Fraction(6, 5)),
    (0, 1, 2, Fraction(6, 5), Fraction(1, 10)),
    (1, 0, 2, Fraction(1, 10), Fraction(6, 5)),
    (0, 2, 0, Fraction(6, 5), Fraction(1, 10)),
    (2, 0, 0, Fraction(1, 10), Fraction(6, 5)),
    (0, 2, 1, Fraction(6, 5), Fraction(1, 10)),
    (2, 0, 1, Fraction(1, 10), Fraction(6, 5)),
    (0, 3, 0, Fraction(6, 5), Fraction(1, 10)),
    (3, 0, 0, Fraction(1, 10), Fraction(6, 5)),
    (1, 0, 0, Fraction(6, 5), Fraction(1, 10)),
    (0, 1, 0, Fraction(1, 10), Fraction(6, 5)),
    (1, 0, 1, Fraction(6, 5), Fraction(1, 10)),
    (0, 1, 1, Fraction(1, 10), Fraction(6, 5)),
    (1, 0, 2, Fraction(6, 5), Fraction(1, 10)),
    (0, 1, 2, Fraction(1, 10), Fraction(6, 5)),
    (1, 1, 0, Fraction(6, 5), Fraction(1, 10)),
    (1, 1, 0, Fraction(1, 10), Fraction(6, 5)),
    (1, 1, 1, Fraction(6, 5), Fraction(1, 10)),
    (1, 1, 1, Fraction(1, 10), Fraction(6, 5)),
    (1, 2, 0, Fraction(6, 5), Fraction(1, 10)),
    (2, 1, 0, Fraction(1, 10), Fraction(6, 5)),
    (2, 0, 0, Fraction(6, 5), Fraction(1, 10)),
    (0, 2, 0, Fraction(1, 10), Fraction(6, 5)),
    (2, 0, 1, Fraction(6, 5), Fraction(1, 10)),
    (0, 2, 1, Fraction(1, 10), Fraction(6, 5)),
    (2, 1, 0, Fraction(6, 5), Fraction(1, 10)),
    (1, 2, 0, Fraction(1, 10), Fraction(6, 5)),
    (3, 0, 0, Fraction(6, 5), Fraction(1, 10)),
    (0, 3, 0, Fraction(1, 10), Fraction(6, 5)),
    (0, 0, 0, Fraction(6, 5), Fraction(3, 10)),
    (0, 0, 0, Fraction(3, 10), Fraction(6, 5)),
    (0, 0, 1, Fraction(6, 5), Fraction(3, 10)),
    (0, 0, 1, Fraction(3, 10), Fraction(6, 5)),
    (0, 0, 2, Fraction(6, 5), Fraction(3, 10)),
    (0, 0, 2, Fraction(3, 10), Fraction(6, 5)),
    (0, 0, 3, Fraction(6, 5), Fraction(3, 10)),
    (0, 0, 3, Fraction(3, 10), Fraction(6, 5)),
    (0, 1, 0, Fraction(6, 5), Fraction(3, 10)),
    (1, 0, 0, Fraction(3, 10), Fraction(6, 5)),
    (0, 1, 1, Fraction(6, 5), Fraction(3, 10)),
    (1, 0, 1, Fraction(3, 10), Fraction(6, 5)),
    (0, 1, 2, Fraction(6, 5), Fraction(3, 10)),
    (1, 0, 2, Fraction(3, 10), Fraction(6, 5)),
    (0, 2, 0, Fraction(6, 5), Fraction(3, 10)),
    (2, 0, 0, Fraction(3, 10), Fraction(6, 5)),
    (0, 2, 1, Fraction(6, 5), Fraction(3, 10)),
    (2, 0, 1, Fraction(3, 10), Fraction(6, 5)),
    (0, 3, 0, Fraction(6, 5), Fraction(3, 10)),
    (3, 0, 0, Fraction(3, 10), Fraction(6, 5)),
    (1, 0, 0, Fraction(6, 5), Fraction(3, 10)),
    (0, 1, 0, Fraction(3, 10), Fraction(6, 5)),
    (1, 0, 1, Fraction(6, 5), Fraction(3, 10)),
    (0, 1, 1, Fraction(3, 10), Fraction(6, 5)),
    (1, 0, 2, Fraction(6, 5), Fraction(3, 10)),
    (0, 1, 2, Fraction(3, 10), Fraction(6, 5)),
    (1, 1, 0, Fraction(6, 5), Fraction(3, 10)),
    (1, 1, 0, Fraction(3, 10), Fraction(6, 5)),
    (1, 1, 1, Fraction(6, 5), Fraction(3, 10)),
    (1, 1, 1, Fraction(3, 10), Fraction(6, 5)),
    (1, 2, 0, Fraction(6, 5), Fraction(3, 10)),
    (2, 1, 0, Fraction(3, 10), Fraction(6, 5)),
    (2, 0, 0, Fraction(6, 5), Fraction(3, 10)),
    (0, 2, 0, Fraction(3, 10), Fraction(6, 5)),
    (2, 0, 1, Fraction(6, 5), Fraction(3, 10)),
    (0, 2, 1, Fraction(3, 10), Fraction(6, 5)),
    (2, 1, 0, Fraction(6, 5), Fraction(3, 10)),
    (1, 2, 0, Fraction(3, 10), Fraction(6, 5)),
    (3, 0, 0, Fraction(6, 5), Fraction(3, 10)),
    (0, 3, 0, Fraction(3, 10), Fraction(6, 5)),
    (0, 0, 0, Fraction(3, 2), Fraction(4, 5)),
    (0, 0, 0, Fraction(4, 5), Fraction(3, 2)),
    (0, 0, 1, Fraction(3, 2), Fraction(4, 5)),
    (0, 0, 1, Fraction(4, 5), Fraction(3, 2)),
    (0, 0, 2, Fraction(3, 2), Fraction(4, 5)),
    (0, 0, 2, Fraction(4, 5), Fraction(3, 2)),
    (0, 0, 3, Fraction(3, 2), Fraction(4, 5)),
    (0, 0, 3, Fraction(4, 5), Fraction(3, 2)),
    (0, 1, 0, Fraction(3, 2), Fraction(4, 5)),
    (1, 0, 0, Fraction(4, 5), Fraction(3, 2)),
    (0, 1, 1, Fraction(3, 2), Fraction(4, 5)),
    (1, 0, 1, Fraction(4, 5), Fraction(3, 2)),
    (0, 1, 2, Fraction(3, 2), Fraction(4, 5)),
    (1, 0, 2, Fraction(4, 5), Fraction(3, 2)),
    (0, 2, 0, Fraction(3, 2), Fraction(4, 5)),
    (2, 0, 0, Fraction(4, 5), Fraction(3, 2)),
    (0, 2, 1, Fraction(3, 2), Fraction(4, 5)),
    (2, 0, 1, Fraction(4, 5), Fraction(3, 2)),
    (0, 3, 0, Fraction(3, 2), Fraction(4, 5)),
    (3, 0, 0, Fraction(4, 5), Fraction(3, 2)),
    (1, 0, 0, Fraction(3, 2), Fraction(4, 5)),
    (0, 1, 0, Fraction(4, 5), Fraction(3, 2)),
    (1, 0, 1, Fraction(3, 2), Fraction(4, 5)),
    (0, 1, 1, Fraction(4, 5), Fraction(3, 2)),
    (1, 0, 2, Fraction(3, 2), Fraction(4, 5)),
    (0, 1, 2, Fraction(4, 5), Fraction(3, 2)),
    (1, 1, 0, Fraction(3, 2), Fraction(4, 5)),
    (1, 1, 0, Fraction(4, 5), Fraction(3, 2)),
    (1, 1, 1, Fraction(3, 2), Fraction(4, 5)),
    (1, 1, 1, Fraction(4, 5), Fraction(3, 2)),
    (1, 2, 0, Fraction(3, 2), Fraction(4, 5)),
    (2, 1, 0, Fraction(4, 5), Fraction(3, 2)),
    (2, 0, 0, Fraction(3, 2), Fraction(4, 5)),
    (0, 2, 0, Fraction(4, 5), Fraction(3, 2)),
    (2, 0, 1, Fraction(3, 2), Fraction(4, 5)),
    (0, 2, 1, Fraction(4, 5), Fraction(3, 2)),
    (2, 1, 0, Fraction(3, 2), Fraction(4, 5)),
    (1, 2, 0, Fraction(4, 5), Fraction(3, 2)),
    (3, 0, 0, Fraction(3, 2), Fraction(4, 5)),
    (0, 3, 0, Fraction(4, 5), Fraction(3, 2)),
]
COEF = [
    -25797505504, -25797774230, -9591260738, -9591260188, 82511574, 82511927,
    14876358, 14876421, 12648647809, 12648660732, 165854210, 165853489,
    -44612459, -44612665, -305042312, -305042160, 42066448, 42066668,
    -11784368, -11784445, 36968742783, 36968719388, 2743449849, 2743449573,
    -37957336, -37957306, -4052951025, -4052949582, 20433449, 20433393,
    34971723, 34971735, -1434098787, -1434098177, -157089961, -157089953,
    233005917, 233005884, 339204656, 339204672, -592841281193, -592841009154,
    21833864511, 21833813631, -3385568730, -3385566261, -204117638, -204117915,
    144259461318, 144259621568, 4718558598, 4718558469, 732861687, 732862169,
    -9452612880, -9452621871, -270402591, -270402854, 24527106, 24527719,
    386971086162, 386970957751, 24708210496, 24708221176, 490273079, 490272665,
    -59697493378, -59697492516, -5661302019, -5661301633, 5563969520, 5563970080,
    -35350878097, -35350853093, 7623428542, 7623427836, -2178254142, -2178255072,
    2444886806, 2444885757, 999984385327, 1000000000000, 158658477022, 158659516219,
    -16829206386, -16829167548, 2250430466, 2250433009, 658713792457, 658707236572,
    -4505758594, -4506148703, 4015463589, 4015442502, -39116076278, -39114989036,
    -3799248354, -3799173459, 17916602590, 17916495627, -544092800748, -544088148529,
    77465014902, 77465296152, -4262163427, -4262155095, 205529250966, 205527827054,
    22206452122, 22206384925, -64383640934, -64383477301, -179234322074, -179233848632,
    11617158140, 11617178533, 34821948646, 34821877447, -41297713171, -41297699737,
]
DENOM = 1000000000000
ZBOUND = Fraction(91109, 100000)


def main():
    n = len(BASIS)
    assert len(COEF) == n
    Z = ZBOUND
    # exact matrix elements <i|H_Z|j> and <i|j>
    num = Fraction(0)
    den = Fraction(0)
    for i in range(n):
        if COEF[i] == 0:
            continue
        ci = Fraction(COEF[i])
        for j in range(n):
            if COEF[j] == 0:
                continue
            cj = Fraction(COEF[j])
            s = overlap(BASIS[i], BASIS[j])
            h = hamiltonian(BASIS[i], BASIS[j], Z)
            num += ci * cj * h
            den += ci * cj * s
    assert den > 0, "the trial function has zero norm"
    quotient = num / den
    threshold = -Z * Z / 2
    print("basis functions: %d" % n)
    print("Rayleigh quotient <psi|H_b|psi>/<psi|psi> = %.15f" % float(quotient))
    print("ionisation threshold -b^2/2              = %.15f" % float(threshold))
    print("margin                                  = %+.3e"
          % float(threshold - quotient))
    if not quotient < threshold:
        raise SystemExit("the variational bound is NOT below the threshold")
    print('{"interval": ["1/2", "91109/100000"]}')


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Rigorous upper bound on the critical nuclear charge Z_c of the two-electron atom.

H_Z = -1/2 D_1 - 1/2 D_2 - Z/r_1 - Z/r_2 + 1/|r_1-r_2|   (infinite nuclear mass, atomic units)
Z_c = inf{ Z > 0 : inf sigma(H_Z) < -Z^2/2 }.

Method.  By the variational principle, for ANY trial function psi the Rayleigh quotient
    E[psi] = <psi|H_Z|psi> / <psi|psi>
is an upper bound on inf sigma(H_Z).  If E[psi] < -Z^2/2 then H_Z has a bound state below the
two-electron ionisation threshold, hence Z >= Z_c, i.e. Z_c <= Z.

Trial function: a Hylleraas expansion
    psi = sum_ijk c_ijk r1^i r2^j r12^k exp(-a(r1+r2))
with the coefficients c below.  Every matrix element is a CLOSED-FORM rational function of a
(Hylleraas integrals; no quadrature anywhere), so the inequality E[psi] < -Z^2/2 is decided in
exact rational arithmetic -- there is no floating point in the certificate and no error analysis
to bound.

Lower end: Z_c >= 1/2 (Lieb's N < 2Z+1 bound).
Prints {"interval": ["lo", "hi"]} on the last line, as the verification contract requires.
"""
import json
from fractions import Fraction as F
from math import comb, factorial

A = F('93/125')            # exponent, exact
Z = F('913/1000')            # charge at which the trial function is shown to bind
OMEGA = 8
C = [F(s) for s in ["-59267153/162989405", "-29644373/676666542", "1738401/590606585", "-8401029/868594243", "-1503409/461735013", "1170533/672658150", "-295601/856143561", "19776/685485781", "-89/90900391", "-39038381/891095666", "52618003/276614326", "-58695757/543111619", "32736559/686556345", "-230745/21634648", "550626/393738569", "-93033/962485370", "720/237761711", "2640274/897013869", "-1451201/13427958", "52170328/931899253", "-5956941/378973553", "1872331/962901048", "-73403/691722235", "325/221984436", "-7601161/785895263", "29955214/628225565", "-1373450/87377269", "2517286/791261445", "-254750/979287509", "2314/287813947", "-1866192/573154597", "-10421089/977081206", "372725/191684752", "-238382/916367093", "8091/872407148", "163155/93758593", "468252/334835041", "-57892/545552431", "7804/970656901", "-344584/998012047", "-51541/533224338", "1402/957606767", "8460/293244821", "2274/750930751", "-119/121540971", "-7409562/59488313", "61062415/983704998", "-2914427/143754647", "2289275/622315312", "-268570/713841509", "1311/67198826", "-337/807865677", "5071014/81693163", "-34751912/733980009", "10365646/772269207", "-1126857/618036494", "77667/665629046", "-2292/809041763", "-19785211/975909168", "7409320/552014769", "-2073775/714106499", "202518/787225753", "-4253/542645507", "3058019/831290280", "-1412013/774433282", "227319/883631929", "-9776/887553055", "-368613/979749272", "30394/260485525", "-7556/964079345", "15412/789983461", "-595/210026113", "-169/405131458", "3998726/688204177", "-438248/222432241", "75629/253845934", "-15478/760850553", "375/704195731", "-1954166/991834585", "91987/149267499", "-12483/192254701", "2095/939440899", "131466/441260755", "-60853/937216641", "3312/973136993", "-14864/730668217", "1719/770834801", "493/925782659", "-32125/983955852", "720/153980429", "-46/233691423", "3923/838979477", "-223/600041267", "-3/15240745", "2/154486927"]]


# ---------------------------------------------------------------- Hylleraas integrals
def _tr(A_, B_, a_):
    """int_{r1>r2>0} r1^A_ r2^B_ exp(-a_(r1+r2)) dr1 dr2  (exact)."""
    tot = F(0)
    for s in range(A_ + 1):
        coef = F(factorial(A_), factorial(A_ - s)) / a_ ** (s + 1)
        k = B_ + A_ - s
        tot += coef * F(factorial(k)) / (2 * a_) ** (k + 1)
    return tot


_J = {}
def J(p, q, r, alpha):
    """\\int\\int\\int r1^p r2^q r12^r e^{-alpha(r1+r2)} r1 r2 r12 dr1 dr2 dr12,
    triangle condition |r1-r2| <= r12 <= r1+r2;  exact rational value."""
    key = (p, q, r, alpha)
    if key in _J:
        return _J[key]
    r = int(r); P = p + 1; Q = q + 1; k = r + 2

    def od(n):
        return F(factorial(n)) / alpha ** (n + 1)

    s1 = F(0)
    for j in range(k + 1):
        s1 += comb(k, j) * od(P + k - j) * od(Q + j)
    s2 = F(0)
    for m in range(k + 1):
        cc = comb(k, m) * (-1) ** m
        s2 += cc * (_tr(k - m + P, m + Q, alpha) + _tr(k - m + Q, m + P, alpha))
    v = (s1 - s2) / (r + 2)
    _J[key] = v
    return v


# ---------------------------------------------------------------- exact operator algebra
def _add(dst, src, s=F(1)):
    for kk, vv in src.items():
        nv = dst.get(kk, F(0)) + s * vv
        if nv:
            dst[kk] = nv
        else:
            dst.pop(kk, None)
    return dst


def _shift(t, dp, dq, dr, cc=F(1)):
    out = {}
    for (p, q, r), v in t.items():
        key = (p + dp, q + dq, r + dr)
        out[key] = out.get(key, F(0)) + cc * v
    return {k: v for k, v in out.items() if v}


def _diff(t, var, a_):
    out = {}
    for e, cc in t.items():
        if e[var] > 0:
            ne = list(e); ne[var] -= 1
            key = tuple(ne)
            out[key] = out.get(key, F(0)) + cc * e[var]
        if var in (0, 1):
            out[e] = out.get(e, F(0)) - cc * a_
    return {k: v for k, v in out.items() if v}


def _lap(t, which, a_):
    """S-state Laplacian D_which in Hylleraas coordinates (r1, r2, r12 independent)."""
    o = 0 if which == 1 else 1
    out = {}
    _add(out, _diff(_diff(t, o, a_), o, a_))
    if which == 1:
        _add(out, _shift(_diff(t, 0, a_), -1, 0, 0, F(2)))
    else:
        _add(out, _shift(_diff(t, 1, a_), 0, -1, 0, F(2)))
    _add(out, _diff(_diff(t, 2, a_), 2, a_))
    _add(out, _shift(_diff(t, 2, a_), 0, 0, -1, F(2)))
    cross = _diff(_diff(t, o, a_), 2, a_)
    if which == 1:
        _add(out, _shift(cross, 1, 0, -1))
        _add(out, _shift(cross, -1, 2, -1), F(-1))
        _add(out, _shift(cross, -1, 0, 1))
    else:
        _add(out, _shift(cross, 0, 1, -1))
        _add(out, _shift(cross, 2, -1, -1), F(-1))
        _add(out, _shift(cross, 0, -1, 1))
    return out


def basis(Om):
    return [(i, j, k) for k in range(0, Om + 1, 2)
            for i in range(Om - k + 1) for j in range(Om - k + 1 - i)]


def rayleigh(a_, Z_, B, c):
    """Exact Rayleigh quotient c^T H c / c^T S c."""
    two = 2 * a_
    nnz = [(idx, F(co)) for idx, co in enumerate(c) if co]
    nS = nH = F(0)
    laps = {}
    for idx, ci in nnz:
        i, j, k = B[idx]
        laps[idx] = (_lap({(i, j, k): F(1)}, 1, a_), _lap({(i, j, k): F(1)}, 2, a_))
    for p1 in range(len(nnz)):
        idx1, c1 = nnz[p1]
        i, j, k = B[idx1]
        l1, l2 = laps[idx1]
        for p2 in range(p1, len(nnz)):
            idx2, c2 = nnz[p2]
            i2, j2, k2 = B[idx2]
            w = c1 * c2 * (1 if p1 == p2 else 2)
            s = J(i + i2, j + j2, k + k2, two)
            v = (-Z_ * J(i + i2 - 1, j + j2, k + k2, two)
                 - Z_ * J(i + i2, j + j2 - 1, k + k2, two)
                 + J(i + i2, j + j2, k + k2 - 1, two))
            t = F(0)
            for (p, q, r), co in l1.items():
                t += co * J(i2 + p, j2 + q, k2 + r, two)
            for (p, q, r), co in l2.items():
                t += co * J(i2 + p, j2 + q, k2 + r, two)
            nS += w * s
            nH += w * (-F(1, 2) * t + v)
    return nH / nS


def main():
    B = basis(OMEGA)
    assert len(B) == len(C), 'basis/vector length mismatch'
    E = rayleigh(A, Z, B, C)
    threshold = -Z * Z / 2
    print('exponent a      =', A)
    print('charge Z        =', Z, '=', float(Z))
    print('Rayleigh E[psi] =', E, '=', float(E))
    print('threshold -Z^2/2=', threshold, '=', float(threshold))
    print('binding margin  =', float(E - threshold))
    if not E < threshold:
        print('CERTIFICATE FAILS: the trial function does not bind at this charge')
        raise SystemExit(1)
    print('exact comparison in rational arithmetic: E < -Z^2/2 holds')
    print(json.dumps({'interval': ['1/2', STR_Z]}))


STR_Z = '913/1000'

if __name__ == '__main__':
    main()

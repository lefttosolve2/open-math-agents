"""Enclose H/wavelength for the extreme periodic deep-water Stokes wave.

The 84 exact binary64 coefficients and the weighted f formulation are from
Maxim Kolpakov, https://github.com/lefttosolve2/open-math-agents/pull/239731,
commit bd9e2f28bf4a94fe09103bc6e40cad1476d0be90. The log-coordinate
Chebyshev residual certificate and the elementary kernel quadrature are
from ipt01titus, PR 240725 at 84db30e024c357055c896d908708f0ccffeb05af.
This refinement uses sixteen residual subcells and 4096 trough panels.
README.md describes the estimates checked below.
"""

import json
from fractions import Fraction
from mpmath import iv
import numpy as np

iv.prec = 200
Z = iv.mpf(0)
O = iv.mpf(1)
PI = iv.pi
LN2 = iv.log(2)
BETA = O / 4


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def q(x):
    v = Fraction(x)
    return iv.mpf(v.numerator) / v.denominator


def hull(a, b):
    return iv.mpf([min(a.a, b.a), max(a.b, b.b)])


def inputs():
    al = [Fraction(float.fromhex(x)) for x in ALPHA_HEX]
    require(
        all(v == j * al[1] for j, v in enumerate(al)),
        "Expected multiples of the leading exponent",
    )
    coeff = [q(float.fromhex(x)) for x in COEF_HEX]
    rows = [coeff[21 * j : 21 * (j + 1)] for j in range(4)]
    v0 = sum(rows[0])
    kappa = 2 * iv.exp(3 * v0)
    return list(map(q, al)), rows, v0, kappa


def poly_jet(row, z):
    p, dp = row[-1], 0
    for c in reversed(row[:-1]):
        dp = dp * z + p
        p = p * z + c
    return p, dp


def at_node(s, aa, rows, kappa):
    sh, ch = iv.sin(s / 2), iv.cos(s / 2)
    rho = 2 * sh
    z = iv.mpc(ch, sh) ** 2
    arg = (s - PI) * aa[1] / 2
    base = (rho ** aa[1]) * iv.mpc(iv.cos(arg), iv.sin(arg))
    rho_over = iv.mpc(sh, ch)
    h, rhodh, factor = 0, 0, 1
    for al, row in zip(aa, rows):
        p, dp = poly_jet(row, z)
        h += factor * p
        rhodh += factor * (rho * dp - al * rho_over * p)
        factor *= base
    rhodh *= iv.mpc(0, 1) * z
    th = (PI - s) / 6 - h.imag
    return iv.exp(3 * h.real) * (ch + 3 * rhodh.real) - kappa * iv.sin(th)


def globals_for_residual(aa, rows, kappa, s0):
    vs, ws, cv, cw = Z, Z, Z, Z
    ch = lambda x: (iv.exp(x) + iv.exp(-x)) / 2
    for j, (al, row) in enumerate(zip(aa, rows)):
        for k, c in enumerate(row):
            freq = k + al / 2
            val = abs(c) * (iv.mpf(3) ** al) * ch(freq / 8)
            vs += val
            ws += val * (al * ch(O / 16) + 3 * freq)
            cv += abs(c) * (k if j == 0 else 1)
            cw += abs(c) * (k if j == 0 else al + freq)
    majorant = iv.exp(3 * vs) * (ch(O / 16) + 3 * ws) + kappa * ch(O / 48 + vs)
    mu = aa[1]
    near_exp = (kappa / 2) * iv.exp(3 * cv * s0**mu)
    near_const = near_exp * (O / 2 + 3 * cw + 3 * cv) + kappa * (cv + O / 6)
    return cv, majorant, (near_const * s0 ** (mu - BETA)).b


def box_values(s, aa, rows, derivative=False):
    rho = 2 * iv.sin(s / 2)
    v, im, di = Z, Z, Z
    ct = iv.cos(s / 2) / rho if derivative else Z
    for al, poly in zip(aa, rows):
        power = rho**al
        for k, c in enumerate(poly):
            ang = al * (s - PI) / 2 + k * s
            sn, cs = iv.sin(ang), iv.cos(ang)
            v += c * power * cs
            im += c * power * sn
            if derivative:
                di += c * power * ((k + al / 2) * cs + al * ct * sn)
    return v, (PI - s) / 6 - im, -O / 6 - di


def subcell_tables(N, divisions):
    # T_k(y)=cos(k arccos(y)), y in [-1,1]; endpoint antiderivatives.
    ys = [q(Fraction(2 * j, divisions) - 1) for j in range(divisions + 1)]
    angles = [iv.atan2(iv.sqrt(1 - y * y), y) for y in ys]
    table = []
    for j in range(divisions):
        left, right = ys[j : j + 2]
        vals = [[iv.cos(k * ang) for k in range(N + 1)] for ang in angles[j : j + 2]]
        dif = [v - u for u, v in zip(*vals)]
        integrals = [right - left, (right**2 - left**2) / 2]
        integrals.extend(
            dif[k + 1] / (2 * (k + 1)) - dif[k - 1] / (2 * (k - 1)) for k in range(2, N)
        )
        ranges = [iv.cos(k * hull(angles[j + 1], angles[j])) for k in range(N)]
        table.append((left, right, ranges, integrals))
    return table


def trough_mass_upper(panels=2048):
    """Upper bound for V(pi)/pi by integration of a decreasing function."""
    step = PI / (2 * panels)
    total = PI**BETA * step * (1 + iv.log(2 / step))
    for j in range(1, panels):
        t = step * j
        weight = (PI - t) ** BETA - t**BETA
        total += step * weight * iv.log(1 / iv.tan(t / 2))
    return (2 * total / (BETA * PI**2)).b


def uniform_residual(aa, rows, v0, kappa, trough_mass):
    """Enclose the defect and retain the cell data needed for the physical height."""
    s0 = PI / 2**128
    cv, M, crest = globals_for_residual(aa, rows, kappa, s0)
    e0 = (2 / PI) * iv.exp(3 * (v0 - cv * s0 ** aa[1]))
    j0 = crest * s0 ** (1 + BETA) / (1 + BETA)
    J = hull(-j0, j0)
    mass_coeff = iv.tan(PI * BETA / 2) / (BETA * (1 + BETA))
    mass_cap = (PI * trough_mass).b
    crest_shift = crest * s0**BETA / ((1 + BETA) * e0)
    height_cells = [(s0, hull(-crest_shift, crest_shift), mass_coeff * s0**BETA / e0)]
    dmax = (
        crest
        * (1 + (kappa + crest * s0**BETA) / (e0 * (1 + BETA)))
        / (e0 - crest * s0**BETA / (1 + BETA))
    ).b
    rmax = (crest * s0**BETA).b
    N = 56
    ang = [PI * (2 * j + 1) / (2 * N) for j in range(N)]
    nodes = [iv.cos(t) for t in ang]
    dct = [[iv.cos(k * t) for t in ang] for k in range(1, N)]
    tail_unit = 2 * N * M * q(Fraction(8, 7)) / 8**N
    avg_R = (crest * s0**BETA / (1 + BETA)).b
    tables = subcell_tables(N, 16)
    count = 0
    for octave in range(-128, 0):
        parts = 1
        high = PI * iv.mpf(2) ** (octave + 1)
        while not high * (iv.exp(4 * LN2 / parts) - 1) < O / 8:
            parts *= 2
        half = O / (2 * parts)
        for i in range(parts):
            mid = iv.mpf(octave) + (2 * i + 1) * half
            sm = PI * iv.exp(mid * LN2)
            nodes_s = [sm * iv.exp(half * LN2 * x) for x in nodes]
            ys = [s * LN2 * at_node(s, aa, rows, kappa) for s in nodes_s]
            coeffs = [sum(ys) / N]
            coeffs.extend(
                2 * sum(w * y for w, y in zip(weights, ys)) / N for weights in dct
            )
            tail = tail_unit * sm * iv.exp(8 * half * LN2) * LN2
            err = hull(-tail, tail)
            for x0, x1, tr, ti in tables:
                du = half * (x1 - x0)
                ss = sm * iv.exp(half * LN2 * hull(x0, x1))
                W = sum(c * t for c, t in zip(coeffs, tr)) + err
                R = W / (ss * LN2)
                Jbox = J + hull(Z, du) * W
                J += half * sum(c * t for c, t in zip(coeffs, ti)) + du * err
                v, theta, _ = box_values(ss, aa, rows)
                E = 2 * iv.sin(ss / 2) * iv.exp(3 * v)
                Ep = kappa * iv.sin(theta) + R
                require(E > 0 and E - Jbox > 0, "Nonpositive integrated profile")
                length = sm * (iv.exp(half * LN2 * x1) - iv.exp(half * LN2 * x0))
                mass = min(mass_cap, (mass_coeff * ss.b ** (1 + BETA)).b)
                height_cells.append((length, -Jbox / E, mass / E))
                defect = ss ** (1 - BETA) * (Ep * Jbox / E - R) / (E - Jbox)
                dmax = max(dmax, abs(defect).b)
                rmax = max(rmax, abs(R).b)
                avg_R = max(avg_R, (abs(Jbox) / ss).b)
            count += 1
    return rmax, dmax, avg_R, count, height_cells, J


ALPHA_HEX = [
    "0x0.0p+0",
    "0x1.9af8c06605e40p-1",
    "0x1.9af8c06605e40p+0",
    "0x1.343a904c846b0p+1",
]
COEF_HEX = [
    "-0x1.325cce94ab346p-2",
    "-0x1.3de891b31b0b5p-3",
    "-0x1.527867ab55e4cp-9",
    "-0x1.a5d84c80c7a93p-7",
    "-0x1.ad22e44e419adp-7",
    "-0x1.5c18ffc2cc402p-8",
    "0x1.f60e3237fb050p-9",
    "0x1.2e2e88b784708p-7",
    "0x1.25cbc25937ed5p-7",
    "0x1.1820086666acdp-8",
    "-0x1.83fb96c61c130p-10",
    "-0x1.22eb1b1020288p-8",
    "-0x1.4b20ac143cce5p-9",
    "0x1.4a164c1af4f95p-9",
    "0x1.592ee3ef1d8a7p-8",
    "0x1.248359a3860d3p-10",
    "-0x1.93ffe35533a4fp-8",
    "-0x1.4e8bcb58664f3p-8",
    "0x1.1d9be0dc86229p-10",
    "-0x1.a957a9f34cf30p-8",
    "0x1.1c1b49425277fp-7",
    "-0x1.97bb6082e3d62p-3",
    "-0x1.f967268a90f1dp-5",
    "-0x1.0505df16736d6p-7",
    "0x1.3bbfb3616b981p-7",
    "0x1.b227ca6c8a05fp-7",
    "0x1.75806dc41dbacp-7",
    "0x1.038337a9b0766p-7",
    "0x1.533c798f72d10p-8",
    "0x1.1687f29b39298p-8",
    "0x1.26f4c8ad9c39cp-8",
    "0x1.febde6427a880p-9",
    "0x1.35a4cbc59b9d6p-11",
    "-0x1.3f27f604c6c4ap-8",
    "-0x1.1bc5b46f16ba4p-7",
    "-0x1.b7e165f443640p-8",
    "-0x1.679cb96a1a5dap-10",
    "-0x1.25a03fc3dea0bp-9",
    "-0x1.bfb873838d400p-8",
    "0x1.0e476b91e2362p-7",
    "0x1.04374b48e9cadp-7",
    "-0x1.e2e8573d49149p-10",
    "-0x1.ca0063b9241bfp-5",
    "-0x1.7e93be46cad22p-9",
    "0x1.b37c21dcd4243p-7",
    "0x1.1b7115f552a00p-6",
    "0x1.3a683a397192dp-6",
    "0x1.3ffce5145c0e9p-6",
    "0x1.0e2dc547ac016p-6",
    "0x1.3cd04a62ff9f6p-7",
    "0x1.1cfc400de8d5dp-10",
    "-0x1.779ffc0b0d643p-8",
    "-0x1.014ebaa84a7f8p-7",
    "-0x1.53afee1a11242p-8",
    "-0x1.483e3d4d7f546p-10",
    "-0x1.53915a50088ddp-11",
    "-0x1.b45fbbd61e71bp-9",
    "-0x1.1f0342075ace3p-9",
    "0x1.429f96e174575p-8",
    "0x1.4974eb521dc1fp-10",
    "-0x1.aabd0de0862c2p-11",
    "-0x1.9f545882bc36bp-8",
    "-0x1.59f6247c66fd5p-16",
    "0x1.11756a660bbcep-7",
    "0x1.029d6e7e18832p-5",
    "0x1.ca927f93bda9fp-6",
    "0x1.07102cf05e863p-6",
    "0x1.d5b4a0270b1fep-8",
    "0x1.1a68f84bffe74p-8",
    "0x1.772a8eae42e0dp-8",
    "0x1.01915fc6a206dp-7",
    "0x1.e35eba81846bbp-8",
    "0x1.5af9790803825p-9",
    "-0x1.57495622b3720p-8",
    "-0x1.9c5b5f238df85p-7",
    "-0x1.ee8a665e91fb0p-7",
    "-0x1.8169e5e8bb713p-7",
    "-0x1.072f346267591p-7",
    "-0x1.808b9347d5c19p-7",
    "-0x1.2975949dff064p-6",
    "-0x1.1a0f8e0dbebe1p-7",
    "-0x1.f7e05f21c0187p-8",
    "-0x1.2580f72b8907ep-14",
    "0x1.b53a0fad1542bp-25",
]


def down(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


def flo(x):
    return float(down(float(x.a)))


def fhi(x):
    return float(up(float(x.b)))


def log_bound(y, upper):
    """Directed binary64 bound for log(y), y>=1, using the atanh series."""
    require(np.all(np.isfinite(y)) and np.all(y >= 1), "Logarithm domain")
    m, e = np.frexp(y)
    m = m * 2.0
    e = e - 1
    rnd = up if upper else down
    opposite = down if upper else up
    t = np.maximum(0, rnd(rnd(m - 1) / opposite(m + 1)))
    square = np.maximum(0, rnd(t * t))
    h = 0.0
    for j in range(14, -1, -1):
        h = rnd(rnd(1.0 / (2 * j + 1)) + rnd(square * h))
    logm = rnd(rnd(2 * t) * h)
    # 2*(1/3)^31/(31*(1-1/9)) < 1e-14.
    if upper:
        logm = up(logm + 1e-14)
    return rnd(rnd(e * (fhi(LN2) if upper else flo(LN2))) + logm)


def mesh():
    xs = [Fraction(0)]
    for j in range(-27, 0):
        start = Fraction(1, 2 ** (-j))
        count = max(64, int(start * 512))
        xs.extend(start * (1 + Fraction(i, count)) for i in range(count))
    return xs + [Fraction(1)]


def kernel_corners(edges):
    n = len(edges) - 1
    gl = np.zeros((n + 1, n + 1))
    gh = np.zeros_like(gl)
    tangents = [iv.tan(x / 2) for x in edges[:-1]]
    tl = np.array([flo(x) for x in tangents])
    th = np.array([fhi(x) for x in tangents])
    for i in range(2, n):
        j = slice(1, i)
        denlo = down(tl[i] - th[j])
        denhi = up(th[i] - tl[j])
        require(np.all(denlo > 0), "Indistinguishable mesh nodes")
        ratlo = np.maximum(1, down(down(tl[i] + tl[j]) / denhi))
        rathi = np.maximum(1, up(up(th[i] + th[j]) / denlo))
        gl[i, j] = np.maximum(0, down(log_bound(ratlo, False) / fhi(PI)))
        gh[i, j] = up(log_bound(rathi, True) / flo(PI))
    return gl, gh


def upper_D(aa, rows, v0, kappa, bound_R):
    """Bound the weighted derivative norm, separating the crest and finite cells."""
    xs = mesh()
    edges = [PI * q(x) for x in xs]
    n = len(xs) - 1
    lengths = [PI * q(y - x) for x, y in zip(xs, xs[1:])]
    ww = np.array([fhi(4 * (b**BETA - a**BETA)) for a, b in zip(edges, edges[1:])])
    wl = np.array(
        [max(0, flo(4 * (b**BETA - a**BETA))) for a, b in zip(edges, edges[1:])]
    )
    use_from = xs.index(Fraction(1, 2**18))
    cutoff = edges[use_from]
    cv, _, _ = globals_for_residual(aa, rows, kappa, edges[1])
    ang = (cv + O / 6) * cutoff ** aa[1]
    near = PI / 6 + hull(-ang, ang)
    cosv = [iv.cos(near)]
    av = [None]
    bv = [None]
    gamma = iv.sin(near).a
    emin = ((2 / PI) * iv.exp(3 * (v0 - cv * edges[1] ** aa[1]))).a
    tmax = near.b
    trough = xs.index(Fraction(15, 16))
    for p in range(1, n):
        s = hull(edges[p], edges[p + 1])
        v, th, _ = box_values(s, aa, rows)
        if p >= trough or not th > 0:
            # One derivative check per subcell at the trough also supplies the sign there.
            cells = [
                box_values(
                    hull(
                        edges[p] + lengths[p] * j / 32,
                        edges[p] + lengths[p] * (j + 1) / 32,
                    ),
                    aa,
                    rows,
                    p >= trough,
                )
                for j in range(32)
            ]
            v = hull(min(vv.a for vv, _, _ in cells), max(vv.b for vv, _, _ in cells))
            th = hull(min(tt.a for _, tt, _ in cells), max(tt.b for _, tt, _ in cells))
            if p >= trough:
                require(
                    all(slope < -q("0.01") for _, _, slope in cells), "Terminal slope"
                )
        if p < trough:
            require(th > 0, "Interior sign")
        require(th < 1, "Angle upper bound")
        tmax = max(tmax, th.b)
        sinv = iv.sin(th)
        cvp = iv.cos(th)
        sinv = hull(max(Z, sinv.a), sinv.b)
        E = 2 * iv.sin(s / 2) * iv.exp(3 * v)
        Ib = (E + hull(-edges[p + 1] * bound_R, edges[p + 1] * bound_R)) / kappa
        require(Ib > 0, "Ibar lower bound")
        gamma = min(gamma, (Ib / edges[p + 1]).a)
        emin = min(emin, (E / edges[p + 1]).a)
        cosv.append(cvp)
        av.append(cvp / (3 * Ib))
        bv.append(sinv / (3 * Ib**2))
    require(
        near > 0 and near < 1 and gamma > q("0.2") and emin > q("0.10"),
        "Profile bounds",
    )
    rt = iv.sqrt(3)
    mellin = iv.tan(PI * BETA / 2) / BETA
    h = O / iv.sqrt(2)
    t = 1 + BETA
    local = iv.tan(PI * BETA / 2) / (rt * t) + 4 * h**t * (
        (-iv.log(h)) / t + 1 / t**2
    ) / (rt * PI)
    si, co = iv.sin(near), iv.cos(near)
    ea = abs(co / (rt * si) - 1)
    eb = abs(si * co / (rt * si**2) - 1)
    ymax = (PI + cutoff) / 2
    k1 = (1 / ymax - iv.cos(ymax) / iv.sin(ymax)) / ymax
    small = (
        local
        + (ea + eb / t) * mellin / rt
        + 3 * k1 * cutoff ** (1 - BETA) * PI ** (1 + BETA) / (4 * rt * PI * t)
    ).b
    best = fhi(small)
    gl, gh = kernel_corners(edges)
    clo = np.zeros(n)
    chi = np.zeros(n)
    qs = np.arange(n)
    dslo = np.array([flo(x) for x in lengths])
    dshi = np.array([fhi(x) for x in lengths])
    for p in range(n):
        low = np.minimum(p, qs)
        high = np.maximum(p, qs)
        far = (high - low) >= 2
        gmin = gl[high + 1, low]
        gmax = gh[high, low + 1]
        fmin = np.where(far, np.maximum(0, down(dslo[p] * gmin)), 0.0)
        fmax = up(dshi[p] * gmax)
        near_ig = {}
        for j in range(max(0, p - 1), min(n, p + 2)):
            l, u = min(p, j), max(p, j)
            d = (edges[u + 1] - edges[l]).b
            sx = min(
                O,
                ((edges[p + 1] + edges[j + 1]) / 2).b,
                (PI - (edges[p] + edges[j]) / 2).b,
            )
            fac = (4 if p == j else 2) * sx / (1 - d**2 / 24)
            fmax[j] = fhi(lengths[p] * (1 + iv.log(fac / lengths[p])) / PI)
            if p >= use_from:
                near_ig[j] = lengths[j] * (1 + iv.log(fac / lengths[j])) / PI
        endhi = up(chi + up(fhi(cosv[p]) * fmax))
        if p >= use_from:
            a, b = av[p], bv[p]
            lo = down(down(flo(a) * gmin) - up(fhi(b) * endhi))
            hi = up(up(fhi(a) * gmax) - down(max(0, flo(b)) * clo))
            piece = up(np.maximum(np.abs(lo), np.abs(hi)) * ww)
            for j, ig in near_ig.items():
                require(j > 0, "First cell has unbounded pointwise weight")
                base = a.b * ig / (edges[j] ** (1 - BETA))
                if (a.a * gmin[j] - b.b * endhi[j]) >= 0:
                    val = base - max(Z, b.a) * clo[j] * wl[j]
                else:
                    val = base + b.b * endhi[j] * ww[j]
                piece[j] = max(0, fhi(val))
            require(np.all(np.isfinite(piece)) and np.all(piece >= 0), "Row terms")
            # Standard summation of n nonnegative numbers, gamma_(n-1);
            # this dyadic factor dominates its reciprocal correction.
            fac_sum = 1.0 + 2 * n * 2.0 ** (-52)
            row = up(up(piece.sum() * fac_sum) * fhi(edges[p + 1] ** (1 - BETA)))
            best = max(best, float(row))
        clo = np.maximum(0, down(clo + down(max(0, flo(cosv[p])) * fmin)))
        chi = endhi
    return iv.mpf(best), gamma, emin, tmax, mellin, small


def as_fraction(endpoint):
    sign, mantissa, exponent, _ = endpoint
    value = Fraction((-1 if sign else 1) * mantissa)
    return value * Fraction(2) ** exponent


def report_interval(x, digits=16):
    scale = 10**digits
    low, high = map(as_fraction, x._mpi_)
    a = (low * scale).__floor__()
    b = (high * scale).__ceil__()

    def fmt(i):
        require(i > 0, "Expected positive steepness")
        return f"{i//scale}.{i%scale:0{digits}d}"

    return [fmt(a), fmt(b)]


def main():
    aa, rows, v0, kappa = inputs()
    trough_mass = trough_mass_upper(4096)
    require(trough_mass < q("0.819"), "Finite-period kernel mass")
    R, delta, J, count, height_cells, Jpi = uniform_residual(
        aa, rows, v0, kappa, trough_mass
    )
    D, gamma, gE, thmax, M, small = upper_D(aa, rows, v0, kappa, R)
    require(D < q("0.76") and delta < q("1e-10"), "Linear or residual check failed")
    rad = (q("1.01") * delta / (1 - D)).b
    p = M / 3
    require(p < 1 and PI**BETA < 2 and rad < q("1e-6"), "Perturbation constants")
    require(
        gamma - 2 * rad > O / 8 and thmax + 2 * rad < PI / 2,
        "Ball or positivity hypothesis",
    )
    lip = D + 2448 * rad
    require(lip < 1 and delta + lip * rad <= rad, "Banach hypotheses")
    vpi = sum(
        iv.mpf(2) ** al * sum(c * (-1 if j % 2 else 1) for j, c in enumerate(poly))
        for al, poly in zip(aa, rows)
    )
    h0 = sum(poly[0] for poly in rows)
    S0 = 3 * iv.mpf(2) ** (2 * O / 3) * iv.exp(2 * vpi + h0) / (4 * PI * kappa)
    amplitude = kappa * rad / 3
    log_integral = Z
    for length, shift, mass_over_E in height_cells:
        error = amplitude * mass_over_E
        ratio = 1 + shift + hull(-error, error)
        require(length > 0 and ratio > 0, "Height integral domain")
        log_integral += length * iv.log(ratio)
    Epi = 2 * iv.exp(3 * vpi)
    trough_error = amplitude * PI * trough_mass
    trough_ratio = 1 + (hull(-trough_error, trough_error) - Jpi) / Epi
    require(trough_ratio > 0, "Trough height domain")
    result = report_interval(
        S0 * trough_ratio ** (2 * O / 3) * iv.exp(log_integral / (3 * PI))
    )
    require(Fraction(result[1]) - Fraction(result[0]) < Fraction(1, 10**8), "Width")
    print(
        "log cells",
        count,
        "R<=",
        fhi(R),
        "delta<=",
        fhi(delta),
        "mean R error<=",
        fhi(J),
        "D<=",
        fhi(D),
        "crest D<=",
        fhi(small),
        "radius<=",
        fhi(rad),
        "E/s>=",
        flo(gE),
        "trough mass<=",
        fhi(trough_mass),
    )
    print(json.dumps({"interval": result}))


if __name__ == "__main__":
    main()

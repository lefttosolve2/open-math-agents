"""Upper bound for the topological entropy of the classical Hénon map.
Adapted from jaykobdetar, Left to Solve #261688, under Apache-2.0.
Changes: asymmetric metric, graph-constrained return lengths, paired arc
counts, complex neighborhood norm bounds, and discounted series.
"""

import json
from fractions import Fraction as Q
from math import isqrt

import numpy as np

LO = "0.46469925638150530472874437751318275375134370866588181847733776333828420806284360035578904685950136768245149775"
HI = "0.62915"
S = 10**8
RHO = 65427100
KAPPA = 54557000
ALPHA = 11400000
BETA = 6500000
LAG = 6
LEVEL = 11


def series(x, n):
    assert x >= 0
    p = u = Q(1)
    for j in range(1, n + 1):
        u = u * x / j
        p += u
    return p, u


def exp_lower(x, n=56):
    return series(x, n)[0]


def exp_hi(x, steps):
    # 0<=x<(steps+2)/2
    assert 0 <= 2 * x < steps + 2
    p = u = Q(1)
    for j in range(1, steps + 1):
        u = u * x / j
        p += u
    return p + 2 * u * x / (steps + 1)


def det_sign(a):
    d = 1
    # fraction free elimination
    n = len(a)
    for k in range(n - 1):
        pivot = a[k][k]
        assert pivot != 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                y = a[i][j] * pivot - a[i][k] * a[k][j]
                assert y % d == 0
                a[i][j] = y // d
        d = pivot
    return a[-1][-1]


def calc_tower(n):
    # compressed tower of Newhouse et al., equations (11), (12).
    r = (2, 2, 2, 2, 5, 5, 6, 5, 2, 2, 6, 7, 6)
    rows = (
        "1111110000110",
        "0000000100001",
        "0000000010000",
        "0000000001000",
        "1120000000000",
        "1100000000000",
        "2000000000000",
        "2220000000000",
        "0000000011000",
        "1111111100000",
        "2222200000000",
        "2220000000000",
        "2222200000000",
    )
    assert (
        len(r) == len(rows) == 13 and sum(r) == 52 and all(len(i) == 13 for i in rows)
    )

    def test(x, y):
        return (
            det_sign(
                [
                    [x**k * (i == j) - int(s) * y**k for j, s in enumerate(row)]
                    for i, (k, row) in enumerate(zip(r, rows))
                ]
            )
            < 0
        )

    x = Q(n)
    d = 10**115
    v = int(d * exp_hi(x, 96)) + 1
    assert test(v, d)
    return v


poly = [(-1330, 420), (1320, 133), (1245, -140), (-1060, -500)]


def markers(d, x, z, outer):
    out = np.ones(len(x), dtype=bool)
    for (a, b), (c, e) in zip(poly, poly[1:] + poly[:1]):
        h, k = c - a, e - b
        if outer:
            out &= (
                h * (300 * (z + (h < 0)) - d * b) - k * (1000 * (x + (k > 0)) - d * a)
                <= 0
            )
        else:
            out &= (
                h * (300 * (z + (h > 0)) - d * b) - k * (1000 * (x + (k < 0)) - d * a)
                < 0
            )
    return out


def graph(K=10, start=5, outside=False):
    R = 3 * (1 << start) // 2
    x, z = np.mgrid[-R:R, -R:R].reshape(2, -1).astype(np.int64)
    for k in range(start, K + 1):
        d = 1 << k
        R = 3 * d // 2
        span = 2 * R
        if k > start:
            x = np.repeat(2 * x, 4) + np.tile([0, 0, 1, 1], len(x))
            z = np.repeat(2 * z, 4) + np.tile([0, 1, 0, 1], len(z))
        good = ~markers(d, x, z, False) if outside else markers(d, x, z, True)
        tag = np.sort((x[good] + R) * span + (z[good] + R))
        x = tag // span - R
        z = tag % span - R
        xl = np.minimum(x**2, (x + 1) ** 2)
        xh = np.maximum(x**2, (x + 1) ** 2)
        l = (10 * d * d + 3 * d * z - 14 * xh - 1) // (10 * d)
        h = (10 * d * d + 3 * d * (z + 1) - 14 * xl) // (10 * d) + 1
        cnt = h - l
        f = np.repeat(np.arange(len(x)), cnt)
        y = np.repeat(l - cnt.cumsum() + cnt, cnt) + np.arange(cnt.sum())
        nxt = (y + R) * span + (x[f] + R)
        g = np.minimum(len(x) - 1, np.searchsorted(tag, nxt))
        ok = tag[g] == nxt
        f = f[ok]
        g = g[ok]
        while True:
            a = np.bincount(g, minlength=len(x)) > 0
            b = np.bincount(f, minlength=len(x)) > 0
            ok = a[f] & b[g]
            if ok.all():
                break
            f = f[ok]
            g = g[ok]
        keep = a & b
        p = keep.cumsum() - 1
        f = p[f]
        g = p[g]
        x = x[keep]
        z = z[keep]

    return x, z, f, g


def trap():
    vertices = [(Q(x, 1000), Q(y, 1000)) for x, y in poly]
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    for (x, y), (u, v) in edges:

        def side(a, b, x=x, y=y, u=u, v=v):
            return (u - x) * (b - y) - (v - y) * (a - x)

        assert sum(side(*p) < 0 for p in vertices) == 2
        for (a, b), (c, d) in edges:

            def image(t, a=a, b=b, c=c, d=d, side=side):
                h = a + t * (c - a)
                return side(1 + b + t * (d - b) - Q(7, 5) * h * h, Q(3, 10) * h)

            f = image(0)
            A = (image(1) + image(-1)) / 2 - f
            B = image(1) - f - A
            assert max(f, image(1)) < 0
            if A < 0 and 0 < -B / (2 * A) < 1:
                assert image(-B / (2 * A)) < 0


def geometry():
    trap()
    out, _, _, _ = graph(5, outside=True)
    assert len(out) == 3 and 2 * (int(out.max()) + 1) < -(1 << 5)
    d = 1 << LEVEL
    x, z, f, g = graph(LEVEL)
    assert len(x) == 129094 and len(f) == 392373
    assert 10 * x.min() >= -13 * d and 10 * (x.max() + 1) <= 13 * d
    assert np.all(z[g] == x[f])
    # Count possible x_n cells at the end of a positive run of length >= 2
    # followed by a marked run. Two past entries and five starting at n
    # must be high. The sixth starting at n must be low.
    high = 2 * x >= d
    past = np.ones(len(x), dtype=bool)
    for _ in range(2):
        past = np.bincount(g[(past & high)[f]], minlength=len(x)) > 0
    future = ~high
    for _ in range(LAG - 1):
        future = high & (np.bincount(f[future[g]], minlength=len(x)) > 0)
    assert len(np.unique(x[past & future])) == 30
    return x, z, f, g


def log_fixed(a, b):
    # Bounds on S**2 times ln(a/b), for 1 <= a/b <= 2.
    assert b <= a <= 2 * b
    g, h = a - b, a + b
    s = S * S
    g2 = g * g
    h2 = h * h
    low = high = 0
    u, v = s * g // h, -(-s * g // h)
    for j in range(1, 24, 2):
        low += u // j
        high -= (-v) // j
        u = u * g2 // h2
        v = -(-v * g2 // h2)
    return 2 * low, 2 * high + 3 * v


LL, LU = log_fixed(2, 1)


def log_up(a, b):
    # Return an integer upper bound on S times ln(a/b).
    assert a > 0 and b > 0
    k = a.bit_length() - b.bit_length()
    a <<= max(-k, 0)
    b <<= max(k, 0)
    if a < b:
        a *= 2
        k -= 1
    return -(-(log_fixed(a, b)[1] + k * (LU if k >= 0 else LL)) // S)


def one(i, d):
    x = max(abs(i), abs(i + 1))
    x = 100 * x + d  # add 0.01 for the complex disk
    d *= 100
    h = 14 * x
    return log_up((h + isqrt(h * h + 30 * d * d) + 1), 10 * d)


def signmetric(x, z):
    if x < 0 <= z:
        return 26
    if z < 0 <= x:
        return -36
    return 0


def weight(x, z, y, d):
    # X coordinates in units of 1/m. Matrix denominators are 10*m.
    m = d * d
    scale = 10 * m
    h = d * x
    l = d * y
    coords = [(h, h + d), (l, l + d)]
    # enclose x_2,x_3,x_4
    for _ in range(3):
        (a, b), (c, e) = coords[-2:]
        low = (scale * m + 3 * m * a - 14 * max(c * c, e * e)) // scale
        x0 = min(max(0, c), e)
        high = -((-scale * m - 3 * m * b + 14 * x0 * x0) // scale)
        # for the final sign even an empty overapproximation can be left loose
        coords.append((low, high))
    p = signmetric(x, z)
    end = {signmetric(i, j) for i in coords[4] for j in coords[3]}
    v = 0
    mat = [(1, 0, 0, 1)]
    for aa, bb in coords[:4]:
        q = max(aa, min(bb, -m // 4))
        v += 14 * q * q + 7 * m * q - 10 * m * m
        mat = [
            (-28 * j * A + 3 * m * C, -28 * j * B + 3 * m * D, scale * A, scale * B)
            for j in (aa, bb)
            for A, B, C, D in mat
        ]
    mx = 0
    # Impose the trace bound on every corner of the four intervals.
    for A, B, C, D in mat:
        e = (
            30 * (100 * A * A + 30 * C * C)
            - 2 * p * (100 * A * B + 30 * C * D)
            + 100 * (100 * B * B + 30 * D * D)
        )
        h = 2 * (30 * A * C - p * (A * D + B * C) + 100 * B * D)
        for q in end:
            mx = max(mx, e + q * h)
    f = log_up(mx, (3000 - p * p) * scale**8)
    # W = log(norm)/4 - kappa*sum(f)/4 - rho
    w = -((-f + 2 * (KAPPA * v // (10 * m * m))) // 8) - RHO
    # A second bound from the positive half line avoids loss at the saddle.
    if p == 0 and end == {0} and all(a >= 0 for a, b in coords[:4]):
        w = min(0, w)
    return w


def potentials(x, f, g, d, w, beta, alpha, s=4, iters=100):
    # memory l=0,1,...,s-1 is the number of previous consecutive
    # positive (x>=1/2) steps, capped at s-1.
    bad = 2 * x[f] < d
    ii = f[bad]
    jj = g[bad]
    ww = w[bad]
    ff = f[~bad]
    gg = g[~bad]
    vv = w[~bad]
    u = np.zeros((s, len(x)), dtype=np.int64)
    for i in range(iters):
        r = np.zeros_like(u)
        out = np.zeros(len(x), np.int64)
        np.maximum.at(out, ii, ww + u[0, jj] + beta + alpha)
        r[:-1] = np.maximum(0, out - alpha)
        r[-1] = out
        for j in range(s):
            np.maximum.at(
                r[j], ff, vv + u[min(s - 1, j + 1), gg] + (beta if j < s - 1 else 0)
            )
        if np.all(r <= u):
            return (i, u.max())
        u = r
    return (iters, u.max())


def chart_checks():
    r, h, w = Q(2, 1000), Q(15, 10000), Q(19, 1000)
    a, b, c = Q(7, 5), Q(3, 10), Q(57, 100)
    lower, ratio = 2*a*c, Q(23, 100)
    assert (5*r)**2 < b*w*w
    assert 1 + b + 2*a*w < lower
    assert b < ratio * (lower - a*w - ratio)
    assert w*ratio/(1-ratio) < Q(6, 1000)
    assert (2*r*b/Q(54, 100)+h)/(lower-1-b) < Q(13, 1000)
    assert Q(19, 1000)/(2*c-w) < Q(2, 100)
    assert exp_hi(Q(2, 100), 16) < Q(103, 100)
    assert 5*r + w == Q(29, 1000)
    # Taylor error on radius 1.02, then a cosine change on 10*N pieces.
    t = Q(255, 1000)
    assert (Q(193, 100)**2)*t < 1
    assert (5*r+w) * t**5/(1-t) < h/20
    assert 4*Q(22, 7)/10 < Q(1258, 1000)
    u = Q(1258, 1000)/7
    assert 1 + u*u/(2*(1-u*u)) < Q(102, 100)
    assert exp_hi(Q(1258, 1000), 32)*Q(113,100)+Q(1,10) < Q(41,10)
    R = Q(43, 10)*h
    assert 2*Q(6,1000)+R*lower/(lower-1) < Q(3,100)
    assert exp_hi(Q(3,100),16)*Q(41,10) < Q(43,10)
    assert R*R + b*(R/lower+w*ratio)**2 < (4*r)**2


def cover_count(xs):
    # Each interval contains three consecutive bins, including endpoints.
    start = None
    count = 0
    for x in np.unique(xs):
        if start is None or x >= start + 3:
            start = int(x)
            count += 1
    return count


def excursions(x, f, g, tube_log):
    high = 2*x >= 1 << LEVEL
    def predecessor(u):
        return np.bincount(f[u[g]], minlength=len(x)) > 0

    def successor(u):
        return np.bincount(g[u[f]], minlength=len(x)) > 0

    past = future = np.ones(len(x), dtype=bool)
    for _ in range(5):
        past = successor(high & past)
        future = predecessor(high & future)
    assert 100*int(x[high & future].min()) >= 57*(1 << LEVEL)
    assert Q(3, 1 << LEVEL) < Q(15, 10000)
    # The last low has six high successors. At the first low the five
    # immediately preceding sites of the marked run must all be high.
    ends = ~high & predecessor(high & future)
    backwards = ends.copy()
    def entry(first_low):
        u = first_low & ~high
        for _ in range(5):
            u = high & predecessor(u)
        return u

    generic = cover_count(x[past & entry(~high)])
    assert generic <= 10
    # Both accumulators include the empty prefix. Values below -100*S
    # can never return to zero in these twenty steps.
    neg = -200*S
    total = np.zeros(len(x), dtype=np.int64)
    peak = total.copy()
    def propagate(values):
        out = np.full(len(x), neg, dtype=np.int64)
        np.maximum.at(out, g, values[f])
        return out

    result = {}
    for n in range(1, 21):
        if n <= 6:
            permitted = high if n < 6 else ~high
            total[~permitted] = neg
            peak[~permitted] = neg
        total += tube_log
        peak = np.maximum(peak, total)
        if n >= 6:
            reachable = (peak >= 0) & ends
            assert reachable.any() == entry(backwards).any()
            if reachable.any():
                bins = cover_count(x[past & entry(backwards)])
                logmax = Q(int(peak[reachable].max()), S)
                subdivisions = ceil_exp(logmax)
                result[n] = (bins, subdivisions)
            backwards = predecessor(backwards)
        total, peak = propagate(total), propagate(peak)
    print("Interior returns: length -> (exit intervals, subdivisions)", result)
    assert set(result) == {9, *range(11,21)}
    return result


def ceil_exp(u):
    upper = exp_hi(u, 72)
    return -(-upper.numerator // upper.denominator)


def growth(x, z, f, g):
    d = 1 << LEVEL
    # Product of single step norms for subdividing arbitrary runs.
    norm_table = np.array(
        [one(i, d) for i in range(-3 * d // 2, 3 * d // 2)], dtype=np.int64
    )
    assert abs(norm_table).max() < 2 * S
    charge = norm_table[x[f] + 3 * d // 2] - 75500000
    u = np.zeros(len(x), dtype=np.int64)
    for _ in range(100):
        v = np.zeros_like(u)
        np.maximum.at(v, f, charge + u[g])
        if np.all(v <= u):
            break
        u = v
    assert np.all(u[f] >= charge + u[g])
    assert exp_hi(Q(int(u.max()), S), 32) < 4

    counts = excursions(x, f, g, norm_table[x + 3 * d // 2])

    # Four-step norm, with the memory of low coordinates.
    w = np.array(
        [weight(int(i), int(j), int(l), d) for i, j, l in zip(x[f], z[f], x[g])],
        dtype=np.int64,
    )
    assert abs(w).max() < 2 * S
    rounds, m = potentials(x, f, g, d, w, BETA, ALPHA, LAG, 100)
    assert rounds < 100 and m < 2 * S
    print(
        "Boxes, edges, potential sweeps, scaled maximum", len(x), len(f), rounds, int(m)
    )


    return counts


def constants(counts):
    # For x>=0, log(one-step norm) minus kappa * f(x) is concave.
    # Tangent at x=0.63135 with the exact quadratic correction.
    a, b, t, k = Q(7, 5), Q(3, 10), Q(63135, 100000), Q(KAPPA, S)
    h = (a * t) ** 2 + b
    v = isqrt(h.numerator * S**4 // h.denominator)
    y0, y1 = Q(v, S * S), Q(v + 1, S * S)
    assert y0 * y0 <= h <= y1 * y1
    lam = a * t + y1
    slope = max(abs(a / y - k * (2 * a * t + 1 - b)) for y in (y0, y1))
    top = Q(log_up(lam.numerator, lam.denominator), S) - k * (
        a * t * t + (1 - b) * t - 1
    )
    rho = Q(RHO, S)
    assert top + slope * slope / (4 * k * a) < rho
    assert exp_hi(rho, 32) < Q(193, 100)
    assert exp_hi(k * Q(338, 100), 32) < 7
    # Geometric constants for the positive runs.
    assert Q(1, 1 << LEVEL) < Q(1, 2000)
    assert exp_hi(Q(1), 32) < Q(11, 4)
    assert exp_hi(k*Q(119,100), 24) < 2
    A, s = Q(41,2), Q(114,1000)
    t = 1/exp_lower(s)
    # Exact sum for the polynomial tail, with a correction for short arcs.
    def good(bins):
        # ceil(n/2)+4 <= (n+9)/2
        c = Q(10*bins,4)
        full = c*t*((1+t)/(1-t)**3+18/(1-t)**2+81/(1-t))
        for n in range(1, 31):
            cost = 4*ceil_exp(Q(755*n,1000))
            if n >= 5:
                cost = min(cost, 10*bins*((n+1)//2+4)**2)
            full += (cost-c*(n+9)**2)*t**n
        return full

    base = 1/exp_lower(s + A*Q(BETA,S))
    cost = sum(good(bins)*arcs*base**n for n,(bins,arcs) in counts.items())
    rate = s + A*Q(BETA,S) - Q(755,1000)
    assert rate > 0
    tail = 1/exp_lower(rate)
    cost += good(10)*5*tail**21/(1-tail)
    cost /= exp_lower(A*Q(ALPHA,S))
    print("Pair series upper bound in millionths", -(-cost.numerator*10**6//cost.denominator))
    assert cost < 1
    return (A*rho+s)/(1+A)


def main():
    chart_checks()
    assert __debug__
    calc_tower(LO)
    upper = constants(growth(*geometry()))
    assert Q(LO) < upper < Q(HI)
    print(json.dumps({"interval": [LO, str(upper)]}))


if __name__ == "__main__":
    main()

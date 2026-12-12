"""Entropy of the classical Henon map. Apache-2.0.
Adapted from rgoldman73-dev #263399 and jaykobdetar #261688.
New short-return matrix enclosures, length-dependent charges,
two-state summation, analytic and graph checks. See README.md.
"""
import json
from fractions import Fraction as Q
from math import isqrt

import numpy as np

LO = "0.46469925638150530472874437751318275375134370866588181847733776333828420806284360035578904685950136768245149775"
HI = "0.6193"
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



    # Four-step norm, with the memory of low coordinates.
    w = np.array(
        [weight(int(i), int(j), int(l), d) for i, j, l in zip(x[f], z[f], x[g])],
        dtype=np.int64,
    )
    assert abs(w).max() < 2 * S
    rounds, m = potentials(x, f, g, d, w, BETA, ALPHA, LAG, 100)
    assert rounds < 100 and m < 132000000
    print(
        "Boxes, edges, potential sweeps, scaled maximum", len(x), len(f), rounds, int(m)
    )


    return w


def constants():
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

FINE = 13
SHORT = 24
LAST = 150
NEG = -1000 * S


def neighbours(f, g, mask):
    return np.bincount(f[mask[g]], minlength=len(mask)) > 0


def highs(f, g, high, count):
    ok = np.ones_like(high)
    for _ in range(count):
        ok = neighbours(f, g, high & ok)
    return ok


def coarse(x, z, f, g, w):
    d = 1 << LEVEL
    high = 2*x >= d
    def propagate(a, src, dst, cost):
        out = np.full(len(x), NEG, dtype=np.int64)
        np.maximum.at(out, dst, a[src] + cost)
        return out

    # W at the last low and following step. Require six following highs.
    end = np.where(high & highs(f,g,high,4), 0, NEG)
    end = propagate(end, g, f, w)
    end[~high] = NEG
    end = propagate(end, g, f, w)
    end[high] = NEG
    paths = [end]
    start = np.where(highs(g,f,high,1), 0, NEG)
    for i in range(5):
        start = propagate(np.where(high,start,NEG),f,g,w if i else 0)
    start[high] = NEG
    first = np.flatnonzero(start > NEG//2)

    # Independent maximum log prefix cost on paths to a final low.
    logL = np.array([one(i,d) for i in range(-3*d//2,3*d//2)])[x+3*d//2]
    peak = np.where(end > NEG//2,np.maximum(logL,0),NEG)
    out = {}
    for m in range(6,LAST+1):
        scores = start[first] + paths[0][first]
        ok = scores > NEG//2
        if ok.any():
            cells = first[ok]
            assert np.all(peak[cells] >= 0)
            if m > SHORT:
                bins = {}
                for k,s,t in zip(x[cells].tolist(), scores[ok].tolist(), peak[cells].tolist()):
                    p,j = bins.get(k,(NEG,0))
                    bins[k] = (max(p,s),max(j,t))
                out[m] = [(Q(-p,S), Q(j,S)) for p,j in bins.values()]
        else:
            assert m in (6,7,8,10)
        # Paths grouped by number of initial consecutive high cells.
        candidates = [propagate(a,g,f,w) for a in paths]
        paths = [np.where(high,NEG,np.maximum.reduce(candidates))]
        paths += [np.where(high,a,NEG) for a in candidates[:5]]
        tmp = propagate(peak,g,f,0)
        peak = np.where(tmp < 0, NEG, np.maximum(0,logL+tmp))
    return out


def chart_count(rows, edges, x, d, m):
    # Hulls of real derivative products, plus errors for complex arguments.
    # For each cell, a,b,c,e are intervals for the entries in row order.
    R = 10**9
    def norm(M):
        a,b,c,e = [max(-l,u) for l,u in M]
        return isqrt((30*a*a + 100*b*b + 9*c*c + 30*e*e)//30) + 1

    identity = ((R,R), (0,0), (0,0), (R,R))
    table = {i:(identity,0) for i in rows[5]}
    peak = R
    for j in range(5,m):
        current = {}
        for i, (M, err) in table.items():
            k = int(x[i])
            def entry(ab, cd):
                nums = [-28*t*v for t in (k,k+1) for v in ab]
                return ((min(nums)+3*d*cd[0])//(10*d),
                        -(-(max(nums)+3*d*cd[1])//(10*d)))
            a,b,c,e = M
            B = (entry(a,c),entry(b,e),a,b)
            h = 14*(100*max(abs(k),abs(k+1))+d)
            L = h + isqrt(h*h+30*(100*d)**2) + 1
            newerr = -(-(err*L+28*d*norm(M))//(1000*d))
            peak = max(peak, norm(B)+newerr)
            current[i] = B,newerr
        table = {}
        for i,k,_ in edges[j]:
            B,err = current[i]
            if k in table:
                old,t = table[k]
                err = max(err,t)
                B = tuple((min(u,a),max(v,b)) for (u,v),(a,b) in zip(B,old))
            table[k] = B,err
    return (peak+R-1)//R


def fine():
    d = 1 << FINE
    x,z,f,g = graph(FINE)
    assert len(x) == 751938 and len(f) == 2323969
    assert np.all(z[g] == x[f])
    high = 2*x >= d
    future = {k:high & highs(f,g,high,k+3) for k in (1,4)}
    past = {k:highs(g,f,high,k) for k in (1,4)}
    cache = {}
    out = {}
    for m in [9,*range(11,SHORT+1)]:
        # Index 5 is the first low. Index m-1 is the last low.
        rows = [high if i < 5 or i >= m else ~high if i == 5
                else np.ones_like(high) for i in range(m+2)]
        rows[0] = rows[0] & past[1]
        rows[m-1] = ~high
        rows[m+1] = high & highs(f,g,high,4)
        for i in reversed(range(m+1)):
            rows[i] = rows[i] & neighbours(f,g,rows[i+1])
        for i in range(1,m+2):
            rows[i] = rows[i] & neighbours(g,f,rows[i-1])
        edges = []
        for i in range(m+1):
            layer = []
            for t in np.flatnonzero(rows[i][f] & rows[i+1][g]).tolist():
                u,v = int(f[t]),int(g[t])
                if i and t not in cache:
                    cache[t] = weight(int(x[u]),int(z[u]),int(x[v]),d)
                layer.append((u,v,cache[t] if i else 0))
            edges.append(layer)
        cells = [np.flatnonzero(r).tolist() for r in rows]
        charts = chart_count(cells,edges,x,d,m)
        # Classify by high stretches of length at least nine at either end.
        for a in (1,4):
            for b in (1,4):
                starts = {u:0 for u in cells[0] if past[a][u]}
                for i in range(5):
                    nxt = {}
                    for u,v,w in edges[i]:
                        if u in starts:
                            nxt[v] = max(nxt.get(v,NEG),starts[u]+w)
                    starts = nxt
                # Value by initial low cell and number of high steps
                # already taken since the most recent low.
                tail = {v:[0]*6 for v in cells[m+1] if future[b][v]}
                for i in range(m,4,-1):
                    prev = {}
                    for u,v,w in edges[i]:
                        if v not in tail:
                            continue
                        if high[u]:
                            vals = [w+t for t in tail[v][1:]]+[NEG]
                        else:
                            vals = [w+tail[v][0]]*6
                        if u in prev:
                            vals = [max(l,r) for l,r in zip(prev[u],vals)]
                        prev[u] = vals
                    tail = prev
                scores = {}
                for u,r in starts.items():
                    if u in tail and r+tail[u][0] > NEG//2:
                        k = int(x[u])
                        scores[k] = max(scores.get(k,NEG), r+tail[u][0])
                # Cover by six-bin intervals and retain the individual
                # maximum score of each interval.
                prices = []
                for k in sorted(scores):
                    if not prices or k >= left+6:
                        left = k
                        prices.append(scores[k])
                    else:
                        prices[-1] = max(prices[-1],scores[k])
                out[m,a,b] = (charts, [Q(-p,S) for p in prices])
        print(m,charts,[(len(p),min(p,default=0)) for c,p in list(out.values())[-4:]],flush=True)
    return out


def analytic():
    a, b = Q(7,5), Q(3,10)
    c, w, r, h = a, Q(19,1000), Q(2,1000), Q(75,100000)
    decay = Q(29,100)
    assert (5*r)**2 <= b*w*w and (1+b+2*a*w) < c
    assert decay*(c-a*w-decay) > b
    assert w*decay/(1-decay) < Q(8,1000)
    assert (2*r*b/Q(54,100)+h)/(c-1-b) < Q(31,1000)
    assert Q(39,1000)/(1-w) < Q(4,100)
    assert exp_hi(Q(4,100),24) < Q(105,100)
    assert exp_hi(Q(KAPPA,S)*Q(299,100),32) < 6
    assert Q(6,1<<FINE) < h and Q(1,1<<LEVEL) < h
    # Chebyshev tail on the images of the parameter disks.
    lam = Q(78,10)
    assert (lam + 1/lam)/2 < 4 and Q(193,100)**3 < lam
    y = Q(11,7)  # pi/2 < 11/7
    assert exp_hi(y/6,32) < Q(13,10)
    tail = 2*(5*r+w)*exp_hi(y*7/6,32)/(1-Q(13,10)/lam)
    assert 6*tail / lam**5 < Q(13,100)*h
    assert exp_hi(y,32)*Q(118,100)+Q(13,100) < Q(59,10)
    R = Q(63,10)*h
    assert 2*Q(8,1000)+R*c/(c-1) < Q(4,100)
    assert exp_hi(Q(4,100),32)*Q(59,10) < Q(63,10)
    assert R**2 + b*(R/c+w*decay**5)**2 < (3*r)**2


GRID = 10**30


def up(x):
    # ceil enclosure on GRID for exp(x). Scale by 256 and square 8 times.
    a, b = abs(x.numerator), 256*x.denominator
    assert a <= b
    total = term = GRID
    for k in range(1,22):
        if x >= 0:
            term = -(-(term*a)//(k*b))
        else:
            term = term*a//(k*b)
        total += term
    z = total+term if x >= 0 else -(-(GRID*GRID)//total)
    for _ in range(8):
        z = -(-z*z//GRID)
    return Q(z,GRID)


def series_check(short, long):
    A, s = Q(1453,100), Q(11,100)
    t = up(-s)
    assert 0 < t < 1
    # n = i+3k for i=1,2,3. The degree is N_i+k.
    v = t**3
    G = {1:Q(0),4:Q(0)}
    for i in (1,2,3):
        n = (i+7)//3+4
        G[1] += 7*t**i*n*n
        G[4] += 7*t**i*(n*n*v/(1-v)+2*n*v/(1-v)**2+v*(1+v)/(1-v)**3)

    shared = Q(0)
    for m, boxes in long.items():
        # exp(j) bounds a prefix norm product. Round upwards for a
        # whole number of subdivisions using exp(j) + 1.
        shared += sum(up(j-s*m-A*p)+up(-s*m-A*p) for p,j in boxes)
    beta, alpha = Q(BETA,S), Q(ALPHA,S)
    rate = Q(755,1000)
    ratio = up(rate-s-A*beta)
    assert ratio < 1
    m = LAST+1
    shared += 4000*5*up(rate*(m-5)-s*m-A*(beta*(m-4)+alpha-Q(132,100)))/(1-ratio)
    M = {}
    for a in (1,4):
        for b in (1,4):
            value = shared
            for m in [9,*range(11,SHORT+1)]:
                J, prices = short[m,a,b]
                value += J*sum(up(-s*m-A*p) for p in prices)
            M[a,b] = G[a]*value
    ceil = lambda x: -(-10**6*x.numerator//x.denominator)
    print("Matrix upper entries in millionths", {i:ceil(z) for i,z in M.items()})
    assert min(M.values()) >= 0 and max(M[1,1],M[4,4]) < 1
    assert (1-M[1,1])*(1-M[4,4]) > M[1,4]*M[4,1]
    return (A*Q(RHO,S)+s)/(A+1)


def main():
    if not __debug__:
        raise ValueError("Assertions must be enabled")
    constants()
    analytic()
    calc_tower(LO)
    x,z,f,g = geometry()
    weights = growth(x,z,f,g)
    long = coarse(x,z,f,g,weights)
    short = fine()
    upper = series_check(short,long)
    assert Q(LO) < upper < Q(HI)
    print(json.dumps({"interval":[LO,str(upper)]}))


if __name__ == "__main__":
    main()

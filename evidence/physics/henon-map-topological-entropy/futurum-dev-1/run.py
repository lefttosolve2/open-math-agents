"""Certificate for the classical Henon map. Run with Python 3.12."""
import json
from fractions import Fraction
from math import factorial, isqrt

# Every interval endpoint is an integer in units 1/D.
D = 1 << 60
N = 512
U = "0.65427061442106"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceildiv(n, d):
    return -((-n) // d)


def rat(n, d=1):
    return n * D // d, ceildiv(n * D, d)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def mul(x, y):
    p = [a*b for a in x for b in y]
    return min(p) // D, ceildiv(max(p), D)


def magnitude(x):
    return max(0, x[0], -x[1]), max(-x[0], x[1])


def square(x):
    lo, hi = magnitude(x)
    return lo*lo // D, ceildiv(hi*hi, D)


def root(x):
    require(x[0] >= 0, "negative radicand")
    return isqrt(x[0]*D), isqrt(x[1]*D) + 1


def div(x, y):
    require(y[0] > 0, "nonpositive denominator")
    return (min(a*D // b for a in x for b in y),
            max(ceildiv(a*D, b) for a in x for b in y))


ONE = rat(1)
A = rat(7, 5)
B = rat(3, 10)
TWO_A = rat(14, 5)
NEG_TWO_A = rat(-14, 5)
Q = rat(7, 10)
S = root(B)


def image(x, z):
    return sub(add(ONE, mul(B, z)), mul(A, square(x)))


def norm1(x):
    v = mul(TWO_A, magnitude(x))
    return mul(rat(1, 2), add(v, root(add(square(v), rat(6, 5)))))


P = div(sub(root(add(square(Q), rat(28, 5))), Q), TWO_A)
RHO = norm1(P)
KAPPA = div(TWO_A, mul(root(add(square(mul(TWO_A, P)), rat(6, 5))),
                        add(Q, mul(TWO_A, P))))


def log_upper(upper):
    # log(q) <= 4096*(q^(1/4096)-1), inputs scaled by D
    require(upper > 0, "nonpositive log bound")
    for _ in range(12):
        upper = isqrt(upper*D) + 1
    return 4096*(upper-D)


def axis(i, n):
    require(D % (2*n) == 0, "inexact grid coordinates")
    step = D // (2*n)
    return (6*i-3*n)*step, (6*i+6-3*n)*step


def successors(i, j, n):
    # Exact floor index of each extreme; z' has exactly index i.
    l = 6*i-3*n
    m = 6*j-3*n
    d = 2*n
    def cell(sq, z):
        return (25*d*d + 3*z*d - 14*sq) // (120*n)
    lo = cell(max(l*l, (l+6)**2), m)
    hi = cell(max(0, l, -l-6)**2, m+6)
    return [(k, i) for k in range(max(lo, 0), min(hi, n-1)+1)]


def prune(boxes, n):
    # A finite number of deletion rounds suffices for an outer cover.
    for _ in range(24):
        active, targets = set(), set()
        for i, j in boxes:
            for t in successors(i, j, n):
                if t in boxes:
                    active.add((i, j))
                    targets.add(t)
        smaller = active & targets
        if len(smaller) == len(boxes):
            break
        boxes = smaller
    return boxes


def graph():
    n = 16
    boxes = {(i, j) for i in range(n) for j in range(n)}
    while True:
        boxes = prune(boxes, n)
        if n == N:
            break
        boxes = {(2*i+a, 2*j+b) for i, j in boxes
                 for a in (0, 1) for b in (0, 1)}
        n *= 2
    edges = {s: [t for t in successors(*s, n) if t in boxes] for s in boxes}
    keep = {s for s in boxes if axis(s[0], n)[1] > -D}
    todo = list(keep)
    while todo:
        for t in edges[todo.pop()]:
            if t not in keep:
                keep.add(t)
                todo.append(t)
    return {s: edges[s] for s in keep}


def triple_ratio(z, x, y):
    # A(y) A(x) A(z); A(v) has diagonal (-2av,0) and off-diagonals sqrt(b).
    l, m, r = (mul(NEG_TWO_A, v) for v in (z, x, y))
    ml = add(mul(m, l), B)
    e = add(mul(r, ml), mul(B, l))
    f = mul(S, add(mul(r, m), B))
    g = mul(S, ml)
    h = mul(B, m)
    plus = root(add(square(add(e, h)), square(sub(f, g))))
    minus = root(add(square(sub(e, h)), square(add(f, g))))
    num = mul(rat(1, 2), add(plus, minus))
    den = mul(mul(norm1(z), norm1(x)), norm1(y))
    return min(D, div(num, den)[1])


def score(box):
    x, z = (axis(i, N) for i in box)
    drift = sub(sub(ONE, mul(Q, x)), mul(A, square(x)))
    base = log_upper(div(norm1(x), RHO)[1]) + mul(KAPPA, drift)[1]
    if x[0] >= 0:
        base = min(base, -mul(mul(A, KAPPA), square(sub(x, P)))[0])
    r = triple_ratio(z, x, image(x, z))
    loss = min(0, log_upper(r))
    return ceildiv(100000*(3*base + loss), 3*D)


def verify_graph(edges, period_two):
    w = {s: score(s) for s in edges}
    v = dict.fromkeys(edges, 0)
    for _ in range(100):
        nxt = {s: max([v[s]] + [w[s]+v[t] for t in ts])
               for s, ts in edges.items()}
        if nxt == v:
            break
        v = nxt
    # Separate, edge-wise certificate check; convergence is not assumed.
    for s, ts in edges.items():
        for t in ts:
            require(w[s]+v[t] <= v[s], "positive residual")
    audit_cycles(edges, w, period_two)
    audit_scores(edges, v)
    return len(edges), sum(map(len, edges.values())), max(v.values())


def audit_cycles(edges, weights, period_two):
    def index(interval):
        lo, hi = ((2*v+3*D)*N // (6*D) for v in interval)
        require(0 <= lo == hi < N, "ambiguous periodic cell")
        return lo

    fixed = (index(P), index(P))
    require(fixed in edges.get(fixed, ()) and weights[fixed] <= 0,
            "fixed cell loop or score")
    i, j = map(index, period_two)
    first, second = (i, j), (j, i)
    require(i != j and second in edges.get(first, ()) and first in edges.get(second, ())
            and weights[first]+weights[second] <= 0, "period two cycle or score")


# Independent rational audit. Only the graph, candidate potential and map
# parameters are inputs; none of the primary interval or score routines are used.
PREC = 10**24


def sqrt_bracket(r):
    require(r >= 0, "audit square root domain")
    k = isqrt((r.numerator * PREC**2) // r.denominator)
    return Fraction(k, PREC), Fraction(k+1, PREC)


def up(n, d):
    return -divmod(-n, d)[0]


# 2*atanh(1/3) = log 2. Bound the remainder after powers through 31.
LOG_TAIL = Fraction(9, 4*33*3**33)
LOG2_LO = 2*sum(Fraction(1, j*3**j) for j in range(1, 32, 2))
LOG2_HI = LOG2_LO + LOG_TAIL


def rational_log_upper(r):
    require(r > 0, "audit log domain")
    a, b = r.numerator, r.denominator
    e = a.bit_length()-b.bit_length()
    if e >= 0:
        b <<= e
    else:
        a <<= -e
    if a < b:
        a *= 2
        e -= 1
    # r = 2**e * (a/b), 1 <= a/b < 2.
    t = up((a-b)*PREC, a+b)
    t2 = up(t*t, PREC)
    power, total = t, 0
    for j in range(1, 32, 2):
        total += up(power, j)
        power = up(power*t2, PREC)
    return (e*(LOG2_HI if e >= 0 else LOG2_LO)
            + Fraction(2*total, PREC) + LOG_TAIL)


def audit_triple_norm(slopes, h, b):
    # In (x,z), propagate each column through three companion matrices
    # multiplied by h. At the corners all matrix entries are integers.
    hb = 3*h//10
    maximum = 0
    for left in slopes[0]:
        for middle in slopes[1]:
            for right in slopes[2]:
                e, f, g, k = left, hb, h, 0
                for u in (middle, right):
                    e, f, g, k = u*e+hb*g, u*f+hb*k, h*e, h*f
                # Change the metric by diag(1,sqrt(b)). Scale by 30*h**6.
                maximum = max(maximum, 30*(e*e+k*k)+100*f*f+9*g*g)
    trace = Fraction(maximum, 30*h**6)
    delta_hi = sqrt_bracket(trace*trace-4*b**6)[1]
    return sqrt_bracket((trace+delta_hi)/2)[1]


def audit_scores(edges, potential):
    a, b = Fraction(7, 5), Fraction(3, 10)
    q = 1-b
    # Rationalize the fixed point formula: p = 2/(q+sqrt(q*q+4*a)).
    dl, dh = sqrt_bracket(q*q+4*a)
    pl, ph = 2/(q+dh), 2/(q+dl)

    def norm_bound(t, side):
        return (t+sqrt_bracket(t*t+4*b)[side])/2

    rho_lo = norm_bound(2*a*pl, 0)
    kl = 2*a/(sqrt_bracket((2*a*ph)**2+4*b)[1]*(q+2*a*ph))
    kh = 2*a/(sqrt_bracket((2*a*pl)**2+4*b)[0]*(q+2*a*pl))
    h = 50*(2*N)**2  # divisible by every slope's denominator and by 10

    def describe(lo, hi):
        near, far = max(0, lo, -hi), max(abs(lo), abs(hi))
        slopes = (-2*a*h*lo, -2*a*h*hi)
        require(all(t.denominator == 1 for t in slopes), "nonintegral audit slope")
        return (tuple(t.numerator for t in slopes), norm_bound(2*a*near, 0),
                norm_bound(2*a*far, 1))

    grid = [Fraction(3*i, N)-Fraction(3, 2) for i in range(N+1)]
    cells = [describe(x, y) for x, y in zip(grid, grid[1:])]
    bases = []
    for i, (_, _, norm_hi) in enumerate(cells):
        xl, xh = grid[i:i+2]
        drift_hi = 1-q*xl-a*max(0, xl, -xh)**2
        base = rational_log_upper(norm_hi/rho_lo) + max(kl*drift_hi, kh*drift_hi)
        if xl >= 0:
            distance = max(0, pl-xh, xl-ph)
            base = min(base, -a*kl*distance**2)
        bases.append(base)

    for (i, j), targets in edges.items():
        xl, xh = grid[i:i+2]
        zl, zh = grid[j:j+2]
        yl = 1+b*zl-a*max(xl*xl, xh*xh)
        yh = 1+b*zh-a*max(0, xl, -xh)**2
        ys, yn, _ = describe(yl, yh)
        zs, zn, _ = cells[j]
        xs, xn, _ = cells[i]
        norm_hi = audit_triple_norm((zs, xs, ys), h, b)
        ratio = norm_hi/(zn*xn*yn)
        loss = min(0, rational_log_upper(ratio)) if ratio < 1 else 0
        weighted = 100000*(bases[i]+Fraction(loss, 3))
        weight = up(weighted.numerator, weighted.denominator)
        for t in targets:
            require(weight+potential[t] <= potential[i, j], "independent edge audit")


def audits():
    # The positive root of a M^2 - (1+b)M - 1 is 10/7.
    a, b = Fraction(7, 5), Fraction(3, 10)
    m = Fraction(10, 7)
    require(a*m*m == (1+b)*m+1 and m < Fraction(3, 2), "trap")
    require(2*a > 1+b, "negative strip uniqueness")
    u = Fraction(U)
    require(sum(u**j / factorial(j) for j in range(25)) > Fraction(RHO[1], D),
            "upper endpoint too low")
    # The geometric bound for the tail gives a rigorous negative control.
    low = Fraction("0.65427")
    partial = sum(low**j / factorial(j) for j in range(21))
    tail = low**21 / factorial(21) / (1-low/22)
    require(partial+tail < Fraction(RHO[0], D), "fixed point negative control")
    # Prime period two: solve x+z=(1-b)/a, az^2=1-(1-b)x.
    disc = sub(rat(28, 5), mul(rat(3), square(Q)))
    px = div(add(Q, root(disc)), TWO_A)
    pz = div(sub(Q, root(disc)), TWO_A)
    def overlaps(x, y):
        return max(x[0], y[0]) <= min(x[1], y[1])
    require(px[0] > pz[1] and overlaps(image(px, pz), pz)
            and overlaps(image(pz, px), px), "period two orbit audit")
    require(mul(norm1(px), norm1(pz))[0] > square(RHO)[1],
            "period two one-step norm obstruction")
    # Characteristic polynomial from the two-step trace and determinant.
    tr = 4*(1-b)**2-4*a+2*b
    require(tr == Fraction(-76, 25), "period two trace")
    mag = -tr
    def multiplier_poly(v):
        return v*v-mag*v+b*b
    require(multiplier_poly(Fraction(3)) < 0 < multiplier_poly(Fraction(31, 10))
            and Fraction(31, 10) < Fraction(RHO[0], D)**2,
            "period two expansion audit")
    # Exact direct rational evaluation of image extremes on all finest x cells
    # and extreme z cells, auditing signs, offsets and floor conventions.
    for i in range(N):
        for j in (0, N-1):
            x, z = [[Fraction(v, D) for v in axis(h, N)] for h in (i, j)]
            lo = 1+b*z[0]-a*max(v*v for v in x)
            hi = 1+b*z[1]-a*max(0, x[0], -x[1])**2
            l, r = ((v+Fraction(3, 2))*N//3 for v in (lo, hi))
            require(successors(i, j, N) ==
                    [(k, i) for k in range(max(0, l), min(N-1, r)+1)],
                    "transition audit")
    return px, pz


if __name__ == "__main__":
    import sys
    period_two = audits()
    stats = verify_graph(graph(), period_two)
    print("boxes=%d edges=%d potential_max=%d" % stats, file=sys.stderr)
    print(json.dumps({"interval": ["0.46469", U]}))

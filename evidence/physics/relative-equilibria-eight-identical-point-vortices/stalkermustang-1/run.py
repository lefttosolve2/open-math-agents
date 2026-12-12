"""Complete list of the equilibria of eight identical planar vortices.

The 19 physical root certificates, boundary Hessian tests, and limiting
partition checks are adapted from Open Math Agents PR 218342 (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/pull/218342
The logarithmic critical-point counts, boundary multiplicity, nonphysical
root certificates, and resulting exact count are new in this contribution.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
import numpy as np


RADIUS = Q(1, 10**9)
SIZE = 15


def preconditioner(jacobian):
    # Floating guesses affect only which rational matrix is tried.
    aug = [
        [float(a) for a in row] + [float(i == j) for j in range(SIZE)]
        for i, row in enumerate(jacobian)
    ]
    for k in range(SIZE):
        j = max(range(k, SIZE), key=lambda i: abs(aug[i][k]))
        aug[k], aug[j] = aug[j], aug[k]
        lead = aug[k][k]
        aug[k] = [a / lead for a in aug[k]]
        for i in range(SIZE):
            if i != k:
                x = aug[i][k]
                aug[i] = [a - x * b for a, b in zip(aug[i], aug[k])]
    return [[Q(round(v * 10**10), 10**10) for v in row[SIZE:]] for row in aug]


def verify(center):
    xy = center + [Q(0)]
    assert xy[-2] > RADIUS and max(map(abs, xy)) < 4
    field = [-v for v in xy]
    jac = [[-int(i == j) for j in range(16)] for i in range(16)]
    separations = []
    for i, j in combinations(range(8), 2):
        u = [xy[2 * i + k] - xy[2 * j + k] for k in range(2)]
        rr = sum(t * t for t in u)
        assert rr > Q(9, 16)
        separations.append(rr)
        for k in range(2):
            field[2 * i + k] += u[k] / rr
            field[2 * j + k] -= u[k] / rr
            for l in range(2):
                v = int(k == l) / rr - 2 * u[k] * u[l] / rr**2
                for a, b in ((i, j), (j, i)):
                    jac[2 * a + k][2 * a + l] += v
                    jac[2 * a + k][2 * b + l] -= v
    jac = [r[:SIZE] for r in jac[:SIZE]]
    A = preconditioner(jac)

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    err = max(
        sum(abs(int(i == j) - dot(row, col)) for j, col in enumerate(zip(*jac)))
        for i, row in enumerate(A)
    )
    norm = max(sum(map(abs, row)) for row in A)
    q = err + norm * 10000 * RADIUS
    displacement = max(abs(dot(row, field[:SIZE])) for row in A)
    assert q < 1 and displacement + q * RADIUS < RADIUS
    # A squared-distance change is <= 2*(2 coordinates)*(8)*(2r)+8r^2 < 65r.
    value = min(separations)
    return value - 65 * RADIUS, value + 65 * RADIUS


def partitions(size, smallest=1):
    if size == 0:
        yield ()
    for first in range(smallest, size + 1):
        for rest in partitions(size - first, first):
            yield (first,) + rest


def check_partitions():
    types = list(partitions(8))

    def internal(p):
        return sum(comb(n, 2) for n in p)

    survivors = []
    for p, q in product(types, repeat=2):
        if p > q or internal(p) + internal(q) != 28:
            continue
        if p == (1,) * 8 and q == (8,):
            continue
        # The two columns of the intersection-count matrix must be
        # proportional, since a nonconstant vector lies in its kernel.
        if len(p) == 2:
            p, q = q, p
        assert len(q) == 2
        if all(n * q[0] % 8 == 0 for n in p):
            survivors.append((p, q))
    assert len(survivors) == 1
    assert set(survivors[0]) == {(2, 6), (4, 4)}


TUBE = Q(1, 10**6)
UNIT = 10**10
Y_CENTER = [-95175409663, -6108145787, 41283555450, 60000000000]
X_CENTERS = [
    [-99271759952, -42540819185, -8187420863, 8187420863, 42540819185, 99271759952],
    [-131497325337, -84436580109, -65933905446, 65933905446, 84436580109, 131497325337],
]


def admissible_orders(load):
    orders = set(permutations(load))
    return sorted(b for b in orders if all(sum(b[:k]) < 0 for k in range(1, len(b))))


def isolate_inner(integers, loads):
    center = [Q(c, UNIT) for c in integers]
    n = len(center)
    assert sum(center) == sum(loads) == 0
    assert min(y - x for x, y in zip(center, center[1:])) > 2 * TUBE
    diameter = center[-1] - center[0] + 2 * TUBE
    residual = [
        loads[i] - sum(1 / (x - y) for j, y in enumerate(center) if i != j)
        for i, x in enumerate(center)
    ]
    # On a centered ball, the complete-graph Laplacian with edge
    # weights >= 1/diameter^2 has minimum eigenvalue >= n/diameter^2.
    assert sum(v * v for v in residual) < (TUBE * n / diameter**2) ** 2
    return center


def cross_square_bound(values, groups):
    return sum(
        (abs(values[i] - values[j]) + 2 * TUBE) ** 2
        for i in groups[0]
        for j in groups[1]
    )


def inverse_quadratic_lower(points, load):
    # A numerical solve proposes a test vector for a concave quadratic.
    # Its rigorously evaluated objective gives a lower bound for g^T H^-1 g.
    n = len(points)
    center = np.array([float(v) for v in points])
    differences = center[:, None] - center[None, :]
    np.fill_diagonal(differences, np.inf)
    weights = 1 / differences**2
    trial = np.linalg.solve(
        np.diag(weights.sum(axis=1)) - weights + np.ones((n, n)) / n,
        np.array([float(v - sum(load) / n) for v in load]),
    )
    trial = [Q(int(round(v * 1000)), 1000) for v in trial]
    mean = sum(trial) / n
    trial = [t - mean for t in trial]
    pairing = sum(v * g - abs(v) * TUBE for v, g in zip(trial, load))
    energy = sum(
        (trial[i] - trial[j]) ** 2 / (abs(points[i] - points[j]) - 2 * TUBE) ** 2
        for i in range(n)
        for j in range(i)
    )
    assert (
        min(abs(points[i] - points[j]) for i in range(n) for j in range(i)) > 2 * TUBE
    )
    return 2 * pairing - energy


def check_second_derivative():
    half = Q(1, 2)
    quarter = Q(1, 4)
    loads_x = admissible_orders([-half] * 3 + [half] * 3)
    loads_y = admissible_orders([-quarter] * 3 + [3 * quarter])
    assert len(loads_x) == 2 and len(loads_y) == 1
    y0 = isolate_inner(Y_CENTER, loads_y[0])
    rows = [[0, 1], [2, 3, 4, 5, 6, 7]]
    columns = [[0, 2, 3, 4], [1, 5, 6, 7]]
    tested = 0
    for b, integers in zip(loads_x, X_CENTERS):
        root = isolate_inner(integers, b)
        x = (
            [Q(1), Q(-1)]
            + [v for v, g in zip(root, b) if g > 0]
            + [v for v, g in zip(root, b) if g < 0]
        )
        for plus, minus in product(permutations(y0[:3]), repeat=2):
            y = [y0[-1], y0[-1], *plus, *minus]
            direct = cross_square_bound(x, rows) + cross_square_bound(y, columns)
            correction = Q(0)
            for coords, loads, groups in [(x, y, rows), (y, x, columns)]:
                for group in groups:
                    correction += inverse_quadratic_lower(
                        [coords[i] for i in group], [loads[i] for i in group]
                    )
            # A stationary analytic family would require the second derivative zero.
            assert direct - correction < -100
            tested += 1
    assert tested == 72


CENTERS = [
    [
        -196536970930166,
        -180032255137862,
        161867404281303,
        -2316975711034,
        -117794489073452,
        -111044510396222,
        62173433116178,
        -8925660456268,
        -47160078072909,
        121302085647531,
        -39817131328942,
        -48577765003818,
        -89262454887197,
        229595081057673,
        266530286895184,
    ],
    [
        132693508676704,
        16060475551410,
        29138102670548,
        56367070441157,
        -88774926496450,
        -171733300270505,
        -143832320878428,
        202931585538066,
        -63627775961896,
        117545787870152,
        80650179682921,
        -181827617902695,
        -194981495743723,
        -39344001227587,
        248734728050324,
    ],
    [
        75146365673918,
        -1,
        94975851775676,
        -182717039618863,
        94975851775677,
        182717039618863,
        -94975851775677,
        -182717039618863,
        -75146365673918,
        0,
        -222578448531768,
        1,
        -94975851775676,
        182717039618863,
        222578448531768,
    ],
    [
        113693760966163,
        -152425980642814,
        107771851700920,
        48788612066388,
        -37479253032182,
        -187020502883554,
        -79134608764455,
        217258599933500,
        8957896598551,
        117961251158757,
        -182132225152325,
        54660803311122,
        -162899362342630,
        -99222782943398,
        231221940025959,
    ],
    [
        157795511756412,
        -6276041563152,
        -34459267096425,
        -52965252019778,
        -148158327494680,
        139064007380048,
        -211272248214658,
        -158564743058453,
        35021242205934,
        200157939510208,
        59353826079993,
        -21676769593448,
        -122437396450136,
        -99739140655425,
        264156659213561,
    ],
    [
        112212837586158,
        -165308375121796,
        -216459958629579,
        0,
        -66043688914906,
        -44831060327941,
        -112212837586158,
        165308375121796,
        -79901824418535,
        -201173090010837,
        79901824418535,
        201173090010837,
        66043688914906,
        44831060327941,
        216459958629579,
    ],
    [
        -117271743626567,
        41933438844037,
        -119619118710522,
        -164601308192049,
        67263758188271,
        -192036223286144,
        31200931307745,
        212536462559273,
        124375872321030,
        6458910967398,
        -233991326940685,
        70214319165806,
        3742647316766,
        25494399941678,
        244298980143963,
    ],
    [
        -57513932463586,
        -125328261705678,
        138554391884786,
        -7664453725113,
        -198951032057882,
        132816905327225,
        52417622330968,
        199441225639275,
        -112100977626139,
        -225367844024764,
        25994590959262,
        -32102561951897,
        -100325386475226,
        58204990440953,
        251924723447816,
    ],
    [
        -23062098394954,
        -230541921425888,
        -23062098394954,
        230541921425888,
        -177167704594152,
        85536181690032,
        115709984451206,
        0,
        -177167704594152,
        -85536181690032,
        21468246688106,
        105932279376323,
        21468246688106,
        -105932279376323,
        241813128150794,
    ],
    [
        -138742988208103,
        0,
        -150844893539804,
        145499465328296,
        -150844893539804,
        -145499465328296,
        85449666006742,
        85693635985101,
        22486293511425,
        214677544584009,
        22486293511425,
        -214677544584009,
        85449666006742,
        -85693635985101,
        224560856251379,
    ],
    [
        -148179296416003,
        -169404033826499,
        -54306432445879,
        -62085115407961,
        2826522646499,
        110700798918064,
        84697563307628,
        -189682208026292,
        -199265982786079,
        58703367674072,
        109340177091140,
        17532306894615,
        -31449252430022,
        234234883774001,
        236336701032716,
    ],
    [
        -33709216827450,
        207371604188961,
        178979229057309,
        -2268525127032,
        -264341447173478,
        -88272368575463,
        -169045500990966,
        -58841560439147,
        2694748994057,
        -16577496435015,
        89652536541394,
        -6679521853701,
        -82920880024293,
        -34732131758603,
        278690530423427,
    ],
    [
        97234874558270,
        -92372458454874,
        -215382542387451,
        -14694302453495,
        11408255392971,
        -222283149033580,
        100285811653063,
        101973380079966,
        -96699131725865,
        -105380701209047,
        -123058400011027,
        116904629066291,
        3635422624742,
        215852602004740,
        222575709895298,
    ],
    [
        0,
        -113419823570756,
        0,
        -239031260761388,
        -239031260761388,
        0,
        0,
        113419823570756,
        0,
        239031260761388,
        113419823570756,
        0,
        -113419823570756,
        0,
        239031260761388,
    ],
    [
        0,
        -187082869338697,
        -132287565553229,
        -132287565553229,
        132287565553230,
        132287565553230,
        0,
        187082869338697,
        -132287565553230,
        132287565553230,
        -187082869338697,
        0,
        132287565553230,
        -132287565553230,
        187082869338697,
    ],
    [
        52281834210180,
        0,
        -261915792633617,
        0,
        -52281834210180,
        0,
        -154490379255356,
        0,
        0,
        211658805860421,
        0,
        -211658805860421,
        154490379255356,
        0,
        261915792633617,
    ],
    [
        124697960371747,
        156366296493606,
        124697960371747,
        -156366296493606,
        -44504186791263,
        -194985582436365,
        -180193773580484,
        -86776747823512,
        -44504186791263,
        194985582436365,
        0,
        0,
        -180193773580484,
        86776747823512,
        200000000000000,
    ],
    [
        115719371244678,
        0,
        -38118699020732,
        0,
        -198165675669584,
        0,
        -115719371244678,
        0,
        198165675669584,
        0,
        -293063742025724,
        0,
        38118699020732,
        0,
        293063742025724,
    ],
    [
        -104334182904447,
        104334182904447,
        104334182904447,
        -104334182904447,
        -104334182904447,
        -104334182904447,
        -219610465495893,
        0,
        0,
        219610465495893,
        104334182904447,
        104334182904447,
        0,
        -219610465495893,
        219610465495893,
    ],
]


def set_partitions(n):
    def generate(i, groups):
        if i == n:
            yield tuple(tuple(group) for group in groups)
            return
        for group in groups:
            group.append(i)
            yield from generate(i + 1, groups)
            group.pop()
        groups.append([i])
        yield from generate(i + 1, groups)
        groups.pop()

    yield from generate(0, [])


def rank(matrix):
    if not matrix:
        return 0
    rows = [list(row) for row in matrix]
    pivot_count = 0
    for col in range(len(rows[0])):
        pos = next((i for i in range(pivot_count, len(rows)) if rows[i][col]), None)
        if pos is None:
            continue
        rows[pivot_count], rows[pos] = rows[pos], rows[pivot_count]
        pivot = rows[pivot_count]
        for i in range(pivot_count + 1, len(rows)):
            coefficient = rows[i][col]
            if coefficient:
                new = [pivot[col] * x - coefficient * y for x, y in zip(rows[i], pivot)]
                divisor = reduce(gcd, new, 0) or 1
                rows[i] = [x // divisor for x in new]
        pivot_count += 1
        if pivot_count == len(rows):
            break
    return pivot_count


def ordinary_mobius(groups):
    return prod((-1) ** (len(g) - 1) * factorial(len(g) - 1) for g in groups)


def intersection_rank(groups, q, perm):
    which = {i: k for k, g in enumerate(groups) for i in g}
    matrix = [[0] * len(groups) for _ in q]
    for row, group in zip(matrix, q):
        for i in group:
            row[which[perm[i]]] += 1
    return rank(matrix) - 1


def ordinary_degree(n):
    shapes = {}
    frequencies = Counter()
    flats = [(p, ordinary_mobius(p)) for p in set_partitions(n)]
    for p, mu in flats:
        key = tuple(sorted(map(len, p)))
        shapes[key] = (p, mu)
        frequencies[key] += 1
    identity = tuple(range(n))
    total = 0
    for key, (p, mu) in shapes.items():
        total += (
            frequencies[key]
            * mu
            * sum(nu * intersection_rank(p, q, identity) for q, nu in flats)
        )
    return total


def reflection_degree(n, swaps):
    perm = list(range(n))
    for i in range(0, 2 * swaps, 2):
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
    return (-1) ** (n - 2) * sum(
        ordinary_mobius(p) * (intersection_rank(p, p, perm) % 2)
        for p in set_partitions(n)
    )


def signed_flats(n):
    for z in range(n + 1):
        for nonzero in combinations(range(n), n - z):
            for groups in set_partitions(n - z):
                options = []
                for first, *rest in groups:
                    columns = []
                    for signs in product((-1, 1), repeat=len(rest)):
                        vector = [0] * n
                        vector[nonzero[first]] = 1
                        for i, sign in zip(rest, signs):
                            vector[nonzero[i]] = sign
                        columns.append(vector)
                    options.append(columns)
                mu = (
                    (-1) ** (n - len(groups))
                    * prod(range(1, 2 * z + 1, 2))
                    * prod(factorial(len(g) - 1) for g in groups)
                )
                for basis in product(*options):
                    yield basis, mu


def half_turn_degree():
    flats = list(signed_flats(4))
    assert len(flats) == 116
    return sum(
        mu * nu * rank([[sum(x * y for x, y in zip(u, v)) for v in b] for u in a])
        for a, mu in flats
        for b, nu in flats
        if a and b
    )


U = 10**32


class Ball:
    """Closed interval with endpoints on the 10^-32 grid."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi

    def __add__(self, b):
        return Ball(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return Ball(self.lo - b.hi, self.hi - b.lo)

    def __mul__(self, b):
        candidates = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Ball(min(candidates) // U, -(-max(candidates) // U))

    def recip(self):
        if self.lo <= 0 <= self.hi:
            raise ArithmeticError("unresolved collision")
        return Ball(U**2 // self.hi, -(-(U**2) // self.lo))

    def absolute_bound(self):
        return max(-self.lo, self.hi)


def constant(i):
    return Ball(i * U, i * U)


def force_data(points, derivative=True):
    zero = constant(0)
    f = [zero] * 8
    jac = [[zero] * 8 for _ in range(8)] if derivative else None
    for i in range(8):
        for j in range(i):
            inv = (points[i] - points[j]).recip()
            f[i] = f[i] + inv
            f[j] = f[j] - inv
            if derivative:
                square = inv * inv
                jac[i][i] = jac[i][i] - square
                jac[j][j] = jac[j][j] - square
                jac[i][j] = jac[i][j] + square
                jac[j][i] = jac[j][i] + square
    return f, jac


def isolate_axial(center_values, places=16):
    scale = U // (10**places)
    coords = [0] + [x * scale for x in center_values] + [U]
    zeros = constant(0)
    one = constant(1)

    def box(radius):
        return [
            Ball(x - radius, x + radius) if 0 < i < 7 else Ball(x, x)
            for i, x in enumerate(coords)
        ]

    points = box(0)
    mean = Ball(sum(coords) // 8, -(-sum(coords) // 8))
    wc, j1 = force_data(points)
    fc, j2 = force_data(wc)
    residual = [f - x + mean for f, x in zip(fc, points)]
    order = tuple(sorted(range(8), key=lambda i: wc[i].lo))
    rows = order[1:-1]

    def product_j(first, second):
        return [
            [
                sum((second[i][k] * first[k][j] for k in range(8)), zeros)
                + Ball(U // 8, U // 8)
                - constant(int(i == j))
                for j in range(1, 7)
            ]
            for i in rows
        ]

    exact = product_j(j1, j2)
    approximate = np.array(
        [[(cell.lo + cell.hi) / (2 * U) for cell in row] for row in exact]
    )
    inverse = np.linalg.inv(approximate)
    if not np.isfinite(inverse).all():
        raise ArithmeticError("invalid proposed inverse")
    a = [
        [Ball(*([round(float(v) * 10**14) * (U // 10**14)] * 2)) for v in row]
        for row in inverse
    ]
    displacement = max(
        sum((av * residual[t] for av, t in zip(row, rows)), zeros).absolute_bound()
        for row in a
    )
    for decimal in (9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20):
        radius = U // (10**decimal)
        if displacement >= radius:
            break
        expanded = box(radius)
        w, first = force_data(expanded)
        if any(w[i].hi >= w[j].lo for i, j in zip(order, order[1:])):
            continue
        unused, second = force_data(w)
        jac = product_j(first, second)
        cols = list(zip(*jac))
        contraction = max(
            sum(
                (
                    constant(int(i == j))
                    - sum((av * c for av, c in zip(row, col)), zeros)
                ).absolute_bound()
                for j, col in enumerate(cols)
            )
            for i, row in enumerate(a)
        )
        if contraction >= U or displacement * U + contraction * radius >= U * radius:
            continue
        error = -(-displacement * U // (U - contraction))
        small = box(error)
        if any(x.hi >= y.lo for x, y in zip(small, small[1:])):
            raise ArithmeticError("axial ordering unresolved")
        actual_w, _ = force_data(small, False)
        ordered = [actual_w[i] for i in order]
        if any(x.hi >= y.lo for x, y in zip(ordered, ordered[1:])):
            raise ArithmeticError("force ordering unresolved")
        width = (ordered[-1] - ordered[0]).recip()
        swapped = [(v - ordered[0]) * width for v in ordered]

        def contained(other):
            return all(
                outer.lo <= inner.lo and inner.hi <= outer.hi
                for outer, inner in zip(expanded[1:-1], other[1:-1])
            )

        centrally = contained([one - z for z in small[::-1]])
        mirror = set()
        for p, candidate in [
            (order, swapped),
            (order[::-1], [one - z for z in swapped[::-1]]),
        ]:
            if all(p[p[i]] == i for i in range(8)) and contained(candidate):
                mirror.add(p)
        if order == tuple(range(8)) and all(
            a.lo <= b.hi and b.lo <= a.hi for a, b in zip(swapped, small)
        ):
            raise ArithmeticError("possibly physical collinear shape")
        return [(v.lo, v.hi) for v in small[1:-1]], order, centrally, mirror
    raise ArithmeticError("contraction inconclusive")


class Rectangle:
    __slots__ = ("re", "im")

    def __init__(self, re, im):
        self.re, self.im = re, im

    def __add__(self, other):
        return Rectangle(self.re + other.re, self.im + other.im)

    def __sub__(self, other):
        return Rectangle(self.re - other.re, self.im - other.im)

    def __mul__(self, other):
        return Rectangle(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conjugate(self):
        return Rectangle(self.re, Ball(-self.im.hi, -self.im.lo))

    def squared_abs(self):
        return self.re * self.re + self.im * self.im

    def recip(self):
        u = self.squared_abs().recip()
        return Rectangle(self.re * u, self.conjugate().im * u)

    def disjoint(self, other):
        return (
            self.re.lo > other.re.hi
            or other.re.lo > self.re.hi
            or self.im.lo > other.im.hi
            or other.im.lo > self.im.hi
        )

    def norm(self):
        return max(self.re.absolute_bound(), self.im.absolute_bound())

    def multiplier_norm(self):
        return self.re.absolute_bound() + self.im.absolute_bound()

    def center(self):
        return complex(
            (self.re.lo + self.re.hi) / (2 * U), (self.im.lo + self.im.hi) / (2 * U)
        )


def cpoint(x, y=0, radius=0):
    return Rectangle(Ball(x - radius, x + radius), Ball(y - radius, y + radius))


CZERO, CONE, CEIGHTH = cpoint(0), cpoint(U), cpoint(U // 8)


def complex_forces(points, derivative=True):
    forces = [CZERO] * 8
    jac = [[CZERO] * 8 for _ in points] if derivative else None
    for i in range(8):
        for j in range(i):
            v = (points[i] - points[j]).recip()
            forces[i] = forces[i] + v
            forces[j] = forces[j] - v
            if derivative:
                g = v * v
                jac[i][i] = jac[i][i] - g
                jac[j][j] = jac[j][j] - g
                jac[i][j] = jac[i][j] + g
                jac[j][i] = jac[j][i] + g
    return forces, jac


def complex_jac(first, second, rows):
    return [
        [
            sum((a * b[j] for a, b in zip(second[i], first)), CEIGHTH)
            - (CONE if i == j else CZERO)
            for j in range(1, 7)
        ]
        for i in rows
    ]


def overlaps(a, b):
    return a.lo <= b.hi and b.lo <= a.hi


class ComplexShape:
    def __init__(self, points):
        self.points = points
        center = sum(points, CZERO) * CEIGHTH
        radii = [(z - center).squared_abs() for z in points]
        self.moment = sum(radii, constant(0))
        fourth = sum((r * r for r in radii), constant(0))
        self.signature = fourth * (self.moment * self.moment).recip()

    def possible_maps_from(self, other):
        """Number of possible images in other of the ordered anchors 0 and 1."""
        if not overlaps(self.signature, other.signature):
            return 0
        matches = 0
        for i, a in enumerate(other.points):
            for j, b in enumerate(other.points):
                if i == j:
                    continue
                gap = b - a
                if not overlaps(gap.squared_abs() * self.moment, other.moment):
                    continue
                if all(
                    any(not image.disjoint(t) for t in other.points)
                    for image in (a + gap * s for s in self.points[1:7])
                ):
                    matches += 1
        return matches


def candidate_permutations(source, target):
    s = np.array([z.center() for z in source])
    t = np.array([z.center() for z in target])
    for i in range(8):
        for j in range(8):
            if i == j:
                continue
            matrix = np.abs((s - s[i])[:, None] / (s[j] - s[i]) - t[None, :])
            perm = tuple(map(int, matrix.argmin(axis=0)))
            if (
                len(set(perm)) == 8
                and max(matrix[perm[k], k] for k in range(8)) < 1.0e-6
            ):
                yield perm


def certified_involutions(source, target, outer):
    count = set()
    for p in candidate_permutations(source, target):
        if not all(p[p[i]] == i for i in range(8)):
            continue
        inv = (source[p[7]] - source[p[0]]).recip()
        for i in range(1, 7):
            value = (source[p[i]] - source[p[0]]) * inv
            r, im = outer[i].re, outer[i].im
            if not (
                r.lo <= value.re.lo <= value.re.hi <= r.hi
                and im.lo <= value.im.lo <= value.im.hi <= im.hi
            ):
                break
        else:
            count.add(p)
    return count


def isolate_complex(seed, places=16):
    if len(seed) != 12:
        raise ValueError("a normalized octuple has six free complex coordinates")
    scale = U // 10**places
    coordinates = [(scale * a, scale * b) for a, b in zip(seed[::2], seed[1::2])]

    def box(radius):
        return [CZERO] + [cpoint(x, y, radius) for x, y in coordinates] + [CONE]

    points = box(0)
    w, first = complex_forces(points)
    fw, second = complex_forces(w)
    mean = sum(points, CZERO) * CEIGHTH
    residual = [a - b + mean for a, b in zip(fw, points)]
    _, p, q = max(
        (abs(w[i].center() - w[j].center()), i, j) for i in range(8) for j in range(i)
    )
    rows = [i for i in range(8) if i not in (p, q)]
    derivative = complex_jac(first, second, rows)
    inverse = np.linalg.inv([[v.center() for v in row] for row in derivative])
    if not np.isfinite(inverse).all():
        raise ArithmeticError("invalid proposed complex preconditioner")
    A = [
        [
            cpoint(
                round(v.real * 10**14) * (U // 10**14),
                round(v.imag * 10**14) * (U // 10**14),
            )
            for v in row
        ]
        for row in inverse
    ]
    displacement = max(
        sum((a * residual[i] for a, i in zip(row, rows)), CZERO).norm() for row in A
    )
    for exponent in range(9, 21):
        radius = U // 10**exponent
        if displacement >= radius:
            break
        outer = box(radius)
        ww, j1 = complex_forces(outer)
        _, j2 = complex_forces(ww)
        columns = list(zip(*complex_jac(j1, j2, rows)))
        contraction = max(
            sum(
                (
                    (CONE if i == j else CZERO)
                    - sum((a * b for a, b in zip(row, col)), CZERO)
                ).multiplier_norm()
                for j, col in enumerate(columns)
            )
            for i, row in enumerate(A)
        )
        if contraction >= U or displacement * U + contraction * radius >= U * radius:
            continue
        error = -(-displacement * U // (U - contraction))
        small = box(error)
        actual_w, _ = complex_forces(small, False)
        if all(z.im.lo <= 0 <= z.im.hi for z in small):
            raise ArithmeticError("axial or unresolved")
        scale_w = actual_w[7] - actual_w[0]
        if all(
            not (z.conjugate() * scale_w).disjoint(y - actual_w[0])
            for z, y in zip(small, actual_w)
        ):
            raise ArithmeticError("physical or unresolved")
        shape = ComplexShape(small)
        stabilizer_cap = shape.possible_maps_from(shape)
        assert 1 <= stabilizer_cap <= 56
        rotations = (
            certified_involutions(small, small, outer) if stabilizer_cap > 1 else ()
        )
        half = any(all(i != v for i, v in enumerate(p)) for p in rotations)
        mirrors = certified_involutions(actual_w, small, outer)
        return shape, stabilizer_cap, int(half), len(mirrors)
    raise ArithmeticError("complex contraction inconclusive")


def physical_orbit_bounds():
    """Count possible images of one nonzero anchored physical vortex."""
    profiles = []
    for row in CENTERS:
        coordinates = row + [0]
        points = [
            cpoint(x * (U // 10**14), y * (U // 10**14), U // 10**9)
            for x, y in zip(coordinates[::2], coordinates[1::2])
        ]
        assert points[7].re.lo > 0

        def possible(source):
            anchor = source[7]
            scaled = [z * anchor for z in points]
            return sum(
                overlaps(image.squared_abs(), anchor.squared_abs())
                and all(
                    any(not (image * z).disjoint(target) for target in scaled)
                    for z in source
                )
                for image in points
            )

        rotations = possible(points)
        reflections = possible([z.conjugate() for z in points])
        assert 1 <= rotations <= 8
        profiles.append((rotations, reflections == 0))
    labeled = sum((1 + chiral) * (factorial(8) // d) for d, chiral in profiles)
    return profiles, labeled


# fmt: off
AXIAL_SEEDS = [
    (44798001398324, 153940504436378, 337943509536598, 9608468760820500, 9651486116068812, 9759954195041790),
    (47027620403001, 9382354705939762, 9488584868497096, 9531029725097634, 9844055219057938, 9888792206169288),
    (72933822767346, 255219178014825, 647261700474359, 9444574552648882, 9516229962948058, 9691144811288952),
    (75920057940714, 251591712050923, 693597128491016, 9427435242460638, 9502597119324390, 9666887536413726),
    (78113922956596, 9216868879433246, 9465438754155572, 9598732183455276, 9663395416314406, 9794528993145448),
    (79470565011595, 8947098487296118, 9159192735007994, 9233390471380922, 9734910276800446, 9806441205730312),
    (111207793830712, 155944780942061, 468970274902366, 511415131502904, 617645294060237, 9952972379597000),
    (112152993680547, 490482068294380, 1099140655421918, 9209339359015682, 9327249250941846, 9569189008861422),
    (122102009397513, 8371345857115385, 8649694957898175, 8774068875819323, 9630770452580596, 9740332193472758),
    (126783650691606, 401677668799390, 1282990377128887, 9163521062256532, 9288423160337980, 9545356900966692),
    (129845631354486, 8256338750844466, 8652852040524115, 8775255036713215, 9602294106029956, 9721554916732118),
    (148900393798547, 550775326306307, 1133559363510070, 8794239971142324, 8929237594947478, 9330807906216590),
    (158849731696898, 8371557385008828, 8822027582435995, 9065372138518628, 9199242725604006, 9455250647940274),
    (193558794269687, 265089723199553, 766609528619078, 840807264992005, 1052901512703882, 9920529434988406),
    (205471006854553, 336604583685594, 401267816544725, 534561245844427, 783131120566754, 9921886077043404),
    (222735741740866, 4144176912690579, 5263406848152027, 6365626051548008, 9285959728379862, 9495184913949496),
    (225177659881159, 4099671776578116, 5216715290983973, 6316391279771376, 9179678720895492, 9382377847254418),
    (240045804958210, 348513883931189, 391531239179500, 9662056490463402, 9846059495563622, 9955201998601676),
    (256376261124942, 6442436392629622, 6871878307339914, 7147192270652459, 9276068852432260, 9521167278840634),
    (259667806527242, 369229547419404, 1225931124180677, 1350305042101825, 1628654142884615, 9877897990602488),
    (260368172250326, 953245785828625, 2117581353167797, 2843197176089332, 3102146080285232, 3187442445332027),
    (263187192364284, 966259080838383, 2157574180083951, 2908713067860030, 3116643913006919, 3205128406851148),
    (266970351383912, 1078992978551755, 1799865242448205, 2814987869199802, 3096080690673123, 3186370664178909),
    (269473017524042, 834760503426996, 2068896246162051, 2812059216590404, 3072414783484183, 3157826264502694),
    (270176240009859, 1097775189637348, 1827065353375733, 2889800070534290, 3110721106727237, 3204735846712927),
    (272494789875167, 844135434801684, 2108347800935865, 2877857468966266, 3086061141210091, 3174676657281104),
    (275488889425735, 973239108814030, 1600569549952115, 2757716477947910, 3043808662434271, 3134739839930508),
    (275841250217385, 1027672663918098, 2492858395145084, 2897906340862584, 3207754944751068, 3298104123521152),
    (278445083267882, 397705893970044, 1224744963286784, 1347147959475885, 1743661249155534, 9870154368645514),
    (278757035099242, 987168292378256, 1620409476305264, 2833376993367836, 3055790028170232, 3150464043324992),
    (282407509284411, 1059338196498111, 2602538508960482, 3052522051965801, 3246325510529666, 3345319781150462),
    (283327168245056, 1064072639722000, 2681353897989696, 2988894809233653, 3250331488612640, 3343661397512590),
    (285138096544858, 700513115826509, 2731273419667204, 8380475348854157, 8603485634061918, 9429807219257364),
    (286238130474020, 1078332936008482, 2729354515015288, 3061798594936834, 3268747231314582, 3367152506539245),
    (286562179907625, 888511302142977, 2456847889443188, 2864221196221854, 3177096864791260, 3267677394941156),
    (290320569587374, 812175763643544, 1514098146276133, 2711215368680735, 2998500555306914, 3089309822268893),
    (291264860166526, 780799058803324, 1635645299825037, 2728021908175294, 3012141684084525, 3102409171374605),
    (293606541377739, 910188167400512, 2567166473610832, 3019748787572332, 3213540060603313, 3312794159483816),
    (293825425551034, 821130165201945, 1531092243236070, 2786743035765946, 3008630619062941, 3103146097798354),
    (294574835247131, 913428140954268, 2647424091301402, 2954642830807734, 3217159573772956, 3310622862173005),
    (294900523978288, 789194948790444, 1656649485420647, 2802541866591542, 3023115632613868, 3117077338870166),
    (297658627319989, 922869505879764, 2695074344035802, 3027451344125547, 3234386448725994, 3332939253148035),
    (308150408178671, 1350869577851669, 2489103278252083, 2899813759925032, 3372640505979514, 3482888841499770),
    (308855188711048, 483770037051941, 555425447351119, 9352738299525642, 9744780821985176, 9927066177232654),
    (314121393921556, 1232008204250564, 2932740188556621, 3129155769031028, 5828979709353912, 6023822989983201),
    (318360684669759, 1610734429208618, 2150902580560230, 2943378726497504, 3385372754771004, 3499073446095330),
    (325463814174856, 1014821280371965, 2851911230761828, 3045884594400594, 5785108609224927, 5977572039304296),
    (325658147953238, 1486043794200369, 2779001227336755, 3089747003672739, 3474880329132639, 3593027424577938),
    (329058840100558, 1701197578507284, 2357507133784723, 2929054223841862, 3472399475687310, 3593356454012190),
    (329201453503522, 1230332084943558, 2378868066249962, 2783322306076747, 3376403305522596, 3495740911377504),
    (331685722622302, 3654187529094906, 4041925641306230, 4489447802869544, 9119147189714752, 9441332546604678),
    (332133330555083, 1534165143395719, 2783583238230332, 3315975527453835, 3534927588903016, 3675407128837108),
    (333112463586274, 497402880675609, 572564757539361, 9306402871508984, 9748408287949078, 9924079942059286),
    (336276790053745, 1407594173733315, 1899840021857785, 2838058389872894, 3330313925178798, 3449111243968953),
    (337467202092744, 1798732318606337, 2344499060194800, 3251492975847630, 3500759694201126, 3632072821916212),
    (340014903260595, 1604612451694306, 2963318462988045, 3343076577348198, 3579894298691158, 3721103041404483),
    (341328946195238, 1016007767255636, 2064878356819857, 6798742139207381, 7063303181452321, 7618490096462587),
    (345392364227993, 2278385863201947, 2586576902774302, 3086540128592798, 9166007348757080, 9481575673113854),
    (346267699178022, 915162126383332, 2339997783100978, 2767715508249882, 3284640672178460, 3398233022195760),
    (349782077550166, 996412508620680, 2297589776018872, 2712765497605580, 3324966771699006, 3445298100339526),
    (350868526803054, 1509231972428940, 2165262118268425, 2733254674403387, 3451933498502892, 3583520658741044),
    (353492450242284, 1452408269695342, 3977592752544318, 4625665242376029, 4847295571374217, 5220174597933934),
    (355144400424260, 1362627076108091, 2734417195451684, 3039358423216308, 3512922403933335, 3644338150442411),
    (355260167292564, 1464537684295493, 4141287101788168, 4580380630505893, 4812797434388958, 5181627614718853),
    (356085768232154, 1489221183704780, 4482560336823579, 5094676917544074, 5282255851409378, 6420862789814866),
    (357305752907705, 1497583926962548, 4618597712488484, 5045291385699915, 5238741616652672, 6398686533425743),
    (358608607503419, 1998816548422191, 2710838397746087, 3433774203118000, 3678884899821490, 3832871607507284),
    (359860671332594, 6454716614136131, 7180374234175668, 7658893870102909, 7921420385305478, 8882357324051727),
    (360709224827332, 2195638870037840, 2597669434100362, 3255902427397906, 3627471293989569, 3753641503043314),
    (363242973731659, 1581041429507333, 2078043383883331, 3198895207440388, 3460880533592052, 3602533208465557),
    (366004074732278, 2253141331503808, 2665408489698530, 3375399129166228, 3665658700988194, 3799558543118670),
    (366880948500634, 1413888363197602, 2823455922714345, 3408135143700712, 3637159644720349, 3809738107789528),
    (367023324281930, 1148328962107230, 3897991912101154, 4540351726396115, 4758622209409636, 5126832685024811),
    (368634322579533, 1152991726770103, 4057095733860418, 4489303328316697, 4717844658827514, 5081267236925650),
    (370265302103440, 1173101600925568, 4375120088396852, 4978966390553629, 5163062969262263, 6297763297546064),
    (371460726881890, 1176432681908108, 4508298094787487, 4927174279516162, 5116847905365390, 6272511884428876),
    (371478636141094, 2340528736077114, 2810319962659254, 3281924546787643, 3724529363364505, 3858122342310400),
    (371813545226644, 970748486615041, 2657770105699110, 2971150481002961, 3383899535128832, 3506753029109620),
    (374970221929020, 1264813977910810, 1837503042076145, 2548537933413428, 3370549378353432, 3506953584789242),
    (375054566746041, 1236587388496182, 1765089850418295, 2609653359616852, 3343497961606038, 3476907582763865),
    (375330070083447, 2246448373158385, 3073882586038754, 3412626869717644, 3781809643198167, 3928324703614088),
    (375905962669811, 2906625750020592, 3255789860000276, 4024496536479430, 8928626338077050, 9257067305568210),
    (377041827286226, 1471161309927360, 3031993210753626, 3436484059713736, 3685344857741462, 3859714327373168),
    (379845869558030, 1079246828522240, 2668403915026879, 2975398853864239, 3457127052336264, 3589859923291322),
    (380156578345968, 2294847344158011, 3156851979220544, 3525944913145045, 3826908994039358, 3984959533272910),
    (383235015286492, 993777907254246, 2657751900972154, 3230787335915379, 3455960454365166, 3606806597974695),
    (384302620538313, 2497341372099512, 3000176195932025, 3557812512841596, 3831888985420784, 3986822413177810),
    (385250037333658, 2524969520522272, 3078638706759209, 3457888798689580, 3834970447130401, 3980192469360017),
    (390549101348645, 5702493566256065, 6455131773110232, 6971828089798638, 7293080619059922, 7807900324746032),
    (390845849066741, 2598599931209446, 3168087768751680, 3584312499675360, 3886707788437796, 4043744917484458),
    (391652954813340, 2935678467718542, 3299348837519709, 4091074833108570, 8609204356604285, 8924069679907464),
    (392003158559473, 1122226429947775, 2749871640152346, 3352109869310654, 3583137306146371, 3758373125251660),
    (393154903983471, 4716863466261655, 5618283249255387, 5907788598670887, 7613310432097951, 7934966529174864),
    (394565415900388, 1017432916425290, 2858276426980570, 3250726973569466, 3495283056254640, 3647103172590930),
    (394696674641417, 2895587269046664, 3239740759856925, 4286211039952290, 8897387652722857, 9236797231112744),
    (402986543951127, 2004815210797719, 2383236808465428, 3202398251370509, 3630143476822282, 3770627873205648),
    (403387417864766, 1153058213679009, 2966532291923157, 3374356436057762, 3625461959731952, 3802051234056596),
    (404423485245359, 866674643750300, 1724010183739460, 2676574720715682, 3226042814722562, 3349145812715043),
    (404675232309940, 898164865987843, 1593314949112788, 2644881348824180, 3216389782358736, 3341035282991954),
    (404750123283812, 4707837787062032, 5351115603276844, 5656026356087842, 7421337571512365, 7736319606640479),
    (406903013890556, 1724484908735063, 4644605084745348, 5304547437836555, 5501292217471515, 7909317215814043),
    (407705833333082, 993129702983310, 1619229600925107, 2517921223353950, 3279311557950419, 3413627897194026),
    (407751122673200, 1002944950272196, 1689079503936874, 2439961022684382, 3301759966430984, 3439155099717502),
    (408396145052008, 1738714256516737, 4830469901994857, 5289050851370365, 5492570437617801, 7920415027924190),
    (409367210270588, 899273395738665, 1916275195867846, 2620604471861424, 3295375135695600, 3425271274775222),
    (409478892742864, 947057414718335, 1846498215613687, 2498832965166786, 3312219080103438, 3447641045010616),
    (410361986346351, 1187730956732525, 2353351681690137, 6708799695303804, 6977424051509552, 8340536612006995),
    (411081139878147, 2059951651222554, 2447652106146148, 3350205621862696, 3675401935079578, 3826187322792714),
    (411508271666297, 1918451032902940, 2707900001025530, 3600634063672108, 3868604560297632, 4076903750660591),
    (412038387339096, 2916596078651925, 3274677482260938, 4360754090387708, 8560666267208434, 8885158370522983),
    (424936647653271, 2238108914077260, 2720969607822643, 3205480935800996, 3818506690842472, 3977668861938666),
    (425379681885589, 3884607291978776, 4008372343359568, 6041713646968239, 6576879921601417, 6749739561087784),
    (426073432574304, 3905956626397670, 4027508870995898, 6125338291435014, 6537673417753525, 6714996843337020),
    (426977080289798, 1463404808086090, 2157161611833411, 6629390977698311, 6899696736644314, 8946442320121901),
    (427950207371941, 1327307111444562, 4546915068882365, 5202561032568287, 5396639796007479, 7875439390497369),
    (429447848410232, 1332510254437132, 4730028473101666, 5182336558375155, 5382768468663699, 7885039241426439),
    (430810991138577, 672750749058153, 790660640984318, 8900859344578083, 9509517931705620, 9887847006319454),
    (437977359565229, 2191564871244723, 3105210625700877, 3451878117505383, 3955753076336454, 4140594275367894),
    (439184776957004, 3530047456692408, 4886737704498856, 7088395482859399, 7468312888145380, 8051268019583560),
    (440936105012250, 2005350306264081, 2281080020253743, 4311496458869970, 9150932036447562, 9534013646094758),
    (444013912690280, 3842931022409838, 5294634975808228, 7782259883538161, 8179180959250333, 8942985414745516),
    (448109686012298, 1485792394117445, 2086179918169914, 3399650253818728, 3687061739163370, 3890007880448590),
    (449027977126923, 899936788782582, 4770030961718679, 5352021694142348, 5529264092947207, 9403301792833804),
    (451619611114708, 896333387216419, 4917577711920680, 5342823602221818, 5525785054426572, 9417258903471066),
    (453479192465958, 3798601620729120, 5245830403317624, 7657374158537549, 8034759785700408, 9017732570985124),
    (454110370293932, 2503279515020923, 3100243967259320, 3491962318934847, 4018244727053567, 4202438029048010),
    (454643099033308, 711576839662019, 836478937743469, 8717009622871112, 9598322331200610, 9873216349308394),
    (456413790942261, 2342922967881356, 3371183207763529, 3790269245706358, 4142411056845439, 4374371265605432),
    (458267321552252, 1610829158311761, 2313829130764681, 3574833029052172, 3865710048074909, 4101510050490616),
    (462476459818546, 2586339100350000, 3139905683283522, 3817165743773180, 4131532774120592, 4355828939253740),
    (463606081582318, 950442715171114, 1899025305257180, 3107845214470262, 3381551683469012, 3537632343385456),
    (465986353905243, 849067963552439, 5688503541130030, 7718919979746257, 7994649693735919, 9559063894987750),
    (466752378278158, 990724101084518, 1741368622482713, 3100449694390422, 3377908241921664, 3537704066633268),
    (469522023018301, 1253073882249100, 2020372669916998, 6378998319263574, 6648000173071601, 8946686621350279),
    (476598644158659, 2746005919328706, 3397127733715634, 3881723065591754, 4238061241048974, 4472918891336028),
    (478832721159365, 723931147567739, 2852807729347540, 3128121692660087, 3557563607370377, 9743623738875058),
    (484797773069982, 1029134915023195, 2281232076476435, 3295649655555185, 3571457552311480, 3757786265307479),
    (494482905424369, 1186446308225926, 1909842133592064, 3331919294060198, 3623742341277734, 3830635540511254),
    (504815086050504, 714040271620139, 3634373948451992, 4736593151847973, 5855823087309421, 9777264258259134),
    (505745707436087, 1153349426893349, 2344699447579040, 3489047748580444, 3776601849389145, 4009184704394990),
    (507943234084134, 1247468382693637, 2126309367785051, 3509363584333760, 3805761918033589, 4049634525658304),
    (509672442628073, 1988527380650312, 2432771925906110, 3089484537823494, 3870933606930658, 4058444773262134),
    (511287446533018, 1920531888804525, 2336547515662909, 3118313158141134, 3819358183617356, 4001686475797007),
    (518424326886147, 833992651242921, 6913459871407202, 7413423097225699, 7721614136798053, 9654607635772006),
    (544749352059727, 800757274395993, 934627861481372, 1177972417564005, 1628442614991172, 9841150268303102),
    (558667453395322, 880852810285249, 5510552197130456, 5958074358693770, 6345812470905094, 9668314277377698),
    (570192780742636, 1396514365938082, 1619524651145842, 7268726580332796, 9299486884173492, 9714861903455142),
    (577303500657860, 2173177131694823, 2642309365689610, 3752320352475022, 4154942456608440, 4410142292753612),
    (580763782144766, 992734605324769, 7610571582049784, 8220465517069825, 8850008325657023, 9258924946040112),
    (582741096528934, 4474214945573428, 4657176397778182, 5082422288079320, 9103666612783580, 9548380388885292),
    (586061716216899, 1161016450165865, 2904451311969470, 3319341238191294, 3806976889849562, 4007288123869358),
    (587966329507116, 2449335218845758, 2980801069305597, 4043251493397754, 4447130756736229, 4756439584104933),
    (589117502253542, 1178499303263182, 3008331412322770, 3458255195086496, 3861789391623817, 4079018779493332),
    (593365124812921, 1027554098481133, 7315825795373041, 7926850061215100, 8555802647554388, 8948190875275757),
    (596698207166196, 4470735907052793, 4647978305857652, 5229969038281321, 9100063211217418, 9550972022873076),
    (598993730250074, 1024023856945444, 7442801649736502, 8017205287622347, 8843760214868801, 9243676813071084),
    (612168692154542, 1060098428287887, 7125074757941978, 7698275127189982, 8531415079938417, 8913426694375146),
    (617616684832508, 2342521052668254, 3671053118397293, 4119539824279672, 4817026157495050, 5181525381581875),
    (617622152745582, 820321279104508, 3683608720228624, 4783284709016026, 5900328223421885, 9774822340118840),
    (636756739413698, 1334395833800496, 3014843601062198, 3428243083428782, 4068407697903541, 4313467292863291),
    (647858017224057, 3512824564718604, 4124818248411000, 5894337400522468, 6420942570875596, 7008199226500127),
    (654810441975313, 1410684249029921, 3375573715743092, 3874793421088254, 4338982548166286, 4657495915509675),
    (665987441196260, 2713515567804372, 4307883482322983, 4803430769817553, 5682555089713116, 6177768912327315),
    (669192093783410, 1070762405052522, 1205760028857676, 8866440636489930, 9449224673693692, 9851099606201452),
    (680869016205891, 4223557679801782, 4875715019789700, 7181086522551045, 7777827766129505, 8752032241739827),
    (689271013868662, 3307481408436556, 3855825023952627, 6413068261877277, 7034219952487900, 7621554845262707),
    (699736226357606, 4131911529171004, 4799623662163417, 6950961361413150, 7493857556944793, 8906826709482786),
    (709727606139205, 1138782612432322, 2043650409958766, 3082354150271003, 3611708778861396, 3785945708080752),
    (723578753648467, 1183354593700724, 1901354743900384, 3070029664873796, 3622437509380765, 3801574961753302),
    (726058361043134, 3569257096118682, 4132629197179734, 7302183584857760, 7995733495052020, 8811648318048830),
    (726562178580897, 1167348749388475, 2111272144822340, 3257592999394866, 3665392005197077, 3853534302448030),
    (741075053959889, 1149991674342977, 1779534482930175, 2389428417950216, 9007265394675232, 9419236217855234),
    (741834135833511, 1215851924254072, 1956813525535955, 3258619709377610, 3678686269984065, 3872901400155540),
    (742932694431790, 1071373661922949, 5975503463520571, 6744210139999725, 7093374249979408, 9624094037330188),
    (744171627189139, 1616540969104464, 4997772978612569, 5627207114823426, 6275857753260796, 6898411219962507),
    (756096944846397, 3557053301653952, 5816740713935871, 6457562162449073, 7450419177358205, 8611994726530010),
    (756323186928916, 1156239785131198, 1982794712377654, 2557198350263498, 8975976143054556, 9401006269749926),
    (760044407700501, 1221564964176600, 2359693165756797, 3094870930721106, 3789260703108962, 3985225398874969),
    (763202768887256, 1102612347277143, 5713788960047710, 6760259240143075, 7104412730953337, 9605303325358582),
    (765064999253284, 3459363447432166, 5607346368892580, 6238294350012210, 7065392525631605, 8858895165700998),
    (776302989121002, 3496918677283527, 5650266276309951, 6240530789495048, 7591658109618747, 8632202406879714),
    (793121112830662, 3029814232701962, 3566106952917078, 6433893047082923, 6970185767298038, 9206878887169338),
    (794322600774644, 1602624642497682, 4997731046530460, 5520850796825703, 7017817570079706, 7554568579555597),
    (797749116159580, 1728294313742306, 6153437809939232, 6860179882420574, 7623790257544280, 8681899162902926),
    (800852735645137, 3125729428317906, 4921625015593349, 5464444293039582, 6406004492809265, 9097527016775214),
    (804735367842950, 1321282188963826, 2331371111561096, 3019265025787728, 3922371433793868, 4141811074969478),
    (811282027015956, 4617877362909895, 5708388124280154, 6459050360765983, 7477493974675808, 8632894666977697),
    (813721455833377, 1770820883825833, 5951420102244671, 6651773988508257, 7335272918618871, 8848454730427503),
    (814655673108243, 1383441658100330, 2037921258256529, 3049025057596326, 3882835127724575, 4100994947972844),
    (820293005740884, 1319678477672046, 2643523267425062, 3586493590090884, 4007512883396054, 4254332973584088),
    (824442628581458, 1329945139871974, 2800797803843227, 3395352273881696, 4010573200141520, 4240075221382382),
    (825582074294111, 4407961631957594, 5478150383581541, 6220016430129104, 7064180673972820, 8879897157403115),
    (828703144406924, 3092530131537237, 4760395546553197, 5239604453446828, 6907469868462781, 9171296855593080),
    (828789888213250, 3279252914755716, 5078725645523815, 5575069465287481, 7659075057099674, 9034216193137952),
    (834965860683218, 1417257924282788, 2152159334403922, 2980439217617812, 3974254193076570, 4205970158716568),
    (839091304328523, 4442646828298478, 5512994432269223, 6201506980047948, 7616948679303635, 8647878874728205),
    (847978646736958, 1671774972381291, 5597295662341092, 6146659989800065, 8067378938039409, 8795114711741020),
    (851841012061543, 2108816401566131, 2638617256060072, 3679434294932021, 4548839225071475, 4867609386733490),
    (854992761401515, 1378257777576610, 2958042278382386, 3640992487568606, 4128864102749451, 4388471929487896),
    (869754996492521, 1355539702395584, 2139633647494716, 3261963176166691, 8596497425114802, 9040548931373476),
    (871902772671349, 2286606001273224, 5593643975008610, 6267787619577736, 7313703719523593, 8537873844643320),
    (874984041226932, 3709651347094694, 4686594749801929, 5313405250198072, 6290348652905307, 9125015958773068),
    (887278564867060, 2295648771270416, 5359953151387067, 6025792316339657, 6891866154241958, 8810023570078117),
    (900568755107650, 1374562112390405, 2617046497189502, 3597418469795498, 8545378369363035, 9010819118552366),
    (901786253746696, 2334008520289181, 5398601936787101, 6019128457319980, 7478126704103069, 8563668561685489),
    (902472983224786, 3593995507190735, 4535555706960418, 5078374984406651, 6874270571682094, 9199147264354862),
    (904262283631567, 3874838000377178, 4858531660388172, 5421326383178930, 7701266105053804, 9068843419031390),
    (905368933350078, 1424764278454295, 2241565451403246, 3393072092819610, 8026793102133922, 8443975712291486),
    (916401270257770, 2337241292942829, 2955530019404004, 3833994024648213, 5032857824111300, 5423653354270253),
    (916814536521571, 1517203610181982, 2902044828881664, 3480098368994611, 4337697554143844, 4622363733457466),
    (917843876774359, 1439579885287201, 2177583931860545, 3941918082957115, 8545071932862219, 9009544322776970),
    (921474579101405, 1783030972840732, 4761422852704393, 5238577147295603, 8216969027159270, 9078525420898592),
    (924434066810282, 1584864028659722, 2322798259695066, 3787667932770792, 4284503725969907, 4592946698559648),
    (927554776928204, 2357093856281220, 2936437479558040, 4295429395577097, 5049073392697099, 5466441913783177),
    (931156580968610, 2298733894946196, 4578673616821070, 5141468339611828, 6125161999622821, 9095737716368432),
    (931161228177934, 1432485515182147, 2749626881346680, 3733068595853011, 7931903123041284, 8361593109217387),
    (947654389583437, 1501028013828767, 2259066693492716, 4069202085291289, 7958184554705481, 8387347341170502),
    (959451068626524, 1403502574885199, 6738036823833309, 7860366352505284, 8644460297604416, 9130245003507478),
    (965783806862048, 2340924942900326, 4424930534712519, 4921274354476185, 6720747085244285, 9171210111786750),
    (977428306184243, 2404242328703368, 4741089191265608, 5258910808734392, 7595757671296630, 9022571693815758),
    (982267429014877, 1965240214299592, 2342625841462451, 4754169596682375, 6201398379270879, 9546520807534042),
    (989180881447633, 1454621630636965, 6402581530204502, 7382953502810499, 8625437887609595, 9099431244892350),
    (990208159509940, 2535325420917780, 3195125790900420, 4162163638236943, 5666077121776554, 6137436763320974),
    (990455677223030, 1454928067137781, 6058081917042886, 7822416068139455, 8560420114712799, 9082156123225640),
    (993165447560096, 1466554975508511, 6252193867906325, 7369589487694032, 8148908683108615, 8608850510652336),
    (999224373433606, 1500965790333919, 4052984646179804, 5505841310361469, 7941380261587676, 8379154952722441),
    (1005670932808247, 2563749516666334, 3177590207478188, 4796541760943271, 5676773855768670, 6183741101836169),
    (1012268252211734, 1511922040953017, 4238659556039434, 5761340443960851, 8488077959046985, 8987731747788270),
    (1012601283702104, 1503563649759994, 5898641287216499, 6856373571314771, 8099189234663322, 8539746907938879),
    (1015328709444605, 1506687829515325, 5507143670421868, 7289097849272557, 8008815148321299, 8495343352629168),
    (1026797901364320, 1873006217412905, 2498199979171554, 3632182349005724, 4549572996766340, 4874521793837656),
    (1033356018337029, 1688787765911130, 3208050138104286, 4529623181016142, 5062262137001500, 5522349768593904),
    (1049969222839600, 1713196302238811, 3275250739964924, 4641252695494008, 5186182091291820, 5667957418438156),
    (1051809124724244, 1444197352445612, 2073149938784900, 2684174204626959, 8972445901518867, 9406634875187078),
    (1053313378649720, 3351999826928399, 3621001680736426, 7979627330083002, 8746926117750899, 9530477976981700),
    (1053557679878099, 3100303263355686, 3370609022301690, 7842838388166589, 8536595191913910, 9573022919710202),
    (1057014585254484, 1820819040749667, 2217740116461839, 4705365024191772, 6157068977590161, 9555986087309720),
    (1064118251771136, 2629413874919010, 3245919209381888, 4832705745731399, 6372903956497141, 6903313491781213),
    (1075930320092537, 1390795643395715, 5908925166891430, 6700651162480291, 7064321532281458, 9608347045186660),
    (1086573305624854, 1468584920061583, 2301724872810018, 2874925242058022, 8939901571712113, 9387831307845458),
    (1093173290517214, 2506142443055207, 3049038638586850, 5200376337836583, 5868088470828996, 9300263773642394),
    (1114841629477017, 1439333732791565, 5639245909612293, 6725322517739062, 7083403921348075, 9587961612660904),
    (1117642675948273, 2078579614694523, 2341106129897092, 2819625765824331, 3545283385863869, 9640139328667406),
    (1120102842596885, 2935819326027180, 3779983569870896, 4521849616418459, 5592038368042406, 9174417925705888),
    (1132387461508516, 2078974416438648, 2826986108132316, 3783874422615028, 5119224737449038, 5528113748741839),
    (1141104834299002, 2934607474368395, 3761705649987790, 4392653631107420, 6540636552567834, 9234935000746716),
    (1149377052899786, 2099359912573563, 2796512577692709, 4346778351225098, 5137931489446904, 5577388019446471),
    (1151545269572497, 2664727081381128, 3348226011491743, 4048579897755329, 8229179116174167, 9186278544166624),
    (1160392185588817, 1852384130799796, 4145865848804423, 4863593432977652, 6812213618870135, 7336436379924574),
    (1188351681951170, 2004266504947980, 2697816415142240, 5867370802820266, 6430742903881318, 9273941638956866),
    (1189976429921883, 3108133845758042, 3974207683660344, 4640046848612933, 7704351228729585, 9112721435132940),
    (1191522509729893, 1997432977724719, 2869429280366288, 5928315645171827, 6691351932170592, 7299455192860222),
    (1202182117719626, 3463032964723638, 4437274119967038, 5562725880032793, 6536967035276241, 8797817882280389),
    (1203548435337938, 2208616080874324, 2993234263897593, 4023600776016794, 5626494905118251, 6098188869493499),
    (1204885288258980, 1932621061960591, 3853340010199934, 4402704337658908, 8328225027618709, 9152021353263042),
    (1210530947632102, 3041202177932052, 3804149107207442, 4982032344034991, 7758821948898134, 8616258661389007),
    (1214145734835228, 3345254060675546, 4207613273183644, 5792386726816356, 6654745939324455, 8785854265164772),
    (1219278231256503, 2943651151935128, 3606478063915991, 5643224042033932, 7864658716261751, 8670417251233513),
    (1221739236089570, 3493972665663794, 4470679001266757, 5469412849994630, 7377722379506740, 8496575323038644),
    (1223595864361902, 3603951483595337, 4609437159120237, 5813927214930295, 7077046559435627, 8432540254298526),
    (1225561334618188, 2235625092219064, 2962491920842970, 4749461104041194, 5640586778929566, 6150477903945160),
    (1236567823581460, 3441031285637748, 4314820700398168, 6067376241926733, 7142509984054233, 8455467600682322),
    (1240130418548832, 3093264276542123, 3785356835741681, 6366822322261600, 7684666126764740, 8623517754711760),
    (1241080805940593, 1954452310819059, 4627102934161256, 5372897065838746, 8045547689180942, 8758919194059404),
    (1247967758260173, 2222172233870495, 2818913477448956, 5124284980210300, 5776442320198218, 9319130983794108),
    (1279361079281518, 2321621083820073, 3038499527816574, 4779068490562614, 6415506780169463, 6950056132052304),
    (1288933685636357, 2143198883079569, 3028943147099732, 6971056852900268, 7856801116920431, 8711066314363644),
    (1309743954597373, 1650446837915334, 2443071570403414, 3387571558087626, 3894594260882126, 4066563541911018),
    (1318100837097074, 2376209742455720, 3139820117579426, 3846562190060768, 8271705686257693, 9202250883840420),
    (1329582748766487, 2135341283738249, 4356775957966068, 6393521936084009, 7056348848064872, 8780721768743497),
    (1330245810699136, 2122463833786199, 4445337170778237, 6649179278716598, 7404317617284919, 8560712548977144),
    (1352121125271794, 2383051320696366, 3798493019952052, 4487005567730778, 5557353171701522, 9160908695671476),
    (1356358142871152, 1716281829358731, 2350789946488346, 3397356467683759, 3924525121470368, 4101323476737754),
    (1367105333022302, 2522506025324192, 3540949639234016, 4291611875719846, 5382122637090105, 9188717972984044),
    (1367797593120286, 2408341890381252, 3759469210504952, 4349733723690049, 6503081322716473, 9223697010878998),
    (1369085196126301, 1715224189597562, 2533949158276682, 3565194950462526, 3965444635450915, 4150262790074474),
    (1376482245288240, 2315333873235260, 3633177677738400, 6214643164258319, 6906735723457877, 8759869581451167),
    (1378672373162338, 2304603643007208, 3625839932451802, 6503033902452962, 7301624055000766, 8507428825050231),
    (1383741338610993, 2241178051101866, 5017967655965010, 6195850892792558, 6958797822067948, 8789469052367898),
    (1387367353515008, 2228957309024385, 5224117471894606, 6466602589598953, 7351725929926510, 8549486889637983),
    (1388005273469989, 2549580822641794, 3542437837550928, 4183259286064130, 6442946698346048, 9243903055153602),
    (1391149489347664, 1851091316891384, 2630410512305968, 3747806132093675, 8533445024491489, 9006834552439904),
    (1423336444932988, 1789642734389352, 2438744160109665, 3589440963596253, 4001717384964882, 4192484249177870),
    (1436331438314511, 2521873295896932, 3980871542680020, 4601398063212899, 7665991479710819, 9098213746253304),
    (1439287451022856, 2595682382715081, 3350820721283402, 5554662829221764, 7877536166213801, 8669754189300863),
    (1450513110362017, 2648274070073490, 3533397410401048, 4775882528105394, 7771042690975615, 8612632646484992),
    (1460253092061121, 1900810765336678, 3143626428685228, 4101358712783500, 8496436350240006, 8987398716297896),
    (1461388738290604, 1817394010075625, 2777271795469153, 3457452227953834, 4100306263714899, 4291464936756544),
    (1462126155356680, 2686296280476407, 3732212380422264, 4406356024991390, 7713393998726776, 9128097227328650),
    (1492571174949769, 2698375944999234, 3496966097547039, 6374160067548198, 7695396356992792, 8621327626837662),
    (1503424676961356, 2622277620493260, 4530587150005370, 5529320998733243, 6506027334336206, 8778260763910430),
    (1504656647370832, 1991184851678701, 2710902150727443, 4492856329578132, 8493312170484675, 8984671290555395),
    (1526489691497663, 2666239968936197, 4552260980705636, 5447739019294364, 7333760031063803, 8473510308502337),
    (1542888097323738, 2684361196923966, 4725190196614054, 5782339941166853, 7042652353700187, 8411953029178650),
    (1544532399317678, 2857490015945767, 3932623758073267, 5685179299601832, 6558968714362252, 8763432176418540),
    (1556024287708514, 1973206897866078, 6606927907180390, 7758434548596753, 8575235721545705, 9094631066649922),
    (1564802471481836, 2047496897974937, 2848284234096801, 3974066288276662, 7828724419400139, 8264665680906546),
    (1567459745701474, 2922953440564373, 4186072785069706, 5390562840879762, 6396048516404663, 8776404135638098),
    (1582453326087680, 2928644994116664, 4019879099797752, 5980120900202465, 7071355005883431, 8417546673912368),
    (1588046970821349, 2957347646299812, 4217660058833147, 5274809803385946, 7315638803076034, 8457111902676262),
    (1603157803406782, 2055910737116578, 3336314167120958, 4278629048365460, 7783480727743652, 8223618144204278),
    (1612652658829497, 2041815445294520, 5930797914708711, 7740933306507284, 8498971986171233, 9052345610416564),
    (1618026514581708, 2002593604470967, 2846295063208290, 3473480094805663, 4280375133216493, 4492981372757158),
    (1620845047277559, 2058619738412324, 4494158689638531, 5947015353820195, 8499034209666081, 9000775626566394),
    (1638406890782613, 2068096876958716, 6266931404146989, 7250373118653319, 8567514484817853, 9068838771822066),
    (1643892844534861, 2077833799303747, 4314451251978171, 5685548748021831, 7922166200696252, 8356107155465138),
    (1648297504986504, 2149068686753570, 2873382350876576, 4641269282690064, 7810407370566359, 8251341130161625),
    (1656568874771693, 2028970687178658, 3099484769707786, 3949398987731879, 4356824715903128, 4593101509524846),
    (1659463387993006, 3022575948490448, 3291200304696196, 7646648318309863, 8812269043267476, 9589638013653650),
    (1664789313494400, 2076682578697078, 2640853988787787, 3522035414258938, 4260225626700319, 4470480398333820),
    (1705388988946269, 2075644381806436, 3233737010823450, 3796181675682862, 4369628170036100, 4588971406115172),
    (1735334319093454, 2171275580599861, 6025933711723337, 7151715765903199, 7952503102025062, 8435197528518164),
    (1747268849035867, 2164298047424798, 2788253341278802, 3515212612484414, 4379279394740016, 4602648007491968),
    (1748658869838376, 2189592629433642, 5358730717309936, 7126617649123423, 7850931313246430, 8351702495013497),
    (1776381855795722, 2216519272256348, 5721370951634539, 6663685832879043, 7944089262883423, 8396842196593218),
    (1809416870757670, 2187632764456428, 3409449396420518, 4049295884564114, 4512409824232002, 4759169779457696),
    (1948731980416440, 2531687111854620, 2911604517140602, 5113262295501144, 6469952543307593, 9560815223042996),
    (2036937969710004, 2472497137771344, 3074915493064580, 4232446079487802, 4695607607785622, 4974018709555644),
    (2039045772247686, 2441745947898874, 3460550722164110, 3990878097807868, 4732499462829395, 4992344925283195),
    (2065033470825136, 2386689567902050, 4092211401329114, 4381716750744613, 5283136533738344, 9606845096016530),
    (2079584972075810, 4507429562382199, 4710949148629636, 5169530098005143, 8261285743483263, 9591603854947992),
    (2090682784185956, 4498707782528485, 4695452562163445, 5355394915254652, 8275515091264937, 9593096986109444),
    (2114960758573560, 4617231531336302, 4817663441624845, 5269971526898334, 8667489745562867, 9570552151589768),
    (2124560609502632, 4603360203992521, 4797438967431712, 5453084931117635, 8672692888555438, 9572049792628058),
    (2192099675253968, 2706919380940078, 3028171910201362, 3544868226889768, 4297506433743935, 9609450898651354),
    (2263680393359521, 2578662428487634, 4343973643912158, 4648884396723156, 5292162212937968, 9595249876716188),
    (2293688269312820, 2727023209321190, 3812298076646277, 4856618203192447, 5342832432441224, 5734806351072456),
    (2378445154737293, 2965780047512100, 3586931738122723, 6144174976047373, 6692518591563444, 9310728986131338),
    (2381509903537413, 2936696818547680, 3201257860792619, 7935121643180143, 8983992232744364, 9658671053804762),
    (2415899632605884, 2861221510017903, 4014273263070779, 5142658013353738, 5659390293369796, 6100310487752911),
    (2445431420444403, 2982182429920294, 4479149203174298, 5002268953469540, 8397375357502318, 9205677399225356),
    (2473598813464609, 2916660197309364, 3403933234655134, 4226284427871520, 4910464763307733, 5171766036760499),
    (2602885141341136, 3081756519198232, 4663754014762563, 5336245985237444, 6918243480801776, 7397114858658871),
    (2619927179851442, 3160040756030426, 3881808022838278, 6118191977161724, 6839959243969576, 7380072820148561),
    (2663563620075427, 3187786381129865, 5136406567022348, 5854134151195577, 8147615869200204, 8839607814411183),
    (2700544807139777, 3308648067829408, 4071684354828174, 7130570719633712, 8002567022275281, 8808477490270107),
    (2757045829239554, 3190509211872330, 3719125120828918, 4380650446727937, 5178918336870314, 5462549774684837),
    (2782761997121106, 3217037205691990, 3716218126303315, 4643902681746042, 5196983478124684, 5496302731051134),
    (2991800773499873, 3579057429124404, 4105662599477532, 5875181751589000, 6487175435281396, 9352141982775944),
    (3049943867947696, 3584493219830537, 5220931509437386, 6961500472183426, 7678378916179927, 8720638920718482),
    (3096686508218786, 3627096043502858, 5167294254268602, 6754080790618111, 7370586125080989, 8935881748228863),
    (3101588780037493, 3724142246739204, 4372792885176574, 5002227021387431, 8383459030895537, 9255828372810860),
    (3250260438912216, 3423120078398582, 3958286353031762, 5991627656640433, 6115392708021223, 9574620318114410),
    (3285003156662980, 3462326582246475, 3874661708564986, 5972491129004102, 6094043373602330, 9573926567425696),
    (3579137210185134, 4717744148590622, 4905323082455926, 5517439663176421, 8510778816295220, 9643914231767846),
    (3601313466574258, 4761258383347328, 4954708614300086, 5381402287511516, 8502416073037452, 9642694247092294),
    (3660254037844386, 4018692158592938, 4737059356368649, 5262940643631350, 5981307841407062, 6339745962155613),
    (3694711055210843, 4031728855038006, 4547231666852284, 5060354618321585, 5678672429075958, 5978177870890156),
    (3702236702453936, 4836937030737737, 5021033609446371, 5624879911603148, 8826898399074432, 9629734697896560),
    (3727488115571124, 4883152094634610, 5072825720483838, 5491701905212513, 8823567318091892, 9628539273118110),
    (3816258898163832, 4323226144231330, 5203458239056729, 6822409792521812, 7436250483333666, 8994329067191753),
    (3822231087672685, 4317444910286884, 5196569230182446, 5692116517677017, 7286484432195628, 9334012558803740),
    (3849522096054840, 4359413221070434, 5250538895958806, 7037508079157030, 7764374907780937, 8774438665381812),
    (3849617672551443, 4177673201841290, 4653947545488406, 5346052454511598, 5822326798158716, 6150382327448561),
    (3862563236679026, 4333922878223447, 5837836361763057, 6804874209099580, 7464674579082220, 9009791840490060),
    (3899689512247088, 4340609706630204, 4857341986646262, 5985726736929221, 7138778489982097, 7584100367394115),
    (3901811130506500, 4373505094881749, 5976399223983206, 7006765736102407, 7791383919125676, 8796451564662062),
    (3976177010016799, 4171020290646088, 6870844230968973, 7067259811443378, 8767991795749436, 9685878606078444),
    (4013452552395526, 4296100705299648, 4753325385983761, 5246674614016257, 5703899294700371, 5986547447604492),
    (4021822129109844, 4321327570924042, 4939645381678415, 5452768333147715, 5968271144961994, 6305288944789157),
    (4022427960695704, 4214891390775073, 6954115405599406, 7148088769238172, 8985178719628035, 9674536185825144),
    (4265193648927544, 4657167567558776, 5143381796807553, 6187701923353723, 7272976790678811, 7706311730687181),
    (4332042581561843, 4813817908708180, 5358747304505992, 6724749260035076, 8286803697761189, 8950030777160400),
    (4422611980553529, 4862068510553096, 5653221648774902, 7203487422307291, 7900640087426437, 8850622947100214),
    (4471886251258162, 4880775262550962, 6216125577384972, 7173013891867684, 7921025583561352, 8867612538491484),
    (4477650231406096, 4937737862998500, 5470376818983858, 6791949861895714, 8311212234088869, 8966643981662971),
    (4503697268948866, 4803016521875316, 5356097318253958, 6283781873696686, 6782962794308010, 7217238002878894),
    (4533558086216823, 4950926607302902, 5704570604422903, 7063562520441961, 7642906143718781, 9072445223071796),
    (4537450225315163, 4821081663129686, 5619349553272063, 6280874879171081, 6809490788127670, 7242954170760445),
    (4576346645729748, 4967142175888700, 6166005975351787, 7044469980595996, 7662758707057171, 9083598729742230),
    (4779825402066066, 5152704428625783, 5374334757623971, 6022407247455681, 8547591730304658, 9646507549757716),
    (4818372385281146, 5187202565611042, 5419619369494107, 5858712898211832, 8535462315704507, 9644739832707436),
    (4818474618418125, 5182973842504950, 5880460175720328, 6328946881602707, 7657478947331746, 9382383315167492),
    (4828233963239501, 5089535236692267, 5773715572128479, 6596066765344866, 7083339802690636, 7526401186535391),
    (4873167314975189, 5241377790590364, 5459648273603885, 6102008087898846, 8851671037892770, 9632976675718070),
    (4918732763074350, 5282155341172486, 5510696671683303, 5942904266139583, 8847008273229897, 9631365677420468),
    (5007655074716805, 5267500537170605, 6009121902192132, 6539449277835889, 7558254052101125, 7960954227752314),
    (5025981290444356, 5304392392214378, 5767553920512198, 6925084506935421, 7527502862228657, 7963062030289996),
    (5125478206162344, 5450427003233660, 6367817650994276, 7501800020828446, 8126993782587095, 8973202098635680),
    (5132390613266511, 5451160774928525, 6320565705067980, 7361382743939928, 7891183598433870, 9148158987938458),
    (5240830220542303, 5487590175767998, 5950704115435885, 6590550603579481, 7812367235543571, 8190583129242330),
    (5243560415895068, 5552869243263772, 5956748506602246, 7019198930694404, 7550664781154242, 9412033670492884),
    (5342504084490325, 5661017451833714, 6125206578911746, 6624426284256908, 8589315750970079, 9345189558024686),
    (5377636266542534, 5662302445856157, 6519901631005389, 7097955171118335, 8482796389818018, 9083185463478430),
    (5397351992508032, 5620720605259983, 6484787387515587, 7211746658721199, 7835701952575203, 8252731150964133),
    (5406898490475154, 5643175284096872, 6050601012268121, 6900515230292215, 7971029312821342, 8343431125228307),
    (5407053301440352, 5715496274030093, 6212332067229208, 7677201740304934, 8415135971340278, 9075565933189718),
    (5411028593884828, 5630371829963899, 6203818324317137, 6766262989176550, 7924355618193564, 8294611011053731),
    (5507018627242842, 5719624866783507, 6526519905194337, 7153704936791710, 7997406395529033, 8381973485418291),
    (5527081108663972, 5761938758951026, 6118276934408245, 6602872266284365, 7253994080671294, 9523401355841342),
    (5529519601666181, 5739774373299681, 6477964585741062, 7359146011212213, 7923317421302922, 8335210686505600),
    (5589857707246387, 5845057543391560, 6247679647524977, 7357690634310390, 7826822868305177, 9422696499342140),
    (5611528070512104, 5871135897250549, 6359007512431394, 7041957721617614, 8621742222423390, 9145007238598484),
    (5625628734394568, 5857588943154561, 6209730754293642, 6628816792236472, 7657077032118644, 9543586209057740),
    (5644171060746260, 5868467225879408, 6182834256226820, 6860094316716477, 7413660899650000, 9537523540181454),
    (5686532707136709, 5931592302096459, 6571756916571219, 6985156398937802, 8665604166199504, 9363243260586302),
    (5708535063243456, 5899693736285101, 6542547772046167, 7222728204530847, 8182605989924375, 8538611261709396),
    (5745667026415913, 5992487116603946, 6413506409909115, 7356476732574939, 8680321522327954, 9179706994259116),
    (5759924778617618, 5989426799858479, 6604647726118303, 7199202196156773, 8670054860128027, 9175557371418542),
    (5794029841283432, 6025745806923430, 7019560782382188, 7847840665596079, 8582742075717212, 9165034139316782),
    (5797561970951990, 5981755272946433, 6508037681065153, 6899756032740680, 7496720484979077, 9545889629706068),
    (5807515750822130, 5998282615035119, 6410559036403747, 7561255839890335, 8210357265610648, 8576663555067012),
    (5849737209925525, 6034555364549086, 6434805049537474, 7466050841723317, 8284775810402438, 8630914803873699),
    (5858188925030521, 6077628566206132, 6980734974212272, 7668628888438904, 8678717811036174, 9195264632157050),
    (5859405724632106, 6044246923663545, 6548121882494617, 6894789374299123, 7808435128755277, 9562022640434770),
    (5898489949509383, 6134289951925092, 6425166970947828, 7686170869235319, 8389170841688238, 9541732678447748),
    (5898676523262245, 6075474878529632, 6602643532316241, 7649210053511655, 8283718170641270, 8643641857128848),
    (5899005052027155, 6117164872275425, 6950974942403674, 7962078741743471, 8616558341899671, 9185344326891758),
    (5920981220506667, 6138210608376182, 6541744804913504, 6991668587677230, 8821500696736818, 9410882497746458),
    (5923096249339409, 6131395439702368, 6399365936327892, 7292099998974469, 8081548967097060, 9588491728333704),
    (5933436458088982, 6105405739117874, 6612428441912374, 7556928429596586, 8349553162084666, 8690256045402627),
    (5941555226737866, 6129066393069342, 6910515462176505, 7567228074093890, 8011472619349689, 9490327557371928),
    (5950365474341696, 6194238081966411, 6490636415666240, 7873690632214949, 8752531617306363, 9492056765915866),
    (5956255082515542, 6113292211562205, 6415687500324639, 6831912231248320, 7401400068790555, 9609154150933258),
    (5990815295605010, 6223398150610855, 6510952251419556, 7655300552420959, 8846650573106651, 9494254292563912),
    (5992711876130642, 6193023110150438, 6680658761808707, 7095548688030530, 8838983549834135, 9413938283783100),
    (5998313524202993, 6180641816382644, 6881686841858866, 7663452484337091, 8079468111195475, 9488712553466982),
    (6013177586822190, 6168111014579216, 6442187487158404, 6999823804067975, 7502658627900489, 9615697379461688),
    (6014774601125030, 6210739296891038, 6905129069278894, 7640306834243202, 8778435035823400, 9239955592299500),
    (6015040466727090, 6173091005960641, 6474055086854955, 6843148020779456, 7705152655841989, 9619843421654032),
    (6019807530639982, 6165029552869599, 6542111201310420, 6921361293240791, 7475030479477729, 9614749962666342),
    (6022331138061334, 6181493309157527, 6794519064199004, 7279030392177357, 7761891085922740, 9575063352346728),
    (6071675296385912, 6218190356801834, 6587373130282357, 6926117413961246, 7753551626841615, 9624669929916552),
    (6109992119551411, 6312938260836630, 6600349746181271, 7913820081830086, 8514207605882556, 9551890313987702),
    (6127098599844459, 6321313730015935, 6741380290622390, 8043186474464045, 8784148075745928, 9258165864166488),
    (6140285672626832, 6314655142258538, 6563515940286264, 6968006789246374, 8528838690072640, 9622958172713774),
    (6141877657689599, 6275470636635495, 6718075453212358, 7189680037340747, 7659471263922887, 9628521363858906),
    (6146465697551970, 6334607994802923, 6742407000605134, 7888727855177660, 8832651250611525, 9273437821419102),
    (6167128392492716, 6321115100178510, 6566225796881999, 7289161602253913, 8001183451577809, 9641391392496582),
    (6169364459488745, 6376257658722266, 6668080705939802, 8090157866407937, 8813553691774074, 9505517094575630),
    (6173812677207287, 6324598064920423, 6649794378137304, 7552347893853851, 7940048348777446, 9588918860121854),
    (6190261892210472, 6362840355279651, 6591864856299288, 7176544077285655, 8586111636802398, 9633119051499366),
    (6197948765943404, 6374538040268047, 6625643563942237, 7033467708076844, 8846941786320991, 9596612582135234),
    (6198425038246698, 6377562490619235, 6929970335126204, 8098645256099616, 8816645406299276, 9276421246351532),
    (6200441456881329, 6334341299011806, 6624600870833772, 7334591510301470, 7746858668496193, 9633995925267722),
    (6214054291919248, 6388291221138604, 6917645849728997, 7956349590041234, 8861217387567677, 9290272393860794),
    (6229372126794352, 6369856523177718, 6797601748629492, 7616763191534571, 7995184789202281, 9597013456048872),
    (6241626874748341, 6416862693853629, 6647890130689346, 7250128359847654, 8877773570052225, 9607996841440528),
    (6242213734692521, 6428542447688520, 6704350344444815, 7718767923523565, 8970865084976805, 9515202226930018),
    (6246358496956687, 6372528706010431, 6744097572602094, 7402330565899637, 7804361129962160, 9639290775172668),
    (6278896958595517, 6420105701308843, 6656923422651801, 7036681537011955, 8395387548305694, 9659985096739406),
    (6324592871162891, 6465072411096984, 6684024472546165, 7216416761769667, 8465834856604282, 9667866669444916),
    (6352896827409069, 6504716943745359, 6749273026430535, 7141723573019430, 8982567083574710, 9605434584099612),
    (6355661849557589, 6487077596066665, 6960641576783693, 7265582804548316, 8637372923891908, 9644855599575740),
    (6367927178083788, 6499240305798875, 6748507024152370, 7655500939805200, 8201267681393662, 9662532797907256),
    (6393193402025306, 6544039545634833, 6769212664084621, 7342248099027846, 9006222092745755, 9616764984713508),
    (6397466791534443, 6539119466407948, 6801104792559611, 7921956616116669, 8418958570492667, 9636757026268342),
    (6406643545987810, 6527600524312690, 7070945776158138, 7642492866215277, 8298802421492716, 9670941159899442),
    (6406972575422062, 6525119670867361, 6910252996327261, 7220998772663245, 8513956205799631, 9674341852046762),
    (6410140076708677, 6542872947663736, 7024601146135760, 7331596084973121, 8920753171477760, 9620154130441970),
    (6416479341258956, 6548066501497107, 7266745325596613, 7834737881731575, 8490768027571060, 9649131473196946),
    (6462295933366732, 6622091758078336, 6899550305609577, 8258631377517287, 9009275898915482, 9533247621721842),
    (6462367656614544, 6618448316530988, 6892154785529738, 8100974694742821, 9049557284828886, 9536393918417682),
    (6493046415210758, 6629450621646569, 7451462066586572, 8162496957923855, 8735186022089190, 9625029778070980),
    (6493246970890379, 6616100464871167, 7028849518997039, 7342229894300890, 9029251513384960, 9628186454773356),
    (6500926553904670, 6614627245228997, 7056621273502496, 7849097419439770, 8389265570791382, 9681639315330240),
    (6504259088622495, 6623596694477405, 7216677693923252, 7621131933750038, 8769667915056442, 9670798546496478),
    (6517111158500229, 6627359494020486, 7100186240074968, 7510896721747917, 8649130422148331, 9691849591821328),
    (6523092417236135, 6656502038393962, 7390346640383147, 8234910149581706, 8763412611503818, 9624945433253958),
    (6550888756031047, 6669686074821202, 7161941610127105, 8100159978142215, 8592405826266685, 9663723209946254),
    (6552358954989383, 6687780919896562, 7501167034833214, 8153501784386312, 9052942585281666, 9590521107257136),
    (6554701899660474, 6675033228300994, 7287234502394421, 7702410223981129, 9003587491379320, 9650217922449834),
    (6560844900282498, 6698240033569016, 7560038977315617, 8310920496063127, 8997055049727803, 9592248877326800),
    (6574728725224779, 6704624864304400, 7379395528138577, 8083724804132154, 9100726604261334, 9590632789729412),
    (6586372102805973, 6720688442049580, 7482078776646049, 8380770399074893, 9006870297016690, 9592294166666918),
    (6601766977804240, 6715359327821541, 7232284491750118, 7660002216899022, 9084837873616668, 9653732300821978),
    (6632847493460755, 6731252768685417, 6938201405063166, 7270645484984711, 8921667063991519, 9713761869525980),
    (6650854187284957, 6773957185277438, 7323425279284318, 8275989816260541, 9133325356249700, 9595576514754642),
    (6654680218849538, 6753674489470334, 6947477948034200, 7397461491039519, 8940661803501889, 9717592490715588),
    (6656338602487409, 6749668511387360, 7011105190766347, 7318646102010304, 8935927360278000, 9716672831754944),
    (6658964717008046, 6783610217641264, 7355118651175819, 8406685050887212, 9101835134012158, 9595324767690060),
    (6667060746851965, 6765613551274006, 6972548655874453, 7304925655964198, 9077130494120236, 9702341372680012),
    (6687205840516184, 6786459939396687, 6980251212427668, 7432833526389169, 9089811832599488, 9706393458622262),
    (6689377137826995, 6782840426227044, 7045357169192266, 7352575908698599, 9086571859045732, 9705425164752868),
    (6701895876478848, 6792245055248932, 7102093659137416, 7507141604854917, 8972327336081902, 9724158749782616),
    (6732322605058845, 6822903135208740, 7135778803778146, 7543152110556812, 9111488697857024, 9713437820092376),
    (6794871593148852, 6883356086993081, 7091286932139971, 7842425819916049, 9033740919161616, 9736812807635716),
    (6795264153287073, 6889278893272763, 7110199929465710, 8172934646624267, 8902224810362652, 9729823759990140),
    (6812557554667973, 6897853919714768, 7156802823910668, 7882418646832203, 9046754214171376, 9739631827749674),
    (6813629335821091, 6903919309326877, 7185012130800198, 8200134757551795, 8921007021448245, 9733029648616088),
    (6825323342718896, 6913938858789910, 7122142531033733, 7891652199064134, 9155864565198316, 9727505210124832),
    (6842173735497307, 6927585216515817, 7187940783409595, 7931103753837949, 9165239496573004, 9730526982475958),
    (6849535956675008, 6944209971829767, 7166623006632165, 8379590523694735, 9012831707621744, 9721242964900758),
    (6865260160069493, 6956191337565729, 7242283522052090, 8399430450047886, 9026760891185970, 9724511110574266),
    (6882922661129834, 6976884367386132, 7197458133408458, 8343350514579353, 9210805051209556, 9705099476021712),
    (6896853902201646, 6991369380937059, 7213256964234054, 8468907756763930, 9178869834798054, 9706174574448966),
    (6897590828625395, 6987858315915475, 7271978091824706, 8364354700174963, 9219200941196676, 9708735139833474),
    (6910690177731107, 7001499444693087, 7288784631319265, 8485901853723867, 9187824236356456, 9709679430412626),
]
# fmt: on


# fmt: off
COMPLEX_SEEDS = [
    (2208269867725221, 1062821293245567, 2831865917168396, 3350931449965016, 3705850139628220, 2666179714080390, 4933653865343015, -1918747461588022, 5917242611650160, 4465126699732342, 6647052247578690, -2659727950883869),
    (2025842060389846, 2417638171584881, 2852877870561347, -2053170062944034, 2979887344633740, 1893744452610084, 4355377086850450, -2667590428836751, 5271585692823028, 3860897321453830, 5425136132034585, -4390632104314281),
    (2208269867725221, -1062821293245567, 2831865917168396, -3350931449965016, 3705850139628220, -2666179714080390, 4933653865343015, 1918747461588022, 5917242611650160, -4465126699732342, 6647052247578690, 2659727950883869),
    (2025842060389846, -2417638171584881, 2852877870561347, 2053170062944034, 2979887344633740, -1893744452610084, 4355377086850450, 2667590428836751, 5271585692823028, -3860897321453830, 5425136132034585, 4390632104314281),
    (877895357986231, -166615506781210, 2329364024584172, -712762596802572, 3722281845101269, -4126808465533504, 4357180155156170, -4422270122930476, 5194248180266126, -5171126462159328, 6113700499640069, -6203853525944664),
    (897524918711099, 162947921577298, 4522726643812463, -2435292818632014, 5793583958425159, -2840046083048346, 6340655630653421, -3253904841680185, 7010693766745424, -1622233566919359, 8394815650961729, -775189762354005),
    (877895357986231, 166615506781210, 2329364024584172, 712762596802572, 3722281845101269, 4126808465533504, 4357180155156170, 4422270122930476, 5194248180266126, 5171126462159328, 6113700499640069, 6203853525944664),
    (897524918711099, -162947921577298, 4522726643812463, 2435292818632014, 5793583958425159, 2840046083048346, 6340655630653421, 3253904841680185, 7010693766745424, 1622233566919359, 8394815650961729, 775189762354005),
    (1991998821399204, 5131709621064177, 2295099522843226, 793702328546678, 2395556876365314, -3224898162470010, 5372559216123911, 52343455088385, 6321534957989572, -3662633522980413, 6901704860457605, 4838127941480448),
    (2009630683200770, 3844368131024662, 2298272648457519, -3867160998258617, 2411539409619436, 387334673920574, 5727261989505504, 1680199335340456, 6196410192580616, 4514842396367758, 6612137157472755, -3873842694741023),
    (1991998821399204, -5131709621064177, 2295099522843226, -793702328546678, 2395556876365314, 3224898162470010, 5372559216123911, -52343455088385, 6321534957989572, 3662633522980413, 6901704860457605, -4838127941480448),
    (2009630683200770, -3844368131024662, 2298272648457519, 3867160998258617, 2411539409619436, -387334673920574, 5727261989505504, -1680199335340456, 6196410192580616, -4514842396367758, 6612137157472755, 3873842694741023),
    (1398969493381038, -1670442860762494, 1439393897194614, -4318657297719176, 2208143688796390, -3634993932957351, 3706780961476049, -6057414900293883, 4522333565769862, 2123877416761251, 7013242076605838, -5308115270143622),
    (555276114030300, -2883417769244222, 1473833051130602, -2366140889384256, 2340649728108140, 1229350004653543, 2653567844534317, -4930306678392309, 2713124090519370, 3874976626667034, 6076111583687539, -4616205418134305),
    (1398969493381038, 1670442860762494, 1439393897194614, 4318657297719176, 2208143688796390, 3634993932957351, 3706780961476049, 6057414900293883, 4522333565769862, -2123877416761251, 7013242076605838, 5308115270143622),
    (555276114030300, 2883417769244222, 1473833051130602, 2366140889384256, 2340649728108140, -1229350004653543, 2653567844534317, 4930306678392309, 2713124090519370, -3874976626667034, 6076111583687539, 4616205418134305),
    (912852652806266, 3960140905935824, 2565563908493751, -2754096226111664, 2762598032718286, 3218733928856676, 4986004036108226, 3090860873470348, 6053463589142973, -2990997128380506, 6221285220477123, 5191093838059780),
    (644088490664082, -3370699395605762, 1814670025193957, 224811117472945, 2988950049422610, 4543897786711268, 3722962883087804, -5164669991245546, 5465183299265518, -465000409928717, 7157016801590080, -4312425088404645),
    (912852652806266, -3960140905935824, 2565563908493751, 2754096226111664, 2762598032718286, -3218733928856676, 4986004036108226, -3090860873470348, 6053463589142973, 2990997128380506, 6221285220477123, -5191093838059780),
    (644088490664082, 3370699395605762, 1814670025193957, -224811117472945, 2988950049422610, -4543897786711268, 3722962883087804, 5164669991245546, 5465183299265518, 465000409928717, 7157016801590080, 4312425088404645),
    (1478560264910361, 1934280960396539, 2828321168340761, 1928780378535826, 3223217307422928, -4985257379662569, 4689603496685883, 4196951347942222, 4827803657753822, -5196137354865400, 7270472547663731, -3725193000584355),
    (558775612331809, -1689497531468946, 3014981084458769, 5599147835898671, 3978192639657842, -4316401234572798, 6114488358080937, 5175024852372577, 7853238771897280, 2381704334860862, 8219381025321245, 3876127053020592),
    (1478560264910361, -1934280960396539, 2828321168340761, -1928780378535826, 3223217307422928, 4985257379662569, 4689603496685883, -4196951347942222, 4827803657753822, 5196137354865400, 7270472547663731, 3725193000584355),
    (558775612331809, 1689497531468946, 3014981084458769, -5599147835898671, 3978192639657842, 4316401234572798, 6114488358080937, -5175024852372577, 7853238771897280, -2381704334860862, 8219381025321245, -3876127053020592),
    (624817983843356, -3351989762652592, 2182371636748408, 267408640797220, 2853404874976318, 4551264993685379, 3780787245850804, -5361849307238725, 6401877894613429, -2419757875018776, 7082507043959367, -4510450894837217),
    (2576782845648422, -4813701885740013, 3449729322764078, 2629516690951206, 4142201572033954, -3342236718008872, 5857798427966043, -3342236718008872, 6550270677235924, 2629516690951206, 7423217154351577, -4813701885740013),
    (2588077067543741, -4027921626527466, 2588077067543737, 4027921626527480, 2883405574504934, 11, 6233710553975352, 12, 6843706915119071, -4159763415285191, 6843706915119073, 4159763415285204),
    (1107418784227033, -3509727391426869, 2169413799779926, 615844775780076, 4235821277448446, 4251205737763940, 4426042735287592, -5092144295816928, 5503571614026010, 1000560617313930, 7617559890954620, -3978979797861958),
    (1107418784227033, 3509727391426869, 2169413799779926, -615844775780076, 4235821277448446, -4251205737763940, 4426042735287592, 5092144295816928, 5503571614026010, -1000560617313930, 7617559890954620, 3978979797861958),
    (1037816426875594, 28960193489260, 3336870124089635, 526337451252302, 4083802965110138, 590333201581933, 4662652516644004, -3371543015625432, 5456044055849996, 1386041408404615, 5993825270640550, 1782871203668287),
    (1071445805698021, 335090616448560, 3373331178796331, 1468081496353258, 3671012606762486, 4207997099319346, 4206803232102966, 1637377400726720, 5817252206724284, 2431956189427542, 6440930530908511, 2739785776930316),
    (1037816426875594, -28960193489260, 3336870124089635, -526337451252302, 4083802965110138, -590333201581933, 4662652516644004, 3371543015625432, 5456044055849996, -1386041408404615, 5993825270640550, -1782871203668287),
    (1071445805698021, -335090616448560, 3373331178796331, -1468081496353258, 3671012606762486, -4207997099319346, 4206803232102966, -1637377400726720, 5817252206724284, -2431956189427542, 6440930530908511, -2739785776930316),
    (1406464340391257, 4574102131054058, 2459615818670504, 189339409565730, 4691248581610040, -2368618951435744, 4716757806241230, -613964214674060, 5014296258091576, 3470386194928060, 5948823254923515, 6322410552503465),
    (1406464340391257, -4574102131054058, 2459615818670504, -189339409565730, 4691248581610040, 2368618951435744, 4716757806241230, 613964214674060, 5014296258091576, -3470386194928060, 5948823254923515, -6322410552503465),
    (387436848396397, -1082478575154203, 6734740680065177, -4968072753043775, 7274963521305805, 3327756427766787, 7700441318807050, 1432946468001770, 8387811142738958, 747693178673302, 8427280000690709, -2449667675191902),
    (809026768801560, -551729749667887, 1784876428919790, -3145557159204417, 4532395228051557, 5210213186299946, 5571756877437358, 5251308271381170, 6895200879499974, 3894560417460016, 7329692135417235, 1676547129352175),
    (387436848396397, 1082478575154203, 6734740680065177, 4968072753043775, 7274963521305805, -3327756427766787, 7700441318807050, -1432946468001770, 8387811142738958, -747693178673302, 8427280000690709, 2449667675191902),
    (809026768801560, 551729749667887, 1784876428919790, 3145557159204417, 4532395228051557, -5210213186299946, 5571756877437358, -5251308271381170, 6895200879499974, -3894560417460016, 7329692135417235, -1676547129352175),
    (2014328357481357, 5938330553401464, 4117875888161440, 3998554825032104, 4747985373258663, -622353808772650, 5943361535401688, -2389784196396850, 6909114531181735, 3245959391841748, 7121689445210646, 5635599938237488),
    (2014328357481357, -5938330553401464, 4117875888161440, -3998554825032104, 4747985373258663, 622353808772650, 5943361535401688, 2389784196396850, 6909114531181735, -3245959391841748, 7121689445210646, -5635599938237488),
    (2164716464683892, -4979505373526247, 2297025554466378, 3466492478537150, 2770909702052513, -477029693638550, 5666174011992533, 1362978281075214, 6410848025718269, 4074243395154477, 7257441710862614, -4338754051602489),
    (2551490419945527, -402000546338846, 3089458516185256, 4142519042377905, 4999999999999997, -3427742042956080, 4999999999999996, -1772672661205900, 6910541483814737, 4142519042377908, 7448509580054472, -402000546338845),
    (656422560450804, -3563363668101713, 2934650603091076, 3782214451568216, 3525636449183395, 1295144963925974, 4412135530052906, -3517179911694638, 4612448635210062, -992464028606887, 4746176633419668, -6051582296459933),
    (2023102033056424, -785800190522014, 2611099846202622, -3371212362399842, 3165711671136642, 4022534319160298, 3438403236308988, -2159916678928812, 5992787989560928, -4317080891126182, 6341190382560388, 3387822550037292),
    (907462366572938, 3601129122328020, 1621969608043701, -2485330015395671, 2739855580060046, -1516161045832526, 3258396180454677, 3095136376630690, 5028871198378717, 6029881161179816, 5279921649857651, -3730331148028962),
    (2023102033056424, 785800190522014, 2611099846202622, 3371212362399842, 3165711671136642, -4022534319160298, 3438403236308988, 2159916678928812, 5992787989560928, 4317080891126182, 6341190382560388, -3387822550037292),
    (907462366572938, -3601129122328020, 1621969608043701, 2485330015395671, 2739855580060046, 1516161045832526, 3258396180454677, -3095136376630690, 5028871198378717, -6029881161179816, 5279921649857651, 3730331148028962),
    (1634327167040419, 489364642391419, 3861797861558907, -3291584566136830, 4875195159577887, -4523494020619219, 6176495538196467, -2566558643662362, 6607993470301534, 4362519312961710, 8162838829751135, -3590064762498811),
    (1634327167040419, -489364642391419, 3861797861558907, 3291584566136830, 4875195159577887, 4523494020619219, 6176495538196467, 2566558643662362, 6607993470301534, -4362519312961710, 8162838829751135, 3590064762498811),
    (2634544921059528, 3109101195877995, 4885514097521744, 3524641554687095, 5234176762521898, 2873286337543432, 5363087271725703, 1074342392575192, 5752985228001321, -729560230713271, 6329881311980189, -1233762890737185),
    (2634544921059528, -3109101195877995, 4885514097521744, -3524641554687095, 5234176762521898, -2873286337543432, 5363087271725703, -1074342392575192, 5752985228001321, 729560230713271, 6329881311980189, 1233762890737185),
    (1844441323765088, 4130131635659778, 4665458936252043, -572403963847228, 5324313578096941, -2615981584067198, 5639859084475101, 5964671703472741, 5887031972833423, 3552844248684184, 6904757915579900, 693660194932621),
    (2688752830844690, 3674167437685444, 2940469629633370, -463457869828780, 4976874949432050, -1966566420173364, 5618941839715155, -4039757511458582, 6149742257584814, 4154064818247178, 6247225357009167, 2261739931249933),
    (1844441323765088, -4130131635659778, 4665458936252043, 572403963847228, 5324313578096941, 2615981584067198, 5639859084475101, -5964671703472741, 5887031972833423, -3552844248684184, 6904757915579900, -693660194932621),
    (2688752830844690, -3674167437685444, 2940469629633370, 463457869828780, 4976874949432050, 1966566420173364, 5618941839715155, 4039757511458582, 6149742257584814, -4154064818247178, 6247225357009167, -2261739931249933),
    (477743356757368, -2580859983664260, 1439410953635312, -2386189524832376, 1935990734287499, 2165368802499964, 3097217349133548, -4067981473690929, 4054801537272614, -6126673631318116, 5173586974105218, 2732080457457824),
    (477743356757368, 2580859983664260, 1439410953635312, 2386189524832376, 1935990734287499, -2165368802499964, 3097217349133548, 4067981473690929, 4054801537272614, 6126673631318116, 5173586974105218, -2732080457457824),
    (686398915722269, -2644301439596596, 1894175161127988, 4871317596861324, 4645274366506363, -3038387230367284, 5319753267426565, 5657429959422455, 7489765692310736, 4611961716447737, 7619763349581598, -1953678735677512),
    (686398915722269, 2644301439596596, 1894175161127988, -4871317596861324, 4645274366506363, 3038387230367284, 5319753267426565, -5657429959422455, 7489765692310736, -4611961716447737, 7619763349581598, 1953678735677512),
    (1117325949017852, -4283772872624854, 1527293151971927, 2948637025623858, 1774590157815289, -1455620155386509, 2701038408751200, 2112604532107557, 5117895672240440, 4433451086634080, 6861332684311628, -3943837096434978),
    (1117325949017852, 4283772872624854, 1527293151971927, -2948637025623858, 1774590157815289, 1455620155386509, 2701038408751200, -2112604532107557, 5117895672240440, -4433451086634080, 6861332684311628, 3943837096434978),
    (709786436782386, 3521186470613490, 1807025783802500, -2566628256954886, 2212748052896227, 1826559154450083, 2637720678254854, -1525800870845216, 4768907210326736, 6242638397879756, 5291266205899495, -3623869979450592),
    (1257981898183367, 4118526788550994, 1673678310603941, -421921795501873, 2252156953537778, -3201695369876071, 2883458025271044, -2031558166912306, 5595166543110253, -4191407973940030, 6102009714939766, 3859186593357154),
    (709786436782386, -3521186470613490, 1807025783802500, 2566628256954886, 2212748052896227, -1826559154450083, 2637720678254854, 1525800870845216, 4768907210326736, -6242638397879756, 5291266205899495, 3623869979450592),
    (1257981898183367, -4118526788550994, 1673678310603941, 421921795501873, 2252156953537778, 3201695369876071, 2883458025271044, 2031558166912306, 5595166543110253, 4191407973940030, 6102009714939766, -3859186593357154),
    (2135826331518958, 167756830311294, 2699820315604794, -3718704733669568, 3425560558025683, -5576365125046409, 5183805805154432, -4315030085100083, 7594483816606559, -6016224072733289, 7682042597999731, 2633276553299376),
    (2040538820557413, 3469627947447722, 2410189571588813, 1834241200728970, 3816853105817634, -4740766768125260, 5555874349775670, 4592324066755655, 6544533784167598, 3346834051215462, 7897948081160834, -541242550815000),
    (2135826331518958, -167756830311294, 2699820315604794, 3718704733669568, 3425560558025683, 5576365125046409, 5183805805154432, 4315030085100083, 7594483816606559, 6016224072733289, 7682042597999731, -2633276553299376),
    (2040538820557413, -3469627947447722, 2410189571588813, -1834241200728970, 3816853105817634, 4740766768125260, 5555874349775670, -4592324066755655, 6544533784167598, -3346834051215462, 7897948081160834, 541242550815000),
    (1720662156145267, -5192243197233058, 1849851488665198, 2387539101411416, 2003872672864882, -3051878565257962, 2143533100260398, -873262959839227, 2397869042044932, 1537420063044501, 4964163644240107, 3415048675070320),
    (1520337836284300, 880290534677113, 2783455905877049, 1823543534494819, 3455930784525168, 3974722896708497, 3676135930547838, 3105771580041295, 5070250400831326, -2958767751752769, 6423859202315256, 4410847433172400),
    (1720662156145267, 5192243197233058, 1849851488665198, -2387539101411416, 2003872672864882, 3051878565257962, 2143533100260398, 873262959839227, 2397869042044932, -1537420063044501, 4964163644240107, -3415048675070320),
    (1520337836284300, -880290534677113, 2783455905877049, -1823543534494819, 3455930784525168, -3974722896708497, 3676135930547838, -3105771580041295, 5070250400831326, 2958767751752769, 6423859202315256, -4410847433172400),
    (1460925166139212, -4025110112551448, 4309260773725135, 948922627646865, 5094155211258820, -6289557916779160, 5685865629154299, -3940657207341755, 5838421800029787, 2704940829729968, 7011645696372705, -1751492130059408),
    (2651225661440030, -3826538426792785, 3117726511744880, 329042773984520, 5425979531833508, 1788986592088596, 6061350175018975, -4723875981463356, 6738533629495153, -2670280485016528, 6782225291583434, 3551446259448654),
    (1460925166139212, 4025110112551448, 4309260773725135, -948922627646865, 5094155211258820, 6289557916779160, 5685865629154299, 3940657207341755, 5838421800029787, -2704940829729968, 7011645696372705, 1751492130059408),
    (2651225661440030, 3826538426792785, 3117726511744880, -329042773984520, 5425979531833508, -1788986592088596, 6061350175018975, 4723875981463356, 6738533629495153, 2670280485016528, 6782225291583434, -3551446259448654),
    (2448463850165086, -4735212464019745, 5076640523547576, 843589104987976, 5720208494284706, 2438159991182078, 6271485588660068, -3391732241538696, 6575378773897508, -4883209123649095, 7466426900175146, -1536312438538488),
    (3164359315131914, -3712851406873085, 4417202673776734, -1231791088379011, 5535855255158139, 1365346594149013, 6248083702118881, 3217226598738683, 6355991450109133, -2430807432512614, 6387224095390904, -3895270239187190),
    (2448463850165086, 4735212464019745, 5076640523547576, -843589104987976, 5720208494284706, -2438159991182078, 6271485588660068, 3391732241538696, 6575378773897508, 4883209123649095, 7466426900175146, 1536312438538488),
    (3164359315131914, 3712851406873085, 4417202673776734, 1231791088379011, 5535855255158139, -1365346594149013, 6248083702118881, -3217226598738683, 6355991450109133, 2430807432512614, 6387224095390904, 3895270239187190),
    (1994786961948159, -936810442274434, 3365781642281339, -3001874260837949, 3880018348295232, -2615882252366476, 5297838860548817, 2262269166827514, 6211457480727947, -2224896457436062, 6828243755127145, -2482670976835808),
    (2097727316332427, -5460713096581402, 3264503515744247, -4896688661905175, 4130932219382054, -4512595153565714, 5993278814408571, -6141775959972896, 7083415609053730, -3706646881675262, 7841280727021507, -3803271694112623),
    (1994786961948159, 936810442274434, 3365781642281339, 3001874260837949, 3880018348295232, 2615882252366476, 5297838860548817, -2262269166827514, 6211457480727947, 2224896457436062, 6828243755127145, 2482670976835808),
    (2097727316332427, 5460713096581402, 3264503515744247, 4896688661905175, 4130932219382054, 4512595153565714, 5993278814408571, 6141775959972896, 7083415609053730, 3706646881675262, 7841280727021507, 3803271694112623),
    (1619624845732571, 382831419577356, 2658154672039674, -3291793360781727, 2904877155187178, 843502168541147, 3578579769271244, 2822747462182434, 3963890369793186, 4755263215321485, 5896372267463847, -3381524841428388),
    (1201890880779256, 342100364123648, 1276106220702913, -2963293452378758, 1897315031631782, 5788627299243270, 2106685500142852, 3077850345836368, 4992610251524384, -3698873415313062, 6544097557742339, -55483571405887),
    (1619624845732571, -382831419577356, 2658154672039674, 3291793360781727, 2904877155187178, -843502168541147, 3578579769271244, -2822747462182434, 3963890369793186, -4755263215321485, 5896372267463847, 3381524841428388),
    (1201890880779256, -342100364123648, 1276106220702913, 2963293452378758, 1897315031631782, -5788627299243270, 2106685500142852, -3077850345836368, 4992610251524384, 3698873415313062, 6544097557742339, 55483571405887),
    (486905830798009, -2778299107362258, 1569298435222514, -2420543551048770, 1959517653960130, 2259656215595618, 2573553578215480, -5059633788146599, 5258312215563872, 2938321375897576, 6073071673143697, -4995488335868495),
    (486905830798009, 2778299107362258, 1569298435222514, 2420543551048770, 1959517653960130, -2259656215595618, 2573553578215480, 5059633788146599, 5258312215563872, -2938321375897576, 6073071673143697, 4995488335868495),
    (1117596357342857, -347314669407028, 3978451676860889, 4190954906149896, 5532065271025344, 4821908609014464, 6424893599640035, 5368296535368196, 8013784642112619, 3951557206350448, 8068655938702882, 1799758950132421),
    (1160264661934094, -109996156463667, 3237456602708768, 226445450727503, 3497251055717492, 5282582863445688, 4352080787988832, 5650554006467503, 5474598527162741, 6926553346662870, 8279598704169278, 4016482285423474),
    (1117596357342857, 347314669407028, 3978451676860889, -4190954906149896, 5532065271025344, -4821908609014464, 6424893599640035, -5368296535368196, 8013784642112619, -3951557206350448, 8068655938702882, -1799758950132421),
    (1160264661934094, 109996156463667, 3237456602708768, -226445450727503, 3497251055717492, -5282582863445688, 4352080787988832, -5650554006467503, 5474598527162741, -6926553346662870, 8279598704169278, -4016482285423474),
    (884859463656927, -1332100009419034, 4215046110441180, -6070579020328384, 4513767817912723, 2671262648776473, 5875476023704980, -3437528341328610, 6292042640334249, 2880708734739248, 6852072440002420, 953312025656953),
    (1368071391408058, -1258214707724198, 4318150666979454, 4121375168969416, 5894731507350143, 5319306690369786, 6360385477700047, -4414501423562192, 7342785772653435, 2884248955476680, 7827379454482664, 1115769206677392),
    (884859463656927, 1332100009419034, 4215046110441180, 6070579020328384, 4513767817912723, -2671262648776473, 5875476023704980, 3437528341328610, 6292042640334249, -2880708734739248, 6852072440002420, -953312025656953),
    (1368071391408058, 1258214707724198, 4318150666979454, -4121375168969416, 5894731507350143, -5319306690369786, 6360385477700047, 4414501423562192, 7342785772653435, -2884248955476680, 7827379454482664, -1115769206677392),
    (1931688657574893, -1133648321613428, 3071398448673400, -5189711764030559, 3855632489256768, -2340617336456692, 5901015332593855, -3943508737978178, 6293005267330846, -4920070730173462, 7859752972333439, -1321027850289672),
    (1503348731448235, -701060869710621, 2796234235924200, -1419542853503210, 3992563509701230, -2315223631890527, 4333399880001904, -3683915312286828, 4758633396655829, -5157287561767947, 4934398566489408, 2834637058434130),
    (1931688657574893, 1133648321613428, 3071398448673400, 5189711764030559, 3855632489256768, 2340617336456692, 5901015332593855, 3943508737978178, 6293005267330846, 4920070730173462, 7859752972333439, 1321027850289672),
    (1503348731448235, 701060869710621, 2796234235924200, 1419542853503210, 3992563509701230, 2315223631890527, 4333399880001904, 3683915312286828, 4758633396655829, 5157287561767947, 4934398566489408, -2834637058434130),
    (483516101189479, -2457743604215215, 1830638429709714, 5269580748674509, 4248010830097253, -3711122478776614, 5159648459973866, 5129142931030348, 7615504777518449, -2465672355694676, 7867808115093029, 3462609092205594),
    (483516101189479, 2457743604215215, 1830638429709714, -5269580748674509, 4248010830097253, 3711122478776614, 5159648459973866, -5129142931030348, 7615504777518449, 2465672355694676, 7867808115093029, -3462609092205594),
    (1098706572168703, 4466967116024770, 1278183082464975, -2671854727564953, 2417429912653012, -2289033834806340, 4541104570355746, -4684600315442020, 5875192351084491, 892947288155382, 7563481773340708, 101800269071524),
    (1778560459846066, 417911094490713, 3079477559354042, 413652000610444, 3926363746202834, 3733200233458799, 4418860479296507, -2804305989146581, 4670397737486058, 4757899607905535, 7359874956115036, 3906077798707060),
    (1098706572168703, -4466967116024770, 1278183082464975, 2671854727564953, 2417429912653012, 2289033834806340, 4541104570355746, 4684600315442020, 5875192351084491, -892947288155382, 7563481773340708, -101800269071524),
    (1778560459846066, -417911094490713, 3079477559354042, -413652000610444, 3926363746202834, -3733200233458799, 4418860479296507, 2804305989146581, 4670397737486058, -4757899607905535, 7359874956115036, -3906077798707060),
    (2144567685708766, -3768466305162896, 4141794963077435, -4459415940120604, 4614681284269206, -3978518588486506, 5417054663838402, 1240837417633296, 6731284321623722, -2915362892228514, 7349214463888091, -3092303529296419),
    (1059797499726584, -4194612847590856, 2920579018988458, -5689186091507284, 3517875054018270, -5221504334431397, 5515690354949822, -6218272111836840, 6779548471756373, -3884836922222404, 7575779252657010, -4059630153407440),
    (2144567685708766, 3768466305162896, 4141794963077435, 4459415940120604, 4614681284269206, 3978518588486506, 5417054663838402, -1240837417633296, 6731284321623722, 2915362892228514, 7349214463888091, 3092303529296419),
    (1059797499726584, 4194612847590856, 2920579018988458, 5689186091507284, 3517875054018270, 5221504334431397, 5515690354949822, 6218272111836840, 6779548471756373, 3884836922222404, 7575779252657010, 4059630153407440),
    (1315602770477055, -4902652224277876, 4108438669114153, -6677547273794647, 4468434586461097, -4339535025856644, 7095609817859234, -6358495984696282, 7295336216110760, -5009755121014915, 8184739566594097, -455488430325878),
    (1297425393246897, -4499223712141247, 2428932196290216, 4253158193363897, 4826158905469860, -5242047190577291, 5210781329174223, -3814975292925438, 6613254717225725, -3238863371104816, 8407866316524178, 170866146663382),
    (1315602770477055, 4902652224277876, 4108438669114153, 6677547273794647, 4468434586461097, 4339535025856644, 7095609817859234, 6358495984696282, 7295336216110760, 5009755121014915, 8184739566594097, 455488430325878),
    (1297425393246897, 4499223712141247, 2428932196290216, -4253158193363897, 4826158905469860, 5242047190577291, 5210781329174223, 3814975292925438, 6613254717225725, 3238863371104816, 8407866316524178, -170866146663382),
    (2094267953751156, -959654609398987, 2890042328702428, 5332013519613448, 4394663139285860, 4081884664331638, 5605336860714136, 4081884664331638, 7109957671297567, 5332013519613449, 7905732046248847, -959654609398989),
    (1551487823542963, -326824894133078, 2084355820899789, 3801611762611876, 2509613908645238, -4234705277287478, 3333428296938344, 4507777471760029, 7145571391932488, 2835801827603998, 7665458093226162, 4333682595837959),
    (2339680143326648, 5170609509279872, 4882151537666173, -2496023673878174, 5017799534477937, -870088190457305, 6335827441857173, 3093761993242814, 6905064257648701, 32147350725874, 7565092280557703, 4508519841174181),
    (3083373724761753, 3920759414395762, 3510570812882730, 1873053714905480, 4115157791807092, -3280875466104948, 4619690350882306, -1306492641796852, 5972270160453560, 2270955163190570, 6497458289601080, 3770709499937890),
    (2339680143326648, -5170609509279872, 4882151537666173, 2496023673878174, 5017799534477937, 870088190457305, 6335827441857173, -3093761993242814, 6905064257648701, -32147350725874, 7565092280557703, -4508519841174181),
    (3083373724761753, -3920759414395762, 3510570812882730, -1873053714905480, 4115157791807092, 3280875466104948, 4619690350882306, 1306492641796852, 5972270160453560, -2270955163190570, 6497458289601080, -3770709499937890),
    (1673307816496938, -1476799288908284, 2543252874601130, -3984424551553632, 3128395656024264, -3643725415973324, 4783684311678171, -5076082773388670, 6356596829007538, -3083911327465154, 7086258266272757, -3300738384258947),
    (2552862798681554, 2800690656468598, 3138105642594883, 2664118165366563, 4685831435762708, -1368648262451928, 5246487404488571, 3348996365304636, 5906321346155791, 3745530394149723, 6771376871608569, 4452878669799556),
    (1673307816496938, 1476799288908284, 2543252874601130, 3984424551553632, 3128395656024264, 3643725415973324, 4783684311678171, 5076082773388670, 6356596829007538, 3083911327465154, 7086258266272757, 3300738384258947),
    (2552862798681554, -2800690656468598, 3138105642594883, -2664118165366563, 4685831435762708, 1368648262451928, 5246487404488571, -3348996365304636, 5906321346155791, -3745530394149723, 6771376871608569, -4452878669799556),
    (874237835303740, 3705955229415086, 2712612648841073, 3834780739320628, 3247809527916772, 5720723171928123, 4241946042108568, 5040708449463122, 6258215308523614, 6392916593657976, 8480753671536102, -615725971959602),
    (863213394379214, -3924460475034736, 1360410395257996, -2948354660717534, 5464524003753312, 4620879559140314, 6093259683579905, -4360879827688008, 6826792340218741, -3526610148565580, 8469885478975278, -3570251323309580),
    (874237835303740, -3705955229415086, 2712612648841073, -3834780739320628, 3247809527916772, -5720723171928123, 4241946042108568, -5040708449463122, 6258215308523614, -6392916593657976, 8480753671536102, 615725971959602),
    (863213394379214, 3924460475034736, 1360410395257996, 2948354660717534, 5464524003753312, -4620879559140314, 6093259683579905, 4360879827688008, 6826792340218741, 3526610148565580, 8469885478975278, 3570251323309580),
    (1268842644753648, 2521973608091209, 1288332802377582, -2942424502174344, 2542030376574960, 2109633271548688, 4016926692290692, -4153913250764963, 4710098059540605, 4419954822408448, 6938237587801942, -3503301478397008),
    (1268842644753648, -2521973608091209, 1288332802377582, 2942424502174344, 2542030376574960, -2109633271548688, 4016926692290692, 4153913250764963, 4710098059540605, -4419954822408448, 6938237587801942, 3503301478397008),
    (2107508055415837, -475498035188393, 2605727462523955, -4189798674718582, 2971061971549017, -5377684244059868, 7028938028450979, -5377684244059863, 7394272537476043, -4189798674718578, 7892491944584167, -475498035188392),
    (1500987767019101, -2090992918868520, 4406166693672841, 5514737522260272, 4699807575547331, 7383581046886746, 6956442635481970, 4186028955534940, 7692312513147010, 3160904875768432, 8135419952596991, 319597143092541),
    (1495485013373588, -403739263119705, 2992673232984442, -4280724046517084, 3857508062677818, -5353714737261136, 4328421255776877, -7374042764627103, 6715327713420504, -3932009061168386, 8163513179733820, -4962526784678948),
    (1287916596746968, 519616007894745, 4467639713229670, -1505027538037924, 5620208502331707, -1599845055577477, 5856746332891717, 2527672214722188, 6427975656178695, -2755422002903466, 7231914488209832, 4963932821814083),
    (1495485013373588, 403739263119705, 2992673232984442, 4280724046517084, 3857508062677818, 5353714737261136, 4328421255776877, 7374042764627103, 6715327713420504, 3932009061168386, 8163513179733820, 4962526784678948),
    (1287916596746968, -519616007894745, 4467639713229670, 1505027538037924, 5620208502331707, 1599845055577477, 5856746332891717, -2527672214722188, 6427975656178695, 2755422002903466, 7231914488209832, -4963932821814083),
    (399200756107319, -2142503243207918, 3245687166561886, -6307311920878086, 3929335665626892, 3669291946657508, 5347956104632023, -4036081743661023, 6039534980092620, 3124553253281066, 7590362322577007, -1942078131646490),
    (1481016205544226, -1960211061559788, 1798465906833420, 5399322235754539, 4213062426808716, 7659348358958097, 6322610934572758, 4924048852354739, 7166275511764381, -1705285887062073, 7945100789252661, 2776589190194339),
    (1412399446680058, -756407768844289, 3676112695281872, 1923904750883892, 4999513066500240, 2114736470033993, 5114318095823667, -5768531861030133, 6122625699101106, 3681298278052466, 7748073620955955, -2505351911492024),
    (1517066118253719, 4673227244395721, 1925959001083498, 638861019452146, 2007553872988338, -2826007042948120, 4128563039787026, -4305655006942370, 5186419832490268, -3153838169177705, 8018055602193765, 712937565376968),
    (1412399446680058, 756407768844289, 3676112695281872, -1923904750883892, 4999513066500240, -2114736470033993, 5114318095823667, 5768531861030133, 6122625699101106, -3681298278052466, 7748073620955955, 2505351911492024),
    (1517066118253719, -4673227244395721, 1925959001083498, -638861019452146, 2007553872988338, 2826007042948120, 4128563039787026, 4305655006942370, 5186419832490268, 3153838169177705, 8018055602193765, -712937565376968),
    (578787412300664, 15571801594112, 3504837895695306, 1752971584611602, 3575317130324404, -1859551579276306, 3886597261198632, 1330742018139138, 5042729079012421, 15705529943527, 5315279264345166, -6379598814415),
    (505788051428436, -35137870242544, 1694422668806504, -3521074861381347, 3575881934759048, 1572961983450232, 4319509165216240, -378454939894299, 4785333930709039, -485743092630964, 5141207607744890, -465240585724647),
    (578787412300664, -15571801594112, 3504837895695306, -1752971584611602, 3575317130324404, 1859551579276306, 3886597261198632, -1330742018139138, 5042729079012421, -15705529943527, 5315279264345166, 6379598814415),
    (505788051428436, 35137870242544, 1694422668806504, 3521074861381347, 3575881934759048, -1572961983450232, 4319509165216240, 378454939894299, 4785333930709039, 485743092630964, 5141207607744890, 465240585724647),
    (555528850408231, 2265737362078200, 5724966752955710, -745974880415196, 6094910092799772, 7895905248693480, 7142179798848343, 5388604108700431, 8325024538903045, -399149059862289, 8471131627456683, 4798418715264109),
    (555528850408231, -2265737362078200, 5724966752955710, 745974880415196, 6094910092799772, -7895905248693480, 7142179798848343, -5388604108700431, 8325024538903045, 399149059862289, 8471131627456683, -4798418715264109),
    (837972433925608, -475278156416843, 3333789529685072, 5329074163897274, 4100765478944701, 5282646763120419, 6476014498581519, -687505091177848, 7281184495554766, -1068372637891040, 8825235988142046, -1292907295164722),
    (487931624577038, 1512113011031895, 1614961815706045, 1106294053466076, 7508807396054947, 1299190052695569, 7741598157947650, -4431649609960454, 8353451120969381, 854812185755579, 8611279895742516, -4286213217310611),
    (837972433925608, 475278156416843, 3333789529685072, -5329074163897274, 4100765478944701, -5282646763120419, 6476014498581519, 687505091177848, 7281184495554766, 1068372637891040, 8825235988142046, 1292907295164722),
    (487931624577038, -1512113011031895, 1614961815706045, -1106294053466076, 7508807396054947, -1299190052695569, 7741598157947650, 4431649609960454, 8353451120969381, -854812185755579, 8611279895742516, 4286213217310611),
    (463053810085197, 91690317591887, 4524586800842423, 464567580395678, 5401876108897983, -1895250548737722, 6616005652786938, -1923748806378797, 6934615219966118, -1956958582894145, 7980480119846283, -1514511789284398),
    (450112877717953, 59261875981115, 2291618549611434, 189207814016330, 3651734740138428, -2584222800867376, 6344312620948045, -2272802517093996, 6670858793678697, -2306712529753406, 7821827423647995, -1841394070503116),
    (463053810085197, -91690317591887, 4524586800842423, -464567580395678, 5401876108897983, 1895250548737722, 6616005652786938, 1923748806378797, 6934615219966118, 1956958582894145, 7980480119846283, 1514511789284398),
    (450112877717953, -59261875981115, 2291618549611434, -189207814016330, 3651734740138428, 2584222800867376, 6344312620948045, 2272802517093996, 6670858793678697, 2306712529753406, 7821827423647995, 1841394070503116),
    (1358419433220395, 901845789269043, 5390640920621461, -1953963456744040, 6456556350540690, 2743857144143788, 6545350162123249, -2675031776583090, 7380727007397913, -671701121251239, 7448130273595445, 5455816557467907),
    (1335212611243348, 548674422527178, 4161064006402092, -2651283475286351, 5488158529146565, -3004822095841704, 6515903348160176, 5300148776216177, 6992509021499507, -4588733049516516, 7433406625431935, -617332469916431),
    (1358419433220395, -901845789269043, 5390640920621461, 1953963456744040, 6456556350540690, -2743857144143788, 6545350162123249, 2675031776583090, 7380727007397913, 671701121251239, 7448130273595445, -5455816557467907),
    (1335212611243348, -548674422527178, 4161064006402092, 2651283475286351, 5488158529146565, 3004822095841704, 6515903348160176, -5300148776216177, 6992509021499507, 4588733049516516, 7433406625431935, 617332469916431),
    (2800971747825474, -2093325953852436, 3335147941065616, -1956763324641842, 5000000000000000, -3577284553395523, 5000000000000000, 1454210252677836, 6664852058934387, -1956763324641843, 7199028252174529, -2093325953852437),
    (2406902903944398, 402048554773186, 4497048587030714, -2443450091062057, 4549773062987486, 1940544083955155, 5089107432286748, -1285091109645909, 5644822788745576, 3136093910190872, 6535615458317112, 4595062458509865),
    (2406902903944398, -402048554773186, 4497048587030714, 2443450091062057, 4549773062987486, -1940544083955155, 5089107432286748, 1285091109645909, 5644822788745576, -3136093910190872, 6535615458317112, -4595062458509865),
    (2121673243620658, 1555152261701514, 2465974997497420, 3117290576430588, 4855317861483498, -1252963881181210, 5300977897505019, 6523320209392873, 6221147278228326, 5146208688904514, 7455454297297371, -2480795416796112),
    (1470179473784374, 1615919766148685, 5694482195163593, -2268151568271516, 6613521811397608, 6482221551864038, 6687269227571190, 3725372911400094, 7157698095756340, -2775574113084734, 8256555899157062, 2203451659772837),
    (2121673243620658, -1555152261701514, 2465974997497420, -3117290576430588, 4855317861483498, 1252963881181210, 5300977897505019, -6523320209392873, 6221147278228326, -5146208688904514, 7455454297297371, 2480795416796112),
    (1470179473784374, -1615919766148685, 5694482195163593, 2268151568271516, 6613521811397608, -6482221551864038, 6687269227571190, -3725372911400094, 7157698095756340, 2775574113084734, 8256555899157062, -2203451659772837),
    (657329945305008, 148359956324428, 1114152039621468, -157892543972681, 8247399483610227, 3498579111766401, 8354683125273890, 1812319665330746, 8619909081777862, 700485623253431, 8973830834274725, 620242822641162),
    (392036910466212, -94983443519295, 3456454039991718, -3254969593967142, 3845138966367959, -3420683158020462, 4554347522396762, -4125046347328774, 8336822027361683, 465414375863827, 8714466808846136, 401077204667762),
    (657329945305008, -148359956324428, 1114152039621468, 157892543972681, 8247399483610227, -3498579111766401, 8354683125273890, -1812319665330746, 8619909081777862, -700485623253431, 8973830834274725, -620242822641162),
    (392036910466212, 94983443519295, 3456454039991718, 3254969593967142, 3845138966367959, 3420683158020462, 4554347522396762, 4125046347328774, 8336822027361683, -465414375863827, 8714466808846136, -401077204667762),
    (1584353970533648, 1991209320952796, 1730953181261450, 5616829541700382, 2568012402495033, 4741082866403267, 4479339034520908, 7027162493377174, 6215903133930625, 4421558335265766, 7804604791224051, 5438376225786952),
    (1322263466433821, -4364798050059952, 2497713100747983, -3861235430291216, 3974874978838610, -4071670619881703, 4567260121907726, 1678866232764616, 5224537723360911, -5411047620463527, 6411272896490108, -6898955107251374),
    (1584353970533648, -1991209320952796, 1730953181261450, -5616829541700382, 2568012402495033, -4741082866403267, 4479339034520908, -7027162493377174, 6215903133930625, -4421558335265766, 7804604791224051, -5438376225786952),
    (1322263466433821, 4364798050059952, 2497713100747983, 3861235430291216, 3974874978838610, 4071670619881703, 4567260121907726, -1678866232764616, 5224537723360911, 5411047620463527, 6411272896490108, 6898955107251374),
    (494499345245066, 87136384359800, 3648642150591536, 321728208107570, 4373764209861162, -2470481596980812, 6447864817591105, -2411510603871962, 6802510744690565, -2457717683456960, 7952424314582180, -1920244294994654),
    (494499345245066, -87136384359800, 3648642150591536, -321728208107570, 4373764209861162, 2470481596980812, 6447864817591105, 2411510603871962, 6802510744690565, 2457717683456960, 7952424314582180, 1920244294994654),
    (1858811772398126, -185745009417274, 2971867385170906, 4181205743009911, 3464206738248764, -619978498739152, 4918173877472319, -1525775845344427, 5265194529753501, -2768751033815025, 6632690392324183, 3942011887501497),
    (1733974484063501, 5134348438204840, 1800659210378119, -2809673462218014, 2487998044799344, 2809717205352261, 3527742709070230, 423275223291652, 4811618558170833, -1703510116021464, 5047406240692809, -3085183819517164),
    (1858811772398126, 185745009417274, 2971867385170906, -4181205743009911, 3464206738248764, 619978498739152, 4918173877472319, 1525775845344427, 5265194529753501, 2768751033815025, 6632690392324183, -3942011887501497),
    (1733974484063501, -5134348438204840, 1800659210378119, 2809673462218014, 2487998044799344, -2809717205352261, 3527742709070230, -423275223291652, 4811618558170833, 1703510116021464, 5047406240692809, 3085183819517164),
    (2117063750421720, -1275561473261678, 3133374215199113, -4573955157115867, 3670979747789312, -3330615846830547, 4792487919707125, 3122530350583618, 6800926893970729, -4968388625144337, 7193854423286781, -1152777307305749),
    (1193679382390054, -4502855758871318, 2351149606578739, -2747172770237270, 3002015285047987, 3921879781084156, 3149740540412484, 1489899322651756, 3525956345368428, -1211644471642809, 6325791607677853, -4590022025172733),
    (2117063750421720, 1275561473261678, 3133374215199113, 4573955157115867, 3670979747789312, 3330615846830547, 4792487919707125, -3122530350583618, 6800926893970729, 4968388625144337, 7193854423286781, 1152777307305749),
    (1193679382390054, 4502855758871318, 2351149606578739, 2747172770237270, 3002015285047987, -3921879781084156, 3149740540412484, -1489899322651756, 3525956345368428, 1211644471642809, 6325791607677853, 4590022025172733),
    (1544895647594709, 545801483540, 2962659997639986, -2933357741297642, 4198354957101442, -3508574720638728, 4235765604252924, -4843216801209411, 6865522106116720, 3294158415584905, 7466713365660377, -4804964304298288),
    (1611963540452970, -5056841886723573, 1656905253382594, 2909614087640120, 2561015012662590, 1731009467700933, 4625694300918317, 4060333495584622, 5529742978120007, 2931412451978736, 8127684777919963, -339784895738347),
    (1544895647594709, -545801483540, 2962659997639986, 2933357741297642, 4198354957101442, 3508574720638728, 4235765604252924, 4843216801209411, 6865522106116720, -3294158415584905, 7466713365660377, 4804964304298288),
    (1611963540452970, 5056841886723573, 1656905253382594, -2909614087640120, 2561015012662590, -1731009467700933, 4625694300918317, -4060333495584622, 5529742978120007, -2931412451978736, 8127684777919963, 339784895738347),
    (788725010560848, 4502018684188, 3242752782817660, 1719539367758522, 4790299489984946, 3553587002666515, 5196442541750833, 3913852923225575, 6289641854190933, 2790145659302890, 7582003806736616, 2977041017184423),
    (783483912170177, 129661320687976, 2717021602304728, 2360733357336180, 4171919640083974, 4255579139610165, 4763610864314190, 4554355390667476, 5199525191801136, 5243465116960146, 7978821760946808, 5127029358276897),
    (788725010560848, -4502018684188, 3242752782817660, -1719539367758522, 4790299489984946, -3553587002666515, 5196442541750833, -3913852923225575, 6289641854190933, -2790145659302890, 7582003806736616, -2977041017184423),
    (783483912170177, -129661320687976, 2717021602304728, -2360733357336180, 4171919640083974, -4255579139610165, 4763610864314190, -4554355390667476, 5199525191801136, -5243465116960146, 7978821760946808, -5127029358276897),
    (1919464030131628, -793436032080351, 3429394863156262, -3079590161199770, 3820194846877346, -2230462316443220, 4695320643963736, 6070628113333643, 5810441174870331, -2186099585142907, 6939300570495093, -3052056031256894),
    (1919464030131628, 793436032080351, 3429394863156262, 3079590161199770, 3820194846877346, 2230462316443220, 4695320643963736, -6070628113333643, 5810441174870331, 2186099585142907, 6939300570495093, 3052056031256894),
    (491526095439156, 43259530202776, 2504108968833478, -104421707789543, 3958846587672134, -2754522282787284, 6403739875815325, -1637751656734886, 6732614834793073, -1673334627413594, 8175182990650021, -669762552665928),
    (472549089005571, 51005666135432, 4369573038424856, 1053124764632385, 4812881056862851, -1264404697546303, 6094785695663867, -1496647799298420, 6452647173498753, -1525000216452178, 7074200851768436, -1658070798751507),
    (491526095439156, -43259530202776, 2504108968833478, 104421707789543, 3958846587672134, 2754522282787284, 6403739875815325, 1637751656734886, 6732614834793073, 1673334627413594, 8175182990650021, 669762552665928),
    (472549089005571, -51005666135432, 4369573038424856, -1053124764632385, 4812881056862851, 1264404697546303, 6094785695663867, 1496647799298420, 6452647173498753, 1525000216452178, 7074200851768436, 1658070798751507),
    (1956290499490513, 836395629050789, 2928623629104340, 4279713049182853, 3870195653987662, 1791895282223838, 5153534672473377, -3205845948345606, 5790017195040793, 2804129848498315, 6447180834981570, 4034814524051157),
    (1956290499490513, -836395629050789, 2928623629104340, -4279713049182853, 3870195653987662, -1791895282223838, 5153534672473377, 3205845948345606, 5790017195040793, -2804129848498315, 6447180834981570, -4034814524051157),
    (1574279056736305, 162884296102539, 2498922550332724, 47160384504164, 3294928973599394, 6282654414009706, 5838998056175638, 2189878588906523, 7076275733640830, 2481121837292960, 7892648539630019, 2332929318081503),
    (1438374837166132, -321329815769279, 2337538188563274, -625238330798520, 3904500774271786, -3039070027496864, 4579914695008842, -2141583367733556, 6406708969533434, 1446576090334886, 7119580217580460, 1547113728530995),
    (1574279056736305, -162884296102539, 2498922550332724, -47160384504164, 3294928973599394, -6282654414009706, 5838998056175638, -2189878588906523, 7076275733640830, -2481121837292960, 7892648539630019, -2332929318081503),
    (1438374837166132, 321329815769279, 2337538188563274, 625238330798520, 3904500774271786, 3039070027496864, 4579914695008842, 2141583367733556, 6406708969533434, -1446576090334886, 7119580217580460, -1547113728530995),
    (1264458698640716, -593890057329726, 4683674668022637, 1936328147704876, 5379504597064414, -5825220321698665, 5707429899183872, 2902095930050390, 6175092734489562, 1025269908801000, 8008254456902724, 394259448989390),
    (1264458698640716, 593890057329726, 4683674668022637, -1936328147704876, 5379504597064414, 5825220321698665, 5707429899183872, -2902095930050390, 6175092734489562, -1025269908801000, 8008254456902724, -394259448989390),
    (902139594461166, -1686339074283602, 1589071774326268, -2038953311438140, 2076374336896156, -3872401276704888, 4492968589470602, -4985655108055365, 7554614350079918, 2422894176208044, 8337185407854346, 2053857132133528),
    (902139594461166, 1686339074283602, 1589071774326268, 2038953311438140, 2076374336896156, 3872401276704888, 4492968589470602, 4985655108055365, 7554614350079918, -2422894176208044, 8337185407854346, -2053857132133528),
    (838251927939893, 237853365961438, 3683444821061226, 2721116982523072, 4165402669902116, 1760005911579660, 4783226246577387, -1105535613246963, 5481554700206215, -1119940004533753, 6115143720397096, -1558876390795648),
    (909287040431226, -81516994694071, 2343275330217465, -5978841636707577, 4201490531752808, -2656434566068190, 5124287902120694, -3002477832005140, 6098075259734361, -2797311078525022, 6875884083348370, -3031283681841106),
    (838251927939893, -237853365961438, 3683444821061226, -2721116982523072, 4165402669902116, -1760005911579660, 4783226246577387, 1105535613246963, 5481554700206215, 1119940004533753, 6115143720397096, 1558876390795648),
    (909287040431226, 81516994694071, 2343275330217465, 5978841636707577, 4201490531752808, 2656434566068190, 5124287902120694, 3002477832005140, 6098075259734361, 2797311078525022, 6875884083348370, 3031283681841106),
    (562104780003429, 376262810257448, 1413778583468016, 24086692392568, 6221277196948636, 4788680548895157, 7255487844893719, 1086909877614630, 7520925092025664, 2786539572691000, 7671115795547596, 1142829894160416),
    (523124603309438, -11100383420278, 4609054929640920, -3430015848962858, 5086221344877616, -3666871846001413, 6308224032601329, -3382694844083360, 6919416131321081, 231226271109008, 7363110889566109, 297380619116350),
    (562104780003429, -376262810257448, 1413778583468016, -24086692392568, 6221277196948636, -4788680548895157, 7255487844893719, -1086909877614630, 7520925092025664, -2786539572691000, 7671115795547596, -1142829894160416),
    (523124603309438, 11100383420278, 4609054929640920, 3430015848962858, 5086221344877616, 3666871846001413, 6308224032601329, 3382694844083360, 6919416131321081, -231226271109008, 7363110889566109, -297380619116350),
    (1901343782160808, 808261102276260, 3592077645510496, 1707697325849070, 3952908061924380, 4274795558618804, 3953839491344738, 6634362404346374, 4526315657893286, -2893495896942082, 7234671400899583, 694375637996006),
    (1901343782160808, -808261102276260, 3592077645510496, -1707697325849070, 3952908061924380, -4274795558618804, 3953839491344738, -6634362404346374, 4526315657893286, 2893495896942082, 7234671400899583, -694375637996006),
    (1935874887805623, 1183391496392495, 3039822784903193, 4091782530666194, 3685283736463810, 3100626364785968, 5023020121949093, -2927874202968404, 5762552424084540, 3046323730523040, 6828662747404408, 4090468588745491),
    (1989927262906222, 495655518637321, 3072973480622589, 3533403335147534, 4037554788459937, 900641491152025, 4583724088611361, -5677179285759855, 5754434087077505, 2069944096224810, 6440591930284572, 3238268572868052),
    (1935874887805623, -1183391496392495, 3039822784903193, -4091782530666194, 3685283736463810, -3100626364785968, 5023020121949093, 2927874202968404, 5762552424084540, -3046323730523040, 6828662747404408, -4090468588745491),
    (1989927262906222, -495655518637321, 3072973480622589, -3533403335147534, 4037554788459937, -900641491152025, 4583724088611361, 5677179285759855, 5754434087077505, -2069944096224810, 6440591930284572, -3238268572868052),
    (3744522950513901, 3331540661304039, 4268406804616996, 2628764214618452, 4734908128791287, 2177175224549224, 5265837933070892, 958261063564696, 5803089586129617, -144163041166704, 6194673683542542, -468215655879138),
    (1917656029600845, 299509669898158, 3879138649630076, 2113735840604205, 4210139817160572, 1685249362397533, 4783672362394485, 377786074949405, 5597215267844772, -796579247818395, 6053338508197037, -1086757978583855),
    (3744522950513901, -3331540661304039, 4268406804616996, -2628764214618452, 4734908128791287, -2177175224549224, 5265837933070892, -958261063564696, 5803089586129617, 144163041166704, 6194673683542542, 468215655879138),
    (1917656029600845, -299509669898158, 3879138649630076, -2113735840604205, 4210139817160572, -1685249362397533, 4783672362394485, -377786074949405, 5597215267844772, 796579247818395, 6053338508197037, 1086757978583855),
    (2033980976435975, -985694821167800, 2873398321674160, -3300661023670914, 3369806446372663, -2405639860527984, 3821289264941210, 1517132279092853, 3938034735168492, 3779032453811034, 5962729270120859, -3991053785646473),
    (2033980976435975, 985694821167800, 2873398321674160, 3300661023670914, 3369806446372663, 2405639860527984, 3821289264941210, -1517132279092853, 3938034735168492, -3779032453811034, 5962729270120859, 3991053785646473),
    (2725733920146794, -978269940206700, 3208997147372452, -936909759192867, 5301538837902010, -2908533508181862, 5716861026691047, 167161959502029, 6697303712820774, 363709025578690, 7216246434698337, 470951552058751),
    (2725733920146794, 978269940206700, 3208997147372452, 936909759192867, 5301538837902010, 2908533508181862, 5716861026691047, -167161959502029, 6697303712820774, -363709025578690, 7216246434698337, -470951552058751),
    (1973983864313191, -2999042529584498, 2356854160567996, 5560431837501798, 2749170338195101, -1933502397849618, 2955990399467606, 2488584838856112, 5435036674999335, -3954019928514421, 6892880920446098, -375525287195683),
    (1583143162386941, -1193430341063716, 2092277687279366, -6121105114674981, 2613672081753855, -4208314970149302, 3098914978456438, -2358885517907023, 4438720905852398, 2445000459469272, 7098905403778225, -5337555859527929),
    (2463011406476245, -3407016344614126, 2463011406476246, 3407016344614130, 5000000000000001, -4741710667500662, 5000000000000001, 4741710667500663, 7536988593523757, -3407016344614126, 7536988593523756, 3407016344614130),
    (1949987523854215, 4878522180937325, 3534496921004779, 3776450600635978, 4784652649426624, -1512391994589146, 5014448597195402, 3476602471312935, 6413449949857262, -2314880096114972, 6888890879213279, 5333792745611665),
    (1516024302154000, 3041866254154027, 2908732805875248, 2763797569580270, 4140784043987252, -1923903840993504, 5061858044020414, 5550670363588914, 5734006274004598, -2839489054035283, 6793899280495985, -240822768817762),
    (1949987523854215, -4878522180937325, 3534496921004779, -3776450600635978, 4784652649426624, 1512391994589146, 5014448597195402, -3476602471312935, 6413449949857262, 2314880096114972, 6888890879213279, -5333792745611665),
    (1516024302154000, -3041866254154027, 2908732805875248, -2763797569580270, 4140784043987252, 1923903840993504, 5061858044020414, -5550670363588914, 5734006274004598, 2839489054035283, 6793899280495985, 240822768817762),
    (1391048122940605, 4504272943567129, 3827191848469150, 5831755886466261, 4387110400199853, 4977775784951319, 5609994577041991, 4809515413194807, 7221744214648510, 5873590585146375, 8371279534525699, 36678966167000),
    (1053493705330219, 37944164630657, 2803096427514778, -3132366334430586, 2837624203141068, 3247030989938875, 3859129212373220, -3340615211070279, 4207002396352884, -4383100558621862, 6931763665626866, -4028113801712204),
    (1391048122940605, -4504272943567129, 3827191848469150, -5831755886466261, 4387110400199853, -4977775784951319, 5609994577041991, -4809515413194807, 7221744214648510, -5873590585146375, 8371279534525699, -36678966167000),
    (1053493705330219, -37944164630657, 2803096427514778, 3132366334430586, 2837624203141068, -3247030989938875, 3859129212373220, 3340615211070279, 4207002396352884, 4383100558621862, 6931763665626866, 4028113801712204),
    (1868870145948559, -482735585847378, 3253123238454068, -509731617796644, 4045343458349130, -4989817823565209, 6212806216625646, -3367183839273306, 6914904171382409, -3846765204131728, 7886667915423077, -1265247666258673),
    (1475345429832138, -331105382889476, 2483972639190801, -415210065088812, 4185494111690005, -2815258699277692, 4409563298711824, 2648395041872882, 5067039641907144, -3355997371489880, 6013875817041432, -4403859975562378),
    (1868870145948559, 482735585847378, 3253123238454068, 509731617796644, 4045343458349130, 4989817823565209, 6212806216625646, 3367183839273306, 6914904171382409, 3846765204131728, 7886667915423077, 1265247666258673),
    (1475345429832138, 331105382889476, 2483972639190801, 415210065088812, 4185494111690005, 2815258699277692, 4409563298711824, -2648395041872882, 5067039641907144, 3355997371489880, 6013875817041432, 4403859975562378),
    (478894983237111, -35130700570405, 4141677890180938, -818322454252271, 4206853854476388, -2583093217477583, 4271423503747316, -1779076993096362, 4702866349038228, -342224758309038, 4906523450088604, -271307470876615),
    (393473670455875, 160778047025860, 1355745550976934, 895606312844734, 2176349465807561, 4330369048520446, 2835298655793202, 2644051682208134, 4046782659306984, 1474317524215381, 4261415839923230, 1534401743296730),
    (478894983237111, 35130700570405, 4141677890180938, 818322454252271, 4206853854476388, 2583093217477583, 4271423503747316, 1779076993096362, 4702866349038228, 342224758309038, 4906523450088604, 271307470876615),
    (393473670455875, -160778047025860, 1355745550976934, -895606312844734, 2176349465807561, -4330369048520446, 2835298655793202, -2644051682208134, 4046782659306984, -1474317524215381, 4261415839923230, -1534401743296730),
    (1246370951667026, -76436081698872, 1922540742269045, -168980889900733, 4297263142582765, -2162439142256961, 4935820806802972, 2685116488674304, 7064306694572805, 996606315781513, 7614107718277282, 991297468380355),
    (1246370951667026, 76436081698872, 1922540742269045, 168980889900733, 4297263142582765, 2162439142256961, 4935820806802972, -2685116488674304, 7064306694572805, -996606315781513, 7614107718277282, -991297468380355),
    (1297756306660376, 819760411105014, 1988943540220296, 3849594010050529, 2542585473383988, 5837163731042944, 2862348386036946, 5010273484188208, 4881432393069750, 6787569659355049, 7754128822736768, 5301154316078409),
    (1297756306660376, -819760411105014, 1988943540220296, -3849594010050529, 2542585473383988, -5837163731042944, 2862348386036946, -5010273484188208, 4881432393069750, -6787569659355049, 7754128822736768, -5301154316078409),
    (446295529688415, -1381484914590918, 2549158917552381, -3404287710906909, 3489928719287448, 6126110134501925, 4312866968653843, 1661007323560710, 4867758741190905, 5921823870227276, 9276444258604976, -1352730171143236),
    (446295529688415, 1381484914590918, 2549158917552381, 3404287710906909, 3489928719287448, -6126110134501925, 4312866968653843, -1661007323560710, 4867758741190905, -5921823870227276, 9276444258604976, 1352730171143236),
    (1934119921826947, -2, 3795923887168920, -6, 3921451297878414, -2360251203906208, 3921451297878414, 2360251203906204, 4158294260036260, -4296636899652579, 4158294260036260, 4296636899652576),
    (2515196664350570, -73936643974942, 5000000000000002, -2536219749077760, 5000000000000002, -1322616457336753, 5000000000000004, 3373065197015722, 5000000000000004, 6016806535649167, 7484803335649429, -73936643974943),
    (1315473859573568, -1652486888593033, 1325896972168631, -4197774044217054, 2144949463852128, -3682808355498565, 4083736046477900, -5128049260428013, 4515901739405379, 1925373246173915, 5376654823959235, -6885009374493685),
    (516887123458952, -2755131724023784, 1422831696468767, -2411759578868560, 2425968663061958, 1181914796501974, 2887895123248492, 3720085925710836, 3208247179934841, -4061315130959604, 4282608828264612, -6020170046067772),
    (1315473859573568, 1652486888593033, 1325896972168631, 4197774044217054, 2144949463852128, 3682808355498565, 4083736046477900, 5128049260428013, 4515901739405379, -1925373246173915, 5376654823959235, 6885009374493685),
    (516887123458952, 2755131724023784, 1422831696468767, 2411759578868560, 2425968663061958, -1181914796501974, 2887895123248492, -3720085925710836, 3208247179934841, 4061315130959604, 4282608828264612, 6020170046067772),
    (778512795970554, -215925765169993, 3673739062623314, 5129144329624412, 4442714171839470, 4877510288168561, 6972194533180899, 3401334743574632, 7598239774385031, 3374351492387578, 8617196481873549, 3408391696555507),
    (417772798921868, -2720399193656204, 619042369881941, -249459115787774, 5945799426666583, 2323458646627521, 5976519568671673, -504071216965305, 6511461089600675, 2340115242995344, 7616373375915216, 465430080834217),
    (778512795970554, 215925765169993, 3673739062623314, -5129144329624412, 4442714171839470, -4877510288168561, 6972194533180899, -3401334743574632, 7598239774385031, -3374351492387578, 8617196481873549, -3408391696555507),
    (417772798921868, 2720399193656204, 619042369881941, 249459115787774, 5945799426666583, -2323458646627521, 5976519568671673, 504071216965305, 6511461089600675, -2340115242995344, 7616373375915216, -465430080834217),
    (2847280142357304, -1012571286966222, 3086860663448077, -2550955149038434, 3249761336388328, 6259508808449989, 6750238663611673, 6259508808449988, 6913139336551923, -2550955149038434, 7152719857642698, -1012571286966222),
    (607394144483775, 1633920437504, 5722992288067618, -1651294479712289, 5882077728017689, 1773731236890587, 6138679901586168, -1882032380124217, 6400103822990650, 1997598196524068, 7192482611466740, -418153392933486),
    (675698564065092, -223408194666367, 1085857528766234, -1518447305631669, 5998892954469048, -7619498817390504, 6064848745482684, -3283159451702825, 6572220298450646, -3530043570755324, 7300394955520436, -3971301226333564),
    (607394144483775, -1633920437504, 5722992288067618, 1651294479712289, 5882077728017689, -1773731236890587, 6138679901586168, 1882032380124217, 6400103822990650, -1997598196524068, 7192482611466740, 418153392933486),
    (675698564065092, 223408194666367, 1085857528766234, 1518447305631669, 5998892954469048, 7619498817390504, 6064848745482684, 3283159451702825, 6572220298450646, 3530043570755324, 7300394955520436, 3971301226333564),
    (1369700155606578, -1103551570326956, 2414725964698730, -2198396568487577, 2676685606012728, -3339356177112796, 5136093600634777, -6916422890131273, 5277179020694592, -5655086248439882, 5284926290735079, 2887604543408997),
    (1556593965995379, 112130496920918, 4057370861394310, 3843491251200854, 4388998449249940, 4892413740860941, 5951889199423200, 2880903258203556, 7143981182016148, 4459275548198476, 8027222740437684, 1256623494303732),
    (1369700155606578, 1103551570326956, 2414725964698730, 2198396568487577, 2676685606012728, 3339356177112796, 5136093600634777, 6916422890131273, 5277179020694592, 5655086248439882, 5284926290735079, -2887604543408997),
    (1556593965995379, -112130496920918, 4057370861394310, -3843491251200854, 4388998449249940, -4892413740860941, 5951889199423200, -2880903258203556, 7143981182016148, -4459275548198476, 8027222740437684, -1256623494303732),
    (436122562889365, -2811819298564512, 756066738141540, 593619584008992, 1970325998668551, -5208222953061046, 2929985087445036, -5152765254121383, 8356793097086100, 184654397179140, 9466318498530818, 1410696629620752),
    (584186735162075, -618286590950915, 3827802830341259, 6063420642372591, 4637230534743036, 5801926394948487, 6691198385807605, 15830021245652, 7400849215277813, -432168495403058, 8128507515299392, -2964532570442545),
    (3037931577836806, -600979306779786, 3486880520300820, -492532368304645, 4999999999999999, 242663655952074, 5000000000000003, 4112829871241306, 6513119479699179, -492532368304644, 6962068422163195, -600979306779784),
    (2797262591745720, -1639495353726253, 3293955483139203, -1625898974516262, 5000000000000001, -3637053003663112, 5000000000000000, -2700594150229608, 6706044516860795, -1625898974516260, 7202737408254279, -1639495353726251),
    (1597784934738345, 1706985653424898, 2430828327860615, 4498796072097628, 3070013565079001, 4187460079225750, 5077907774012148, 4884069901227255, 5553630195629092, 5455954493912796, 7829668135352474, 4508516056438839),
    (1102151237070983, -2263714337968152, 1421821271222136, 4659617132334905, 1806651871657904, -2136963256928914, 3838517660832168, -2720298946513870, 4465493984790688, -3466353451248156, 5295681439887686, -4498409417186436),
    (1597784934738345, -1706985653424898, 2430828327860615, -4498796072097628, 3070013565079001, -4187460079225750, 5077907774012148, -4884069901227255, 5553630195629092, -5455954493912796, 7829668135352474, -4508516056438839),
    (1102151237070983, 2263714337968152, 1421821271222136, -4659617132334905, 1806651871657904, 2136963256928914, 3838517660832168, 2720298946513870, 4465493984790688, 3466353451248156, 5295681439887686, 4498409417186436),
    (262844317443359, -60686561307154, 682190178989076, -1068688076064332, 4642003977791545, 758497460913360, 8954183949792474, 238092657478758, 9192727597626140, 192662105024429, 9210776704122518, -1694282477334835),
    (265475489590240, -53966843658737, 5646972211353354, 395470681168729, 6397466317485884, 2719710512644330, 6681050714749086, 2689376919222438, 9030928676540380, 237547034646570, 9265924304220950, 192214439317144),
    (262844317443359, 60686561307154, 682190178989076, 1068688076064332, 4642003977791545, -758497460913360, 8954183949792474, -238092657478758, 9192727597626140, -192662105024429, 9210776704122518, 1694282477334835),
    (265475489590240, 53966843658737, 5646972211353354, -395470681168729, 6397466317485884, -2719710512644330, 6681050714749086, -2689376919222438, 9030928676540380, -237547034646570, 9265924304220950, -192214439317144),
    (1707427796440802, -2690474172438980, 2317819881288896, -2446074217737731, 4822498333940402, -4599315788730804, 5448286645077889, -4581317254218013, 7529140170764541, -2457054390571908, 8156725838421368, -2674266698141836),
    (1240555549267498, 677508398790184, 2917395556443536, -3110468569700120, 3468484292242280, -2923841321115080, 6658494256086313, -2793421969157554, 7212400797544297, -2937186864836085, 8544764064201266, 746738305974245),
    (1707427796440802, 2690474172438980, 2317819881288896, 2446074217737731, 4822498333940402, 4599315788730804, 5448286645077889, 4581317254218013, 7529140170764541, 2457054390571908, 8156725838421368, 2674266698141836),
    (1240555549267498, -677508398790184, 2917395556443536, 3110468569700120, 3468484292242280, 2923841321115080, 6658494256086313, 2793421969157554, 7212400797544297, 2937186864836085, 8544764064201266, -746738305974245),
    (952865288339091, 3673140252773477, 1229139938323681, 973695505876176, 1629304244809793, 2964579586193436, 2214943791559150, -3871420397476996, 3079140518420114, 5420002717722201, 6432331355668918, 4789935246304404),
    (952865288339091, -3673140252773477, 1229139938323681, -973695505876176, 1629304244809793, -2964579586193436, 2214943791559150, 3871420397476996, 3079140518420114, -5420002717722201, 6432331355668918, -4789935246304404),
    (264983744195903, 50248675907613, 5767400756037254, -74510023157774, 6456877029287177, -1953158297077854, 6712925398956113, -1977688846088741, 8988038387579006, -240324214922181, 9235963209539014, -194136077696857),
    (301705466920105, 116562121342179, 802493978127298, 103424757022193, 4563834493129580, -1097965406515344, 8986788033076109, -225014599808931, 9224352070551316, -182964634451182, 9443556159326252, 2568022745747802),
    (264983744195903, -50248675907613, 5767400756037254, 74510023157774, 6456877029287177, 1953158297077854, 6712925398956113, 1977688846088741, 8988038387579006, 240324214922181, 9235963209539014, 194136077696857),
    (301705466920105, -116562121342179, 802493978127298, -103424757022193, 4563834493129580, 1097965406515344, 8986788033076109, 225014599808931, 9224352070551316, 182964634451182, 9443556159326252, -2568022745747802),
    (2712887631123268, -1532093079241368, 3256010162950867, -1438221490419076, 5782059953142492, -2213276367975655, 5910346982524216, 1271251867356721, 6388614811380008, -2689695316729216, 6566058680239467, 1618058890919988),
    (2031885009013731, -2473509158808665, 2634766110924304, -2294962448185646, 3258724104810959, -6213667992248331, 5389290368837597, -1101106448930217, 5847912535077937, 205455535887019, 6494360808911054, 461136404341230),
    (2712887631123268, 1532093079241368, 3256010162950867, 1438221490419076, 5782059953142492, 2213276367975655, 5910346982524216, -1271251867356721, 6388614811380008, 2689695316729216, 6566058680239467, -1618058890919988),
    (2031885009013731, 2473509158808665, 2634766110924304, 2294962448185646, 3258724104810959, 6213667992248331, 5389290368837597, 1101106448930217, 5847912535077937, -205455535887019, 6494360808911054, -461136404341230),
    (1396748159017300, -172232275170859, 2171574727462858, -210934090060938, 3517414582145749, -3283211757106848, 6482585417854251, -3283211757106848, 7828425272537142, -210934090060938, 8603251840982700, -172232275170859),
    (1389537129891145, -163174774889168, 2162197108435367, -200291649586431, 4056775812157713, -3468431772309270, 5943224187842289, -3468431772309274, 7837802891564634, -200291649586431, 8610462870108856, -163174774889168),
    (1805020136470809, -763299364374930, 3757816198582176, 2376553894979908, 5000000000000000, -5472481740496447, 5000000000000000, 3578788434086329, 6242183801417824, 2376553894979908, 8194979863529190, -763299364374930),
    (890155751655505, 3118596416419860, 1382886638336646, 2857772775868778, 4691645003312573, -1754523926743654, 4814298267681696, 1304149452465372, 5351971628992611, 988380581436790, 5748611505106053, 988995445113070),
    (681010633169819, 147416661555814, 2705816379423714, 2813474255515902, 3231916364637449, 2599062156171349, 4602505143297885, 3541147998289592, 5402383753273949, 1230789336964052, 5745023487319457, 1245415448332007),
    (890155751655505, -3118596416419860, 1382886638336646, -2857772775868778, 4691645003312573, 1754523926743654, 4814298267681696, -1304149452465372, 5351971628992611, -988380581436790, 5748611505106053, -988995445113070),
    (681010633169819, -147416661555814, 2705816379423714, -2813474255515902, 3231916364637449, -2599062156171349, 4602505143297885, -3541147998289592, 5402383753273949, -1230789336964052, 5745023487319457, -1245415448332007),
    (1904908112348324, -1757283113980774, 2017825344237806, -4726760680249938, 4101356440330211, -5461393615388627, 4466858104055506, -4816928114403177, 6415462918050947, -3579923580907821, 7220121814009809, -3754415324215020),
    (1349138801641191, -3781252116617268, 1476954146710825, 4859478764232262, 2494583698008946, -3058862647626736, 3381788957921582, -2675575301687398, 5561377763270516, -2331416278318709, 6249880238919977, -2747425034346606),
    (1904908112348324, 1757283113980774, 2017825344237806, 4726760680249938, 4101356440330211, 5461393615388627, 4466858104055506, 4816928114403177, 6415462918050947, 3579923580907821, 7220121814009809, 3754415324215020),
    (1349138801641191, 3781252116617268, 1476954146710825, -4859478764232262, 2494583698008946, 3058862647626736, 3381788957921582, 2675575301687398, 5561377763270516, 2331416278318709, 6249880238919977, 2747425034346606),
    (537967767458255, 173919822024724, 578095361096533, 1601402552698024, 5134706834449576, 3991644294732706, 6195583460272157, 782790421762401, 6292236021529544, 2385932618244656, 6578431573205819, 843080684336046),
    (564560255337949, 9552384164248, 4191039672574856, -3821551742862040, 4859922686050260, -3974040990612973, 6018102663056705, -3338611756622346, 6406611372906099, -655958180743062, 6776146960063567, -585041774514813),
    (537967767458255, -173919822024724, 578095361096533, -1601402552698024, 5134706834449576, -3991644294732706, 6195583460272157, -782790421762401, 6292236021529544, -2385932618244656, 6578431573205819, -843080684336046),
    (564560255337949, -9552384164248, 4191039672574856, 3821551742862040, 4859922686050260, 3974040990612973, 6018102663056705, 3338611756622346, 6406611372906099, 655958180743062, 6776146960063567, 585041774514813),
    (1169940490847338, 876718784069076, 2133642637675890, 1573099158553123, 2587868184252982, 3246327090544736, 2762459874300625, 4881443704482921, 2864988159402362, 6690137227218443, 4116725274609601, -2217228853909459),
    (1604381567009792, -1175715371377803, 2989918574131044, -2409950620068996, 3641766167348554, -4917699579961907, 3870100212013528, -4075685226350373, 6591823278138295, -5244295279852739, 7531798172559229, -1318892810718162),
    (1169940490847338, -876718784069076, 2133642637675890, -1573099158553123, 2587868184252982, -3246327090544736, 2762459874300625, -4881443704482921, 2864988159402362, -6690137227218443, 4116725274609601, 2217228853909459),
    (1604381567009792, 1175715371377803, 2989918574131044, 2409950620068996, 3641766167348554, 4917699579961907, 3870100212013528, 4075685226350373, 6591823278138295, 5244295279852739, 7531798172559229, 1318892810718162),
    (586076978594006, -296654024978926, 1599224425025964, -312653363157525, 3986664577947888, -6905265944908985, 4802685294352564, -1658962139702295, 5272779344483937, -1865822651107342, 5710736940766760, -1921137985559214),
    (576769499780402, 40872437957448, 3911680899306893, 1212072018797404, 4555710381737977, 1415122790562629, 4674514788062710, 1997308016199228, 5250678617460787, -198582291033133, 5587532130935708, -319954450206251),
    (586076978594006, 296654024978926, 1599224425025964, 312653363157525, 3986664577947888, 6905265944908985, 4802685294352564, 1658962139702295, 5272779344483937, 1865822651107342, 5710736940766760, 1921137985559214),
    (576769499780402, -40872437957448, 3911680899306893, -1212072018797404, 4555710381737977, -1415122790562629, 4674514788062710, -1997308016199228, 5250678617460787, 198582291033133, 5587532130935708, 319954450206251),
    (1710679710172614, -741126615254189, 2774387336082068, -2529567912352288, 2794947880591994, 5375944171062090, 3371561036423630, -2054229881917254, 5557444890851460, -1720067721382683, 6187829719373229, -2195268079254752),
    (1710679710172614, 741126615254189, 2774387336082068, 2529567912352288, 2794947880591994, -5375944171062090, 3371561036423630, 2054229881917254, 5557444890851460, 1720067721382683, 6187829719373229, 2195268079254752),
    (872394834746506, 3347685885470562, 1082280677677834, 2377529181630556, 5571361653802065, -3929011212345234, 7372493465585485, 4754584087626495, 8054540040815010, 2201294471311637, 8137890889958916, 3958605303575498),
    (582951584736201, -1119847774989002, 6341075329956152, 5290429192127153, 7361393565915000, 3352929094952900, 7496086608147227, -2648840403380392, 8509687643670392, 1592581459814347, 8529386133818353, 3058025109268160),
    (872394834746506, -3347685885470562, 1082280677677834, -2377529181630556, 5571361653802065, 3929011212345234, 7372493465585485, -4754584087626495, 8054540040815010, -2201294471311637, 8137890889958916, -3958605303575498),
    (582951584736201, 1119847774989002, 6341075329956152, -5290429192127153, 7361393565915000, -3352929094952900, 7496086608147227, 2648840403380392, 8509687643670392, -1592581459814347, 8529386133818353, -3058025109268160),
    (1041539214531618, -372699988422718, 2362212939695356, -3350544692331182, 3489307380099354, 4297761950233210, 4572581905107284, 4746990972086798, 5547616753223329, 3270371304219154, 7710806567746006, 3743222162806110),
    (1038058699524482, -950284130641092, 5275781968444764, 4637752376161964, 6238831723189820, 2937004796556447, 7209907355078609, 2432181243959350, 7315463875976598, -3851515278441775, 8510573040325460, 2799847999307582),
    (1041539214531618, 372699988422718, 2362212939695356, 3350544692331182, 3489307380099354, -4297761950233210, 4572581905107284, -4746990972086798, 5547616753223329, -3270371304219154, 7710806567746006, -3743222162806110),
    (1038058699524482, 950284130641092, 5275781968444764, -4637752376161964, 6238831723189820, -2937004796556447, 7209907355078609, -2432181243959350, 7315463875976598, 3851515278441775, 8510573040325460, -2799847999307582),
    (2280729402531299, 3354704825629206, 4124957764393270, 3938461847678870, 4454690060557442, 3554378835853644, 5198349399223368, 3023773955817469, 6561443197250922, 2262904498090061, 7065072846497360, 2246741562635688),
    (2471541163339477, 3431649822296376, 4305307210077246, 3915296885778307, 4619400669099895, 3564411633134684, 5638556868258748, 2412461750671762, 6594509339038059, 2207239136589506, 7124459210167119, 2175282899505720),
    (2280729402531299, -3354704825629206, 4124957764393270, -3938461847678870, 4454690060557442, -3554378835853644, 5198349399223368, -3023773955817469, 6561443197250922, -2262904498090061, 7065072846497360, -2246741562635688),
    (2471541163339477, -3431649822296376, 4305307210077246, -3915296885778307, 4619400669099895, -3564411633134684, 5638556868258748, -2412461750671762, 6594509339038059, -2207239136589506, 7124459210167119, -2175282899505720),
    (509688514830683, -100097372112132, 3618057949985326, -758330890221678, 4584672666291545, 2281309192516689, 6680345563630291, 1669974927385085, 7037777120365808, 1693213069000622, 8282323022541863, 676426840392304),
    (491086296662287, -66051771438146, 3678885971030322, -705694977303095, 4235949701337954, 2271833149984265, 6255330567224043, 1973915452895809, 6649070686377119, 1982369798556482, 7364601693757822, 2090316477370167),
    (509688514830683, 100097372112132, 3618057949985326, 758330890221678, 4584672666291545, -2281309192516689, 6680345563630291, -1669974927385085, 7037777120365808, -1693213069000622, 8282323022541863, -676426840392304),
    (491086296662287, 66051771438146, 3678885971030322, 705694977303095, 4235949701337954, -2271833149984265, 6255330567224043, -1973915452895809, 6649070686377119, -1982369798556482, 7364601693757822, -2090316477370167),
    (484723518816800, 189848228557993, 1327424248236525, 306901502327136, 3793494442169238, 679202493298398, 6419212926302746, -2176741885697622, 6805181844202018, -2122153646231599, 7595745137214331, -2145134266325734),
    (481048514290726, 185232074045061, 5507878584377280, -2221014256657403, 6304187838986018, -2177616462167268, 7428394387975870, -1804242174418872, 7801305858807918, -1750159455321078, 8680861821149294, -778889410345149),
    (484723518816800, -189848228557993, 1327424248236525, -306901502327136, 3793494442169238, -679202493298398, 6419212926302746, 2176741885697622, 6805181844202018, 2122153646231599, 7595745137214331, 2145134266325734),
    (481048514290726, -185232074045061, 5507878584377280, 2221014256657403, 6304187838986018, 2177616462167268, 7428394387975870, 1804242174418872, 7801305858807918, 1750159455321078, 8680861821149294, 778889410345149),
    (810657315599180, -16598288654960, 3027390518579568, -2402965114666800, 4585735443714462, -4678560438903837, 5181335677298523, -4982209006673474, 6016150261715277, -5786292586476153, 8245296368172633, -3594850364864859),
    (810830603032267, 103308779811040, 3626824033956418, -1877097999520029, 5287686475431711, -4014509348646391, 5784412665026464, -4338248865417646, 7272542703150082, -3656453563492804, 7870841972919257, -1404907935572286),
    (810657315599180, 16598288654960, 3027390518579568, 2402965114666800, 4585735443714462, 4678560438903837, 5181335677298523, 4982209006673474, 6016150261715277, 5786292586476153, 8245296368172633, 3594850364864859),
    (810830603032267, -103308779811040, 3626824033956418, 1877097999520029, 5287686475431711, 4014509348646391, 5784412665026464, 4338248865417646, 7272542703150082, 3656453563492804, 7870841972919257, 1404907935572286),
    (524866284189323, -22683293597886, 4106051028482023, -2543621991907059, 4626251477077958, -2731481878698745, 5340568991243209, -3474335623392144, 6060206657549924, -296279366657856, 6455901031882384, -229726490156135),
    (570428663403805, 332420732467208, 1519231129629286, 155884818171796, 5913434901915511, 2744480602035906, 6191561467195542, 4833186929387089, 6333923859628655, 1009128893343968, 6697897486254263, 1051018185878611),
    (524866284189323, 22683293597886, 4106051028482023, 2543621991907059, 4626251477077958, 2731481878698745, 5340568991243209, 3474335623392144, 6060206657549924, 296279366657856, 6455901031882384, 229726490156135),
    (570428663403805, -332420732467208, 1519231129629286, -155884818171796, 5913434901915511, -2744480602035906, 6191561467195542, -4833186929387089, 6333923859628655, -1009128893343968, 6697897486254263, -1051018185878611),
    (306464044812750, -26371258333755, 956506287102658, -2795668171812788, 1261193491930119, -2935743715103535, 2017710900124080, -3569954675097498, 8992010275002092, -99434345378975, 9310489271057018, -206470367845083),
    (306464044812750, 26371258333755, 956506287102658, 2795668171812788, 1261193491930119, 2935743715103535, 2017710900124080, 3569954675097498, 8992010275002092, 99434345378975, 9310489271057018, 206470367845083),
    (1081636919921809, -231197197077665, 3143814386021736, 361919894904392, 3918220820466062, 356140112635818, 4119074410746646, -7282729080920093, 5578194768231792, 719129342580316, 6100477398711103, 1165259799260374),
    (1232257632936232, 436182109635963, 3023206989073310, 2383947634026012, 3807149721085870, 3744330137983622, 4112034852080382, 3168971298302608, 6044402328822276, 2552021749697090, 6766487499872960, 2750272090636547),
    (1081636919921809, 231197197077665, 3143814386021736, -361919894904392, 3918220820466062, -356140112635818, 4119074410746646, 7282729080920093, 5578194768231792, -719129342580316, 6100477398711103, -1165259799260374),
    (1232257632936232, -436182109635963, 3023206989073310, -2383947634026012, 3807149721085870, -3744330137983622, 4112034852080382, -3168971298302608, 6044402328822276, -2552021749697090, 6766487499872960, -2750272090636547),
    (3211167289140870, -1359160455324570, 3704724490499924, -1199466463132716, 5121715405010550, 1332680252892402, 5939938776905818, 2613576657736656, 6292714780242769, -1390126899013069, 6770286649237656, -1619616802424098),
    (2524858844920748, 3067580743940918, 3126694849131224, 2930128057328319, 4264571928919964, 5862986777363707, 5678618856604851, 3928990269115587, 6837689917633263, 2724138853324974, 7444552728224603, 2760419558456410),
    (3211167289140870, 1359160455324570, 3704724490499924, 1199466463132716, 5121715405010550, -1332680252892402, 5939938776905818, -2613576657736656, 6292714780242769, 1390126899013069, 6770286649237656, 1619616802424098),
    (2524858844920748, -3067580743940918, 3126694849131224, -2930128057328319, 4264571928919964, -5862986777363707, 5678618856604851, -3928990269115587, 6837689917633263, -2724138853324974, 7444552728224603, -2760419558456410),
    (1427943694983064, -568800811519359, 2506623972794980, -877697999321808, 3441192625897719, -4363083630591489, 4654143238920675, -2335518539856633, 5621144686068171, -2593160896575333, 6274906928270539, -3047496738369866),
    (1371164286042060, -134966091572555, 2342085389089447, -194850999661286, 4306644169994694, -1201757679342068, 4413016557910752, 3381180475521653, 5177676951399220, -1480341556937648, 5719719803823020, -2037056654535465),
    (1427943694983064, 568800811519359, 2506623972794980, 877697999321808, 3441192625897719, 4363083630591489, 4654143238920675, 2335518539856633, 5621144686068171, 2593160896575333, 6274906928270539, 3047496738369866),
    (1371164286042060, 134966091572555, 2342085389089447, 194850999661286, 4306644169994694, 1201757679342068, 4413016557910752, -3381180475521653, 5177676951399220, 1480341556937648, 5719719803823020, 2037056654535465),
    (1384956698836702, 5068134322419680, 2450555904361186, -3879710763951446, 2876608679865408, 1744640135115664, 3763641211653030, -2567064739072867, 5084113386860754, -2238503881315750, 8537945168343704, 589224325708168),
    (1384956698836702, -5068134322419680, 2450555904361186, 3879710763951446, 2876608679865408, -1744640135115664, 3763641211653030, 2567064739072867, 5084113386860754, 2238503881315750, 8537945168343704, -589224325708168),
    (228133378895872, -2078333390244491, 619323824061665, 2220523590284252, 1538476589523445, -2635712473613512, 2303350249581255, 4883470820323861, 3585869327393474, -3395964588695618, 9501600282342132, 1144795505764846),
    (1130923064517566, -613523263118191, 3559353457101785, -868246101168240, 3721894118169228, 7183925337046557, 4868776961585199, 7534028058110893, 6906419859733858, 6487280168584252, 8689785661157898, 4102097244059544),
    (228133378895872, 2078333390244491, 619323824061665, -2220523590284252, 1538476589523445, 2635712473613512, 2303350249581255, -4883470820323861, 3585869327393474, 3395964588695618, 9501600282342132, -1144795505764846),
    (1130923064517566, 613523263118191, 3559353457101785, 868246101168240, 3721894118169228, -7183925337046557, 4868776961585199, -7534028058110893, 6906419859733858, -6487280168584252, 8689785661157898, -4102097244059544),
    (415813501355940, 146420671476261, 1502009959205616, 969886238681163, 1883518400484924, 2871397096514054, 4448361079144584, 3407138957234561, 4550845132777131, 1292976115690124, 4793029524397726, 1352971080019806),
    (489602253037738, -19255562873046, 4029667321332744, -2433014056133997, 4379363292275940, -777114542544370, 5116017266489693, -305806608786507, 5348368350199326, -238325072218815, 5525756830978048, -2300523225375746),
    (415813501355940, -146420671476261, 1502009959205616, -969886238681163, 1883518400484924, -2871397096514054, 4448361079144584, -3407138957234561, 4550845132777131, -1292976115690124, 4793029524397726, -1352971080019806),
    (489602253037738, 19255562873046, 4029667321332744, 2433014056133997, 4379363292275940, 777114542544370, 5116017266489693, 305806608786507, 5348368350199326, 238325072218815, 5525756830978048, 2300523225375746),
    (1643731373347084, -1827172618338384, 1717921672645005, -2773256247250556, 3881262623336328, 5548335719687287, 7084188874791111, 2561097125362122, 8070883820145812, -2513320424482514, 8337604073906021, -1573823182456453),
    (867876008335014, 1072928633923006, 5225282166036485, -7271691354581971, 6899264733541220, -5423347151840860, 8206401845333758, -5558587891981398, 8549135317913938, -2092854635897603, 8755276307974320, -3806954465083116),
    (1643731373347084, 1827172618338384, 1717921672645005, 2773256247250556, 3881262623336328, -5548335719687287, 7084188874791111, -2561097125362122, 8070883820145812, 2513320424482514, 8337604073906021, 1573823182456453),
    (867876008335014, -1072928633923006, 5225282166036485, 7271691354581971, 6899264733541220, 5423347151840860, 8206401845333758, 5558587891981398, 8549135317913938, 2092854635897603, 8755276307974320, 3806954465083116),
    (340179029505510, 34297252717246, 1352588752997283, 192853081162333, 3473897114707738, 359030916778113, 3642024466126394, 1966271183565828, 3808639533519844, 361527503365519, 3951531725460344, 359778121747280),
    (350003678739899, -37537471139885, 1080294232693900, -115771013069147, 3257110381111687, -373412801907481, 3534295097473563, -1992361868782529, 3731819712616330, -353423146076660, 3868263092261827, -352670639835139),
    (340179029505510, -34297252717246, 1352588752997283, -192853081162333, 3473897114707738, -359030916778113, 3642024466126394, -1966271183565828, 3808639533519844, -361527503365519, 3951531725460344, -359778121747280),
    (350003678739899, 37537471139885, 1080294232693900, 115771013069147, 3257110381111687, 373412801907481, 3534295097473563, 1992361868782529, 3731819712616330, 353423146076660, 3868263092261827, 352670639835139),
    (1253960091371385, -1178841650001208, 1685356605459759, -5103698692445084, 2282287910584821, -2205454118944222, 2300092235143711, -3983580782315974, 4373233875128698, 2159795778406806, 5705477725188606, -7580165380932047),
    (1787902539736335, -2391442541237010, 1915328455540302, 5548012725902882, 2361352694823556, 2739797335926886, 2513658608841324, -1647461948911213, 4652021925516978, -1867202613353521, 5622509394692986, -3043081167876962),
    (1253960091371385, 1178841650001208, 1685356605459759, 5103698692445084, 2282287910584821, 2205454118944222, 2300092235143711, 3983580782315974, 4373233875128698, -2159795778406806, 5705477725188606, 7580165380932047),
    (1787902539736335, 2391442541237010, 1915328455540302, -5548012725902882, 2361352694823556, -2739797335926886, 2513658608841324, 1647461948911213, 4652021925516978, 1867202613353521, 5622509394692986, 3043081167876962),
    (2193964398421154, -3235017422586113, 2896810037729214, -3317651492897482, 4193693028252594, -4027984086526320, 4702919429617385, -4504984468121275, 6901459705935487, -5208710837001280, 7376804246589097, -5906138653090743),
    (1321018159457073, 187073618820634, 3912345736950676, 3534427584974286, 4174779168767020, 2826676966190464, 4949698199918339, 2564310309953250, 6402619986700983, 2255612814034396, 7083043382701769, 2376157962266672),
    (2193964398421154, 3235017422586113, 2896810037729214, 3317651492897482, 4193693028252594, 4027984086526320, 4702919429617385, 4504984468121275, 6901459705935487, 5208710837001280, 7376804246589097, 5906138653090743),
    (1321018159457073, -187073618820634, 3912345736950676, -3534427584974286, 4174779168767020, -2826676966190464, 4949698199918339, -2564310309953250, 6402619986700983, -2255612814034396, 7083043382701769, -2376157962266672),
    (1942794277165866, -59709683342004, 3805700132701958, -408162279678515, 5033146969608296, 2731411598638180, 5103709762764850, -1323542065176014, 5298333001359988, -2423714668393238, 5651347602257701, 4719186316759280),
    (2127336015620530, 815991290949945, 3575655931344598, 2330892259215359, 3607192217099322, 6097606391856573, 3617508073427414, 4191107557298720, 4399534757791542, -1818293741575154, 4457192788476746, -557806647262555),
    (1942794277165866, 59709683342004, 3805700132701958, 408162279678515, 5033146969608296, -2731411598638180, 5103709762764850, 1323542065176014, 5298333001359988, 2423714668393238, 5651347602257701, -4719186316759280),
    (2127336015620530, -815991290949945, 3575655931344598, -2330892259215359, 3607192217099322, -6097606391856573, 3617508073427414, -4191107557298720, 4399534757791542, 1818293741575154, 4457192788476746, 557806647262555),
    (737680264305312, 227755548445555, 4307922699722466, -4277513119674148, 5002960944337562, -3835089114520816, 7023491994077986, -2792389236516220, 7491959519505482, -2819954600357799, 8395593779003959, -1203720731999158),
    (569441155117632, 144586865118667, 1092192608536362, 2813468866991784, 4788378095971506, -429040794839146, 5171854776301392, -2543439723697204, 5705555829811735, -2552222937756508, 6649367333283129, -2876332592493454),
    (737680264305312, -227755548445555, 4307922699722466, 4277513119674148, 5002960944337562, 3835089114520816, 7023491994077986, 2792389236516220, 7491959519505482, 2819954600357799, 8395593779003959, 1203720731999158),
    (569441155117632, -144586865118667, 1092192608536362, -2813468866991784, 4788378095971506, 429040794839146, 5171854776301392, 2543439723697204, 5705555829811735, 2552222937756508, 6649367333283129, 2876332592493454),
    (911884277180778, -690591650372172, 4878037652215610, 2681782053449312, 6533279817749396, 2674764729959225, 7656816938663278, 2870596745105931, 7893091564135217, -4388078921165790, 8115365544099753, 1052145983222071),
    (920634607274172, -792649875175688, 2915902331994798, -1653970233024668, 6008726503208729, 2469329787719604, 6960993253080705, 2555381296338310, 7739488055372655, 875576448419964, 8011121418965902, -5469769786951219),
    (911884277180778, 690591650372172, 4878037652215610, -2681782053449312, 6533279817749396, -2674764729959225, 7656816938663278, -2870596745105931, 7893091564135217, 4388078921165790, 8115365544099753, -1052145983222071),
    (920634607274172, 792649875175688, 2915902331994798, 1653970233024668, 6008726503208729, -2469329787719604, 6960993253080705, -2555381296338310, 7739488055372655, -875576448419964, 8011121418965902, 5469769786951219),
    (3097492477290412, -749445818911849, 3528275876077655, -671295107299335, 5261442660580254, 2516046160205756, 5414971721936483, -495081948459133, 6246971388168618, -637910179363500, 6668069018847883, -753206919953767),
    (2764059076479813, -1418141987183233, 3243936282255510, -1414723586669534, 4169036585272088, -1444337166149858, 4667625331578266, -3563707553964654, 6213110844844980, -1519893646603487, 6645615346127565, -1576229037968266),
    (3097492477290412, 749445818911849, 3528275876077655, 671295107299335, 5261442660580254, -2516046160205756, 5414971721936483, 495081948459133, 6246971388168618, 637910179363500, 6668069018847883, 753206919953767),
    (2764059076479813, 1418141987183233, 3243936282255510, 1414723586669534, 4169036585272088, 1444337166149858, 4667625331578266, 3563707553964654, 6213110844844980, 1519893646603487, 6645615346127565, 1576229037968266),
    (594183365691110, -65692074579540, 3053056438166698, -3431460424589550, 3748475237912106, -3381266657152295, 5069782315012480, -4200676886095169, 5747897529801153, -1357519288663242, 6097818191630471, -1352006070747529),
    (547279959470861, 133748528413425, 599233321263340, 2203534754975966, 5097464177573990, 1630029978488064, 5447944245200187, 395777553345487, 5688008468210612, 3412260377549106, 5807133155019460, 378279343318432),
    (594183365691110, 65692074579540, 3053056438166698, 3431460424589550, 3748475237912106, 3381266657152295, 5069782315012480, 4200676886095169, 5747897529801153, 1357519288663242, 6097818191630471, 1352006070747529),
    (547279959470861, -133748528413425, 599233321263340, -2203534754975966, 5097464177573990, -1630029978488064, 5447944245200187, -395777553345487, 5688008468210612, -3412260377549106, 5807133155019460, -378279343318432),
    (603815892221452, -419581278694932, 5204875447727810, 7168005583172381, 6003206876901105, 6933377351078741, 7652240190365907, 3223702117590540, 8337533924656501, 3011232844620694, 9254138117263534, 2085368406039958),
    (332570880218478, 2018376989882819, 719306255181705, 1337391422950051, 7286508818008647, -2507292570392986, 8385617293205541, -1832781418880516, 9109798181296482, 2404101509709922, 9645265781798888, 1979907616003781),
    (603815892221452, 419581278694932, 5204875447727810, -7168005583172381, 6003206876901105, -6933377351078741, 7652240190365907, -3223702117590540, 8337533924656501, -3011232844620694, 9254138117263534, -2085368406039958),
    (332570880218478, -2018376989882819, 719306255181705, -1337391422950051, 7286508818008647, 2507292570392986, 8385617293205541, 1832781418880516, 9109798181296482, -2404101509709922, 9645265781798888, -1979907616003781),
    (933499560941397, 312974385723745, 2488604354031954, 3160735587786546, 4069897340658435, -3912466525857185, 5019107404814637, -3977545461824596, 6523747187435474, -4909435665770135, 7083452221733540, -1151132692975770),
    (1213350821706660, 483802440303978, 4246571486821008, -5918523630478704, 5790772075212515, -4460018532319850, 6813166698924400, -4483866488482316, 7965622033178529, -1775461987300260, 8362689413368460, -5028605462474126),
    (933499560941397, -312974385723745, 2488604354031954, -3160735587786546, 4069897340658435, 3912466525857185, 5019107404814637, 3977545461824596, 6523747187435474, 4909435665770135, 7083452221733540, 1151132692975770),
    (1213350821706660, -483802440303978, 4246571486821008, 5918523630478704, 5790772075212515, 4460018532319850, 6813166698924400, 4483866488482316, 7965622033178529, 1775461987300260, 8362689413368460, 5028605462474126),
    (440443671881919, -12580966887692, 1391927070864418, -88940004464116, 2938988548453350, -2565766768424666, 5783627335587360, -1613248252200632, 6111156154129949, -1647029135397546, 6730554370586556, -1743518668575312),
    (473081001857325, 58706819456189, 5047720101154940, 1247363645659503, 6003565558427176, -810198456691099, 6660570126910883, -888619093417092, 6965341896374727, -931485840244376, 8399878430132933, -302788973691316),
    (440443671881919, 12580966887692, 1391927070864418, 88940004464116, 2938988548453350, 2565766768424666, 5783627335587360, 1613248252200632, 6111156154129949, 1647029135397546, 6730554370586556, 1743518668575312),
    (473081001857325, -58706819456189, 5047720101154940, -1247363645659503, 6003565558427176, 810198456691099, 6660570126910883, 888619093417092, 6965341896374727, 931485840244376, 8399878430132933, 302788973691316),
    (976271025374172, 3140350923149356, 1112302383044361, 2010374263336299, 4753151584872713, 3900917428481208, 5362263601503018, 7926560981498976, 6328895932503371, 7211769917473876, 8750993786479685, -802554592910658),
    (976271025374172, -3140350923149356, 1112302383044361, -2010374263336299, 4753151584872713, -3900917428481208, 5362263601503018, -7926560981498976, 6328895932503371, -7211769917473876, 8750993786479685, 802554592910658),
    (879545924377505, 1236463116539379, 1371741781640885, 1519825346566264, 2230196425419643, 2628199623012646, 2646490724562642, 4465564933519978, 8008978938618950, -1804283752083335, 8578345687632514, -1499855909068856),
    (879545924377505, -1236463116539379, 1371741781640885, -1519825346566264, 2230196425419643, -2628199623012646, 2646490724562642, -4465564933519978, 8008978938618950, 1804283752083335, 8578345687632514, 1499855909068856),
    (545914721938316, 124841238705013, 2132426077811566, 2567800894363954, 4263720866568724, 1666817210218326, 5858257757645982, -469435085672750, 6350398421327328, -413016728996418, 7010737032769931, -509145417422847),
    (619390214814869, 45140633574813, 3945135654748740, -3157525955093594, 5016783507090109, -2605749910259694, 6345179982488943, -1284084751078656, 6844186661122224, -1220837675676538, 7468866346526454, -1192550874260379),
    (545914721938316, -124841238705013, 2132426077811566, -2567800894363954, 4263720866568724, -1666817210218326, 5858257757645982, 469435085672750, 6350398421327328, 413016728996418, 7010737032769931, 509145417422847),
    (619390214814869, -45140633574813, 3945135654748740, 3157525955093594, 5016783507090109, 2605749910259694, 6345179982488943, 1284084751078656, 6844186661122224, 1220837675676538, 7468866346526454, 1192550874260379),
    (257239872447128, 58577187271967, 673663907071322, 1037924210614315, 4705696288661088, -711142394617428, 9138100029270524, -158587807135843, 9383259477666652, -108700761799768, 9383453463702078, 1767992783117625),
    (259020240892659, 51717110405129, 5746860014478176, -389569839945253, 6541438590399407, -2697416061425330, 6817549880039411, -2669343162352224, 9185996673344452, -160030802732153, 9428060534258848, -110339342933015),
    (257239872447128, -58577187271967, 673663907071322, -1037924210614315, 4705696288661088, 711142394617428, 9138100029270524, 158587807135843, 9383259477666652, 108700761799768, 9383453463702078, -1767992783117625),
    (259020240892659, -51717110405129, 5746860014478176, 389569839945253, 6541438590399407, 2697416061425330, 6817549880039411, 2669343162352224, 9185996673344452, 160030802732153, 9428060534258848, 110339342933015),
    (2217936838693582, -3075466104334548, 2944976990348711, -2949224751836866, 3471529367214345, -5007682149704324, 6528470632785655, -5007682149704324, 7055023009651287, -2949224751836864, 7782063161306415, -3075466104334546),
    (2994333818693209, -1734293820614152, 3558487887448198, -1512767364251515, 4098340557512404, 2827321839433114, 5901659442487596, 2827321839433114, 6441512112551803, -1512767364251516, 7005666181306791, -1734293820614152),
    (1395153542216096, 2144873152280011, 2357657689400567, 2427142975951818, 3808590475922680, 2368753358512555, 5725489629483553, 5362924831397958, 6707348247589712, -2028569502698245, 7650159088049264, -1959639308105160),
    (1384262132055996, 2058226607225502, 2297128035042736, 2259374966774172, 3986994540120812, 4331181745395196, 5213076149131782, 2899821947382646, 6617737281464627, -2086482613062264, 7558734723003836, -2030602076728531),
    (1395153542216096, -2144873152280011, 2357657689400567, -2427142975951818, 3808590475922680, -2368753358512555, 5725489629483553, -5362924831397958, 6707348247589712, 2028569502698245, 7650159088049264, 1959639308105160),
    (1384262132055996, -2058226607225502, 2297128035042736, -2259374966774172, 3986994540120812, -4331181745395196, 5213076149131782, -2899821947382646, 6617737281464627, 2086482613062264, 7558734723003836, 2030602076728531),
    (420225691019750, 96918391001837, 567823670823607, -1705368475465046, 3016381657100284, -3699181802371340, 5847378939196225, -1628634944109950, 6171932023278468, -1655594191307148, 9556618399586734, -537620866798919),
    (496273488084416, 86333610358458, 4035426770902717, 1441195913636372, 4691421393665103, 1465886189386053, 5045325221012251, 1291404017601699, 7032242390401259, -2437961855480927, 7357048982148878, -2468701893208462),
    (420225691019750, -96918391001837, 567823670823607, 1705368475465046, 3016381657100284, 3699181802371340, 5847378939196225, 1628634944109950, 6171932023278468, 1655594191307148, 9556618399586734, 537620866798919),
    (496273488084416, -86333610358458, 4035426770902717, -1441195913636372, 4691421393665103, -1465886189386053, 5045325221012251, -1291404017601699, 7032242390401259, 2437961855480927, 7357048982148878, 2468701893208462),
    (1759035534859807, 3498864306466912, 1836352307485815, 2189147171327296, 5048755760198047, 53594038054603, 6280260559654979, 6348938868202626, 7073034744183269, 5480263056813645, 7832056078135113, -362706531528463),
    (527895230281535, -1764522758161718, 3756123420075902, 7094118060599540, 4934630064717252, 5107842266322675, 6541146549968399, 4404512833273302, 8140263682047418, 3292271780284508, 8435297208134207, -624879841235077),
    (1759035534859807, -3498864306466912, 1836352307485815, -2189147171327296, 5048755760198047, -53594038054603, 6280260559654979, -6348938868202626, 7073034744183269, -5480263056813645, 7832056078135113, 362706531528463),
    (527895230281535, 1764522758161718, 3756123420075902, -7094118060599540, 4934630064717252, -5107842266322675, 6541146549968399, -4404512833273302, 8140263682047418, -3292271780284508, 8435297208134207, 624879841235077),
    (1732744486389259, 803913299063478, 2846325464667707, 5772600681743856, 3061898445577493, 1056815730725834, 5187222838568666, 4011561121908309, 6211686620592934, 4512968226040275, 7464267395789104, 5370171993923273),
    (1667926858042911, 74231313392498, 2830810322328578, -16836562826255, 4304691623872260, -3554260508374008, 5158096032603977, 2355644027025164, 5864691076711124, 2965707392377168, 7492487975335378, 606629469863328),
    (1732744486389259, -803913299063478, 2846325464667707, -5772600681743856, 3061898445577493, -1056815730725834, 5187222838568666, -4011561121908309, 6211686620592934, -4512968226040275, 7464267395789104, -5370171993923273),
    (1667926858042911, -74231313392498, 2830810322328578, 16836562826255, 4304691623872260, 3554260508374008, 5158096032603977, -2355644027025164, 5864691076711124, -2965707392377168, 7492487975335378, -606629469863328),
    (4255406720906691, -1280288210982628, 4564560051801267, -635258643905956, 4916413075139845, 1931812532586165, 5234982809842871, 401149725122523, 5358721115788415, 2669595822346613, 5715897509582444, 3668186706273884),
    (2070626898999344, -190039957477045, 4351295790931845, -2448063025423020, 4555291002257710, -1722026174667190, 5247969364998183, 1317885296491430, 5301013500218015, -470718722861530, 5680065511428236, 1879422685155693),
    (4255406720906691, 1280288210982628, 4564560051801267, 635258643905956, 4916413075139845, -1931812532586165, 5234982809842871, -401149725122523, 5358721115788415, -2669595822346613, 5715897509582444, -3668186706273884),
    (2070626898999344, 190039957477045, 4351295790931845, 2448063025423020, 4555291002257710, 1722026174667190, 5247969364998183, -1317885296491430, 5301013500218015, 470718722861530, 5680065511428236, -1879422685155693),
    (1089951107497324, 308321479353700, 1639653167193980, 4266567987438938, 3002721681523824, -2142165411020391, 3950790042014810, -2221346677663162, 4892444062902525, -3656053576806510, 8264319351824423, 846837276711451),
    (1089951107497324, -308321479353700, 1639653167193979, -4266567987438938, 3002721681523824, 2142165411020391, 3950790042014809, 2221346677663162, 4892444062902524, 3656053576806510, 8264319351824423, -846837276711452),
    (1541604240790752, 1484991463909598, 2454484081922052, 6300083650583916, 2680774370502078, 5193709208897892, 3120932232257874, 2521460196945104, 5267273114960048, 7108598336975261, 8196907569069285, 5238523352013503),
    (1541604240790752, -1484991463909598, 2454484081922052, -6300083650583916, 2680774370502078, -5193709208897892, 3120932232257874, -2521460196945104, 5267273114960048, -7108598336975261, 8196907569069285, -5238523352013503),
    (3042366415642744, -3015400420155915, 3781407519339804, -2459945672043830, 4999999999999999, -2276022289110442, 4999999999999999, 2877080782989248, 6218592480660193, -2459945672043828, 6957633584357256, -3015400420155912),
    (2264983709678524, -4320750908997434, 3276963376965758, -3912487885589991, 5000000000000000, -6043316129301247, 5000000000000001, -3930512697064054, 6723036623034242, -3912487885589992, 7735016290321476, -4320750908997435),
    (2237984479827971, 3973296591294655, 3111748717969719, -119535152025600, 3314236496838640, 2968115009576583, 4883027378762185, -838599056477391, 5128652534894892, -2260414835663431, 6506058502484323, 5420919845917231),
    (3159550131015154, -3860831763688385, 3986092041620420, 2937700795501854, 4217750736148020, -2038579644514366, 4700539347159846, 1218205645224554, 5936333208183999, -2318738466837682, 6574205503695429, -3490656782632658),
    (2237984479827971, -3973296591294655, 3111748717969719, 119535152025600, 3314236496838640, -2968115009576583, 4883027378762185, 838599056477391, 5128652534894892, 2260414835663431, 6506058502484323, -5420919845917231),
    (3159550131015154, 3860831763688385, 3986092041620420, -2937700795501854, 4217750736148020, 2038579644514366, 4700539347159846, -1218205645224554, 5936333208183999, 2318738466837682, 6574205503695429, 3490656782632658),
    (721305140042436, -2824229944399439, 1584850753684298, 4568523514743210, 2627965884371652, -3981537497773043, 3232005765049442, -3408594287165760, 5524644816312984, -2594141098431138, 6277640008294478, -3077413135531640),
    (721305140042436, 2824229944399439, 1584850753684298, -4568523514743210, 2627965884371652, 3981537497773043, 3232005765049442, 3408594287165760, 5524644816312984, 2594141098431138, 6277640008294478, 3077413135531640),
    (109933283057803, -904054749584406, 1827282475734435, -3868159551479021, 2698927087294886, -3355400354328664, 8166960591700334, 3865434786598393, 8796425698088347, 3207275233898655, 9050858210731148, -349021757184524),
    (1810065174850888, -972589606681635, 2565547490866833, -732474334255437, 4591640280777049, -8318339373342374, 5408359719222947, -8318339373342374, 7434452509133168, -732474334255436, 8189934825149112, -972589606681634),
    (1231579052493766, 1315833027773077, 1815547327225852, 1544716252969480, 3025489362351510, 1940937983834730, 3484420626100848, 4182034468442683, 7538570426866069, -1546466692629951, 8169445061688096, -1371788935280195),
    (1231579052493766, -1315833027773077, 1815547327225852, -1544716252969480, 3025489362351510, -1940937983834730, 3484420626100848, -4182034468442683, 7538570426866069, 1546466692629951, 8169445061688096, 1371788935280195),
    (568459425371053, -1056272591906100, 1845336959012284, -908698379614504, 7118785312100668, -5406276590391044, 7837450871643841, 622333147619240, 8189393686600454, -5172372595291521, 8577073942047349, 260506851493395),
    (749356958638523, -2334475285846304, 2118064786439582, -1062331693387030, 2957407890073563, -1426377622198143, 6074695744532480, -5406746480087373, 6885639146818116, -5196963241954700, 9224207021921864, 304912781204182),
    (568459425371053, 1056272591906100, 1845336959012284, 908698379614504, 7118785312100668, 5406276590391044, 7837450871643841, -622333147619240, 8189393686600454, 5172372595291521, 8577073942047349, -260506851493395),
    (749356958638523, 2334475285846304, 2118064786439582, 1062331693387030, 2957407890073563, 1426377622198143, 6074695744532480, 5406746480087373, 6885639146818116, 5196963241954700, 9224207021921864, -304912781204182),
    (637166071966512, 57096676885003, 3656412085672465, 2578062641418616, 4793231375055511, 2941196284876658, 5055750937493588, 2160594933691077, 5653056303988050, 379844102851038, 5990969329887079, 302683394653876),
    (550890835207858, -160354643500446, 999455224422592, -2192764698002906, 3706310087502238, -5375743078896185, 4813093780653611, -1239422635239189, 5303825820927605, -1439894117889850, 5799442975928376, -1411976925655069),
    (637166071966512, -57096676885003, 3656412085672465, -2578062641418616, 4793231375055511, -2941196284876658, 5055750937493588, -2160594933691077, 5653056303988050, -379844102851038, 5990969329887079, -302683394653876),
    (550890835207858, 160354643500446, 999455224422592, 2192764698002906, 3706310087502238, 5375743078896185, 4813093780653611, 1239422635239189, 5303825820927605, 1439894117889850, 5799442975928376, 1411976925655069),
    (1997952823860403, -5181538037295685, 2423980467954534, -3293820008370910, 2850734185696654, -1504023425251273, 3071224923951148, 3555948768277962, 3153025685279864, 1864089264104228, 3395470642344766, 335641188950855),
    (1877519518858444, 458338285093661, 3559106966913466, 1076859498022547, 4985219074668982, -3731645372390444, 4996946619957534, 2249536360038632, 5130646774314042, 3248729617679668, 7621992797298602, 559980629569688),
    (1997952823860403, 5181538037295685, 2423980467954534, 3293820008370910, 2850734185696654, 1504023425251273, 3071224923951148, -3555948768277962, 3153025685279864, -1864089264104228, 3395470642344766, -335641188950855),
    (1877519518858444, -458338285093661, 3559106966913466, -1076859498022547, 4985219074668982, 3731645372390444, 4996946619957534, -2249536360038632, 5130646774314042, -3248729617679668, 7621992797298602, -559980629569688),
    (1183245264941789, -142600233693864, 4009298148366554, -443028661038479, 5000000000000001, -4190840328737168, 5000000000000000, -491550396566757, 5990701851633445, -443028661038479, 8816754735058211, -142600233693864),
    (2473304311609144, 1107141514923880, 2974692206317920, 965154024067256, 3351224988818050, -4843305140621388, 4977159729386283, 477656090434006, 5840162149665271, 501207306927772, 6300706493027409, 711966319080402),
    (2136302527934451, 2142056310949312, 2799586048715836, 2150589245975323, 4238643612024674, 3681961185110846, 4529848149146967, 3130862091602590, 6131349783812613, 1985526523994438, 6615729098989012, 2033611193791934),
    (2473304311609144, -1107141514923880, 2974692206317920, -965154024067256, 3351224988818050, 4843305140621388, 4977159729386283, -477656090434006, 5840162149665271, -501207306927772, 6300706493027409, -711966319080402),
    (2136302527934451, -2142056310949312, 2799586048715836, -2150589245975323, 4238643612024674, -3681961185110846, 4529848149146967, -3130862091602590, 6131349783812613, -1985526523994438, 6615729098989012, -2033611193791934),
    (1922736395813472, 3609624683609732, 2807897397964787, 3579902620644547, 3929709533967566, 3976899390362932, 4892238523872265, 4688253124902850, 5119971561801320, 5327287162618534, 7603695572158911, 4725590096503247),
    (1922736395813472, -3609624683609732, 2807897397964787, -3579902620644547, 3929709533967566, -3976899390362932, 4892238523872265, -4688253124902850, 5119971561801320, -5327287162618534, 7603695572158911, -4725590096503247),
    (2853595087148824, -838328753219052, 3301379700351380, -811701242338968, 5133939638122339, -560142952450593, 5162823283628148, -3094490210129832, 6556182645485552, 92228864885992, 7004817687169597, 179688583671070),
    (2853595087148824, 838328753219052, 3301379700351380, 811701242338968, 5133939638122339, 560142952450593, 5162823283628148, 3094490210129832, 6556182645485552, -92228864885992, 7004817687169597, -179688583671070),
    (896138975949189, 681433447746601, 2186149160034754, 3001836835786090, 2913614178362712, 3642549346593984, 3354392902080837, 4781814115338472, 3755070963116092, 6019804809739042, 4170404731657965, 7457650118671031),
    (1312956353479684, 228185584868376, 4001651466219416, 2039924220830138, 5185000403720070, 2764020614074316, 5269970307205267, 3484889397524535, 6719914779324395, 1396078210688656, 8269732774645674, 682438062048498),
    (896138975949189, -681433447746601, 2186149160034754, -3001836835786090, 2913614178362712, -3642549346593984, 3354392902080837, -4781814115338472, 3755070963116092, -6019804809739042, 4170404731657965, -7457650118671031),
    (1312956353479684, -228185584868376, 4001651466219416, -2039924220830138, 5185000403720070, -2764020614074316, 5269970307205267, -3484889397524535, 6719914779324395, -1396078210688656, 8269732774645674, -682438062048498),
    (507250807229881, -15974099354692, 2842285409416726, -4557039549401612, 3983853449789665, 877682822868732, 3996096096220358, 366052078593850, 4914873634586553, -1116585714419185, 5180397545099819, -1190213228163388),
    (507250807229881, 15974099354692, 2842285409416726, 4557039549401612, 3983853449789665, -877682822868732, 3996096096220358, -366052078593850, 4914873634586553, 1116585714419185, 5180397545099819, 1190213228163388),
    (3038730464960938, -2476728614409355, 3786804726859248, -1880389161528599, 4999999999999999, -1569897403074951, 4999999999999999, 5428009095907160, 6213195273140751, -1880389161528598, 6961269535039063, -2476728614409354),
    (1986361983561488, -4392097043387214, 3205111634745265, -4147016932087570, 4999999999999998, -5909896034266197, 4999999999999998, -4999635602962401, 6794888365254735, -4147016932087572, 8013638016438512, -4392097043387220),
    (64025984570230, 1002188547414631, 6917166803131661, -4629699362990747, 8678807225222607, -2918629724868545, 9365452603915276, 820046790006593, 9388622919282800, 2859719989155078, 9629007608117238, -1438901483131364),
    (216115289802626, -899744922363075, 622957347193454, 1710033249651875, 2315281951518602, 3608220397539834, 5648719680470313, 5602151155162201, 8220519645399875, -2453669798707627, 8446378397376330, -1643984946331878),
    (64025984570230, -1002188547414631, 6917166803131661, 4629699362990747, 8678807225222607, 2918629724868545, 9365452603915276, -820046790006593, 9388622919282800, -2859719989155078, 9629007608117238, 1438901483131364),
    (216115289802626, 899744922363075, 622957347193454, -1710033249651875, 2315281951518602, -3608220397539834, 5648719680470313, -5602151155162201, 8220519645399875, 2453669798707627, 8446378397376330, 1643984946331878),
    (1458848202457146, -818236171103428, 2657892818540460, -1332046475951294, 3784870270468809, -3649650899590356, 3879774807697448, -4471619518863294, 5759271759704656, -3141107304986303, 6881452653675644, -3766566252040725),
    (1642871982665451, 25880293941091, 2871961543954234, 206859291339172, 4755500775696415, -965766439871155, 5815866596046544, -1300834710812534, 6446190182232074, -2033699388127673, 6983707650541977, 6427234805792668),
    (1458848202457146, 818236171103428, 2657892818540460, 1332046475951294, 3784870270468809, 3649650899590356, 3879774807697448, 4471619518863294, 5759271759704656, 3141107304986303, 6881452653675644, 3766566252040725),
    (1642871982665451, -25880293941091, 2871961543954234, -206859291339172, 4755500775696415, 965766439871155, 5815866596046544, 1300834710812534, 6446190182232074, 2033699388127673, 6983707650541977, -6427234805792668),
    (771204058263520, -83242978057913, 3675965090078580, 1055173388833839, 5635004969451799, 2601515827881432, 6059323379700027, 2880091919332672, 6843724970891005, 1462542046305567, 8304056891637275, 677864835257992),
    (700354410604165, 139923063090511, 2591754348736968, 2123982272316629, 4210860585517607, 3783717532683134, 4758368207460732, 4037628428046166, 5492272088477866, 4628853626607000, 6332720065860155, 5435955268052700),
    (771204058263520, 83242978057913, 3675965090078580, -1055173388833839, 5635004969451799, -2601515827881432, 6059323379700027, -2880091919332672, 6843724970891005, -1462542046305567, 8304056891637275, -677864835257992),
    (700354410604165, -139923063090511, 2591754348736968, -2123982272316629, 4210860585517607, -3783717532683134, 4758368207460732, -4037628428046166, 5492272088477866, -4628853626607000, 6332720065860155, -5435955268052700),
    (1521937091789696, -2202574902823519, 2289980835663576, -2305566057551751, 3092471006409392, -4513041227532963, 5770401069144940, -4871014793571250, 7255212600419758, 267513178257110, 8213560086610030, -11672129362427),
    (1395975597823352, -383838396731923, 2192065001827746, -683795801469873, 2721824816875406, -3141776251766184, 5234319435723355, -3811120987971531, 6583639517827831, 1843919435193584, 7404360631538222, 1841822253567942),
    (1521937091789696, 2202574902823519, 2289980835663576, 2305566057551751, 3092471006409392, 4513041227532963, 5770401069144940, 4871014793571250, 7255212600419758, -267513178257110, 8213560086610030, 11672129362427),
    (1395975597823352, 383838396731923, 2192065001827746, 683795801469873, 2721824816875406, 3141776251766184, 5234319435723355, 3811120987971531, 6583639517827831, -1843919435193584, 7404360631538222, -1841822253567942),
    (605229790764724, 187344159469461, 672080163158334, 2998901113713928, 5151454811567653, -1150706673563716, 5166280037585178, -3163682739352618, 5715315255565485, -3263820793216655, 7285868148072473, -2471883720194500),
    (813174187416101, 252773112250252, 3762071898564763, -5102527741732573, 4458481201348900, -4728211883428539, 7039228316083219, -4077334648512709, 7566068280105965, -4153026713919239, 8928617880834731, -2971108687469234),
    (605229790764724, -187344159469461, 672080163158334, -2998901113713928, 5151454811567653, 1150706673563716, 5166280037585178, 3163682739352618, 5715315255565485, 3263820793216655, 7285868148072473, 2471883720194500),
    (813174187416101, -252773112250252, 3762071898564763, 5102527741732573, 4458481201348900, 4728211883428539, 7039228316083219, 4077334648512709, 7566068280105965, 4153026713919239, 8928617880834731, 2971108687469234),
    (429135758839584, 73054863898846, 3962508355005630, 3222787203965077, 4420056523512105, 3311744733155954, 5224868397168231, 3058657290802880, 8426291429567098, -261766937179864, 8775829543384777, -236928147534125),
    (204050862678544, -1595627205725616, 420384467241986, 42851857755975, 6975066920715195, -3017655021298023, 7856843168170518, -748488807395807, 8376592887874386, -839644807814134, 8828368931833529, -635839661294691),
    (429135758839584, -73054863898846, 3962508355005630, -3222787203965077, 4420056523512105, -3311744733155954, 5224868397168231, -3058657290802880, 8426291429567098, 261766937179864, 8775829543384777, 236928147534125),
    (204050862678544, 1595627205725616, 420384467241986, -42851857755975, 6975066920715195, 3017655021298023, 7856843168170518, 748488807395807, 8376592887874386, 839644807814134, 8828368931833529, 635839661294691),
    (938616758450475, -3108981327895769, 2106778231410250, -2675780080511246, 3114670787738489, 4512864128309820, 3810521821824512, -3792467909950980, 3879396147098154, -5036461830740451, 7104686873759094, -4656638128263151),
    (566455550843518, -20592959059713, 4377320944241661, -1120965854042022, 4541478899808550, -1499103906640474, 4712825714998137, -473261072664432, 4726967114830943, 404389343450634, 4947098066573113, 564723382757309),
    (3426344152166358, -4107186906347234, 3491979829669176, -5611819922048894, 3642692359999502, -5192108390060642, 4549554706857732, -1971331621786619, 4649314416825350, -1614467998738461, 4767665068325389, -1306601546219290),
    (566455550843518, 20592959059713, 4377320944241661, 1120965854042022, 4541478899808550, 1499103906640474, 4712825714998137, 473261072664432, 4726967114830943, -404389343450634, 4947098066573113, -564723382757309),
    (3426344152166358, 4107186906347234, 3491979829669176, 5611819922048894, 3642692359999502, 5192108390060642, 4549554706857732, 1971331621786619, 4649314416825350, 1614467998738461, 4767665068325389, 1306601546219290),
    (767280397740207, -679676490656689, 3921391111803308, 4175868088587044, 4527341182651626, 3771160631233850, 7927365618692269, 2381260445621352, 8548875098137515, 2338387533745710, 9141851122875600, -2299699646630094),
    (1038457496426831, 2532559539689968, 1614269441707953, 2173978011132079, 5968076615022605, 4979825759798867, 6615402010815474, 4895816690717052, 6965709398847617, 2266439749305774, 7825004811761719, 2492778029876286),
    (767280397740207, 679676490656689, 3921391111803308, -4175868088587044, 4527341182651626, -3771160631233850, 7927365618692269, -2381260445621352, 8548875098137515, -2338387533745710, 9141851122875600, 2299699646630094),
    (1038457496426831, -2532559539689968, 1614269441707953, -2173978011132079, 5968076615022605, -4979825759798867, 6615402010815474, -4895816690717052, 6965709398847617, -2266439749305774, 7825004811761719, -2492778029876286),
    (1030334973229946, 413375244504358, 1561895886816483, 678407039578742, 2621707774740170, 1791803705722095, 3062737969141752, 3752543317743100, 7599093552546528, -1316623586568056, 8171585148032802, -1159805766613862),
    (1243510785397089, 1199123372053929, 1752628485218654, 1383074655025292, 2838916847073354, 2409816950653877, 3342662446702111, 4328748719202384, 8029290511056493, -554183934449984, 8645272400151622, -288301254680623),
    (1030334973229946, -413375244504358, 1561895886816483, -678407039578742, 2621707774740170, -1791803705722095, 3062737969141752, -3752543317743100, 7599093552546528, 1316623586568056, 8171585148032802, 1159805766613862),
    (1243510785397089, -1199123372053929, 1752628485218654, -1383074655025292, 2838916847073354, -2409816950653877, 3342662446702111, -4328748719202384, 8029290511056493, 554183934449984, 8645272400151622, 288301254680623),
    (465818967047306, -188775492765044, 5601872243231103, 2670405074384292, 6420676809223052, 2645028003797932, 7459740565460184, 2134032818889490, 7857702195991692, 2003746251420072, 8574978224808016, 1868689292955141),
    (448733909603419, -262624333020970, 1303044907716233, -489556594083219, 3664818156711418, -1417450397929790, 6966242932669773, 1759545213762766, 7330335617589827, 1688153345212099, 8316657822375219, 754214851016759),
    (465818967047306, 188775492765044, 5601872243231103, -2670405074384292, 6420676809223052, -2645028003797932, 7459740565460184, -2134032818889490, 7857702195991692, -2003746251420072, 8574978224808016, -1868689292955141),
    (448733909603419, 262624333020970, 1303044907716233, 489556594083219, 3664818156711418, 1417450397929790, 6966242932669773, -1759545213762766, 7330335617589827, -1688153345212099, 8316657822375219, -754214851016759),
    (1094286748412338, -2324773302885204, 1484309477992318, 4809486162736058, 1857480744519488, -2203864216283679, 3801152251770166, -3301609747884156, 4091665360168096, -4017630848666660, 6647590935718055, -3754422091577834),
    (1013307297224429, 48757356150858, 3628825621580986, -3379761074152149, 4880745671342981, -4028906947327600, 5449523094888783, -4638607165425666, 6569836060299211, -3132434220837554, 7968341347641795, -3334867493242812),
    (948408679691674, 494887906285956, 2731824608970852, 951501898718515, 5550716099948245, -1622891873881962, 6369186189354985, -1500471352022715, 7293850755771287, -1996966164627986, 8074822168704209, 5877254588448763),
    (1013307297224429, -48757356150858, 3628825621580986, 3379761074152149, 4880745671342981, 4028906947327600, 5449523094888783, 4638607165425666, 6569836060299211, 3132434220837554, 7968341347641795, 3334867493242812),
    (948408679691674, -494887906285956, 2731824608970852, -951501898718515, 5550716099948245, 1622891873881962, 6369186189354985, 1500471352022715, 7293850755771287, 1996966164627986, 8074822168704209, -5877254588448763),
    (1029328556458281, -3676677673440670, 2862006695026201, -6779286658091599, 4164669084334796, -5796379801689615, 5227625195536475, -5511227738329681, 6711215893123005, -4894651919029311, 8911917775389379, 178725835308031),
    (1056508791337032, -360719272801833, 3046567763267125, -358653529398135, 4801145033426385, 4477623011704750, 5532237253162068, 4843846511388605, 7184529590862925, 3824770521519436, 7538433071672299, 1514291994839022),
    (1029328556458281, 3676677673440670, 2862006695026201, 6779286658091599, 4164669084334796, 5796379801689615, 5227625195536475, 5511227738329681, 6711215893123005, 4894651919029311, 8911917775389379, -178725835308031),
    (1056508791337032, 360719272801833, 3046567763267125, 358653529398135, 4801145033426385, -4477623011704750, 5532237253162068, -4843846511388605, 7184529590862925, -3824770521519436, 7538433071672299, -1514291994839022),
    (453107983476298, 0, 3002116378195174, -2, 4010829486435640, -1974566677563509, 4010829486435639, 1974566677563508, 4906433583258289, 0, 5145534048194451, 0),
    (472262922440096, -2091211654476, 4299960738735768, -1461814842207176, 4633843896749565, 1159994415282928, 5089216913765091, 1460918373595536, 5345195228865309, -267960282154374, 5602229946791850, -313925014248907),
    (441263262007776, -62770847540007, 1535380256460715, -949413793787505, 3358097834787376, 1630795036117103, 5051863388085809, -810311432932156, 5264083969829474, -4113129047662842, 5306764164073299, -853307038101896),
    (472262922440096, 2091211654476, 4299960738735768, 1461814842207176, 4633843896749565, -1159994415282928, 5089216913765091, -1460918373595536, 5345195228865309, 267960282154374, 5602229946791850, 313925014248907),
    (441263262007776, 62770847540007, 1535380256460715, 949413793787505, 3358097834787376, -1630795036117103, 5051863388085809, 810311432932156, 5264083969829474, 4113129047662842, 5306764164073299, 853307038101896),
    (466573738084364, 80590966230024, 2340677677446330, 1580005056676671, 3601115308497256, 1604008058841419, 4740998763048594, 3065524103815520, 4841917274602420, 737502239752781, 5090925276471109, 732009690830635),
    (466573738084364, -80590966230024, 2340677677446328, -1580005056676670, 3601115308497254, -1604008058841420, 4740998763048592, -3065524103815522, 4841917274602421, -737502239752781, 5090925276471110, -732009690830636),
    (817542405450966, 1115564183820185, 5588625751248283, -3832906271620954, 5926866084942822, 4488478451671568, 6261865717487864, -2165440208924465, 7103322593566777, -1729150570691482, 8365227872161054, 152708850295806),
    (938917383384082, 625443467795575, 1588746341418900, 3857863271455892, 4108447992217020, -3709110110391549, 5337512370180528, -3861026873013152, 6225317235542811, -2673293882443170, 7911396983243612, 43118954708161),
    (817542405450966, -1115564183820185, 5588625751248283, 3832906271620954, 5926866084942822, -4488478451671568, 6261865717487864, 2165440208924465, 7103322593566777, 1729150570691482, 8365227872161054, -152708850295806),
    (938917383384082, -625443467795575, 1588746341418900, -3857863271455892, 4108447992217020, 3709110110391549, 5337512370180528, 3861026873013152, 6225317235542811, 2673293882443170, 7911396983243612, -43118954708161),
    (1629530739540249, 177913507972972, 2759698744560070, 262665914413701, 4822902049820204, 4213298096248359, 5767662998310912, 362849261413015, 6865065026811854, 329404197893630, 8313655185513672, 197311731999120),
    (1629530739540250, -177913507972972, 2759698744560071, -262665914413701, 4822902049820204, -4213298096248360, 5767662998310912, -362849261413014, 6865065026811854, -329404197893629, 8313655185513673, -197311731999120),
    (453200702307724, -103833914413744, 3618423406200232, -1817480651998833, 3980711046402886, -1784457066987370, 4789055213959691, -1715862351928786, 8520123868813404, 284640798171237, 8853421429877033, 245279881735368),
    (1134510115120302, -2150924754245717, 1491605001764018, -2120000314943803, 7188487620575680, 24688455313589, 7729981882013083, 223796647392365, 8407523081066547, 261266359753704, 8842222898990327, 208743595736792),
    (453200702307724, 103833914413744, 3618423406200232, 1817480651998833, 3980711046402886, 1784457066987370, 4789055213959691, 1715862351928786, 8520123868813404, -284640798171237, 8853421429877033, -245279881735368),
    (1134510115120302, 2150924754245717, 1491605001764018, 2120000314943803, 7188487620575680, -24688455313589, 7729981882013083, -223796647392365, 8407523081066547, -261266359753704, 8842222898990327, -208743595736792),
    (1422912480816066, 1926622501927886, 1580291931048479, 5193816837951297, 2605179058939542, 4614984855576951, 4423616976407636, 5471492548715648, 4667800496481617, 6495888221575401, 7692879050134382, 5574443577319006),
    (1496199884775710, 642765674664240, 2810022125823310, 1293288278922023, 3469599200767761, 3438578177736566, 3608569966949353, 2563918042053752, 4097287572656539, -5012473107881356, 6363643355117508, 3817951179363494),
    (1422912480816066, -1926622501927886, 1580291931048479, -5193816837951297, 2605179058939542, -4614984855576951, 4423616976407636, -5471492548715648, 4667800496481617, -6495888221575401, 7692879050134382, -5574443577319006),
    (1496199884775710, -642765674664240, 2810022125823310, -1293288278922023, 3469599200767761, -3438578177736566, 3608569966949353, -2563918042053752, 4097287572656539, 5012473107881356, 6363643355117508, -3817951179363494),
    (4385234840538095, 3585515938578482, 4545028102880967, -939605679500250, 4761679602644336, 2161331225999489, 5238320397355669, -2161331225999488, 5454971897119038, 939605679500251, 5614765159461909, -3585515938578482),
    (2548317989112910, 67159788521075, 4449495967358354, 3090506759477104, 4898638644099810, 1958548347001837, 5101361355900188, -1958548347001836, 5550504032641645, -3090506759477102, 7451682010887091, -67159788521076),
    (4385234840538095, -3585515938578482, 4545028102880967, 939605679500250, 4761679602644336, -2161331225999489, 5238320397355669, 2161331225999488, 5454971897119038, -939605679500251, 5614765159461909, 3585515938578482),
    (2548317989112910, -67159788521075, 4449495967358354, -3090506759477104, 4898638644099810, -1958548347001837, 5101361355900188, 1958548347001836, 5550504032641645, 3090506759477102, 7451682010887091, 67159788521076),
    (2508477831489030, -63193737736422, 4999999999999997, -2442993602675109, 4999999999999998, -1256480123079737, 4999999999999995, 3540157901603419, 4999999999999992, 6248282534046973, 7491522168510969, -63193737736421),
    (1863694301161786, 1, 3584282338287743, 5, 3847671050424644, -2367923824689842, 3847671050424644, 2367923824689844, 4119815290576610, -4305025940125494, 4119815290576612, 4305025940125495),
    (1498418484940340, 131171352363283, 2795208218327553, 276596012299853, 3836433806986232, 372409694029449, 4888941931211589, -3302474455315966, 5469305082126296, 1652620697814524, 6082693298520417, 2104745657352943),
    (1517099236961415, 595259925185945, 2870836365982425, 1084585375302214, 3741422479977402, 4660021923809901, 4047005244435820, 1321362708054833, 5953962822842879, 2687120588908006, 6650366987182613, 3039648361402122),
    (1498418484940340, -131171352363283, 2795208218327553, -276596012299853, 3836433806986232, -372409694029449, 4888941931211589, 3302474455315966, 5469305082126296, -1652620697814524, 6082693298520417, -2104745657352943),
    (1517099236961415, -595259925185945, 2870836365982425, -1084585375302214, 3741422479977402, -4660021923809901, 4047005244435820, -1321362708054833, 5953962822842879, -2687120588908006, 6650366987182613, -3039648361402122),
    (636960276177418, -74969310440162, 2664876753645546, 2620898706362502, 5545969848960371, 3137137581634108, 6217869895383494, 3292541803543856, 6785089634295808, 3449666638288794, 8212590209643799, 2531829312046058),
    (620642024042788, -102791275126006, 3433900241149590, -58645315228682, 4435226430784590, 156085241841615, 5757560976485363, 2953079741629601, 6174465186904531, 3081324285250572, 7576594906801555, 2530524497205792),
    (636960276177418, 74969310440162, 2664876753645546, -2620898706362502, 5545969848960371, -3137137581634108, 6217869895383494, -3292541803543856, 6785089634295808, -3449666638288794, 8212590209643799, -2531829312046058),
    (620642024042788, 102791275126006, 3433900241149590, 58645315228682, 4435226430784590, -156085241841615, 5757560976485363, -2953079741629601, 6174465186904531, -3081324285250572, 7576594906801555, -2530524497205792),
    (490040851157172, -120281994930924, 2921424657259520, 1498317893399067, 3180582798050985, 1491439769618649, 4085638688852607, 683992785676718, 8639607953967606, 1318645337878949, 8948693091217623, 1343055416811305),
    (430487110121041, -3533784489994, 2771836835075356, -2139050762757927, 3119215636341506, -2124751459953086, 3555591780693826, -2175702899140639, 8027810602577232, -855849123264467, 8309327169473665, -898856750776086),
    (490040851157172, 120281994930924, 2921424657259520, -1498317893399067, 3180582798050985, -1491439769618649, 4085638688852607, -683992785676718, 8639607953967606, -1318645337878949, 8948693091217623, -1343055416811305),
    (430487110121041, 3533784489994, 2771836835075356, 2139050762757927, 3119215636341506, 2124751459953086, 3555591780693826, 2175702899140639, 8027810602577232, 855849123264467, 8309327169473665, 898856750776086),
    (1016263304074983, -24631900720949, 3414497769045061, 911137249609726, 4275937250150052, 1015994868089048, 4420936968000772, -3830805494858862, 5264786174483076, 1448364641059364, 5790041204350432, 2014359510235050),
    (1107474311617692, 321711762223017, 3469298065518394, 4254603287333534, 3471740269259026, 2103872690103615, 4494859471826524, 2345683539929500, 5686880173878195, 2693130695417808, 6359628238884484, 3147454185532766),
    (1016263304074983, 24631900720949, 3414497769045061, -911137249609726, 4275937250150052, -1015994868089048, 4420936968000772, 3830805494858862, 5264786174483076, -1448364641059364, 5790041204350432, -2014359510235050),
    (1107474311617692, -321711762223017, 3469298065518394, -4254603287333534, 3471740269259026, -2103872690103615, 4494859471826524, -2345683539929500, 5686880173878195, -2693130695417808, 6359628238884484, -3147454185532766),
    (1231932304094258, 491258228747959, 4660156224658132, -4873056506656214, 6310055694678618, -3408143149645624, 7052734554546198, -3885936336385712, 7256254086730712, -2200118437058290, 8493436969375664, -1059499310890801),
    (920602747800121, -78505056064063, 2598024032953822, -4307867563910058, 3200928240692325, 2278231810660514, 3470168313788351, -4569552703157727, 4607896483598867, -5602334719592035, 5725865722924672, -7050401406737619),
    (1231932304094258, -491258228747959, 4660156224658132, 4873056506656214, 6310055694678618, 3408143149645624, 7052734554546198, 3885936336385712, 7256254086730712, 2200118437058290, 8493436969375664, 1059499310890801),
    (920602747800121, 78505056064063, 2598024032953822, 4307867563910058, 3200928240692325, -2278231810660514, 3470168313788351, 4569552703157727, 4607896483598867, 5602334719592035, 5725865722924672, 7050401406737619),
    (1628437997646101, -222653512764668, 3785767379408591, -3859036025866017, 4213526731096808, -5014001056419284, 6449801647850621, -3435984575700205, 7031279433225217, -4517915318023081, 8096223165741361, -1392530063391389),
    (1247369372434152, 6627883123850, 3056214574070272, -2420079404290628, 4057896872939518, -2747138471958400, 4922682675677854, -3960693483437408, 5725276332535199, -5416196534597760, 6524354388395637, 3614949904568400),
    (1628437997646101, 222653512764668, 3785767379408591, 3859036025866017, 4213526731096808, 5014001056419284, 6449801647850621, 3435984575700205, 7031279433225217, 4517915318023081, 8096223165741361, 1392530063391389),
    (1247369372434152, -6627883123850, 3056214574070272, 2420079404290628, 4057896872939518, 2747138471958400, 4922682675677854, 3960693483437408, 5725276332535199, 5416196534597760, 6524354388395637, -3614949904568400),
    (1622453609181368, 40110275226253, 3051352904351344, 136499973892934, 4435189691319538, 336883922361810, 5445199643456319, 1048906314968095, 5677763565130696, -7264491127151699, 5946075754868875, 1799912445018078),
    (1409458660137354, 1044779958753296, 2640722080921714, 2086207665780054, 3361091147662179, 4368613227325570, 3631196821666980, 3639419138208882, 5610222625265472, 3305830558099254, 6580054768383659, 3881722683209282),
    (1622453609181368, -40110275226253, 3051352904351344, -136499973892934, 4435189691319538, -336883922361810, 5445199643456319, -1048906314968095, 5677763565130696, 7264491127151699, 5946075754868875, -1799912445018078),
    (1409458660137354, -1044779958753296, 2640722080921714, -2086207665780054, 3361091147662179, -4368613227325570, 3631196821666980, -3639419138208882, 5610222625265472, -3305830558099254, 6580054768383659, -3881722683209282),
    (495751143660378, -449442179918879, 3662747334823710, -2210370415477120, 4383801177658298, -2213762306594174, 8294719436856186, -5428915669018489, 8355873515955952, 441636205091519, 8858567421469318, 225961384796270),
    (551492482195848, -209197889186824, 2090555003095853, 3495657279389615, 6484691376476021, 3007341595951633, 7010535810806315, 3114023905807048, 8299937843030267, 1356328132418512, 8856090177599486, 801903382940559),
    (495751143660378, 449442179918879, 3662747334823710, 2210370415477120, 4383801177658298, 2213762306594174, 8294719436856186, 5428915669018489, 8355873515955952, -441636205091519, 8858567421469318, -225961384796270),
    (551492482195848, 209197889186824, 2090555003095853, -3495657279389615, 6484691376476021, -3007341595951633, 7010535810806315, -3114023905807048, 8299937843030267, -1356328132418512, 8856090177599486, -801903382940559),
    (1792407415988628, -288962369124243, 3308924334179818, 4681178538484290, 4502202582138718, 3520054541638998, 5497797417861283, 3520054541638998, 6691075665820182, 4681178538484290, 8207592584011372, -288962369124243),
    (1327068770086414, -61473317551256, 2682487941651682, 3205519901761523, 2983889488859142, -4214954883461372, 3590197944639990, 3750830113706886, 7111059545041436, 3413280981726165, 7679991374632769, 4613783819118598),
    (960610206066276, -1128382438594569, 3536387121111368, 1459521459818486, 3753493933311948, -7131923545104432, 4982087578327341, 1077104322922092, 5325915957606637, -5242622294032518, 6246211654639950, 2465071662661254),
    (960610206066276, 1128382438594569, 3536387121111368, -1459521459818486, 3753493933311948, 7131923545104432, 4982087578327341, -1077104322922092, 5325915957606637, 5242622294032518, 6246211654639950, -2465071662661254),
    (201303102095808, -1043277554975809, 468208019165942, 136709589605578, 8112349307643751, -3202450381586210, 8660208190675780, -936778182161086, 8737630817120469, -1892552318466310, 9057327629855512, -822839569561066),
    (419133240999550, 123732202743559, 3278198872137354, 4731840339242702, 3685033789012692, 4908182255545671, 4764860566810146, 4999288640165941, 8397347263448826, -561075948581308, 8778674250178417, -485883593505839),
    (201303102095808, 1043277554975809, 468208019165942, -136709589605578, 8112349307643751, 3202450381586210, 8660208190675780, 936778182161086, 8737630817120469, 1892552318466310, 9057327629855512, 822839569561066),
    (419133240999550, -123732202743559, 3278198872137354, -4731840339242702, 3685033789012692, -4908182255545671, 4764860566810146, -4999288640165941, 8397347263448826, 561075948581308, 8778674250178417, 485883593505839),
    (679477707034379, -1290880844322533, 5466725029477454, -8277724450569911, 5770013264251452, -5816976794912369, 6427541077140397, -25468058187683, 6958753269561452, -4130829668879645, 7704649144202460, -514420245530306),
    (679477707034379, 1290880844322533, 5466725029477454, 8277724450569911, 5770013264251452, 5816976794912369, 6427541077140397, 25468058187683, 6958753269561452, 4130829668879645, 7704649144202460, 514420245530306),
    (460933460370920, -141878663203030, 1592083522825270, -1577073454096146, 3605280738987328, -3455202313635160, 3812561275228631, -2409652691980642, 4663303901707252, -1069991675082246, 4924408635476935, -1095586470544964),
    (501957368577639, 61344588180417, 3215478444722642, 1783930533604016, 4267109954488583, 1720261243525949, 4278366017605900, 3832869804483330, 4930936767281714, 731408283136970, 5185981440420083, 690010912687147),
    (460933460370920, 141878663203030, 1592083522825270, 1577073454096146, 3605280738987328, 3455202313635160, 3812561275228631, 2409652691980642, 4663303901707252, 1069991675082246, 4924408635476935, 1095586470544964),
    (501957368577639, -61344588180417, 3215478444722642, -1783930533604016, 4267109954488583, -1720261243525949, 4278366017605900, -3832869804483330, 4930936767281714, -731408283136970, 5185981440420083, -690010912687147),
    (917363752654199, 30936380679910, 3100777777961406, 2541122365822546, 3192667678046795, -3071680931853993, 3947514364984922, 2705885371396882, 4750662452047993, 3554970702156745, 5600089354966027, 4627419144054584),
    (1357519646140962, -54784851576847, 3962628598123054, 4641016751777220, 5117236775950436, 3205297999754896, 6224340526490033, 3234426484449563, 6846116948518156, 3839723025894652, 8152794271823665, 1226492394485210),
    (917363752654199, -30936380679910, 3100777777961406, -2541122365822546, 3192667678046795, 3071680931853993, 3947514364984922, -2705885371396882, 4750662452047993, -3554970702156745, 5600089354966027, -4627419144054584),
    (1357519646140962, 54784851576847, 3962628598123054, -4641016751777220, 5117236775950436, -3205297999754896, 6224340526490033, -3234426484449563, 6846116948518156, -3839723025894652, 8152794271823665, -1226492394485210),
    (566949033381912, -24070561687400, 4062251954187368, -156015430178384, 4266740493178050, -2387181412277620, 4816605263137839, -94405090749387, 5276358689452509, -52237566328541, 5660824105827293, 34519681210797),
    (566146966221570, 98282883824554, 1593995890972188, 274713720094759, 3227651315933814, 3100024188268354, 4473058035005297, 734896206312818, 4887945913172372, 782722268993485, 5302554710406797, 826765328829220),
    (566949033381912, 24070561687400, 4062251954187368, 156015430178384, 4266740493178050, 2387181412277620, 4816605263137839, 94405090749387, 5276358689452509, 52237566328541, 5660824105827293, -34519681210797),
    (566146966221570, -98282883824554, 1593995890972188, -274713720094759, 3227651315933814, -3100024188268354, 4473058035005297, -734896206312818, 4887945913172372, -782722268993485, 5302554710406797, -826765328829220),
    (851367307875868, 20864653832779, 3176846846190036, 2534963290003544, 4593254732248953, 4945681722567040, 5068729408256161, 5380278252506404, 6490638129594469, 4598553667453641, 8373231756749866, 4840159200133163),
    (851367307875868, -20864653832779, 3176846846190036, -2534963290003544, 4593254732248953, -4945681722567040, 5068729408256161, -5380278252506404, 6490638129594469, -4598553667453641, 8373231756749866, -4840159200133163),
    (1439427520424132, -515127704299732, 2763216160081338, -5830194744276416, 2967144663941925, -4436371198294072, 4534144312751092, -4559341621040561, 5953949411373243, -5446132016752244, 7423455405915524, -6465707623870540),
    (1221683695682792, 329111810185564, 3997276238644441, -1707446018646702, 4794896987082031, 5690830372458318, 5258138298484948, -1810079492164051, 5742649482022183, -2753421102335566, 7749586641375551, -543758200916136),
    (1439427520424132, 515127704299732, 2763216160081338, 5830194744276416, 2967144663941925, 4436371198294072, 4534144312751092, 4559341621040561, 5953949411373243, 5446132016752244, 7423455405915524, 6465707623870540),
    (1221683695682792, -329111810185564, 3997276238644441, 1707446018646702, 4794896987082031, -5690830372458318, 5258138298484948, 1810079492164051, 5742649482022183, 2753421102335566, 7749586641375551, 543758200916136),
    (1972314335702499, 45277243803699, 3525802965145557, 384252095127411, 5532219261994683, -1736601680344238, 6162126375337393, -2617671669232870, 7269395209066948, 6569652633567458, 7768995639111516, -397743078882767),
    (1972314335702499, -45277243803699, 3525802965145557, -384252095127411, 5532219261994683, 1736601680344238, 6162126375337393, 2617671669232870, 7269395209066948, -6569652633567458, 7768995639111516, 397743078882767),
    (873497462246125, -73984824109014, 3394589836035186, 2649927472470374, 4805881701375058, 5365728742972070, 5354294411446019, 5778994767212524, 7008024015527681, 5321710485452733, 8611360560786296, 3543218422323526),
    (873497462246125, 73984824109014, 3394589836035186, -2649927472470374, 4805881701375058, -5365728742972070, 5354294411446019, -5778994767212524, 7008024015527681, -5321710485452733, 8611360560786296, -3543218422323526),
    (2140624886100187, 2928512060414130, 2814170392095412, 2975088275091408, 4183482404171600, 3635961123968423, 4917493263866731, 4159112352341138, 5141070281303728, 4709349098914813, 7406497513664183, 4255884719099154),
    (2140624886100187, -2928512060414130, 2814170392095412, -2975088275091408, 4183482404171600, -3635961123968423, 4917493263866731, -4159112352341138, 5141070281303728, -4709349098914813, 7406497513664183, -4255884719099154),
    (560872058570079, -206863443181806, 1822815254289571, 3178731841187204, 6315802560018079, 3429854958888104, 6862026541977149, 3559183400786604, 8312134113724524, 2095459211367086, 8920075290007137, 1682117016590432),
    (507377829537726, -425431366240109, 3786770661482746, -1852703542036056, 4498486086640003, -1898060557262952, 8121796271157196, -4678506566197293, 8151417491450555, 1180482757680442, 8638712897955304, 1052031792396442),
    (560872058570079, 206863443181806, 1822815254289571, -3178731841187204, 6315802560018079, -3429854958888104, 6862026541977149, -3559183400786604, 8312134113724524, -2095459211367086, 8920075290007137, -1682117016590432),
    (507377829537726, 425431366240109, 3786770661482746, 1852703542036056, 4498486086640003, 1898060557262952, 8121796271157196, 4678506566197293, 8151417491450555, -1180482757680442, 8638712897955304, -1052031792396442),
    (476876290161099, 23416413037557, 3062997631453027, -921912657271230, 4332040555299295, -1224597906752476, 5919059354762909, -2103821125823863, 6220695594448102, -2182705990805572, 7464413877023015, -1800564148282752),
    (476876290161099, -23416413037557, 3062997631453027, 921912657271230, 4332040555299295, 1224597906752476, 5919059354762909, 2103821125823863, 6220695594448102, 2182705990805572, 7464413877023015, 1800564148282752),
    (987050447318815, -170060789224720, 4142313326645536, 2585157188310008, 5447992411766459, 3023193935684730, 6052958390748909, 3559336356113848, 6797468132039527, 2260727556700930, 8508533806869956, 333469457281820),
    (1001905566266847, 226962365893118, 2579530529261607, 965515947016323, 3352994698042690, 4421290494722623, 3914253865121783, 4829942911948049, 5766646817755099, 5664476923367996, 6355996382020228, 6796617506828362),
    (987050447318815, 170060789224720, 4142313326645536, -2585157188310008, 5447992411766459, -3023193935684730, 6052958390748909, -3559336356113848, 6797468132039527, -2260727556700930, 8508533806869956, -333469457281820),
    (1001905566266847, -226962365893118, 2579530529261607, -965515947016323, 3352994698042690, -4421290494722623, 3914253865121783, -4829942911948049, 5766646817755099, -5664476923367996, 6355996382020228, -6796617506828362),
    (438819859319696, 0, 2494986418121609, -1, 3792700623058300, -2106531924785234, 3792700623058300, 2106531924785233, 4766946012287259, 0, 5003024309985625, 0),
    (460746133105501, 0, 3481708388251064, 0, 4165855447656108, -1834573755596236, 4165855447656108, 1834573755596236, 4971211555425854, 0, 5205899678732563, 0),
    (445211458628152, 160365013161570, 1457166521337827, 1227851049892184, 2446189160188968, 1905371290565015, 4781612270403807, 1925385797084406, 5018414397650014, 2012823056832430, 5414567634287777, 5822057366553360),
    (458511043372932, -13702398938459, 3626853190935138, -739690829613723, 4761289345869040, -1137257248438758, 4879779922452574, 263123402297887, 5114850841528459, 361739601667713, 5156936086329703, -1414659446855146),
    (445211458628152, -160365013161570, 1457166521337827, -1227851049892184, 2446189160188968, -1905371290565015, 4781612270403807, -1925385797084406, 5018414397650014, -2012823056832430, 5414567634287777, -5822057366553360),
    (458511043372932, 13702398938459, 3626853190935138, 739690829613723, 4761289345869040, 1137257248438758, 4879779922452574, -263123402297887, 5114850841528459, -361739601667713, 5156936086329703, 1414659446855146),
    (441476298482810, 80840625342807, 4899125221835449, 571781725781112, 5976688355022249, -1497839954478740, 6623780505811421, -1560190351651904, 6932313163904587, -1592199328730953, 7949345691765420, -1223053195688723),
    (443440242225697, 40191311810061, 1426933938337754, 53799986072082, 3219798063268682, -2561707982838063, 6197100645418341, -2068131187658261, 6497607827828444, -2099525736144572, 7645612100082282, -1724332616311502),
    (441476298482810, -80840625342807, 4899125221835449, -571781725781112, 5976688355022249, 1497839954478740, 6623780505811421, 1560190351651904, 6932313163904587, 1592199328730953, 7949345691765420, 1223053195688723),
    (443440242225697, -40191311810061, 1426933938337754, -53799986072082, 3219798063268682, 2561707982838063, 6197100645418341, 2068131187658261, 6497607827828444, 2099525736144572, 7645612100082282, 1724332616311502),
    (1862299761900043, -138258807812698, 3737558860634046, -584365365852489, 4870658751473419, -1534377079588916, 4906777005850114, 1794070847704756, 4928829005711086, -2413238680580158, 5243294405344192, 2859847085829096),
    (3757623065989340, 1009312127140453, 4347109781338364, 5188932737163842, 4352957131488052, 3732580648035416, 4354601187280218, 2403465608074202, 4488274962468017, -1227332170248234, 4642141662620479, -377905630679328),
    (1862299761900043, 138258807812698, 3737558860634046, 584365365852489, 4870658751473419, 1534377079588916, 4906777005850114, -1794070847704756, 4928829005711086, 2413238680580158, 5243294405344192, -2859847085829096),
    (3757623065989340, -1009312127140453, 4347109781338364, -5188932737163842, 4352957131488052, -3732580648035416, 4354601187280218, -2403465608074202, 4488274962468017, 1227332170248234, 4642141662620479, 377905630679328),
    (556689215785409, -401679377156379, 1807522190864748, -607044877713688, 5320866819929256, -5254370794037270, 6964024416122299, 581635118258575, 7498449700299299, 364983910320491, 8559878404989170, 138222927991087),
    (631204521209698, -221638992885084, 5758186007322313, 2688460328190046, 6456361305837949, 3029431371439104, 7245828901744349, 1246074583292213, 7822537280142648, 938711245656796, 8781924637177254, 494452140222873),
    (556689215785409, 401679377156379, 1807522190864748, 607044877713688, 5320866819929256, 5254370794037270, 6964024416122299, -581635118258575, 7498449700299299, -364983910320491, 8559878404989170, -138222927991087),
    (631204521209698, 221638992885084, 5758186007322313, -2688460328190046, 6456361305837949, -3029431371439104, 7245828901744349, -1246074583292213, 7822537280142648, -938711245656796, 8781924637177254, -494452140222873),
    (2438243949550740, 3015801478156619, 3132221520185576, 2902665414768682, 4639152797180191, 4906770397829763, 5386412553891228, 2922973179919316, 6351489051118329, 3041739405292544, 7064399729563080, 3318992453737286),
    (2863627717963750, 2091265642654994, 3440689645253220, 1879238351994642, 4691743124210469, -2463640593385305, 5187556184539338, 1728077934198697, 5972388867770857, 1894430437414361, 6553969292180187, 2279627933672866),
    (2438243949550740, -3015801478156619, 3132221520185576, -2902665414768682, 4639152797180191, -4906770397829763, 5386412553891228, -2922973179919316, 6351489051118329, -3041739405292544, 7064399729563080, -3318992453737286),
    (2863627717963750, -2091265642654994, 3440689645253220, -1879238351994642, 4691743124210469, 2463640593385305, 5187556184539338, -1728077934198697, 5972388867770857, -1894430437414361, 6553969292180187, -2279627933672866),
    (1387170968632604, -440850859614335, 2284299756899193, -571881138947212, 3043059590087815, -2250205884772481, 6251074677707250, -5893806026235893, 6720840037325049, -2372120046927995, 7321945015894064, -2533563550113801),
    (1283426858540216, 74622995216623, 2035302584892659, 122068537152875, 5009699893571016, 2288442716440202, 5857284670152916, 2847372769188917, 5879834376106827, -1373409189389565, 6473072092097915, -1604423355380635),
    (1387170968632604, 440850859614335, 2284299756899193, 571881138947212, 3043059590087815, 2250205884772481, 6251074677707250, 5893806026235893, 6720840037325049, 2372120046927995, 7321945015894064, 2533563550113801),
    (1283426858540216, -74622995216623, 2035302584892659, -122068537152875, 5009699893571016, -2288442716440202, 5857284670152916, -2847372769188917, 5879834376106827, 1373409189389565, 6473072092097915, 1604423355380635),
    (477998456880331, -64130334682725, 4721061126535633, -1184902602305860, 4832491225578311, -411556241691371, 5192329223744987, -345147910259380, 7016638235685969, 2140351096472328, 7362763237583951, 2190755618363988),
    (549167094620154, 59963718680540, 1202826509644604, -193512418425456, 2745152527095340, 5102055434855873, 6010089019187267, 1815749896793157, 6328880312902186, 1861442926594006, 9311286247440224, 540118475552335),
    (477998456880331, 64130334682725, 4721061126535633, 1184902602305860, 4832491225578311, 411556241691371, 5192329223744987, 345147910259380, 7016638235685969, -2140351096472328, 7362763237583951, -2190755618363988),
    (549167094620154, -59963718680540, 1202826509644604, 193512418425456, 2745152527095340, -5102055434855873, 6010089019187267, -1815749896793157, 6328880312902186, -1861442926594006, 9311286247440224, -540118475552335),
    (2387606986708875, 314626392003694, 4274037822686428, 4762987127170358, 4641857759367057, 3005857212506937, 5223708537919342, -1364498907917652, 5544391061568168, 1575955675768701, 5923916998368406, -2399600721645218),
    (2387606986708875, -314626392003694, 4274037822686428, -4762987127170358, 4641857759367057, -3005857212506937, 5223708537919342, 1364498907917652, 5544391061568168, -1575955675768701, 5923916998368406, 2399600721645218),
    (629269874979460, -532945504927551, 3153178926521756, 3060551657549118, 4027027883477546, 3053999856817556, 7659462337569817, -898593753574014, 8333529955330989, -1317325432732960, 8637814615463325, -4077150894091726),
    (989004809091548, -915135025156452, 1976206611944394, -841831976990276, 7463976396538636, -4105203334551562, 7595655908592089, 1976023086197321, 8315528529972558, 1922319035746631, 8430216341349549, -4102173036887480),
    (629269874979460, 532945504927551, 3153178926521756, -3060551657549118, 4027027883477546, -3053999856817556, 7659462337569817, 898593753574014, 8333529955330989, 1317325432732960, 8637814615463325, 4077150894091726),
    (989004809091548, 915135025156452, 1976206611944394, 841831976990276, 7463976396538636, 4105203334551562, 7595655908592089, -1976023086197321, 8315528529972558, -1922319035746631, 8430216341349549, 4102173036887480),
    (2459661460533651, -3124558786034653, 4203755367775071, -3591250884309777, 4510250716317422, -3269238492101003, 5384521012519695, -2393863614145090, 6516606533330523, -1804306779560829, 6981091923645615, -1755191526433996),
    (2459661460533651, 3124558786034653, 4203755367775071, 3591250884309777, 4510250716317422, 3269238492101003, 5384521012519695, 2393863614145090, 6516606533330523, 1804306779560829, 6981091923645615, 1755191526433996),
    (1632786549279742, -3882635764389810, 2153102708737995, -3518034465592365, 5963883441781489, -3609299927690359, 6654125810498215, -3200592846172154, 7206701354019943, -3311914781815017, 8352973012348014, -1333191117948148),
    (975553978027251, -20371077267127, 3077982020650461, -3750479908381797, 3571773014784442, -3472545119801126, 5783336375953236, -3338695788850266, 6320690823909105, -3458152123604834, 7180302828662617, -3735292788805314),
    (1632786549279742, 3882635764389810, 2153102708737995, 3518034465592365, 5963883441781489, 3609299927690359, 6654125810498215, 3200592846172154, 7206701354019943, 3311914781815017, 8352973012348014, 1333191117948148),
    (975553978027251, 20371077267127, 3077982020650461, 3750479908381797, 3571773014784442, 3472545119801126, 5783336375953236, 3338695788850266, 6320690823909105, 3458152123604834, 7180302828662617, 3735292788805314),
    (450217579067804, 9035584382363, 2106182826540698, 357049479211085, 3287041812018883, 2809615845632010, 5879246094030822, 1859039581030731, 6231531160538347, 1899390863565356, 6882016340391918, 2016574173009612),
    (490415618929209, -66757265090783, 4740932565315852, -1402476583624803, 5396347588013909, 831897744874572, 6563459367577420, 1095791828490054, 6872408618912237, 1144424673540361, 8306476218118163, 374883783108121),
    (450217579067804, -9035584382363, 2106182826540698, -357049479211085, 3287041812018883, -2809615845632010, 5879246094030822, -1859039581030731, 6231531160538347, -1899390863565356, 6882016340391918, -2016574173009612),
    (490415618929209, 66757265090783, 4740932565315852, 1402476583624803, 5396347588013909, -831897744874572, 6563459367577420, -1095791828490054, 6872408618912237, -1144424673540361, 8306476218118163, -374883783108121),
    (1561623541678332, 3555537024933610, 1887782573813033, 2516798855049916, 4057746772541902, -5300132785138981, 6250256863801800, 3275758226851970, 6925047884296183, 2522032324112360, 8167152543592106, 96203219666810),
    (1466150674394392, -846518623749134, 4144211413883760, 5480789534926357, 5873745530712532, 3954782754424501, 7000465153981246, 4532982766447362, 7403180113490944, 3075282234525108, 8256131573314280, 498973082997912),
    (1561623541678332, -3555537024933610, 1887782573813033, -2516798855049916, 4057746772541902, 5300132785138981, 6250256863801800, -3275758226851970, 6925047884296183, -2522032324112360, 8167152543592106, -96203219666810),
    (1466150674394392, 846518623749134, 4144211413883760, -5480789534926357, 5873745530712532, -3954782754424501, 7000465153981246, -4532982766447362, 7403180113490944, -3075282234525108, 8256131573314280, -498973082997912),
    (1499115402099665, -276032561326707, 2807604947944858, -594539741702917, 4006259864516548, -1030071893731907, 4964084197012540, 3556758199191408, 5044192256747956, -1696356994054136, 5458077311364983, -2398471979249148),
    (1443093240415989, -835697432353496, 2753806709832462, -1610685696016194, 3028719929901997, -4650841353117167, 4112539055027562, -2375923133311518, 5414596486439306, -3069342529702920, 6014186855126251, -3712478228343850),
    (1499115402099665, 276032561326707, 2807604947944858, 594539741702917, 4006259864516548, 1030071893731907, 4964084197012540, -3556758199191408, 5044192256747956, 1696356994054136, 5458077311364983, 2398471979249148),
    (1443093240415989, 835697432353496, 2753806709832462, 1610685696016194, 3028719929901997, 4650841353117167, 4112539055027562, 2375923133311518, 5414596486439306, 3069342529702920, 6014186855126251, 3712478228343850),
    (446587965990940, -521359518797362, 3402334702761201, -1822876955913648, 3764748315638626, -1802845093831716, 6021915549348521, -5334738008682782, 8843214208049818, 298721260542945, 9342573112760350, -29703772988105),
    (512426216806001, -106033400353265, 4280806947833328, -1098941493979263, 4802436980790660, -1416116474873428, 5217845919152944, -1144574249219946, 7600736292774789, 2922824839557856, 7993791499697009, 2940825679928219),
    (446587965990940, 521359518797362, 3402334702761201, 1822876955913648, 3764748315638626, 1802845093831716, 6021915549348521, 5334738008682782, 8843214208049818, -298721260542945, 9342573112760350, 29703772988105),
    (512426216806001, 106033400353265, 4280806947833328, 1098941493979263, 4802436980790660, 1416116474873428, 5217845919152944, 1144574249219946, 7600736292774789, -2922824839557856, 7993791499697009, -2940825679928219),
    (729604727823188, 124269266145854, 2692602693178855, 1650071572180401, 4104072837510438, 2974967991173990, 4675104039350524, 3214646120508001, 4970822246656832, 3696059643261830, 6999801315691048, 3383785158182337),
    (729604727823188, -124269266145854, 2692602693178855, -1650071572180401, 4104072837510438, -2974967991173990, 4675104039350524, -3214646120508001, 4970822246656832, -3696059643261830, 6999801315691048, -3383785158182337),
    (951990546861767, 410590516080921, 2346869831965195, 3820768722614750, 4716453119049431, -2767214673155164, 5633790146765801, -3155855280188566, 6173940154987910, -1580068534257068, 7953314242011726, -639928538682790),
    (933396953639328, 791405019782270, 5768447551231717, -3037597691554894, 6214285252799702, -1234030928982046, 6657597888321178, 5755774185467732, 7017336916244047, -698384905119324, 8378007890139691, -294758957539211),
    (951990546861767, -410590516080921, 2346869831965195, -3820768722614750, 4716453119049431, 2767214673155164, 5633790146765801, 3155855280188566, 6173940154987910, 1580068534257068, 7953314242011726, 639928538682790),
    (933396953639328, -791405019782270, 5768447551231717, 3037597691554894, 6214285252799702, 1234030928982046, 6657597888321178, -5755774185467732, 7017336916244047, 698384905119324, 8378007890139691, 294758957539211),
    (1152034890563759, 677697296249322, 2298140839873092, 3493884795526468, 3215639301635876, 4297887819282470, 3319439374632432, 5466751726625236, 3384874541348134, 6893053462071034, 7523824273366627, 5319022913180204),
    (1354522500728655, 439087936042971, 3213066108612544, 3180072384516318, 4246894815028430, 4888379285415748, 4268852733216452, 4032330791809110, 6874065784994257, 4846419797374315, 7642088175927333, 1403489206908013),
    (1152034890563759, -677697296249322, 2298140839873092, -3493884795526468, 3215639301635876, -4297887819282470, 3319439374632432, -5466751726625236, 3384874541348134, -6893053462071034, 7523824273366627, -5319022913180204),
    (1354522500728655, -439087936042971, 3213066108612544, -3180072384516318, 4246894815028430, -4888379285415748, 4268852733216452, -4032330791809110, 6874065784994257, -4846419797374315, 7642088175927333, -1403489206908013),
    (3088983621741610, -1068363733997486, 3511234292729678, -1062454444227796, 5000000000000000, -3330845426662836, 4999999999999999, -1242211315250616, 6488765707270320, -1062454444227795, 6911016378258388, -1068363733997484),
    (3194566050429117, -305732110779284, 3598812323454151, -239865563647248, 5000000000000002, 26743388929204, 5000000000000000, 2768827342158830, 6401187676545851, -239865563647253, 6805433949570885, -305732110779289),
    (944275726425540, 150909168382899, 2632990900241037, 20453706939577, 4812880546883307, -3692113585576924, 5505520834402049, -3893567545646306, 6537897574719026, -4631528376815433, 7495018798426616, -1178051733751918),
    (911887097949264, 154110996999195, 4111584118981336, -3348009619469885, 5374897028840333, -3720780554700714, 6202883726035082, -3936596299645196, 7264954231914963, -4584265914574409, 7903966730348490, -1370100680449770),
    (944275726425540, -150909168382899, 2632990900241037, -20453706939577, 4812880546883307, 3692113585576924, 5505520834402049, 3893567545646306, 6537897574719026, 4631528376815433, 7495018798426616, 1178051733751918),
    (911887097949264, -154110996999195, 4111584118981336, 3348009619469885, 5374897028840333, 3720780554700714, 6202883726035082, 3936596299645196, 7264954231914963, 4584265914574409, 7903966730348490, 1370100680449770),
    (1738501202211679, 828060161017989, 3218706825070426, 1256630651324874, 4086541291928852, 4158386374212104, 4323925941959662, 5130100423943152, 7067838777094400, 4708987666856359, 7462004090951121, 1277150773600654),
    (1526248782718067, 1161681703249880, 2886658370455054, 1818195621883465, 3337867407659688, 4449484595646390, 3833001708480534, 5630742486204083, 4121820678882970, 7228645122533495, 8114395157572105, 4990247736779287),
    (1738501202211679, -828060161017989, 3218706825070426, -1256630651324874, 4086541291928852, -4158386374212104, 4323925941959662, -5130100423943152, 7067838777094400, -4708987666856359, 7462004090951121, -1277150773600654),
    (1526248782718067, -1161681703249880, 2886658370455054, -1818195621883465, 3337867407659688, -4449484595646390, 3833001708480534, -5630742486204083, 4121820678882970, -7228645122533495, 8114395157572105, -4990247736779287),
    (504298503099431, -911873662593239, 3654096832685094, 1425460935923008, 4834709716458129, 7549120862719563, 5820013673479441, 7558260470193068, 6111939140804756, 2784734975392732, 9468499110700474, -829707312743740),
    (1458516352881976, -892559560781616, 2736246421457148, -1804870535858634, 3503894191154480, -3696980801235496, 3844630402625305, -3183719676153226, 5885575782165785, -2584953439636205, 6581640312562865, -2794831850628481),
    (1413173026226567, 60604468988307, 2619885862910526, 57326088034971, 3559761497335727, 7567145569334278, 3586271284123512, -69023194647985, 5349524993075132, -629969828107836, 5842442154918291, -1097613672413295),
    (1458516352881976, 892559560781616, 2736246421457148, 1804870535858634, 3503894191154480, 3696980801235496, 3844630402625305, 3183719676153226, 5885575782165785, 2584953439636205, 6581640312562865, 2794831850628481),
    (1413173026226567, -60604468988307, 2619885862910526, -57326088034971, 3559761497335727, -7567145569334278, 3586271284123512, 69023194647985, 5349524993075132, 629969828107836, 5842442154918291, 1097613672413295),
    (589038819370864, 362476257173454, 4316356654898014, -5410726838026132, 5159352788860571, -5426885231749786, 7751375373700307, -3073279755039448, 8516629992380969, -2886670206257700, 9254018704882812, -2042211162021898),
    (396353313995481, 734436951481653, 1583293624302018, 1035728548580359, 6717434971397863, 3478391357790572, 8013730918132402, 2988795661745404, 8360767141191019, -1859703328384360, 8925323604579161, -1610658633275538),
    (589038819370864, -362476257173454, 4316356654898014, 5410726838026132, 5159352788860571, 5426885231749786, 7751375373700307, 3073279755039448, 8516629992380969, 2886670206257700, 9254018704882812, 2042211162021898),
    (396353313995481, -734436951481653, 1583293624302018, -1035728548580359, 6717434971397863, -3478391357790572, 8013730918132402, -2988795661745404, 8360767141191019, 1859703328384360, 8925323604579161, 1610658633275538),
    (747257361100450, 164528516329415, 3259920358767271, 1789818573876301, 3505522002615578, 1498757007874870, 4041429773362869, 1016473626579389, 4681734552063119, 267144942660241, 4931321427679210, 203914428789348),
    (2630484983045499, 3424552178884654, 2949476407152654, 3156585921888738, 4255906168017488, 1645592521228362, 4563837459344194, 1298622999545634, 5004444672045463, 1040631223163136, 5259980662780087, 905619296418794),
    (747257361100450, -164528516329415, 3259920358767271, -1789818573876301, 3505522002615578, -1498757007874870, 4041429773362869, -1016473626579389, 4681734552063119, -267144942660241, 4931321427679210, -203914428789348),
    (2630484983045499, -3424552178884654, 2949476407152654, -3156585921888738, 4255906168017488, -1645592521228362, 4563837459344194, -1298622999545634, 5004444672045463, -1040631223163136, 5259980662780087, -905619296418794),
    (682871108006264, -174215537941979, 5394557987328527, 3433697397008273, 6438102858874721, 3410450379560870, 7151386224337078, 946846186599492, 7735301168677814, 752051712699106, 8736633487146555, 416069999105852),
    (613974863471280, -243673064617835, 1345031438816064, -2215334448503026, 5999073343152699, -3752002564218092, 6793816005459764, 383353131170843, 7376404167451139, 203826126615326, 8503914883326453, 43731104291830),
    (682871108006264, 174215537941979, 5394557987328527, -3433697397008273, 6438102858874721, -3410450379560870, 7151386224337078, -946846186599492, 7735301168677814, -752051712699106, 8736633487146555, -416069999105852),
    (613974863471280, 243673064617835, 1345031438816064, 2215334448503026, 5999073343152699, 3752002564218092, 6793816005459764, -383353131170843, 7376404167451139, -203826126615326, 8503914883326453, -43731104291830),
    (554801122026824, -389334194153998, 1745689282563281, -616149497876602, 4337028774501450, -4080756126366506, 6093738516708802, 1684476549505198, 6621297740911669, 1492326185829615, 7500916527813493, 1565706943952174),
    (664644510322998, -259371390099355, 5151358908250430, 3310703909964552, 6072091482604565, 3769606017475737, 6940581406394484, 2343689009033479, 7516403855258295, 2045264992026262, 8335449497970306, 1935621562019870),
    (554801122026824, 389334194153998, 1745689282563281, 616149497876602, 4337028774501450, 4080756126366506, 6093738516708802, -1684476549505198, 6621297740911669, -1492326185829615, 7500916527813493, -1565706943952174),
    (664644510322998, 259371390099355, 5151358908250430, -3310703909964552, 6072091482604565, -3769606017475737, 6940581406394484, -2343689009033479, 7516403855258295, -2045264992026262, 8335449497970306, -1935621562019870),
    (242299431239907, 0, 4540747121952080, 0, 5575812505113269, -1300471859344653, 5575812505113269, 1300471859344653, 9109826460997504, 0, 9327106177945606, 0),
    (418593428380443, 0, 1291976347209730, 0, 3092246901092964, -2256458495638350, 3092246901092964, 2256458495638349, 4245031742261372, 0, 4457503359336354, 0),
    (466206505035676, 0, 4348404155898942, -1572678075585938, 4348404155898942, 1572678075585938, 4404169551016616, 0, 4935764379729492, 0, 5156546922762277, 0),
    (1757105762669494, -1020757751183977, 3280449702728982, -3324367459697876, 3719792767000744, -2961819276865420, 5072909843914681, -2374588714861586, 5955782146629901, -2426347593946354, 6617171230364015, -2632284064105077),
    (2736012325848612, 3084035393083061, 3393397971650734, 3000572927224719, 4233380087709760, 3071975472525276, 5485076494255027, 3716468869379297, 6106841312483953, 4131549196804068, 6892692123460953, 4714928008144816),
    (1757105762669494, 1020757751183977, 3280449702728982, 3324367459697876, 3719792767000744, 2961819276865420, 5072909843914681, 2374588714861586, 5955782146629901, 2426347593946354, 6617171230364015, 2632284064105077),
    (2736012325848612, -3084035393083061, 3393397971650734, -3000572927224719, 4233380087709760, -3071975472525276, 5485076494255027, -3716468869379297, 6106841312483953, -4131549196804068, 6892692123460953, -4714928008144816),
    (259464839731684, 47182836543838, 5855126284635531, -65829354052381, 6568594970003927, -1919973260456412, 6818570371912791, -1943699801217392, 9147223511815670, -158050144298739, 9403151150287674, -108479659594575),
    (296813438941643, 112027167039985, 786144313076155, 96038710667734, 4620371894085142, -1051726414944864, 9156344890484510, -144144446813504, 9401434201059902, -98753062990170, 9622010296288522, 2614882736996946),
    (259464839731684, -47182836543838, 5855126284635531, 65829354052381, 6568594970003927, 1919973260456412, 6818570371912791, 1943699801217392, 9147223511815670, 158050144298739, 9403151150287674, 108479659594575),
    (296813438941643, -112027167039985, 786144313076155, -96038710667734, 4620371894085142, 1051726414944864, 9156344890484510, 144144446813504, 9401434201059902, 98753062990170, 9622010296288522, -2614882736996946),
    (544169369472623, 682956166748499, 808182226770145, -2203665801199036, 1867642889381257, -4540625452248023, 2822425705611904, -4743688974131476, 9067746271021054, 810797021431140, 9275796562375758, 1869343868757995),
    (595007727437425, -630130875805391, 5209098014208677, 8011399662540247, 5986511570419785, 7677775148192074, 6204186100664000, 982485733042559, 6858105795711970, 529350415348808, 8228267079096030, -1492178747047746),
    (544169369472623, -682956166748499, 808182226770145, 2203665801199036, 1867642889381257, 4540625452248023, 2822425705611904, 4743688974131476, 9067746271021054, -810797021431140, 9275796562375758, -1869343868757995),
    (595007727437425, 630130875805391, 5209098014208677, -8011399662540247, 5986511570419785, -7677775148192074, 6204186100664000, -982485733042559, 6858105795711970, -529350415348808, 8228267079096030, 1492178747047746),
    (1229670259850399, -150509204226384, 1949362625939952, -235107902117464, 3301157070542696, -4353204335466420, 4807882731643388, -1263724903601340, 6057661111583520, 395702069224053, 6594333034949298, 496457092931569),
    (1326904741348382, 264861564839172, 2119741187705656, 330017561293539, 3760920263474140, 3851660326364854, 4496898979824982, 2828921603421819, 6435850680761724, 1437986128706746, 6972270118934242, 1467204065112672),
    (1229670259850399, 150509204226384, 1949362625939952, 235107902117464, 3301157070542696, 4353204335466420, 4807882731643388, 1263724903601340, 6057661111583520, -395702069224053, 6594333034949298, -496457092931569),
    (1326904741348382, -264861564839172, 2119741187705656, -330017561293539, 3760920263474140, -3851660326364854, 4496898979824982, -2828921603421819, 6435850680761724, -1437986128706746, 6972270118934242, -1467204065112672),
    (282180003126343, -2059208280825531, 883617674632173, -1248204981856935, 6957522243093496, 4156472213215558, 8021139904719062, 3758088441846118, 8097317126796639, -1201805453310027, 8715303396475711, -596136169894714),
    (753677790552028, 355811631385285, 4348072349743722, -6460382338320696, 5166172428337195, -6411477397089673, 6680182054803877, -1697246007640954, 7392743355375025, -1380422006303393, 8905233998592466, -1858606244072589),
    (282180003126343, 2059208280825531, 883617674632173, 1248204981856935, 6957522243093496, -4156472213215558, 8021139904719062, -3758088441846118, 8097317126796639, 1201805453310027, 8715303396475711, 596136169894714),
    (753677790552028, -355811631385285, 4348072349743722, 6460382338320696, 5166172428337195, 6411477397089673, 6680182054803877, 1697246007640954, 7392743355375025, 1380422006303393, 8905233998592466, 1858606244072589),
    (394885773251565, -97812654547217, 3169424637314918, -4487834637959353, 3559721004042868, -4630474441986879, 4538125674707367, -4684947326098607, 8753079991111922, 192166764030204, 9127273826214002, 108845180141858),
    (99783057527617, 1083146717579346, 420803400599228, -104008815043135, 8140306335652236, 2697366860314086, 8817033127683598, 473677784845525, 8826852772883663, 1460392475420401, 9203422965474884, 357574888881678),
    (394885773251565, 97812654547217, 3169424637314918, 4487834637959353, 3559721004042868, 4630474441986879, 4538125674707367, 4684947326098607, 8753079991111922, -192166764030204, 9127273826214002, -108845180141858),
    (99783057527617, -1083146717579346, 420803400599228, 104008815043135, 8140306335652236, -2697366860314086, 8817033127683598, -473677784845525, 8826852772883663, -1460392475420401, 9203422965474884, -357574888881678),
    (1604614363108758, 3754783019215434, 2139204917282771, 3442400365252385, 4758927188098253, 1747281107401945, 5262352306973065, 1449785271396714, 6206474408956018, 471275424525854, 6724449353577215, 326603345668371),
    (899031080404052, 70016761970490, 3641375179702786, 2312753960522796, 4105624757901630, 1994444208318248, 5660675822582673, -7078191176606, 6308232202878649, -67798017571946, 6858376568312046, -180133471619130),
    (1604614363108758, -3754783019215434, 2139204917282771, -3442400365252385, 4758927188098253, -1747281107401945, 5262352306973065, -1449785271396714, 6206474408956018, -471275424525854, 6724449353577215, -326603345668371),
    (899031080404052, -70016761970490, 3641375179702786, -2312753960522796, 4105624757901630, -1994444208318248, 5660675822582673, 7078191176606, 6308232202878649, 67798017571946, 6858376568312046, 180133471619130),
    (527899671893070, -858809300257826, 3610983247699270, 1933945139512451, 4520929286814377, 7364606186490001, 5479070713185609, 7364606186490001, 6389016752300731, 1933945139512439, 9472100328106930, -858809300257827),
    (2145061162087250, -4152725985061767, 4300139332996340, -4900589310103178, 4657460778900815, -4398282370057408, 5786459255173834, -3413622060524832, 6743284115012061, -3279988625512654, 7506727634813055, -3358126671148497),
    (2145061162087250, 4152725985061767, 4300139332996340, 4900589310103178, 4657460778900815, 4398282370057408, 5786459255173834, 3413622060524832, 6743284115012061, 3279988625512654, 7506727634813055, 3358126671148497),
    (2656310644890604, -1990771104834629, 3259649735309976, 5497419044361599, 3337980240376650, -1530135437010128, 4216443592290195, -1405302299860381, 5962056704862665, -1415438830318190, 6541311687727328, -1778178726505383),
    (2139066641963470, -3738489505689730, 3295343081169822, -3531630486373880, 4716540313615101, -4952005632609928, 4961416334904855, -4315030626253976, 6725745635634695, -3256889123301364, 7478905987469900, -3324457411003410),
    (2656310644890604, 1990771104834629, 3259649735309976, -5497419044361599, 3337980240376650, 1530135437010128, 4216443592290195, 1405302299860381, 5962056704862665, 1415438830318190, 6541311687727328, 1778178726505383),
    (2139066641963470, 3738489505689730, 3295343081169822, 3531630486373880, 4716540313615101, 4952005632609928, 4961416334904855, 4315030626253976, 6725745635634695, 3256889123301364, 7478905987469900, 3324457411003410),
    (1045578277657896, 197777088644359, 3119076806470480, 4126519111416263, 4008400988514230, -2004913975001169, 5061389833168249, -2077520967754147, 5606110541994356, -2897097592566436, 7687147675726810, -632926728861352),
    (1317902762822492, -249080451072350, 2758535029097677, -5404882521929856, 3986321187233996, -4012299519138930, 5054966108323845, -4148257641402393, 6108785412194954, -4843481939820226, 7300297610610293, -5673792177438338),
    (1045578277657896, -197777088644359, 3119076806470480, -4126519111416263, 4008400988514230, 2004913975001169, 5061389833168249, 2077520967754147, 5606110541994356, 2897097592566436, 7687147675726810, 632926728861352),
    (1317902762822492, 249080451072350, 2758535029097677, 5404882521929856, 3986321187233996, 4012299519138930, 5054966108323845, 4148257641402393, 6108785412194954, 4843481939820226, 7300297610610293, 5673792177438338),
    (934120182882041, -199792738253633, 2559058451086444, -161306072096864, 5353111252768348, 2741797186144950, 5875953259400690, 3047340787116975, 6599337253313813, 1552409986913986, 8171809219101640, 691001522389703),
    (853191017135375, 98654627975238, 3206441046750942, 3605919372129404, 4282354946465187, 4122440456176430, 5057099241622789, 4383672498332394, 5964115964737414, 5014870276644759, 6973717602751901, 5852784624282603),
    (934120182882041, 199792738253633, 2559058451086444, 161306072096864, 5353111252768348, -2741797186144950, 5875953259400690, -3047340787116975, 6599337253313813, -1552409986913986, 8171809219101640, -691001522389703),
    (853191017135375, -98654627975238, 3206441046750942, -3605919372129404, 4282354946465187, -4122440456176430, 5057099241622789, -4383672498332394, 5964115964737414, -5014870276644759, 6973717602751901, -5852784624282603),
    (655293836375681, 269491355888317, 5616547611587320, -2769498354976361, 6427314013477390, -3171887516766936, 7173422858387809, -1537997620424712, 7714654812888079, -1259784002704899, 8869630351923902, -369128942733984),
    (560420658942620, 435673769370110, 1827338680199978, 729017408125476, 4706931144255541, 5135294563700000, 6713195161272389, -853694087285619, 7227437154057252, -661960302218885, 8665169824790392, -20191705656180),
    (655293836375681, -269491355888317, 5616547611587320, 2769498354976361, 6427314013477390, 3171887516766936, 7173422858387809, 1537997620424712, 7714654812888079, 1259784002704899, 8869630351923902, 369128942733984),
    (560420658942620, -435673769370110, 1827338680199978, -729017408125476, 4706931144255541, -5135294563700000, 6713195161272389, 853694087285619, 7227437154057252, 661960302218885, 8665169824790392, 20191705656180),
    (2642233339349454, 297119963284886, 3098159653029874, 312065910232613, 3843865336257800, 355086646092315, 5035275398610308, 505790435108525, 5548918119697708, 559057415175645, 5958536720974741, 640458653080830),
    (2676396940994099, 304138894291336, 3103296747164022, 316871232366765, 4306187787952020, 428496006994716, 5052350333380323, 501697465503408, 5606104610719982, 560197641645603, 6014332394010736, 640925043830535),
    (2642233339349454, -297119963284886, 3098159653029874, -312065910232613, 3843865336257800, -355086646092315, 5035275398610308, -505790435108525, 5548918119697708, -559057415175645, 5958536720974741, -640458653080830),
    (2676396940994099, -304138894291336, 3103296747164022, -316871232366765, 4306187787952020, -428496006994716, 5052350333380323, -501697465503408, 5606104610719982, -560197641645603, 6014332394010736, -640925043830535),
    (846789399178705, -51884851415018, 1912531099331792, -95273403427973, 4514743262708396, -2902027860430922, 5202106607254291, -3099874334004686, 5657250517246851, -3454773460083440, 7475658623575111, -2875080805585209),
    (748223588901994, 1263052503770, 3434288053845701, -1845750385259172, 4167969093348287, -1881256533345662, 5391150294831186, -3260397523261986, 5816984079098331, -3501432729770459, 7470868643396483, -2912409539844586),
    (846789399178705, 51884851415018, 1912531099331792, 95273403427973, 4514743262708396, 2902027860430922, 5202106607254291, 3099874334004686, 5657250517246851, 3454773460083440, 7475658623575111, 2875080805585209),
    (748223588901994, -1263052503770, 3434288053845701, 1845750385259172, 4167969093348287, 1881256533345662, 5391150294831186, 3260397523261986, 5816984079098331, 3501432729770459, 7470868643396483, 2912409539844586),
    (758573103832654, 37918068107493, 3375139086360145, -1682240565438263, 5218838213751424, -3427179308880402, 5784145077206674, -3644608375969939, 6611713249094769, -4249719704898255, 7771449895784651, -1191319046353326),
    (758573103832654, -37918068107493, 3375139086360145, 1682240565438263, 5218838213751424, 3427179308880402, 5784145077206674, 3644608375969939, 6611713249094769, 4249719704898255, 7771449895784651, 1191319046353326),
    (125274544247183, -1014648978119184, 411852353435018, 183525175453774, 8805715866675404, -3101849248678728, 8816512111075631, -1748298301284050, 8890778113327532, -919493138627140, 9240373150495832, -763456303422477),
    (381279440786500, 157971504440524, 2682693464454754, 4422126777879114, 3055134857500586, 4580085988162860, 3832730273170230, 5247819110298232, 8574714215687654, -665464903123386, 8930049045650517, -551649290806930),
    (125274544247183, 1014648978119184, 411852353435018, -183525175453774, 8805715866675404, 3101849248678728, 8816512111075631, 1748298301284050, 8890778113327532, 919493138627140, 9240373150495832, 763456303422477),
    (381279440786500, -157971504440524, 2682693464454754, -4422126777879114, 3055134857500586, -4580085988162860, 3832730273170230, -5247819110298232, 8574714215687654, 665464903123386, 8930049045650517, 551649290806930),
    (1135107267564203, 1537140089079807, 1997047361045204, 5450271372636060, 2036289590966730, 3031262559857632, 2431183905883430, 4767401668978062, 4245834869422616, 6764082880030126, 7304898496457680, 5493486197222457),
    (1135107267564203, -1537140089079807, 1997047361045204, -5450271372636060, 2036289590966730, -3031262559857632, 2431183905883430, -4767401668978062, 4245834869422616, -6764082880030126, 7304898496457680, -5493486197222457),
    (1072172727309475, 103433880115125, 3179143209138514, -4035176793335426, 3691593318376623, -3725180645227959, 6028546348331534, -3931671583381518, 6506044742289527, -4117874524678296, 8083736193718168, -3272442939481088),
    (1295122745447308, -4000793213865950, 1856461599256351, -3660608271159284, 5651259513575509, -4765159780952217, 6424669842284260, -4393053722661466, 7011638041903978, -4590175020407145, 8496238382144619, -3434576126484693),
    (1072172727309475, -103433880115125, 3179143209138514, 4035176793335426, 3691593318376623, 3725180645227959, 6028546348331534, 3931671583381518, 6506044742289527, 4117874524678296, 8083736193718168, 3272442939481088),
    (1295122745447308, 4000793213865950, 1856461599256351, 3660608271159284, 5651259513575509, 4765159780952217, 6424669842284260, 4393053722661466, 7011638041903978, 4590175020407145, 8496238382144619, 3434576126484693),
    (457501791937253, 44770362126395, 4701409982930163, 992952123838449, 5481937487644578, -1063133896207091, 6144297659874445, -1140359843310746, 6498830540989332, -1166328681378720, 7070488718666748, -1273098165950102),
    (488123055175308, 25569968535949, 1529169925956590, 16193520861738, 3439509279373983, -2658159635288066, 6219410764299248, -1404190706944220, 6525568142066649, -1434190216698357, 8109764491253139, -571258337359156),
    (457501791937253, -44770362126395, 4701409982930163, -992952123838449, 5481937487644578, 1063133896207091, 6144297659874445, 1140359843310746, 6498830540989332, 1166328681378720, 7070488718666748, 1273098165950102),
    (488123055175308, -25569968535949, 1529169925956590, -16193520861738, 3439509279373983, 2658159635288066, 6219410764299248, 1404190706944220, 6525568142066649, 1434190216698357, 8109764491253139, 571258337359156),
    (1124929988168361, -203302569491157, 3423171628079791, -4118472916749809, 4631155662146330, -707531750617736, 5368844337853673, -707531750617736, 6576828371920210, -4118472916749811, 8875070011831638, -203302569491157),
    (1451645241334917, -421526131157612, 2738259668910004, -786337590248856, 3793407429504372, -1764834185760028, 4030878353247386, 5535495053554734, 4254035157137628, -3020336548348038, 4783639520693099, -4436132227124472),
    (2002917018779534, -1424485063483531, 3313420215015286, -4714997917440626, 3977576436962454, -3870260539102733, 6022423563037549, -3870260539102732, 6686579784984719, -4714997917440625, 7997082981220468, -1424485063483530),
    (1156627027464309, 154761540121022, 1826746747322607, 214207441740707, 4063306822144012, 1199054595317016, 4477665335070532, 3522413872457780, 6126637981400720, 401203214559649, 6593841596174612, 380833576317336),
    (1156627027464308, -154761540121022, 1826746747322606, -214207441740707, 4063306822144010, -1199054595317014, 4477665335070529, -3522413872457776, 6126637981400717, -401203214559649, 6593841596174608, -380833576317336),
    (349778777202508, -125362756710355, 3200071209637585, -9007049317743, 3499137897289498, -51093524731765, 3687064396120888, -1506470759777238, 8725372205284772, 1218109586477712, 9019724533895788, 1176796496524369),
    (442710883633833, -153463094425474, 2745697313799132, -1748336274412731, 3022349559698108, -1785354012453546, 4204141387184942, -3022685710777026, 9091932175229406, 205890871849413, 9478105338086502, 93691092556225),
    (349778777202508, 125362756710355, 3200071209637585, 9007049317743, 3499137897289498, 51093524731765, 3687064396120888, 1506470759777238, 8725372205284772, -1218109586477712, 9019724533895788, -1176796496524369),
    (442710883633833, 153463094425474, 2745697313799132, 1748336274412731, 3022349559698108, 1785354012453546, 4204141387184942, 3022685710777026, 9091932175229406, -205890871849413, 9478105338086502, -93691092556225),
    (576897149229389, -167934415104555, 4494285672475676, 2999922898758683, 5304698173843181, 3027441212473274, 6934394041007397, 3010343576975756, 7384724900080449, 3036823912069776, 8509795764855864, 2187035225059802),
    (609466012418411, -222312745642980, 1544608477993902, -292322197997514, 4729966415558234, 178143543080970, 6068620744757052, 2913629607863042, 6487374595672878, 2957452479965722, 7746145539957245, 2325209524352426),
    (576897149229389, 167934415104555, 4494285672475676, -2999922898758683, 5304698173843181, -3027441212473274, 6934394041007397, -3010343576975756, 7384724900080449, -3036823912069776, 8509795764855864, -2187035225059802),
    (609466012418411, 222312745642980, 1544608477993902, 292322197997514, 4729966415558234, -178143543080970, 6068620744757052, -2913629607863042, 6487374595672878, -2957452479965722, 7746145539957245, -2325209524352426),
    (1194092303713142, -706755692585537, 4529428633198533, 341890133092596, 4999999999999999, -6966925886104930, 5000000000000000, -4348881660226258, 5470571366801465, 341890133092596, 8805907696286858, -706755692585537),
    (1460384821969109, -94661605637061, 3851048896341655, -2859468608154918, 5000000000000000, -5715441768755536, 5000000000000000, -3680492896570404, 6148951103658346, -2859468608154917, 8539615178030892, -94661605637062),
    (425570137117871, 144471915674377, 1315770921713784, 444463794698712, 1785715040083746, 2534418749910090, 4263881089724388, 3239371889791129, 4397053255519456, 1108435867806837, 4627739765557848, 1158719595817596),
    (483851081111467, -17978882988197, 3996416795591267, -2208466926633784, 4511594794438741, -434897882030583, 5063754652871315, -313138697825654, 5297866573993266, -248264644424457, 5390232740188909, -2200225057209468),
    (425570137117871, -144471915674377, 1315770921713784, -444463794698712, 1785715040083746, -2534418749910090, 4263881089724388, -3239371889791129, 4397053255519456, -1108435867806837, 4627739765557848, -1158719595817596),
    (483851081111467, 17978882988197, 3996416795591267, 2208466926633784, 4511594794438741, 434897882030583, 5063754652871315, 313138697825654, 5297866573993266, 248264644424457, 5390232740188909, 2200225057209468),
    (673905168546845, 391341506788880, 3965854221777720, -890430378366354, 4638901748692743, -697455440527738, 7610657876616871, -1444777628256098, 8175720194549837, -1408723428260238, 8389991380070296, 3943416900292862),
    (878452902198822, 155134852968214, 1805703996351922, 276483029688275, 5205120134998803, -3234938674481695, 5740683132211124, -3442294761442874, 7107896007397621, -1862917731316750, 7947657607314356, -1842664713657474),
    (673905168546845, -391341506788880, 3965854221777720, 890430378366354, 4638901748692743, 697455440527738, 7610657876616871, 1444777628256098, 8175720194549837, 1408723428260238, 8389991380070296, -3943416900292862),
    (878452902198822, -155134852968214, 1805703996351922, -276483029688275, 5205120134998803, 3234938674481695, 5740683132211124, 3442294761442874, 7107896007397621, 1862917731316750, 7947657607314356, 1842664713657474),
    (3563962667841326, -4017458510711361, 4147978640262452, -2988282941275919, 4737680599876026, -2157787384689144, 5350263108459362, 565698152243534, 5495646073277348, -1075621169101598, 5790110215670499, 1121337760080670),
    (2021305754212931, -32693676806710, 4143839689555384, -2358066692449169, 4371277873032156, 627351547130056, 4523277381666661, -1678567044924428, 5441179113739667, 1461951518844195, 5969771758022090, 2052872948833381),
    (3563962667841326, 4017458510711361, 4147978640262452, 2988282941275919, 4737680599876026, 2157787384689144, 5350263108459362, -565698152243534, 5495646073277348, 1075621169101598, 5790110215670499, -1121337760080670),
    (2021305754212931, 32693676806710, 4143839689555384, 2358066692449169, 4371277873032156, -627351547130056, 4523277381666661, 1678567044924428, 5441179113739667, -1461951518844195, 5969771758022090, -2052872948833381),
    (776822154386282, 133638191026574, 3172614571191722, 2307113403766164, 4108874162783234, 2698098752395010, 4812342070815216, 2909498312003526, 5402300012157563, 3417091680557933, 6108196190731735, 4040522225961022),
    (906963517889542, 2681870057902, 2334862955511066, 255049626349959, 4633128498265444, 2132905219713209, 5303845147170972, 2291855877483356, 5727040185861361, 2756608006940846, 7879870134297474, 736377124708542),
    (776822154386282, -133638191026574, 3172614571191722, -2307113403766164, 4108874162783234, -2698098752395010, 4812342070815216, -2909498312003526, 5402300012157563, -3417091680557933, 6108196190731735, -4040522225961022),
    (906963517889542, -2681870057902, 2334862955511066, -255049626349959, 4633128498265444, -2132905219713209, 5303845147170972, -2291855877483356, 5727040185861361, -2756608006940846, 7879870134297474, -736377124708542),
    (1368797063029190, -547414291651225, 2319024643014174, -744136949367769, 3799490633114580, -2896622958466532, 4695049162319982, -3694114591037352, 5107561189057220, -4271481232175538, 7382185222611918, -3609320867418690),
    (1340495527649702, -515867125335986, 2344756389295216, -760697615317119, 3747305966807376, -1358114898861594, 4445543224803834, -3600576255709596, 4838003228323262, -4097728897236832, 7028700113080347, -3629531491443388),
    (1368797063029190, 547414291651225, 2319024643014174, 744136949367769, 3799490633114580, 2896622958466532, 4695049162319982, 3694114591037352, 5107561189057220, 4271481232175538, 7382185222611918, 3609320867418690),
    (1340495527649702, 515867125335986, 2344756389295216, 760697615317119, 3747305966807376, 1358114898861594, 4445543224803834, 3600576255709596, 4838003228323262, 4097728897236832, 7028700113080347, 3629531491443388),
    (1282081233403109, 839853362145948, 2389600818285201, 1593502631532519, 3415635081465001, 2211430474021198, 3944886369751452, 3730318169058204, 4100136835320706, 4390346156908793, 6712510472245826, 4206435891790430),
    (1282081233403109, -839853362145948, 2389600818285201, -1593502631532519, 3415635081465001, -2211430474021198, 3944886369751452, -3730318169058204, 4100136835320706, -4390346156908793, 6712510472245826, -4206435891790430),
    (1940304155823538, -1540902013262849, 2914520876023104, -5708141805901422, 3734718390736594, -4764576118385170, 4413266475522896, -4169344256677040, 6428916294061633, -3405120200479822, 7160248144074799, -3548543140256618),
    (1940304155823538, 1540902013262849, 2914520876023104, 5708141805901422, 3734718390736594, 4764576118385170, 4413266475522896, 4169344256677040, 6428916294061633, 3405120200479822, 7160248144074799, 3548543140256618),
    (482428125248934, 53141823815365, 3017656808373022, 4207599996244806, 3466157319066337, 692334154685233, 4115125684584691, 763386318126850, 4535912849493137, 812974173812702, 4799352092196031, 762315684853728),
    (504582247394789, -121747263434457, 1396313060880525, -353402023054297, 3081931498692754, -2167811950506534, 3330927635543220, -1680359823644628, 4207472140533048, -535699779202811, 4429824322737418, -536831370472393),
    (482428125248934, -53141823815365, 3017656808373022, -4207599996244806, 3466157319066337, -692334154685233, 4115125684584691, -763386318126850, 4535912849493137, -812974173812702, 4799352092196031, -762315684853728),
    (504582247394789, 121747263434457, 1396313060880525, 353402023054297, 3081931498692754, 2167811950506534, 3330927635543220, 1680359823644628, 4207472140533048, 535699779202811, 4429824322737418, 536831370472393),
    (1329307858344077, -60245528595335, 4433581538358784, -3254250107993240, 5306962131894383, -4070703595792348, 5823518826847154, -5626662064787346, 6445256322874127, -1961854312676731, 8159001525345621, -951717094143590),
    (1236108072067071, -361423120291482, 3314357877564845, -4072746856534696, 4259815702902268, -4761635917002845, 5120548029268598, -6217812390668099, 5856488748595087, -7998279222300249, 7465491785818624, -1504474399644318),
    (1329307858344077, 60245528595335, 4433581538358784, 3254250107993240, 5306962131894383, 4070703595792348, 5823518826847154, 5626662064787346, 6445256322874127, 1961854312676731, 8159001525345621, 951717094143590),
    (1236108072067071, 361423120291482, 3314357877564845, 4072746856534696, 4259815702902268, 4761635917002845, 5120548029268598, 6217812390668099, 5856488748595087, 7998279222300249, 7465491785818624, 1504474399644318),
    (459687633988728, 94110796329392, 3769625798799836, 351185171935425, 4000611566352767, 280070186133879, 4594641396458862, -1813999853106874, 7915866662430542, -2106734860249528, 8196763891362350, -2119113216649364),
    (459687633988728, -94110796329392, 3769625798799836, -351185171935425, 4000611566352767, -280070186133879, 4594641396458862, 1813999853106874, 7915866662430542, 2106734860249528, 8196763891362350, 2119113216649364),
    (326962999099687, 149873988789603, 1202325739861346, -3981376763553884, 1606317570168726, -3972288813357440, 3808932095150790, -1277731995160152, 9149717505722148, -666779093397196, 9540574856415282, -620984104542098),
    (326962999099687, -149873988789603, 1202325739861346, 3981376763553884, 1606317570168726, 3972288813357440, 3808932095150790, 1277731995160152, 9149717505722148, 666779093397196, 9540574856415282, 620984104542098),
    (992047314738668, -33835688208365, 2536575171442057, 247214010790692, 4427706946770351, 2209041304720906, 5076951909756391, 2340989680156348, 5509316194620684, 3090492399437108, 8433711975984848, -71924662025475),
    (924685693349270, 196098124287609, 3065958182649447, 2830365662481532, 4016356060621728, 3389365410893950, 4575545225358053, 3771039461354112, 6652722286741648, 4153306797022911, 7168761929098836, 4841134853135747),
    (992047314738668, 33835688208365, 2536575171442057, -247214010790692, 4427706946770351, -2209041304720906, 5076951909756391, -2340989680156348, 5509316194620684, -3090492399437108, 8433711975984848, 71924662025475),
    (924685693349270, -196098124287609, 3065958182649447, -2830365662481532, 4016356060621728, -3389365410893950, 4575545225358053, -3771039461354112, 6652722286741648, -4153306797022911, 7168761929098836, -4841134853135747),
    (563196630306682, 39616782204850, 3476374494909202, 692790736800540, 4345366938721531, 2743952753757186, 5006145047115240, 66813705394146, 5450168567344851, 40008797628429, 5889194282766498, -66555790994148),
    (553697621718114, -86096972542053, 2454051222200486, -1054777018834624, 3842686916736065, -3326676041196270, 4925380692590772, -903552400838312, 5372411514474706, -946897034586521, 5835427958642931, -989242585537351),
    (563196630306682, -39616782204850, 3476374494909202, -692790736800540, 4345366938721531, -2743952753757186, 5006145047115240, -66813705394146, 5450168567344851, -40008797628429, 5889194282766498, 66555790994148),
    (553697621718114, 86096972542053, 2454051222200486, 1054777018834624, 3842686916736065, 3326676041196270, 4925380692590772, 903552400838312, 5372411514474706, 946897034586521, 5835427958642931, 989242585537351),
    (1093055094551226, 1536532861077488, 1913245065350126, 5446660598305105, 1973429790540256, 3014131101484224, 2406893398985641, 4810958961613819, 4636932886381188, 5885060747476923, 6165969751924727, 7248596443226294),
    (1093055094551226, -1536532861077488, 1913245065350126, -5446660598305105, 1973429790540256, -3014131101484224, 2406893398985641, -4810958961613819, 4636932886381188, -5885060747476923, 6165969751924727, -7248596443226294),
    (301853420449272, 6145827327720, 1057295490179097, 2876124291834958, 1377570563114264, 3014793176436265, 2151386779107981, 3270224064071176, 9031098724140768, 160133309542995, 9351447466737214, 246353878536724),
    (301853420449272, -6145827327720, 1057295490179097, -2876124291834958, 1377570563114264, -3014793176436265, 2151386779107981, -3270224064071176, 9031098724140768, -160133309542995, 9351447466737214, -246353878536724),
    (1753223324396299, -793951718536225, 3438304853225867, -2664693561654886, 3810821919030193, -2364323844198891, 4632631535703632, -1962234378639208, 6134167772094786, -1485389160801164, 6621822438893656, -1513215269453212),
    (2874629584741548, 1834639882708788, 3359368328501864, 1885511035477042, 4220717936124590, 2068944573637948, 5396130225321214, 2988801361233204, 5863429029336509, 3292017549765207, 6496330771838769, 3786538955986702),
    (1753223324396299, 793951718536225, 3438304853225867, 2664693561654886, 3810821919030193, 2364323844198891, 4632631535703632, 1962234378639208, 6134167772094786, 1485389160801164, 6621822438893656, 1513215269453212),
    (2874629584741548, -1834639882708788, 3359368328501864, -1885511035477042, 4220717936124590, -2068944573637948, 5396130225321214, -2988801361233204, 5863429029336509, -3292017549765207, 6496330771838769, -3786538955986702),
    (238595993830129, 0, 4584413436144599, 0, 5635217351234276, -1287831122744673, 5635217351234276, 1287831122744673, 9237464530508104, 0, 9461676058876496, 0),
    (1808333491574035, -1000923061803744, 3629633102338833, -3391364982744700, 3998330286209122, -2924270053543063, 4833676565403026, -2572158816164819, 6335348505250897, -2350415263031730, 6984581725974758, -2451181883021528),
    (2310829190411297, 2823907409736510, 2923601261240116, 2845709107815066, 4271273290706467, 3268984632815332, 5056320475309857, 3638017778703818, 5613984102651617, 4224238754563890, 6300628741427372, 4921806156705262),
    (1808333491574035, 1000923061803744, 3629633102338833, 3391364982744700, 3998330286209122, 2924270053543063, 4833676565403026, 2572158816164819, 6335348505250897, 2350415263031730, 6984581725974758, 2451181883021528),
    (2310829190411297, -2823907409736510, 2923601261240116, -2845709107815066, 4271273290706467, -3268984632815332, 5056320475309857, -3638017778703818, 5613984102651617, -4224238754563890, 6300628741427372, -4921806156705262),
    (1074544463494044, -1228813923486588, 2002262465430975, -2328681888644430, 2915479249570150, -3418925999463914, 3200783566940148, -4812195019610456, 3484599355040748, -6222804402226046, 3778006292845491, -7828588270443764),
    (1809271207133574, -664995157037690, 3469227320839856, -1368984804331258, 5000000000000001, -3711779900520575, 5000000000000001, -2918763278592892, 6530772679160145, -1368984804331258, 8190728792866427, -664995157037690),
    (1035548881712418, 77973803537200, 2752246618202818, -290301519208979, 4328618786701997, -3796775314585847, 4851632275458257, -4253215466823399, 5995416535663668, -2985370539849891, 7499123241101828, -3360556195269062),
    (891138822623292, 440750027998672, 4563758024777493, -1890937149069672, 5895966967631322, -1848120840927862, 6851166872941318, -1693346253614591, 7741978911699262, -2148007149231044, 8296643728926146, 5080168186944788),
    (1035548881712418, -77973803537200, 2752246618202818, 290301519208979, 4328618786701997, 3796775314585847, 4851632275458257, 4253215466823399, 5995416535663668, 2985370539849891, 7499123241101828, 3360556195269062),
    (891138822623292, -440750027998672, 4563758024777493, 1890937149069672, 5895966967631322, 1848120840927862, 6851166872941318, 1693346253614591, 7741978911699262, 2148007149231044, 8296643728926146, -5080168186944788),
    (2525184006841384, -6279431961934467, 2674390472394736, -5893695876047600, 2976479047711591, -3837230401464180, 3004946172813886, -5146745409225927, 4027708563815456, -2508172650557552, 4104425545588414, -2328596873029932),
    (450146600516175, -10656420809730, 4040809653152666, -120361735196293, 4303052766394726, -874811690764825, 4450655604112620, -1194670461338092, 4476648469349478, 189828782139119, 4650132466493988, 300087289354208),
    (2525184006841384, 6279431961934467, 2674390472394736, 5893695876047600, 2976479047711591, 3837230401464180, 3004946172813886, 5146745409225927, 4027708563815456, 2508172650557552, 4104425545588414, 2328596873029932),
    (450146600516175, 10656420809730, 4040809653152666, 120361735196293, 4303052766394726, 874811690764825, 4450655604112620, 1194670461338092, 4476648469349478, -189828782139119, 4650132466493988, -300087289354208),
    (781378260652080, 665375733791792, 2853644479302858, 2058963975749599, 3534424032405023, 1837150868064739, 6412504377450813, -3558456137135254, 7062058587846178, -3482275968391655, 8918945005390578, 163320238527171),
    (506402180330506, -1881476049019474, 730485145265918, 488387260615707, 4770217209292366, 2323454875865084, 5429483847832773, 2549896496595892, 7333602039072916, 5162997822081657, 9401073683862530, -556857064403681),
    (781378260652080, -665375733791792, 2853644479302858, -2058963975749599, 3534424032405023, -1837150868064739, 6412504377450813, 3558456137135254, 7062058587846178, 3482275968391655, 8918945005390578, -163320238527171),
    (506402180330506, 1881476049019474, 730485145265918, -488387260615707, 4770217209292366, -2323454875865084, 5429483847832773, -2549896496595892, 7333602039072916, -5162997822081657, 9401073683862530, 556857064403681),
    (599481524679947, -303254505280545, 1320216873383803, -2442287620262408, 5065481849753060, -3740112933266040, 6502973286170786, 727561085384472, 7045558908880903, 550613809000490, 8645181500611254, -27346473846719),
    (706885824994531, -250788033475988, 5281946699202230, 3561821061398830, 6552414080692854, 3317765284306748, 7080983599411597, 1348811469788144, 7613413906812265, 1149186865544777, 8873551484266797, 334763523430768),
    (599481524679947, 303254505280545, 1320216873383803, 2442287620262408, 5065481849753060, 3740112933266040, 6502973286170786, -727561085384472, 7045558908880903, -550613809000490, 8645181500611254, 27346473846719),
    (706885824994531, 250788033475988, 5281946699202230, -3561821061398830, 6552414080692854, -3317765284306748, 7080983599411597, -1348811469788144, 7613413906812265, -1149186865544777, 8873551484266797, -334763523430768),
    (971019506102198, 469966085175507, 2700535933201454, 1643328640944786, 3438476295567834, 1966960909248486, 4345500947885745, 3059815841343724, 4846699188182555, 3693170836360578, 5447700637164605, 4535715442663340),
    (1138316636422100, 298223861178075, 3240342709393776, 1204015544650225, 4098156585253921, 1426757205304696, 5174263708131331, 2572807109563026, 5519548056934851, 3102878573647672, 7823805222986175, 727348361065283),
    (971019506102198, -469966085175507, 2700535933201454, -1643328640944786, 3438476295567834, -1966960909248486, 4345500947885745, -3059815841343724, 4846699188182555, -3693170836360578, 5447700637164605, -4535715442663340),
    (1138316636422100, -298223861178075, 3240342709393776, -1204015544650225, 4098156585253921, -1426757205304696, 5174263708131331, -2572807109563026, 5519548056934851, -3102878573647672, 7823805222986175, -727348361065283),
    (901041772258269, 250626992631039, 2768761845967766, 6307609945208731, 3363471628008774, -857540704510370, 4230868112435472, -793316725467111, 5336441992078720, -1131336816666930, 6034180351300421, -1690290940192812),
    (1304857078249476, -204562868424843, 3892485878162986, -3927176054168688, 4097623959699626, -3080065244007969, 5094378380599879, -2760866194593895, 6268772486854974, -2668124208257736, 7099846515596092, -2920727582099996),
    (901041772258269, -250626992631039, 2768761845967766, -6307609945208731, 3363471628008774, 857540704510370, 4230868112435472, 793316725467111, 5336441992078720, 1131336816666930, 6034180351300421, 1690290940192812),
    (1304857078249476, 204562868424843, 3892485878162986, 3927176054168688, 4097623959699626, 3080065244007969, 5094378380599879, 2760866194593895, 6268772486854974, 2668124208257736, 7099846515596092, 2920727582099996),
    (625540026167286, 2941459569762286, 1152638226017634, 2549959471280425, 6287743055265771, 1271355921870744, 6636924839367092, 3457109752440570, 7194430496289275, 3348412519409817, 8101260453041091, 1021582774697559),
    (828538146688595, -178200768910595, 3433125451333482, 4926759453814453, 4141826372871150, 4670411033361627, 6894646290242203, 3645172077866578, 7512516774437942, 3672883556015039, 8555027327412782, 3790248880501672),
    (625540026167286, -2941459569762286, 1152638226017634, -2549959471280425, 6287743055265771, -1271355921870744, 6636924839367092, -3457109752440570, 7194430496289275, -3348412519409817, 8101260453041091, -1021582774697559),
    (828538146688595, 178200768910595, 3433125451333482, -4926759453814453, 4141826372871150, -4670411033361627, 6894646290242203, -3645172077866578, 7512516774437942, -3672883556015039, 8555027327412782, -3790248880501672),
    (233927117381165, 1759620566298284, 2893574190711241, 2629187368537882, 5126824524100210, -5930739266235823, 5326831645797031, 2377469404095282, 6439285073124359, -5516980642098664, 7662268098720753, 1570806805798856),
    (233927117381165, -1759620566298284, 2893574190711241, -2629187368537882, 5126824524100210, 5930739266235823, 5326831645797031, -2377469404095282, 6439285073124359, 5516980642098664, 7662268098720753, -1570806805798856),
    (552254800691795, -29117422287777, 3779294944137856, -1716197204445394, 4068818376340431, 2046934806763425, 6002005822815377, 481579904713404, 6466614036042139, 465991084572425, 7055112226607869, 501035752881472),
    (552254800691795, 29117422287777, 3779294944137856, 1716197204445394, 4068818376340431, -2046934806763425, 6002005822815377, -481579904713404, 6466614036042139, -465991084572425, 7055112226607869, -501035752881472),
    (1262770267793866, -411066416846759, 2084124024722011, -545841106776813, 3714449091537132, -1902868379886826, 4775565003645023, -3373444296204691, 5173027019020306, -3763669091637567, 7162905556894027, -3239945358110243),
    (1262770267793866, 411066416846759, 2084124024722011, 545841106776813, 3714449091537132, 1902868379886826, 4775565003645023, 3373444296204691, 5173027019020306, 3763669091637567, 7162905556894027, 3239945358110243),
    (1578423608117960, 3269859524838073, 2343784927845836, 3054577062678636, 4736739499592573, 153587376049637, 5263260500407421, -153587376049639, 7656215072154154, -3054577062678634, 8421576391882031, -3269859524838070),
    (1020951959153931, 229572433857884, 3401691147398679, 2158592573417822, 3999814483595018, 2044535920602580, 6000185516404989, -2044535920602578, 6598308852601328, -2158592573417820, 8979048040846068, -229572433857886),
    (1578423608117960, -3269859524838073, 2343784927845836, -3054577062678636, 4736739499592573, -153587376049637, 5263260500407421, 153587376049639, 7656215072154154, 3054577062678634, 8421576391882031, 3269859524838070),
    (1020951959153931, -229572433857884, 3401691147398679, -2158592573417822, 3999814483595018, -2044535920602580, 6000185516404989, 2044535920602578, 6598308852601328, 2158592573417820, 8979048040846068, 229572433857886),
    (477182562647567, 32201822755065, 2993299110031414, 2434953522191740, 3662935529212878, -1486210190381380, 3868454233740238, 1458178747164216, 4849215086231357, 299488651376104, 5098955706150454, 296266739839074),
    (477182562647567, -32201822755065, 2993299110031416, -2434953522191738, 3662935529212879, 1486210190381379, 3868454233740239, -1458178747164215, 4849215086231357, -299488651376104, 5098955706150454, -296266739839073),
    (1800331297782112, -759289278194318, 3483362176598166, -2635810301359514, 3848712033716002, -2366531129959148, 5154872076857445, -1490929735419504, 6081484376423915, -1433395370083241, 6595553971848841, -1462416098931791),
    (3022031941832160, 1900565986046823, 3478296915823534, 1928307617402619, 4780902332268593, 2523440311197686, 5572659151766862, 2925590560873966, 6091213507835596, 3248569870745208, 6748993393028825, 3718609016958339),
    (1800331297782112, 759289278194318, 3483362176598166, 2635810301359514, 3848712033716002, 2366531129959148, 5154872076857445, 1490929735419504, 6081484376423915, 1433395370083241, 6595553971848841, 1462416098931791),
    (3022031941832160, -1900565986046823, 3478296915823534, -1928307617402619, 4780902332268593, -2523440311197686, 5572659151766862, -2925590560873966, 6091213507835596, -3248569870745208, 6748993393028825, -3718609016958339),
    (708578665282246, 46320411058500, 1322455720342085, 4865163061596427, 5618895763370820, 454162744323339, 6449255507820101, 646866349833969, 7326377829998612, 421214343001844, 8528733137747627, 226347112498827),
    (852700658946903, -79101401045681, 4307885530425470, -2789516588119994, 4873230982047763, -2333248309310980, 6965846638206623, -345378049950495, 7609120889307464, -331735601164916, 8666067987053727, -205559424557429),
    (708578665282246, -46320411058500, 1322455720342085, -4865163061596427, 5618895763370820, -454162744323339, 6449255507820101, -646866349833969, 7326377829998612, -421214343001844, 8528733137747627, -226347112498827),
    (852700658946903, 79101401045681, 4307885530425470, 2789516588119994, 4873230982047763, 2333248309310980, 6965846638206623, 345378049950495, 7609120889307464, 331735601164916, 8666067987053727, 205559424557429),
    (1452001705582835, 1884641315705956, 1870660626298072, 5268116930882879, 2652492115200958, 4739863516841248, 4355743081273678, 4854251500028624, 5482875725181914, 5846733077582393, 6717128161408427, 6952456468622835),
    (1452001705582836, -1884641315705956, 1870660626298072, -5268116930882878, 2652492115200960, -4739863516841246, 4355743081273681, -4854251500028623, 5482875725181915, -5846733077582393, 6717128161408427, -6952456468622836),
    (309830156673520, -5237463198866, 5051915807777093, -344653882819591, 5142703801313071, 1595992217966311, 5458569721061242, 1484021252856520, 8904625718422324, 26275335839989, 9159849734021120, 18542431379285),
    (290168869593933, -9837154222449, 1277065392907962, -2495783781515613, 4769782033254945, 1277900457594756, 8291607749623224, -73997825177573, 8653300639741133, -132943050955756, 9031849896585140, -86414738569952),
    (309830156673520, 5237463198866, 5051915807777093, 344653882819591, 5142703801313071, -1595992217966311, 5458569721061242, -1484021252856520, 8904625718422324, -26275335839989, 9159849734021120, -18542431379285),
    (290168869593933, 9837154222449, 1277065392907962, 2495783781515613, 4769782033254945, -1277900457594756, 8291607749623224, 73997825177573, 8653300639741133, 132943050955756, 9031849896585140, 86414738569952),
    (997157693685232, -533632362502385, 2475460689886830, -2154294660850589, 3247875150006070, -2696133987293312, 3908426572954356, -3567919176530702, 3966877804901146, -4172680985189644, 6472333618350874, -4193207139744184),
    (997157693685232, 533632362502385, 2475460689886830, 2154294660850589, 3247875150006070, 2696133987293312, 3908426572954356, 3567919176530702, 3966877804901146, 4172680985189644, 6472333618350874, 4193207139744184),
    (323421357785438, -48712850308455, 571655970253213, -2906715854403352, 850071986698556, -3041191753800922, 1550934090115034, -3319278585347556, 9174009416178496, 606954552195626, 9481215470327656, 546196718663107),
    (323421357785438, 48712850308455, 571655970253213, 2906715854403352, 850071986698556, 3041191753800922, 1550934090115034, 3319278585347556, 9174009416178496, -606954552195626, 9481215470327656, -546196718663107),
    (571393455172320, 198662587000356, 1057019401015926, -34520709878645, 7509174396718330, 2943213114527379, 8622714182343002, 1587973906221044, 8788224187898880, 222486390468602, 9164364383432138, 180522501452996),
    (387930218100259, -37220645339680, 3843691537543832, -3456859323946017, 4244862529576706, -3622201171039994, 5187371043550547, -3628307116534296, 8727859456024691, 39250598382883, 9121126171950562, 9950474592778),
    (571393455172320, -198662587000356, 1057019401015926, 34520709878645, 7509174396718330, -2943213114527379, 8622714182343002, -1587973906221044, 8788224187898880, -222486390468602, 9164364383432138, -180522501452996),
    (387930218100259, 37220645339680, 3843691537543832, 3456859323946017, 4244862529576706, 3622201171039994, 5187371043550547, 3628307116534296, 8727859456024691, -39250598382883, 9121126171950562, -9950474592778),
    (389155332492713, 133574463056879, 2118557282372049, -427684902512888, 2408492801540944, -418296400548904, 3448380349563786, 666028239469037, 8990345766162204, -1320704797712066, 9285757181670918, -1308780756009986),
    (378264970515984, 56721436211168, 3205844753688044, 2227917148368877, 3551697036242648, 2257434243562123, 4048538551053938, 2242052507470320, 9091494216871858, -137129637844194, 9430927932268576, -89887537582740),
    (389155332492713, -133574463056879, 2118557282372049, 427684902512888, 2408492801540944, 418296400548904, 3448380349563786, -666028239469037, 8990345766162204, 1320704797712066, 9285757181670918, 1308780756009986),
    (378264970515984, -56721436211168, 3205844753688044, -2227917148368877, 3551697036242648, -2257434243562123, 4048538551053938, -2242052507470320, 9091494216871858, 137129637844194, 9430927932268576, 89887537582740),
    (527654679042490, -129124461161115, 1393791197933245, -4331338119235362, 2679836162495518, -2757450189230265, 4083624325760550, -1053178157966730, 4574745866786121, -1159719181156756, 4951144693218615, -1103343696331234),
    (618126187446982, 134510228141750, 2997671522693036, 3064558175189937, 3551194502379196, 2406808145080722, 4073369916174200, 1879477632470830, 4932661932058603, 801600263763365, 5222289159123502, 770626587163729),
    (527654679042490, 129124461161115, 1393791197933245, 4331338119235362, 2679836162495518, 2757450189230265, 4083624325760550, 1053178157966730, 4574745866786121, 1159719181156756, 4951144693218615, 1103343696331234),
    (618126187446982, -134510228141750, 2997671522693036, -3064558175189937, 3551194502379196, -2406808145080722, 4073369916174200, -1879477632470830, 4932661932058603, -801600263763365, 5222289159123502, -770626587163729),
    (760005212928989, -163836370298592, 2604364779698085, -2339314715392884, 3995549130393407, -4139341183580602, 4473721499554945, -4453371724196862, 5983079484955812, -5048704209592931, 6599343278794961, -5925134760880033),
    (808336324421975, 98447296774367, 3566424518005454, -1185794310171686, 5418411725572109, -2760832486052129, 5871817487558200, -3076568828796156, 6684168323489253, -2014577664094933, 8497777019524564, -292911679462977),
    (760005212928989, 163836370298592, 2604364779698085, 2339314715392884, 3995549130393407, 4139341183580602, 4473721499554945, 4453371724196862, 5983079484955812, 5048704209592931, 6599343278794961, 5925134760880033),
    (808336324421975, -98447296774367, 3566424518005454, 1185794310171686, 5418411725572109, 2760832486052129, 5871817487558200, 3076568828796156, 6684168323489253, 2014577664094933, 8497777019524564, 292911679462977),
    (672795791154482, 232399145694289, 1659556792783428, 4060517508044838, 2022783187321457, 3651667416069993, 3787910355850608, 1618511567444296, 4117838337795205, 1185226635892191, 4378816792501285, 1131083947771888),
    (672795791154482, -232399145694289, 1659556792783428, -4060517508044838, 2022783187321457, -3651667416069993, 3787910355850608, -1618511567444296, 4117838337795205, -1185226635892191, 4378816792501285, -1131083947771888),
    (264644452633853, 2050184597187858, 645515419486285, 1418688772050582, 6259986774418214, -3384974563443714, 7430518149023443, -2688149711711667, 8282890263040968, 1249219068946038, 8734049908250331, 769114632417080),
    (605808246163469, -372537323488910, 5559391668109790, 5841498866906502, 6352303559711174, 5664358149417070, 7429225845770931, 2240287409906464, 8091673185307477, 2051315521234980, 8717806015200269, 1030460304785488),
    (264644452633853, -2050184597187858, 645515419486285, -1418688772050582, 6259986774418214, 3384974563443714, 7430518149023443, 2688149711711667, 8282890263040968, -1249219068946038, 8734049908250331, -769114632417080),
    (605808246163469, 372537323488910, 5559391668109790, -5841498866906502, 6352303559711174, -5664358149417070, 7429225845770931, -2240287409906464, 8091673185307477, -2051315521234980, 8717806015200269, -1030460304785488),
    (1003154103736019, 118159505581837, 3771584728400866, -3412396756799154, 4239406581942564, -3049216443996468, 6440724284122453, -2677747885856003, 6893985531148451, -2791754565658932, 8211085513502351, -1065558911083807),
    (1061067688387112, -4044255378632907, 1605047481799298, -3748910966682298, 5299679825922948, -4288731167323419, 5986794004487910, -3924747226975959, 6680826220422967, -3991514535953732, 7645858224716564, -4131883228532444),
    (1003154103736019, -118159505581837, 3771584728400866, 3412396756799154, 4239406581942564, 3049216443996468, 6440724284122453, 2677747885856003, 6893985531148451, 2791754565658932, 8211085513502351, 1065558911083807),
    (1061067688387112, 4044255378632907, 1605047481799298, 3748910966682298, 5299679825922948, 4288731167323419, 5986794004487910, 3924747226975959, 6680826220422967, 3991514535953732, 7645858224716564, 4131883228532444),
    (729048031566936, 1428541750685246, 1793842318698059, 1007548430612860, 7111792783028348, 5142470207275848, 7562172067971185, -654881681557098, 7995005519218522, 4927867287994149, 8431873525794482, -341735427117963),
    (467479498295566, -2024780188102597, 2468303501330484, -1239039620947417, 3249341533312477, -693803132542096, 5850944814686372, 5135973041268602, 6804984290605420, 5107114399524536, 9223200531280832, -482171090357467),
    (729048031566936, -1428541750685246, 1793842318698059, -1007548430612860, 7111792783028348, -5142470207275848, 7562172067971185, 654881681557098, 7995005519218522, -4927867287994149, 8431873525794482, 341735427117963),
    (467479498295566, 2024780188102597, 2468303501330484, 1239039620947417, 3249341533312477, 693803132542096, 5850944814686372, -5135973041268602, 6804984290605420, -5107114399524536, 9223200531280832, 482171090357467),
    (914205606103373, -152216978951764, 2282492025433850, -709726713630188, 3713651211613142, -3061573550800945, 4363571856713096, -3346020040702043, 4644013078506181, -3927465751589728, 6862075772346998, -3673622155493098),
    (871840369503074, -147675909657309, 3031271440423034, -2732989218443592, 4014101981602070, -3246131850811780, 4784197813805928, -3587538775608774, 5077532750950875, -4151417889635858, 7259630599705326, -3686984906882099),
    (914205606103373, 152216978951764, 2282492025433850, 709726713630188, 3713651211613142, 3061573550800945, 4363571856713096, 3346020040702043, 4644013078506181, 3927465751589728, 6862075772346998, 3673622155493098),
    (871840369503074, 147675909657309, 3031271440423034, 2732989218443592, 4014101981602070, 3246131850811780, 4784197813805928, 3587538775608774, 5077532750950875, 4151417889635858, 7259630599705326, 3686984906882099),
    (1035540304405155, 218068832812518, 2806108129691892, 113828251921378, 4994287936010235, -2922956034681553, 5580955814075498, -3314117239872180, 6417240011222326, -2229190446046076, 8401960616371753, -159698421781379),
    (990619704119273, -162531730363454, 2836155617993426, -3987404314185176, 3915482166289655, -4683390280855881, 4613983242441233, -5120822230120462, 6639072283721082, -5665438364686911, 7348803721879764, -6706296508512605),
    (1035540304405155, -218068832812518, 2806108129691892, -113828251921378, 4994287936010235, 2922956034681553, 5580955814075498, 3314117239872180, 6417240011222326, 2229190446046076, 8401960616371753, 159698421781379),
    (990619704119273, 162531730363454, 2836155617993426, 3987404314185176, 3915482166289655, 4683390280855881, 4613983242441233, 5120822230120462, 6639072283721082, 5665438364686911, 7348803721879764, 6706296508512605),
    (919179693161263, -100720962182451, 4285858965272869, -2870531565762892, 4816060691610391, -2357286029467988, 6596711211924591, -457308510839033, 7189710531146184, -429024157864668, 8857372358974653, -206174814530957),
    (1161603548851862, 499514085863610, 2892854044693740, 1187979054294406, 3658597151303158, 1437368009629485, 4260767405859412, 2036276561258058, 7771671889101112, 4725138901656942, 8366213843673541, 5170254449130655),
    (919179693161263, 100720962182451, 4285858965272869, 2870531565762892, 4816060691610391, 2357286029467988, 6596711211924591, 457308510839033, 7189710531146184, 429024157864668, 8857372358974653, 206174814530957),
    (1161603548851862, -499514085863610, 2892854044693740, -1187979054294406, 3658597151303158, -1437368009629485, 4260767405859412, -2036276561258058, 7771671889101112, -4725138901656942, 8366213843673541, -5170254449130655),
    (429839565781850, 90469437495785, 1148790234296233, 226309437825614, 2130059212789166, 409784786466779, 3251534363809070, 2816060109679510, 3917725168942287, 634467883254606, 4106985625920667, 659024267111909),
    (448471407473522, -14838318825504, 3521130274084612, -272409642516980, 4189150829360144, -236236699137549, 4491809462786683, -1929059014843706, 4609489302715913, -186640454887958, 4817120507839547, -149861888482855),
    (429839565781850, -90469437495785, 1148790234296233, -226309437825614, 2130059212789166, -409784786466779, 3251534363809070, -2816060109679510, 3917725168942287, -634467883254606, 4106985625920667, -659024267111909),
    (448471407473522, 14838318825504, 3521130274084612, 272409642516980, 4189150829360144, 236236699137549, 4491809462786683, 1929059014843706, 4609489302715913, 186640454887958, 4817120507839547, 149861888482855),
    (278175183889866, 1431187001440092, 670866810143150, 1485438013395228, 7979174198704219, -2620928023425136, 8195952029207526, -363839626208793, 8817910013173548, -459001030522117, 9208435313064324, -265125126406636),
    (397651437691131, 131152367919364, 3119745136840344, 3118000615906711, 3489821047404658, 3187029689266958, 4262274244711052, 3877422573142336, 8807690035902804, -242862390758883, 9162398704740604, -143900269018229),
    (278175183889866, -1431187001440092, 670866810143150, -1485438013395228, 7979174198704219, 2620928023425136, 8195952029207526, 363839626208793, 8817910013173548, 459001030522117, 9208435313064324, 265125126406636),
    (397651437691131, -131152367919364, 3119745136840344, -3118000615906711, 3489821047404658, -3187029689266958, 4262274244711052, -3877422573142336, 8807690035902804, 242862390758883, 9162398704740604, 143900269018229),
    (314509622490427, 72762705470834, 364761703702858, -2097952919656498, 4691919262132846, -577624762258012, 5325692536637137, -481623176517195, 5517081815310826, -465635974089709, 9578654336056350, -330163576636923),
    (335921184274618, 58665653295534, 1325710990132884, 327977580053242, 3011676386706315, 1167355740831350, 3214639346525654, 1144770966950714, 5934797614882398, -931086836568054, 6132759454735482, -915797803891763),
    (314509622490427, -72762705470834, 364761703702858, 2097952919656498, 4691919262132846, 577624762258012, 5325692536637137, 481623176517195, 5517081815310826, 465635974089709, 9578654336056350, 330163576636923),
    (335921184274618, -58665653295534, 1325710990132884, -327977580053242, 3011676386706315, -1167355740831350, 3214639346525654, -1144770966950714, 5934797614882398, 931086836568054, 6132759454735482, 915797803891763),
    (1375106892990402, -217069162423175, 2350034705424450, -276394021055221, 3726152448341857, -528510306930282, 5414003858988052, -2417173265956796, 5887894890218665, -2752016311420026, 7764502050257960, -678392813282025),
    (1262289695587376, -416556343049922, 2093216970492696, -566093421288956, 3884826312770570, -2306276625815117, 4847985832984382, -2865858528001316, 5505145919368976, -3268142786347382, 6309086949288518, -3897109408630790),
    (1375106892990402, 217069162423175, 2350034705424450, 276394021055221, 3726152448341857, 528510306930282, 5414003858988052, 2417173265956796, 5887894890218665, 2752016311420026, 7764502050257960, 678392813282025),
    (1262289695587376, 416556343049922, 2093216970492696, 566093421288956, 3884826312770570, 2306276625815117, 4847985832984382, 2865858528001316, 5505145919368976, 3268142786347382, 6309086949288518, 3897109408630790),
    (534413329222053, 49649890288781, 3059915875565178, 493679045433107, 3579148982993249, 527243934368974, 4018459086278118, 2488205385885817, 4800816391822865, 387233965453034, 5066409582287764, 373639173482617),
    (597528438845074, -97235353944511, 1368123402835068, -156741704714692, 3854216382115766, -2942934095874638, 4165946884935264, -454035189717394, 4609395989112477, -485407910749072, 4921881012181984, -475469751962110),
    (534413329222053, -49649890288781, 3059915875565178, -493679045433107, 3579148982993249, -527243934368974, 4018459086278118, -2488205385885817, 4800816391822865, -387233965453034, 5066409582287764, -373639173482617),
    (597528438845074, 97235353944511, 1368123402835068, 156741704714692, 3854216382115766, 2942934095874638, 4165946884935264, 454035189717394, 4609395989112477, 485407910749072, 4921881012181984, 475469751962110),
    (1829883357541993, 977821825320042, 2373129282812762, 1040318742742231, 4345162539377765, 2301899107451710, 5654837460622235, -2301899107451710, 7626870717187237, -1040318742742231, 8170116642458007, -977821825320042),
    (1829883357541993, -977821825320042, 2373129282812762, -1040318742742231, 4345162539377765, -2301899107451710, 5654837460622235, 2301899107451710, 7626870717187237, 1040318742742231, 8170116642458007, 977821825320042),
    (1652956297490377, -1029912535388575, 3133831865260139, -2049200182704736, 4502229569748100, -3396864371766788, 4680592550441775, -4780567409751237, 4906800412295222, -6369256449547824, 7633625502603465, -1162505125972549),
    (1652956297490377, 1029912535388575, 3133831865260139, 2049200182704736, 4502229569748100, 3396864371766788, 4680592550441775, 4780567409751237, 4906800412295222, 6369256449547824, 7633625502603465, 1162505125972549),
    (805467697851613, 154775436524863, 2043505621781151, 612870453760580, 3827014245918088, 2609761003719628, 4418652021225871, 2809058126561254, 4978360142545528, 3341562130898583, 5648870129695582, 4025259860297671),
    (848689403073229, 17584176384712, 3824418270946262, 1901555016923481, 4873078537833040, 2202611472261396, 5636278345307885, 2401273820699576, 6039351119272195, 2847503249536626, 8038571521712892, 809098317477772),
    (805467697851613, -154775436524863, 2043505621781151, -612870453760580, 3827014245918088, -2609761003719628, 4418652021225871, -2809058126561254, 4978360142545528, -3341562130898583, 5648870129695582, -4025259860297671),
    (848689403073229, -17584176384712, 3824418270946262, -1901555016923481, 4873078537833040, -2202611472261396, 5636278345307885, -2401273820699576, 6039351119272195, -2847503249536626, 8038571521712892, -809098317477772),
    (1699554418105690, -412895195768037, 2616461183558279, -3404000047994072, 3254599450431772, -4388595039443795, 5945011160793869, -6317186091602386, 6263059703151062, -4991784452846452, 7611360720162286, 253947759428960),
    (1699554418105690, 412895195768037, 2616461183558279, 3404000047994072, 3254599450431772, 4388595039443795, 5945011160793869, 6317186091602386, 6263059703151062, 4991784452846452, 7611360720162286, -253947759428960),
    (348712641018844, -712351126497535, 1550013639044330, -1088654588917069, 6192689336575301, -4578262264749813, 7540658978549324, -4064227709850778, 8178453474195205, 820790207730579, 8689558519975058, 456832181777798),
    (575241576647638, -362820256050691, 4857379518352213, 4854871242207141, 5654067217088707, 4900228715242095, 7625334261027764, 2306509024102954, 8397414799609590, 2100396759261905, 8831202930477807, 1098689929823884),
    (348712641018844, 712351126497535, 1550013639044330, 1088654588917069, 6192689336575301, 4578262264749813, 7540658978549324, 4064227709850778, 8178453474195205, -820790207730579, 8689558519975058, -456832181777798),
    (575241576647638, 362820256050691, 4857379518352213, -4854871242207141, 5654067217088707, -4900228715242095, 7625334261027764, -2306509024102954, 8397414799609590, -2100396759261905, 8831202930477807, -1098689929823884),
    (531908672920654, -182315730011285, 1444727701637385, -4153846106237590, 1932208851627689, -3618370080459492, 3663259370528440, -1816274320494038, 4077068891330752, -1307037105413394, 4334090992974800, -1286125039527148),
    (531908672920654, 182315730011285, 1444727701637388, 4153846106237590, 1932208851627692, 3618370080459492, 3663259370528440, 1816274320494038, 4077068891330752, 1307037105413394, 4334090992974800, 1286125039527148),
    (581765742586346, -114713342286127, 2979688661532760, -641698823481320, 3992741088343628, -323988174109585, 5763502185398827, 2487641711333846, 6227157225504165, 2520344353152530, 7064012584927241, 2768241704574031),
    (617831675915635, -140102091097165, 3478694048882391, 2891241738178742, 6022841756572875, 2330252449128918, 6722287147602884, 2392675747029790, 7267152971326426, 2424129541921508, 8362328594313476, 949266688126115),
    (581765742586346, 114713342286127, 2979688661532760, 641698823481320, 3992741088343628, 323988174109585, 5763502185398827, -2487641711333846, 6227157225504165, -2520344353152530, 7064012584927241, -2768241704574031),
    (617831675915635, 140102091097165, 3478694048882391, -2891241738178742, 6022841756572875, -2330252449128918, 6722287147602884, -2392675747029790, 7267152971326426, -2424129541921508, 8362328594313476, -949266688126115),
    (1798699372034026, -674132339799414, 3520498872953646, -2399875627170486, 3869349973331051, -2141923394783777, 4909542597296728, -1407732051127824, 6154220772283381, -996687144056152, 6618457946924360, -980378692104358),
    (3009886722546622, 1353819999012528, 3440914164808006, 1423619646146130, 4497421076279844, 1955624812156862, 5491185448086739, 2684654021305916, 5944369631057702, 2962747651048176, 6554838856523985, 3420678729385840),
    (1798699372034026, 674132339799414, 3520498872953646, 2399875627170486, 3869349973331051, 2141923394783777, 4909542597296728, 1407732051127824, 6154220772283381, 996687144056152, 6618457946924360, 980378692104358),
    (3009886722546622, -1353819999012528, 3440914164808006, -1423619646146130, 4497421076279844, -1955624812156862, 5491185448086739, -2684654021305916, 5944369631057702, -2962747651048176, 6554838856523985, -3420678729385840),
    (1136590731087290, 68807460920085, 1802416201707161, 95434222513849, 4603319666463412, 2897058018621842, 4707520989487956, 115047551924039, 5585234269498738, 18564493510472, 6020778154098351, -48344599751116),
    (1074465503412766, -174565911392203, 1770637879138108, -270378212742671, 2881990750368737, -428719872402496, 3806551175123674, -3202630655244320, 5434980820445211, -707226326859142, 5848085431338603, -738249346243446),
    (1136590731087290, -68807460920085, 1802416201707161, -95434222513849, 4603319666463412, -2897058018621842, 4707520989487956, -115047551924039, 5585234269498738, -18564493510472, 6020778154098351, 48344599751116),
    (1074465503412766, 174565911392203, 1770637879138108, 270378212742671, 2881990750368737, 428719872402496, 3806551175123674, 3202630655244320, 5434980820445211, 707226326859142, 5848085431338603, 738249346243446),
    (471012228167678, -1712061542304, 4550119631001830, -1663618587297042, 4947331077220177, 817154794682758, 5235919708986270, 994263210185790, 5492026987752278, -578635610718453, 5808813477262267, -639733034207543),
    (483149938328609, -136675253200918, 1470858506210019, 60958756413530, 3524214276497974, 1965635812699989, 5513362418173113, -1031570280422755, 5790064107660368, -1084802633803089, 6703217561204434, -5567596206087820),
    (471012228167678, 1712061542304, 4550119631001830, 1663618587297042, 4947331077220177, -817154794682758, 5235919708986270, -994263210185790, 5492026987752278, 578635610718453, 5808813477262267, 639733034207543),
    (483149938328609, 136675253200918, 1470858506210019, -60958756413530, 3524214276497974, -1965635812699989, 5513362418173113, 1031570280422755, 5790064107660368, 1084802633803089, 6703217561204434, 5567596206087820),
    (1077971462737959, 0, 4652363972345080, 0, 5000000000000000, -3270452307510488, 5000000000000000, 3270452307510488, 5347636027654921, 0, 8922028537262041, 0),
    (771382187179307, 77347376162127, 1723590886510484, 144058648572504, 4497734894533526, 2289808724925412, 5135778784288152, 2437112161869339, 5717303374862952, 2682139811473870, 6482083539561214, 3085914363765761),
    (726432143576733, -52204737418395, 3736680305747086, 1089425842668594, 4440864933024166, 1068461813126740, 5985181503606735, 2104301010937065, 6404152060740244, 2266044773689722, 8061741500963585, 678990729073159),
    (771382187179307, -77347376162127, 1723590886510484, -144058648572504, 4497734894533526, -2289808724925412, 5135778784288152, -2437112161869339, 5717303374862952, -2682139811473870, 6482083539561214, -3085914363765761),
    (726432143576733, 52204737418395, 3736680305747086, -1089425842668594, 4440864933024166, -1068461813126740, 5985181503606735, -2104301010937065, 6404152060740244, -2266044773689722, 8061741500963585, -678990729073159),
    (608620437892372, 208572944670820, 3054617362664790, 1270475914159186, 4119471915791152, 998833773124416, 6307296248601822, -1901024206038780, 6753706797355981, -1942162650200040, 8000934960417050, -644132355836624),
    (632817167423741, 93338002819624, 2983723590899958, -3456315945364812, 5618581260359834, -2814200127328368, 6346854317751153, -2905896602827887, 6995596013676043, -2836860197402056, 7923560919547095, -2917398983209158),
    (608620437892372, -208572944670820, 3054617362664790, -1270475914159186, 4119471915791152, -998833773124416, 6307296248601822, 1901024206038780, 6753706797355981, 1942162650200040, 8000934960417050, 644132355836624),
    (632817167423741, -93338002819624, 2983723590899958, 3456315945364812, 5618581260359834, 2814200127328368, 6346854317751153, 2905896602827887, 6995596013676043, 2836860197402056, 7923560919547095, 2917398983209158),
    (491977248428542, 47404032264831, 4577676082077399, 1445529410979966, 4951118883932403, 824815589796996, 5270690052027251, 696810106109014, 6424007339310156, -2196640125193853, 6728562987135155, -2265242916847336),
    (446029732047849, 34445532016256, 1126741998019539, -1364138533078900, 1470118987491382, -4486046028753276, 5623707491529155, -1820526000069310, 5928468875835440, -1883746269781259, 9415251163649822, -656745059569382),
    (491977248428542, -47404032264831, 4577676082077399, -1445529410979966, 4951118883932403, -824815589796996, 5270690052027251, -696810106109014, 6424007339310156, 2196640125193853, 6728562987135155, 2265242916847336),
    (446029732047849, -34445532016256, 1126741998019539, 1364138533078900, 1470118987491382, 4486046028753276, 5623707491529155, 1820526000069310, 5928468875835440, 1883746269781259, 9415251163649822, 656745059569382),
    (1004684867258094, -513449719608015, 2683985618837362, -1942219689987544, 3460091092061652, -2334963162177752, 4095246505762058, -3573375403710126, 4271191684058191, -4161062528863578, 6708843432042003, -3992047788287650),
    (1004684867258094, 513449719608015, 2683985618837362, 1942219689987544, 3460091092061652, 2334963162177752, 4095246505762058, 3573375403710126, 4271191684058191, 4161062528863578, 6708843432042003, 3992047788287650),
    (935206566723348, -26457879335877, 3594310741514224, 2018159352318990, 4674741324095916, 2340070675287586, 5436281419526846, 2503972194945710, 5853002088043570, 3235552413635694, 8441584826983414, 51044376840852),
    (969845015483969, 212532322214538, 2393102096324567, 864576386452820, 3704317081155018, 3246857063573514, 4194709998072715, 3583392074690303, 6178106300403733, 4079475051783094, 6657372242461194, 4822421758108240),
    (935206566723348, 26457879335877, 3594310741514224, -2018159352318990, 4674741324095916, -2340070675287586, 5436281419526846, -2503972194945710, 5853002088043570, -3235552413635694, 8441584826983414, -51044376840852),
    (969845015483969, -212532322214538, 2393102096324567, -864576386452820, 3704317081155018, -3246857063573514, 4194709998072715, -3583392074690303, 6178106300403733, -4079475051783094, 6657372242461194, -4822421758108240),
    (1625057677758634, 678140609519454, 2894119425232750, 1008427999324197, 4445197898500112, 3394958727094411, 5162089301279860, 4266662080990673, 5836015019183997, 5585298055612368, 7568938738215939, 1086141603279655),
    (1625057677758634, -678140609519454, 2894119425232750, -1008427999324197, 4445197898500112, -3394958727094411, 5162089301279860, -4266662080990673, 5836015019183997, -5585298055612368, 7568938738215939, -1086141603279655),
    (310029890585775, -38912948513719, 861417711192454, -2247353459709781, 1130859267179800, -2404912387454528, 1775311031626118, -3028463004236148, 9223738139679628, 632147690278137, 9545278364791852, 575773329086368),
    (229214450659743, -209584707605234, 731496310193519, 3396026115297538, 757688735064062, -972332818370366, 1009488880654745, 3234301843868408, 9046631023001220, 378076303887822, 9285032348077996, 165133237482381),
    (310029890585775, 38912948513719, 861417711192454, 2247353459709781, 1130859267179800, 2404912387454528, 1775311031626118, 3028463004236148, 9223738139679628, -632147690278137, 9545278364791852, -575773329086368),
    (229214450659743, 209584707605234, 731496310193519, -3396026115297538, 757688735064062, 972332818370366, 1009488880654745, -3234301843868408, 9046631023001220, -378076303887822, 9285032348077996, -165133237482381),
    (441660056580591, -4467580983142, 4133618535203210, -99691880614880, 4145573605000666, -569613428063630, 4196545717466084, 361096679807220, 4254355585749162, -755840704392065, 4318679492634917, 494536077386623),
    (4339458927911873, -3991099874061667, 4397978359410812, -4934601793913526, 4445699593737591, -4643969107546873, 4534541972365531, -3055154551301560, 4729455255998598, -1984297559727195, 4746543124813689, -1845451339181008),
    (441660056580591, 4467580983142, 4133618535203210, 99691880614880, 4145573605000666, 569613428063630, 4196545717466084, -361096679807220, 4254355585749162, 755840704392065, 4318679492634917, -494536077386623),
    (4339458927911873, 3991099874061667, 4397978359410812, 4934601793913526, 4445699593737591, 4643969107546873, 4534541972365531, 3055154551301560, 4729455255998598, 1984297559727195, 4746543124813689, 1845451339181008),
    (407648203509804, -152137067246450, 3151787200232438, -3150583125463358, 3539406559767748, -3237632193233600, 4301038214633524, -3961441276664000, 8545905796597515, 559994180567334, 8896102666881083, 471691048128517),
    (171507797564834, -1452082593769005, 590695124894420, -1524202349628076, 7875504218260133, 2959709523942074, 7981825205829668, 692852757967679, 8624380905732401, 795046855097758, 9013873983377610, 610684447420122),
    (407648203509804, 152137067246450, 3151787200232438, 3150583125463358, 3539406559767748, 3237632193233600, 4301038214633524, 3961441276664000, 8545905796597515, -559994180567334, 8896102666881083, -471691048128517),
    (171507797564834, 1452082593769005, 590695124894420, 1524202349628076, 7875504218260133, -2959709523942074, 7981825205829668, -692852757967679, 8624380905732401, -795046855097758, 9013873983377610, -610684447420122),
    (1956735225025247, -1282569484769482, 3384596980542204, -3865681473854415, 3944411632906973, -3450189836022416, 6055588367093027, -3450189836022416, 6615403019457796, -3865681473854415, 8043264774974754, -1282569484769481),
    (1201374993230442, -289551619528867, 2001266062320054, 5997694653454174, 2078122676498990, -527235019405024, 3714928218861562, -1754561734690121, 4188761809805096, -2529585364515050, 4803349003985457, -3601697576683509),
    (507557905303583, 126048732970919, 2179529404528064, 3512930365718824, 3025634564698669, 2635764530297472, 3790058403033486, 1895319215348327, 4514066331740116, 1026231166139810, 4774412508780073, 1014762828652551),
    (507557905303583, -126048732970919, 2179529404528066, -3512930365718825, 3025634564698670, -2635764530297472, 3790058403033485, -1895319215348327, 4514066331740114, -1026231166139810, 4774412508780072, -1014762828652550),
    (828036648684565, 63052232839304, 3127677902962698, -640210898191839, 3706306766099062, -629422652083507, 5996097700940891, -2300743675622990, 6474093096961321, -2465651347905250, 8819946417079206, 4257024836190),
    (923839090567127, -99490393672033, 1850427328669698, -76449751714677, 4166996645462164, -2097791838361811, 4643573859495033, -2256884393309448, 7282399318808893, -2730872007678292, 7871892605835720, -2981312455672266),
    (828036648684565, -63052232839304, 3127677902962698, 640210898191839, 3706306766099062, 629422652083507, 5996097700940891, 2300743675622990, 6474093096961321, 2465651347905250, 8819946417079206, -4257024836190),
    (923839090567127, 99490393672033, 1850427328669698, 76449751714677, 4166996645462164, 2097791838361811, 4643573859495033, 2256884393309448, 7282399318808893, 2730872007678292, 7871892605835720, 2981312455672266),
    (1221398899164805, 829354571428118, 2019273828037507, 3863338760961306, 2502668944866342, 5822265082213569, 2897930762212544, 5020334407953184, 5161514500324229, 5899768926094934, 6856874658776825, 7087810998813487),
    (1221398899164805, -829354571428118, 2019273828037507, -3863338760961306, 2502668944866342, -5822265082213569, 2897930762212544, -5020334407953184, 5161514500324229, -5899768926094934, 6856874658776825, -7087810998813487),
    (766435101430001, 154119260178762, 2736307222851862, 1757860239210191, 4089582118478602, 3097373401831414, 4531858781761681, 3367296615956823, 6221106084488929, 3726291947666634, 6709511345156974, 4340486743957170),
    (797910139325001, -15586154169800, 3103769925934956, 1114110752181673, 4772398917958308, 2185689885321384, 5354207595736309, 2306340703238008, 5780052939195944, 2895722776008620, 8426463675545016, 54727698136588),
    (766435101430001, -154119260178762, 2736307222851862, -1757860239210191, 4089582118478602, -3097373401831414, 4531858781761681, -3367296615956823, 6221106084488929, -3726291947666634, 6709511345156974, -4340486743957170),
    (797910139325001, 15586154169800, 3103769925934956, -1114110752181673, 4772398917958308, -2185689885321384, 5354207595736309, -2306340703238008, 5780052939195944, -2895722776008620, 8426463675545016, -54727698136588),
    (1563662571012748, -1610640647561977, 2426441524568782, -4324358060242794, 3006770037847047, -4039084076310036, 4981616704270118, -4248085409939060, 5750500663385637, -4724399845486900, 6749288269935786, -5416746667760526),
    (1563662571012748, 1610640647561977, 2426441524568782, 4324358060242794, 3006770037847048, 4039084076310037, 4981616704270118, 4248085409939060, 5750500663385637, 4724399845486901, 6749288269935786, 5416746667760526),
    (373507569434550, 134816916764254, 2671072629550150, 4269373902264302, 3035433915944408, 4402667811419166, 3821665264503168, 5028449967928509, 8785999620745255, -310118157217147, 9142187135448218, -190935349407099),
    (57492723666490, -1050969208632905, 394181591864860, 149119646072161, 8756152962495034, -2796225450269029, 8828043074157758, -1405634428536098, 8932078464570237, -558884726998159, 9284550307637434, -401466215170785),
    (373507569434550, -134816916764254, 2671072629550150, -4269373902264302, 3035433915944408, -4402667811419166, 3821665264503168, -5028449967928509, 8785999620745255, 310118157217147, 9142187135448218, 190935349407099),
    (57492723666490, 1050969208632905, 394181591864860, -149119646072161, 8756152962495034, 2796225450269029, 8828043074157758, 1405634428536098, 8932078464570237, 558884726998159, 9284550307637434, 401466215170785),
    (1094640258784706, -138187348236779, 1741863462715384, -197270873713399, 3777183510457125, -740147720289055, 4283977765226732, -3224531308329930, 5554916505085578, -402125282075456, 5964764154494339, -387578474206325),
    (1094640258784706, 138187348236779, 1741863462715384, 197270873713399, 3777183510457125, 740147720289055, 4283977765226732, 3224531308329930, 5554916505085578, 402125282075455, 5964764154494339, 387578474206324),
    (1191445033801044, 218653163886572, 3651745219004255, -600506291492062, 4682468257216107, -549355259731053, 5725649345134002, -1070663509487378, 6148915765536254, 7109163455953801, 6316656411281417, -1751031738694570),
    (1196408521504714, -491800840766697, 2972191637003550, -2705579999207610, 3841684279352905, -4311264031504658, 3976035452754498, -3558678835260506, 5860571030106763, -3176608944923356, 6892636811258828, -3641619095881342),
    (1191445033801044, -218653163886572, 3651745219004255, 600506291492062, 4682468257216107, 549355259731053, 5725649345134002, 1070663509487378, 6148915765536254, -7109163455953801, 6316656411281417, 1751031738694570),
    (1196408521504714, 491800840766697, 2972191637003550, 2705579999207610, 3841684279352905, 4311264031504658, 3976035452754498, 3558678835260506, 5860571030106763, 3176608944923356, 6892636811258828, 3641619095881342),
    (487783474132216, 104655711069883, 3646527413743892, 1806820799258626, 3998386358262681, 1761374042182368, 5127016844696612, 1598011794796734, 8447864158112542, -258330042917761, 8792957919066692, -225037190557101),
    (1212251363228266, 176211632982835, 1634721523201664, 211304720688572, 2535833438544617, 110638651807909, 3032167181863467, -78215142838868, 8362386479667920, -2193717294776244, 8727539098656595, -2238530691076801),
    (487783474132216, -104655711069883, 3646527413743892, -1806820799258626, 3998386358262681, -1761374042182368, 5127016844696612, -1598011794796734, 8447864158112542, 258330042917761, 8792957919066692, 225037190557101),
    (1212251363228266, -176211632982835, 1634721523201664, -211304720688572, 2535833438544617, -110638651807909, 3032167181863467, 78215142838868, 8362386479667920, 2193717294776244, 8727539098656595, 2238530691076801),
    (404718146147996, 65479243738908, 3868549322759993, 3207452640971510, 4291824406322666, 3278866815522021, 5049060371133011, 3075885275925968, 8831838396180299, -73983015962761, 9188755242567718, -30720283430374),
    (183025444552067, 1568530203256299, 573016801739924, 1551853273156860, 6930252825069181, -2123352182054817, 8158237411312603, -157948279882595, 8655882550595947, -312675209484472, 9131734639483064, -160343199376452),
    (404718146147996, -65479243738908, 3868549322759993, -3207452640971510, 4291824406322666, -3278866815522021, 5049060371133011, -3075885275925968, 8831838396180299, 73983015962761, 9188755242567718, 30720283430374),
    (183025444552067, -1568530203256299, 573016801739924, -1551853273156860, 6930252825069181, 2123352182054817, 8158237411312603, 157948279882595, 8655882550595947, 312675209484472, 9131734639483064, 160343199376452),
    (475493188885591, -36077263543231, 4022228253190786, -2536891252062951, 4167039370928106, -542527441664048, 4196973864622032, -1727438818743478, 4668190041410247, -400112532095806, 4877160175035610, -338455009057190),
    (407927313275490, 152445937422524, 1253443319723048, 438627583060175, 2118942276030380, 3842584244108638, 2862766796511522, 2279925188573834, 3970043015492550, 1186196480769521, 4178165820179086, 1230700422313969),
    (475493188885591, 36077263543231, 4022228253190786, 2536891252062951, 4167039370928106, 542527441664048, 4196973864622032, 1727438818743478, 4668190041410247, 400112532095806, 4877160175035610, 338455009057190),
    (407927313275490, -152445937422524, 1253443319723048, -438627583060175, 2118942276030380, -3842584244108638, 2862766796511522, -2279925188573834, 3970043015492550, -1186196480769521, 4178165820179086, -1230700422313969),
    (479809329393627, 117786946173709, 1954048364512776, 863437529061558, 3344028076934406, 2295243261470472, 3564030709582978, 1798264493528586, 4404702143539968, 621603726810602, 4637344225340372, 620104360731543),
    (478916843849424, -64590497747343, 2921137598703930, -951093100167349, 3073165661902831, -4589328010773360, 4145381821896497, -846374760439497, 4538372024961772, -903338476329048, 4818019971324642, -848232882923120),
    (479809329393627, -117786946173709, 1954048364512776, -863437529061558, 3344028076934406, -2295243261470472, 3564030709582978, -1798264493528586, 4404702143539968, -621603726810602, 4637344225340372, -620104360731543),
    (478916843849424, 64590497747343, 2921137598703930, 951093100167349, 3073165661902831, 4589328010773360, 4145381821896497, 846374760439497, 4538372024961772, 903338476329048, 4818019971324642, 848232882923120),
    (3455147385902386, -1311843781684589, 3906957394514563, -1212854606560668, 4522557879231866, -1168498811577985, 5477442120768138, -1168498811577984, 6093042605485440, -1212854606560666, 6544852614097618, -1311843781684587),
    (422266279664297, 1748879308025489, 777501011429044, 1795251387761435, 4537227330308515, -1733808236802798, 6084463100651696, -701616093584008, 6379656095482690, -725599305311293, 9542006180345304, -296697078906035),
    (434080403092751, 135136418572578, 3388881711866745, 1597656020609984, 3836439702065580, 1639473716087663, 4258424018417022, 1538284428921097, 7869418520533732, -1837208795317685, 8172852138326345, -1811289110126886),
    (422266279664297, -1748879308025489, 777501011429044, -1795251387761435, 4537227330308515, 1733808236802798, 6084463100651696, 701616093584008, 6379656095482690, 725599305311293, 9542006180345304, 296697078906035),
    (434080403092751, -135136418572578, 3388881711866745, -1597656020609984, 3836439702065580, -1639473716087663, 4258424018417022, -1538284428921097, 7869418520533732, 1837208795317685, 8172852138326345, 1811289110126886),
    (1202966966857305, 0, 1826282945455471, 0, 5000000000000000, -2189275515798123, 4999999999999999, 2189275515798123, 8173717054544529, 0, 8797033033142695, 0),
    (346559586631997, 4423965506282, 1404951074290648, 27299037409003, 3977853016953697, 605599028925085, 4006582419376426, -396870391090663, 4186953868976374, -468267336731102, 4198850132535235, 712389168534063),
    (408678012022970, -123317785038278, 1177775189226668, -792195041901021, 4081784437867800, -1534094648526794, 4670613968784890, -1741307827407184, 4842621968865122, -1803014328256558, 6700844029628045, -6065279595312978),
    (346559586631997, -4423965506282, 1404951074290648, -27299037409003, 3977853016953697, -605599028925085, 4006582419376426, 396870391090663, 4186953868976374, 468267336731102, 4198850132535235, -712389168534063),
    (408678012022970, 123317785038278, 1177775189226668, 792195041901021, 4081784437867800, 1534094648526794, 4670613968784890, 1741307827407184, 4842621968865122, 1803014328256558, 6700844029628045, 6065279595312978),
    (1682185360158872, -204612304659347, 3085262177319980, -6379399512314938, 3168318988743478, -263441057101492, 3220568029106596, -3900143984796607, 4534871463279461, 801260429220044, 4936183872014336, 1864245387140852),
    (1682185360158872, 204612304659347, 3085262177319980, 6379399512314938, 3168318988743478, 263441057101492, 3220568029106596, 3900143984796607, 4534871463279461, -801260429220044, 4936183872014336, -1864245387140852),
    (1220223730387271, 378406262034495, 3476985207168720, 2764572906632208, 4523112236274319, 3323591525365322, 4981486237169632, 4414414947663296, 5454964622661390, 5734526583729764, 7691814179498589, 1179039934839113),
    (1220223730387271, -378406262034495, 3476985207168720, -2764572906632208, 4523112236274319, -3323591525365322, 4981486237169632, -4414414947663296, 5454964622661390, -5734526583729764, 7691814179498589, -1179039934839113),
    (843919752273292, 216571798546519, 1744218492731893, 317749176322986, 5870393634111942, -2607894336136176, 6380075359744058, -2755043831669490, 7395452883597989, -669781004460378, 8424273151701799, -419312992001457),
    (743133621769714, 47215744990855, 3286910849363906, -2585536822785600, 3959559677893112, -2730212954796725, 6783233433460667, -4045490669676522, 7395139295552816, -4189886846145718, 8462438573351179, -4576277887041981),
    (843919752273292, -216571798546519, 1744218492731893, -317749176322986, 5870393634111942, 2607894336136176, 6380075359744058, 2755043831669490, 7395452883597989, 669781004460378, 8424273151701799, 419312992001457),
    (743133621769714, -47215744990855, 3286910849363906, 2585536822785600, 3959559677893112, 2730212954796725, 6783233433460667, 4045490669676522, 7395139295552816, 4189886846145718, 8462438573351179, 4576277887041981),
    (748682782262301, -25086883398697, 1849021892571796, -82887046748333, 3799000134828908, -268544036425179, 4298172956533436, -290335451022130, 5139428202200768, -378512765391051, 5584161509292950, -439222326051622),
    (701749486229108, -23330571655811, 3100385649760699, -230701264393779, 3921474180083154, -275463788034392, 4483302882823268, -299708912275156, 5317767336358493, -384655112005137, 5749116393094249, -441892364301656),
    (748682782262301, 25086883398697, 1849021892571796, 82887046748333, 3799000134828908, 268544036425179, 4298172956533436, 290335451022130, 5139428202200768, 378512765391051, 5584161509292950, 439222326051622),
    (701749486229108, 23330571655811, 3100385649760699, 230701264393779, 3921474180083154, 275463788034392, 4483302882823268, 299708912275156, 5317767336358493, 384655112005137, 5749116393094249, 441892364301656),
    (670229330807499, 129709946473643, 2606038880955866, 1423359204481648, 4128716405563456, 2516747787878847, 4670108638667622, 2694545660201856, 5200045978095093, 3144146173036934, 5845158105344225, 3721922828160499),
    (747281630699295, 26980325641418, 3147539955399176, 1054229132606366, 4894127085052923, 2048195925660919, 5492299396433517, 2200968079629044, 5883887574774320, 2597039029221605, 7983398907278280, 728031438177234),
    (670229330807499, -129709946473643, 2606038880955866, -1423359204481648, 4128716405563456, -2516747787878847, 4670108638667622, -2694545660201856, 5200045978095093, -3144146173036934, 5845158105344225, -3721922828160499),
    (747281630699295, -26980325641418, 3147539955399176, -1054229132606366, 4894127085052923, -2048195925660919, 5492299396433517, -2200968079629044, 5883887574774320, -2597039029221605, 7983398907278280, -728031438177234),
    (325106024660129, -67411967201578, 490392966047320, -2835906827458608, 759220208033487, -2969358750971452, 1450047310448483, -3528787776854597, 9185693131161620, 643571634645133, 9493035882855064, 565799642786172),
    (325106024660129, 67411967201578, 490392966047320, 2835906827458608, 759220208033487, 2969358750971452, 1450047310448483, 3528787776854597, 9185693131161620, -643571634645133, 9493035882855064, -565799642786172),
    (421866369490781, 57147158011294, 2292328910722520, 799574380952768, 3325285949885650, 856101527605021, 4257961855439577, 2600029827258988, 4452844342728179, 544006327544947, 4657260093436618, 541170869048296),
    (421866369490781, -57147158011294, 2292328910722522, -799574380952767, 3325285949885652, -856101527605020, 4257961855439577, -2600029827258988, 4452844342728180, -544006327544946, 4657260093436619, -541170869048295),
    (2285262826781416, -3556188408268010, 3048052194066902, -3461859320521426, 4106969624304610, -3676580566422631, 5154202233286823, -4092433909430888, 5819778274050239, -4756819406550251, 6628695272031037, -5525956825809770),
    (1773685686213392, 1130368863971874, 3407164552826942, 3774856878646863, 3830747272577093, 3253309612258640, 4938900394932518, 2859526407143978, 6090757778575188, 2827717165865190, 6855331683925678, 3094384788692150),
    (2285262826781416, 3556188408268010, 3048052194066902, 3461859320521426, 4106969624304610, 3676580566422631, 5154202233286823, 4092433909430888, 5819778274050239, 4756819406550251, 6628695272031037, 5525956825809770),
    (1773685686213392, -1130368863971874, 3407164552826942, -3774856878646863, 3830747272577093, -3253309612258640, 4938900394932518, -2859526407143978, 6090757778575188, -2827717165865190, 6855331683925678, -3094384788692150),
    (450993778490554, 3447111392611, 4027584263404508, 263036716185799, 4508878575009515, 610547354443855, 4510086626110588, -511666071018528, 4710096252241756, -681750892316097, 4713976001152279, 812329504608902),
    (4668101630978520, 5031488736091541, 4988412994371022, 7201651987170875, 4993179578601978, 3055535701641024, 4994570653530225, 2833380733173382, 5002949057948013, 7670436131187424, 5138355370870008, 6321105401971446),
    (450993778490554, -3447111392611, 4027584263404508, -263036716185799, 4508878575009515, -610547354443855, 4510086626110588, 511666071018528, 4710096252241756, 681750892316097, 4713976001152279, -812329504608902),
    (4668101630978520, -5031488736091541, 4988412994371022, -7201651987170875, 4993179578601978, -3055535701641024, 4994570653530225, -2833380733173382, 5002949057948013, -7670436131187424, 5138355370870008, -6321105401971446),
    (302771858375090, -6804235466028, 5150029509877521, -311458678434347, 5244819738955637, 1602340821569472, 5552507008467524, 1495070921358856, 9119012272740750, 35427112980437, 9386478881623478, 27707164571119),
    (284067230871264, -10265819953602, 1246140338671266, -2488464256477846, 4859780752212851, 1302919292279952, 8508719088094748, -41066057104252, 8869573454231999, -101071044674615, 9271736620630368, -50411828564713),
    (302771858375090, 6804235466028, 5150029509877521, 311458678434347, 5244819738955637, -1602340821569472, 5552507008467524, -1495070921358856, 9119012272740750, -35427112980437, 9386478881623478, -27707164571119),
    (284067230871264, 10265819953602, 1246140338671266, 2488464256477846, 4859780752212851, -1302919292279952, 8508719088094748, 41066057104252, 8869573454231999, 101071044674615, 9271736620630368, 50411828564713),
    (1524671500425196, -1287033133834516, 2666664490088054, -2686786952733563, 2783485289617262, -3813768933991240, 5216010435408068, -6418930893960746, 5678614304682160, -5383959382850455, 7951872674185665, 345900576832853),
    (1524671500425196, 1287033133834516, 2666664490088054, 2686786952733563, 2783485289617262, 3813768933991240, 5216010435408068, 6418930893960746, 5678614304682160, 5383959382850455, 7951872674185665, -345900576832853),
    (935953256168071, -249292255548615, 1435254863486812, -406562625317804, 2398064006903044, -670148598499819, 3311007720294304, -2903716536533366, 8395614800338361, 283178712695650, 8904089573340089, 162013079404528),
    (935953256168071, 249292255548615, 1435254863486812, 406562625317804, 2398064006903044, 670148598499819, 3311007720294304, 2903716536533366, 8395614800338361, -283178712695650, 8904089573340089, -162013079404528),
    (408116008818509, 76467010495182, 1584665513743990, 394305756310583, 2383641278213794, 496772669289858, 3474768011561757, 2712557338570764, 4070201067371810, 621345006891388, 4263983828142166, 642002101262460),
    (441019841904616, -20605307974085, 3035782740351590, -386599193422807, 4177055044806608, -268899062828858, 4436268474536924, -2084627077175903, 4563038001858626, -241667283943077, 4779759490016318, -206628072313618),
    (408116008818509, -76467010495182, 1584665513743990, -394305756310583, 2383641278213794, -496772669289858, 3474768011561757, -2712557338570764, 4070201067371810, -621345006891388, 4263983828142166, -642002101262460),
    (441019841904616, 20605307974085, 3035782740351590, 386599193422807, 4177055044806608, 268899062828858, 4436268474536924, 2084627077175903, 4563038001858626, 241667283943077, 4779759490016318, 206628072313618),
    (411977104401654, -43072393032334, 4878129135287471, 2173086922880954, 5407062131843050, 2319053899625632, 5947102749995872, 1983174481335496, 8414464897909506, 275439747672576, 8754443807135468, 227952823130928),
    (474072455065386, -185901978646207, 1076120450690512, -130273827116884, 4970602456000666, -3425331859428257, 7641714612973873, -1452671435951, 8066765516039207, -128973798170262, 8566683380218271, -76690595411135),
    (411977104401654, 43072393032334, 4878129135287471, -2173086922880954, 5407062131843050, -2319053899625632, 5947102749995872, -1983174481335496, 8414464897909506, -275439747672576, 8754443807135468, -227952823130928),
    (474072455065386, 185901978646207, 1076120450690512, 130273827116884, 4970602456000666, 3425331859428257, 7641714612973873, 1452671435951, 8066765516039207, 128973798170262, 8566683380218271, 76690595411135),
    (1201289797219834, 281812612045009, 3180603567204636, 1521763790831448, 4138370595389734, 1886530372663661, 5004606203253058, 2485984104191154, 5009356126975236, 3257056004850870, 8610592958550213, -7321721616281),
    (993456438535313, 655424176934637, 2355848536396474, 2421446748245972, 3062107047589480, 3045248687226351, 3432959476646186, 3764520851835440, 5517867091720742, 5304903165289514, 5760362678351668, 6142224739357819),
    (1201289797219834, -281812612045009, 3180603567204636, -1521763790831448, 4138370595389734, -1886530372663661, 5004606203253058, -2485984104191154, 5009356126975236, -3257056004850870, 8610592958550213, 7321721616281),
    (993456438535313, -655424176934637, 2355848536396474, -2421446748245972, 3062107047589480, -3045248687226351, 3432959476646186, -3764520851835440, 5517867091720742, -5304903165289514, 5760362678351668, -6142224739357819),
    (1181822026506667, -86125705285044, 1913925213631635, -112305714170779, 2533632046865328, -5957332447544591, 4487972458421311, -6695275785982, 5432639385206934, -17915588440473, 5926011619551881, 229102868039146),
    (1316762769682568, 454838920132141, 2231636032077264, 717319864412519, 3468409628260380, 3058129845212116, 3844390845995404, 2564052132799716, 5774567823413145, 1422715931824663, 6258414799237134, 1485391065837364),
    (1181822026506667, 86125705285044, 1913925213631635, 112305714170779, 2533632046865328, 5957332447544591, 4487972458421311, 6695275785982, 5432639385206934, 17915588440473, 5926011619551881, -229102868039146),
    (1316762769682568, -454838920132141, 2231636032077264, -717319864412519, 3468409628260380, -3058129845212116, 3844390845995404, -2564052132799716, 5774567823413145, -1422715931824663, 6258414799237134, -1485391065837364),
    (1085875659931088, -103358397201558, 1788836819783116, -153454992253364, 3633927008679883, -499441330999542, 4498934364189804, -621865524702283, 5124539356823925, -710164333582479, 5597129555007794, -839401764960287),
    (1078537498338435, -100919099886248, 1839228909992972, -158935064321197, 2849236779239048, -268664004254685, 4473069140059842, -624866032572607, 5039806770599387, -701779514030064, 5513764728494152, -832234605858959),
    (1085875659931088, 103358397201558, 1788836819783116, 153454992253364, 3633927008679883, 499441330999542, 4498934364189804, 621865524702283, 5124539356823925, 710164333582479, 5597129555007794, 839401764960287),
    (1078537498338435, 100919099886248, 1839228909992972, 158935064321197, 2849236779239048, 268664004254685, 4473069140059842, 624866032572607, 5039806770599387, 701779514030064, 5513764728494152, 832234605858959),
    (380115830903184, -134646691166206, 1860482682655698, 3440295518042600, 2180091727337153, 3443507661112450, 3850631407933083, 1621417646351160, 9046749868764322, 797622675566656, 9385200844540028, 811549605927316),
    (380115830903184, 134646691166206, 1860482682655695, -3440295518042598, 2180091727337150, -3443507661112450, 3850631407933082, -1621417646351161, 9046749868764322, -797622675566656, 9385200844540030, -811549605927316),
    (338170011012380, 34917105760594, 1339372071749196, 193945208171206, 3336069331040692, 386934624585504, 3660447728778140, 2005989292519633, 3816412532704640, 367262778190605, 3955178942881175, 366400982132130),
    (338170011012380, -34917105760594, 1339372071749196, -193945208171206, 3336069331040694, -386934624585504, 3660447728778138, -2005989292519634, 3816412532704642, -367262778190605, 3955178942881177, -366400982132130),
    (1369174076559512, -159331334369576, 2123438211990085, -195281192539198, 3845496947135127, -3271474177796249, 6154503052864868, -3271474177796244, 7876561788009915, -195281192539197, 8630825923440488, -159331334369575),
    (1181481443666340, -903312517682213, 2184460816942215, -1736593919260244, 3069147752727598, -2607525290884754, 3685193129602408, -4250435074614508, 3689993731095804, -3626087905752764, 6313269912257267, -4373434860388298),
    (1181481443666340, 903312517682213, 2184460816942215, 1736593919260244, 3069147752727598, 2607525290884754, 3685193129602408, 4250435074614508, 3689993731095804, 3626087905752764, 6313269912257267, 4373434860388298),
    (318973145268755, -38141850468112, 668084424139567, -3592615329239156, 969213801255187, -3710978495542226, 1724987888117093, -3927950079420644, 8978720950913479, -32120864791541, 9281615339179952, -134707359143541),
    (307362304567620, -20751039477280, 876865161486863, -2298347507067984, 1159855278848832, -2460951410995270, 1851806542175990, -2796421639065600, 9213445631933756, 606501688707025, 9534236490904494, 569958934436232),
    (318973145268755, 38141850468112, 668084424139567, 3592615329239156, 969213801255187, 3710978495542226, 1724987888117093, 3927950079420644, 8978720950913479, 32120864791541, 9281615339179952, 134707359143541),
    (307362304567620, 20751039477280, 876865161486863, 2298347507067984, 1159855278848832, 2460951410995270, 1851806542175990, 2796421639065600, 9213445631933756, -606501688707025, 9534236490904494, -569958934436232),
    (694978515112619, -42235689605154, 3137333744998354, -488357662547477, 3969621800021868, -581037123444392, 4570548328478425, -638197211558159, 5246264711741596, -751212930785771, 5693062777488449, -878299273999136),
    (741069487399807, -45202333418278, 1839797811257809, -157881712724476, 3839227533513488, -565174743592388, 4370908532643914, -615875659666293, 5050493756783362, -733169525193694, 5511166342359671, -868468667080228),
    (694978515112619, 42235689605154, 3137333744998354, 488357662547477, 3969621800021868, 581037123444392, 4570548328478425, 638197211558159, 5246264711741596, 751212930785771, 5693062777488449, 878299273999136),
    (741069487399807, 45202333418278, 1839797811257809, 157881712724476, 3839227533513488, 565174743592388, 4370908532643914, 615875659666293, 5050493756783362, 733169525193694, 5511166342359671, 868468667080228),
    (874997015950748, -783133382892161, 1892887104223572, -3072022498917536, 2534491408702056, -3793476606443260, 2738948713354040, -4737059842499042, 3987599656434530, -6908691588354606, 4104274322218226, -8077154123349672),
    (1327896804825957, -258101664254322, 3755002110931872, -1982833305456791, 5000000000000000, -3404887714507660, 5000000000000000, -2687295007998553, 6244997889068128, -1982833305456791, 8672103195174043, -258101664254322),
    (376624229447619, -64875611896521, 3615575399744538, -1816695171850838, 3987067467688727, -1896088517206340, 4577158122139065, -2741942578914052, 8827025352191558, 117167279740194, 9186205655642384, 64231220315602),
    (583026546696559, 49358651849833, 1045047287716554, -109846543583998, 7560599729445212, 3174622088197955, 8271984158180867, 347387231282557, 8812216837978434, 358531980277660, 9222133004763626, 211429219835591),
    (376624229447619, 64875611896521, 3615575399744538, 1816695171850838, 3987067467688727, 1896088517206340, 4577158122139065, 2741942578914052, 8827025352191558, -117167279740194, 9186205655642384, -64231220315602),
    (583026546696559, -49358651849833, 1045047287716554, 109846543583998, 7560599729445212, -3174622088197955, 8271984158180867, -347387231282557, 8812216837978434, -358531980277660, 9222133004763626, -211429219835591),
    (1229953915508414, 135739804326783, 3995061733967222, 396063550652443, 4859659848046973, 420877373283475, 4965141694490245, 4172394364977900, 7251923195208169, 295375855667699, 8407420200558878, 189375601156555),
    (1229953915508414, -135739804326783, 3995061733967222, -396063550652443, 4859659848046973, -420877373283475, 4965141694490247, -4172394364977900, 7251923195208169, -295375855667700, 8407420200558878, -189375601156556),
    (1219503401216478, 951164069978838, 2183999398464046, 1511753400263201, 3128940897649266, 3610087380093968, 3816978887173714, 4453935629738258, 4406739912971293, 5613730113263629, 5022745573751034, 6989357259610790),
    (1673685576647354, 429462492997556, 2960349466697047, 628112585388082, 5064132800060703, 2805859536500308, 5373242105234398, 3502720628772222, 6444870767432672, 1414974185612974, 8144570536094237, 658205051326261),
    (1219503401216478, -951164069978838, 2183999398464046, -1511753400263201, 3128940897649266, -3610087380093968, 3816978887173714, -4453935629738258, 4406739912971293, -5613730113263629, 5022745573751034, -6989357259610790),
    (1673685576647354, -429462492997556, 2960349466697047, -628112585388082, 5064132800060703, -2805859536500308, 5373242105234398, -3502720628772222, 6444870767432672, -1414974185612974, 8144570536094237, -658205051326261),
    (246407237285633, 0, 5137096521081929, -1484868802118029, 5137096521081929, 1484868802118029, 5362257643883600, 0, 9094457370959242, 0, 9315109728507268, 0),
    (432398116545537, 30972009960143, 4084205654642536, 3491996286402480, 4519210289921413, 3681556776378817, 5553669701748655, 3612542648773154, 8048497663687402, -121489228434432, 8443014861213318, -122850255706164),
    (579191857383876, -260389080762671, 1159992521741253, 12508765100524, 6980239309382781, -3512882764519742, 8156597472648409, -1969474319481862, 8194695514224944, -522042722633872, 8572726104768709, -509558469325230),
    (432398116545537, -30972009960143, 4084205654642536, -3491996286402480, 4519210289921413, -3681556776378817, 5553669701748655, -3612542648773154, 8048497663687402, 121489228434432, 8443014861213318, 122850255706164),
    (579191857383876, 260389080762671, 1159992521741253, -12508765100524, 6980239309382781, 3512882764519742, 8156597472648409, 1969474319481862, 8194695514224944, 522042722633872, 8572726104768709, 509558469325230),
    (205338448530373, 1700957466310240, 497295861714038, 1610842737227404, 5184196054434389, 2197091878940158, 8169039542794924, 1572465288628594, 8431695725322919, 1501611424772359, 9429701966519038, -95988441728793),
    (324653388699731, -72433420278206, 4593409666891387, 2735748282170488, 4638878161895226, 422492813361898, 4868595960393791, 2670053475692556, 8799369870913382, 500095884869980, 9067155239061178, 475106977207043),
    (205338448530373, -1700957466310240, 497295861714038, -1610842737227404, 5184196054434389, -2197091878940158, 8169039542794924, -1572465288628594, 8431695725322919, -1501611424772359, 9429701966519038, 95988441728793),
    (324653388699731, 72433420278206, 4593409666891387, -2735748282170488, 4638878161895226, -422492813361898, 4868595960393791, -2670053475692556, 8799369870913382, -500095884869980, 9067155239061178, -475106977207043),
    (1497546731509557, 148104816447482, 2352078536240478, 43205554941717, 4796546964804509, 3164068075195046, 5422251597817149, 3961780205306119, 7229124268428264, 2098394720309778, 8001993534443335, 2030035924248133),
    (1368094408225526, -322932164109524, 2211071295918032, -708738198243220, 3466836324129769, -658195992922367, 5963286628364000, -5067974766446393, 6776896670421635, 1359242778961062, 7460308100453891, 1419956464275450),
    (1497546731509557, -148104816447482, 2352078536240478, -43205554941717, 4796546964804509, -3164068075195046, 5422251597817149, -3961780205306119, 7229124268428264, -2098394720309778, 8001993534443335, -2030035924248133),
    (1368094408225526, 322932164109524, 2211071295918032, 708738198243220, 3466836324129769, 658195992922367, 5963286628364000, 5067974766446393, 6776896670421635, -1359242778961062, 7460308100453891, -1419956464275450),
    (1175539106668245, -254950281244084, 2171729378826116, -477115084964151, 2997907905864504, -651904223222198, 4190817028899482, -1093227441853461, 4885177136763169, -1328872698611230, 5329405455935220, -1601713855824074),
    (1175539106668245, 254950281244084, 2171729378826116, 477115084964151, 2997907905864504, 651904223222198, 4190817028899482, 1093227441853461, 4885177136763169, 1328872698611230, 5329405455935220, 1601713855824074),
    (1570530534762227, 4287401528142419, 2072204967709530, 3946129920392106, 5016698233224020, 2723442318496621, 5562866835174235, 2286295391109804, 6265306753195221, 2135682854051705, 6888673968238738, 2056172928541562),
    (890327994655845, 99731433250945, 3574289895305726, 2826954644341924, 4001690141251616, 2453995961365294, 5576142804948492, 1386864722524999, 6144047345292843, 1387680772775558, 6730015841941722, 1424102384547098),
    (1570530534762227, -4287401528142419, 2072204967709530, -3946129920392106, 5016698233224020, -2723442318496621, 5562866835174235, -2286295391109804, 6265306753195221, -2135682854051705, 6888673968238738, -2056172928541562),
    (890327994655845, -99731433250945, 3574289895305726, -2826954644341924, 4001690141251616, -2453995961365294, 5576142804948492, -1386864722524999, 6144047345292843, -1387680772775558, 6730015841941722, -1424102384547098),
    (1427236483050374, -45267133994938, 5020822122587707, 3291401301374658, 5044516459991957, 2467999761297833, 5892637985918132, 1998715503812647, 7367309465390531, 801839379369118, 8525026201942532, 482276372799757),
    (1190799304581098, -931963653240782, 2130776701957613, -1598351610600760, 3035298016477360, -3127443634308128, 3438713148445690, -3771389886421088, 5612578259615285, -5249786359711254, 5868956366907393, -6116791833946524),
    (1427236483050374, 45267133994938, 5020822122587707, -3291401301374658, 5044516459991957, -2467999761297833, 5892637985918132, -1998715503812647, 7367309465390531, -801839379369118, 8525026201942532, -482276372799757),
    (1190799304581098, 931963653240782, 2130776701957613, 1598351610600760, 3035298016477360, 3127443634308128, 3438713148445690, 3771389886421088, 5612578259615285, 5249786359711254, 5868956366907393, 6116791833946524),
    (761729503608552, 142220412306791, 3205196377584990, 1647307868389322, 3438043123133558, 1401158109104742, 3941850745684441, 811551347542531, 4539439094493460, 239411793896196, 4767254090007575, 176380868411688),
    (2649929018939448, 3119634063633940, 2952916254696916, 2874151122617980, 4173112195550313, 1606896179803341, 4469596269600194, 1323180101877671, 4890901131261530, 979318073046562, 5115297974137981, 869425192932502),
    (761729503608552, -142220412306791, 3205196377584990, -1647307868389322, 3438043123133558, -1401158109104742, 3941850745684441, -811551347542531, 4539439094493460, -239411793896196, 4767254090007575, -176380868411688),
    (2649929018939448, -3119634063633940, 2952916254696916, -2874151122617980, 4173112195550313, -1606896179803341, 4469596269600194, -1323180101877671, 4890901131261530, -979318073046562, 5115297974137981, -869425192932502),
    (3164945051959555, 1231594941119694, 3614575537622479, 1176945020564274, 4542655262257252, 1147894739021853, 5201072126485562, 1198851054158786, 5876761963365369, 1298003229136944, 6314254466591670, 1435493457266674),
    (3164945051959555, -1231594941119694, 3614575537622479, -1176945020564274, 4542655262257252, -1147894739021853, 5201072126485562, -1198851054158786, 5876761963365369, -1298003229136944, 6314254466591670, -1435493457266674),
    (1927420488983998, -3703370797428024, 2190666208173524, -3444543096812014, 2754795863802140, -2954964472513272, 3980354788010592, -1678222692256784, 4182329195790181, -1461099582042768, 4364181710609169, -1345492046149117),
    (534778833212423, -52082728355508, 3537069322490884, -1564607304941764, 3706174760092556, -1274595301181172, 3935768326049844, -366993239207939, 4350446306045520, -207012334121487, 4533128575839769, -145258249514458),
    (1927420488983998, 3703370797428024, 2190666208173524, 3444543096812014, 2754795863802140, 2954964472513272, 3980354788010592, 1678222692256784, 4182329195790181, 1461099582042768, 4364181710609169, 1345492046149117),
    (534778833212423, 52082728355508, 3537069322490884, 1564607304941764, 3706174760092556, 1274595301181172, 3935768326049844, 366993239207939, 4350446306045520, 207012334121487, 4533128575839769, 145258249514458),
    (1111878772558393, -287583135315456, 4610375591126191, -1109730299590138, 4999999999999999, -5671861317890503, 5000000000000000, -3665542929576753, 5389624408873810, -1109730299590138, 8888121227441607, -287583135315456),
    (357917694007684, -231379098065579, 3171445715616865, -1578707753937583, 3471058870384388, -1621296801530932, 3899572022650014, -2913545109968268, 9095842685670872, 1586987573465621, 9399234066250300, 1499347400683556),
    (357917694007684, 231379098065579, 3171445715616865, 1578707753937583, 3471058870384388, 1621296801530932, 3899572022650014, 2913545109968268, 9095842685670872, -1586987573465621, 9399234066250300, -1499347400683556),
    (484578629292518, 33096874416522, 3334051535067898, -538353708417806, 4627756931776740, -687697888244264, 6283183726257534, -1217364629035956, 6580743878177119, -1265173360661196, 8192967917173629, -438809175024317),
    (449387321462752, 3562348774237, 2853074279497494, -629222525977893, 4058381798055165, -857488456239805, 5750107030507345, -1468497754336443, 6082778790252859, -1512327034074920, 6669786965806790, -1642163819259112),
    (484578629292518, -33096874416522, 3334051535067898, 538353708417806, 4627756931776740, 687697888244264, 6283183726257534, 1217364629035956, 6580743878177119, 1265173360661196, 8192967917173629, 438809175024317),
    (449387321462752, -3562348774237, 2853074279497494, 629222525977893, 4058381798055165, 857488456239805, 5750107030507345, 1468497754336443, 6082778790252859, 1512327034074920, 6669786965806790, 1642163819259112),
    (1215723015982819, -421738295629022, 2086943414750238, -631031098598326, 3309537869625507, -1082846434119731, 4601954885460772, -2919252771622985, 5163021744972667, -3281513475809488, 5905035733611419, -3945686258632840),
    (1382553731129458, -257605956260496, 2276905804061278, -312940339472709, 4478910695537644, -1897240902197687, 5495666467573395, -2447955886491012, 5974505237548916, -2845172043045988, 7865469358523444, -770872147906144),
    (1215723015982819, 421738295629022, 2086943414750238, 631031098598326, 3309537869625507, 1082846434119731, 4601954885460772, 2919252771622985, 5163021744972667, 3281513475809488, 5905035733611419, 3945686258632840),
    (1382553731129458, 257605956260496, 2276905804061278, 312940339472709, 4478910695537644, 1897240902197687, 5495666467573395, 2447955886491012, 5974505237548916, 2845172043045988, 7865469358523444, 770872147906144),
    (513406823993580, 0, 4587586525535304, -1672356642631624, 4587586525535304, 1672356642631624, 7510794416887823, 0, 7970304932171177, 0, 8833189612736808, 0),
    (1432588637450474, 485996692461192, 2521884012231072, 806371729700122, 4166551005753938, 2014790520527328, 5037497755313498, 2595115535387039, 5306234609165329, 3208378321148904, 7792814924199221, 769587797665018),
    (1174517984328223, 689530877008964, 2078047708653756, 1156186150591468, 3335998564169756, 2452755449591413, 4108056147400412, 3009720510149399, 4526961759195950, 3786773005339724, 5052917074703880, 4705473454750731),
    (1432588637450474, -485996692461192, 2521884012231072, -806371729700122, 4166551005753938, -2014790520527328, 5037497755313498, -2595115535387039, 5306234609165329, -3208378321148904, 7792814924199221, -769587797665018),
    (1174517984328223, -689530877008964, 2078047708653756, -1156186150591468, 3335998564169756, -2452755449591413, 4108056147400412, -3009720510149399, 4526961759195950, -3786773005339724, 5052917074703880, -4705473454750731),
    (1408706290493473, 54629481343362, 2191529889925268, -24142103862722, 5359003555861098, 2682251130176540, 5996508296179557, 3241820856032670, 7646879773664791, 628437860627107, 8537139580278235, 382937661076234),
    (1389592425990988, -404652548825099, 2229182188253982, -806261764186080, 3481833682989374, -687304873846324, 6959900895099450, -5933117834560148, 7791164742896065, 82083154466914, 8578180826969057, -6292228004124),
    (1408706290493473, -54629481343362, 2191529889925268, 24142103862722, 5359003555861098, -2682251130176540, 5996508296179557, -3241820856032670, 7646879773664791, -628437860627107, 8537139580278235, -382937661076234),
    (1389592425990988, 404652548825099, 2229182188253982, 806261764186080, 3481833682989374, 687304873846324, 6959900895099450, 5933117834560148, 7791164742896065, -82083154466914, 8578180826969057, 6292228004124),
    (800981035805398, -43281042891771, 1250755624591002, -112563695773373, 1921056484727050, -85909443965649, 2450663003201688, 96977733293436, 8415493068348928, 1991812284680118, 8751703291473224, 2020779145773041),
    (437380102531794, -87787112990350, 3671410789375576, -1802430080553923, 4012350805320076, -1772322478369611, 4782184679907829, -1711294746243044, 8868747246999830, 106286852006360, 9216939883390958, 56736022029970),
    (800981035805398, 43281042891771, 1250755624591002, 112563695773373, 1921056484727050, 85909443965649, 2450663003201688, -96977733293436, 8415493068348928, -1991812284680118, 8751703291473224, -2020779145773041),
    (437380102531794, 87787112990350, 3671410789375576, 1802430080553923, 4012350805320076, 1772322478369611, 4782184679907829, 1711294746243044, 8868747246999830, -106286852006360, 9216939883390958, -56736022029970),
    (237593912118584, 0, 4942054155526824, -1286340183843677, 4942054155526827, 1286340183843676, 5884434083808021, 0, 9241435340287962, 0, 9464554017615646, 0),
    (444371940567556, -94600069537744, 1107720236901480, -199323956237314, 2469338169649558, -559168045150442, 3437974032288974, -2796646719151364, 3997025548418201, -624370897344669, 4188720017714562, -646154628237564),
    (444900682042445, 19146322801838, 3366103119364226, 345793520784521, 3951697539850418, 350427606942213, 4444762152640467, 2021328838462870, 4579584306938546, 228632042342685, 4776979135093299, 199968925198055),
    (444371940567556, 94600069537744, 1107720236901480, 199323956237314, 2469338169649558, 559168045150442, 3437974032288974, 2796646719151364, 3997025548418201, 624370897344669, 4188720017714562, 646154628237564),
    (444900682042445, -19146322801838, 3366103119364226, -345793520784521, 3951697539850418, -350427606942213, 4444762152640467, -2021328838462870, 4579584306938546, -228632042342685, 4776979135093299, -199968925198055),
    (826746547148753, -19075393724660, 1831815314031529, -42778277867016, 5033732666198130, 1893604951253954, 5705894179590711, 2010162242212875, 6163226911573658, 2258435967052806, 7987117118069168, 694393622412722),
    (675665233846330, 36091572642039, 3261991144541542, 1488358644597344, 3911638468020653, 1547811092854163, 5296226338999593, 2584886930851190, 5778195185103248, 2742594493560460, 6494127408462531, 3105468552121132),
    (826746547148753, 19075393724660, 1831815314031529, 42778277867016, 5033732666198130, -1893604951253954, 5705894179590711, -2010162242212875, 6163226911573658, -2258435967052806, 7987117118069168, -694393622412722),
    (675665233846330, -36091572642039, 3261991144541542, -1488358644597344, 3911638468020653, -1547811092854163, 5296226338999593, -2584886930851190, 5778195185103248, -2742594493560460, 6494127408462531, -3105468552121132),
    (238119207412268, 67481947936, 4521041191165877, 875558671385082, 5163122345791006, -1279410333167755, 5943222656944649, 501242475358990, 9128041669152440, 941941372431, 9341706822265334, 869536218021),
    (238119207412268, -67481947936, 4521041191165875, -875558671385082, 5163122345791006, 1279410333167756, 5943222656944650, -501242475358990, 9128041669152440, -941941372431, 9341706822265334, -869536218021),
    (1504567513656264, 479374577495232, 2808175996606755, 910021198800316, 3945425193802258, 1226771191860702, 5122463536511250, 2682322602555896, 5496176971671706, 3265634532875734, 7763615197405836, 725122695752500),
    (1275035477442156, 713205938826453, 2376132012007559, 1332021711397122, 3355280490941392, 1786006694380442, 4308629284139642, 3149566200691437, 4855912355090167, 3840779232816324, 5494405095631607, 4764925175936324),
    (1504567513656264, -479374577495232, 2808175996606755, -910021198800316, 3945425193802258, -1226771191860702, 5122463536511250, -2682322602555896, 5496176971671706, -3265634532875734, 7763615197405836, -725122695752500),
    (1275035477442156, -713205938826453, 2376132012007559, -1332021711397122, 3355280490941392, -1786006694380442, 4308629284139642, -3149566200691437, 4855912355090167, -3840779232816324, 5494405095631607, -4764925175936324),
    (3416254912952262, -1718560024100864, 3892491537841592, -1580917042399452, 4619281908128066, -1512491879649243, 5380718091871936, -1512491879649243, 6107508462158410, -1580917042399451, 6583745087047740, -1718560024100864),
    (234865906719037, -55086434230, 4574230310279768, -872873288490885, 5211400860237572, 1274998948202880, 5999783317541240, -493079327609637, 9249384685451124, -650334351070, 9469983962161430, -586140662787),
    (234865906719037, 55086434230, 4574230310279767, 872873288490885, 5211400860237571, -1274998948202881, 5999783317541239, 493079327609638, 9249384685451124, 650334351070, 9469983962161430, 586140662787),
    (526892621668500, 52477635045267, 3493518130196428, 1450605169179626, 3640483819736380, 1187836757287299, 3843742828719822, 484486324915628, 4257627113907112, 161137114027601, 4420656440703582, 98751773905596),
    (2298879516020776, 3514612992841012, 2526431692888416, 3281985509731782, 3046910610580829, 2578657296309106, 4098186556152524, 1535712845892402, 4275454360230846, 1328767238842256, 4434035222873215, 1213995101133545),
    (526892621668500, -52477635045267, 3493518130196428, -1450605169179626, 3640483819736380, -1187836757287299, 3843742828719822, -484486324915628, 4257627113907112, -161137114027601, 4420656440703582, -98751773905596),
    (2298879516020776, -3514612992841012, 2526431692888416, -3281985509731782, 3046910610580829, -2578657296309106, 4098186556152524, -1535712845892402, 4275454360230846, -1328767238842256, 4434035222873215, -1213995101133545),
    (1203307027639871, 154357433749522, 1779124028545358, 305551959910621, 6262442701886612, -3475630804768567, 7001082531806240, -1217795369862589, 8018376383273182, -978505092850217, 8518729471215353, -847017339592458),
    (1005646838946893, 276350741172950, 1556786558448151, 472861833557083, 2608639418087913, 773840629863024, 3333408173124892, 3114889820860550, 7632067620679781, -810836951529920, 8139586347243405, -725879750858231),
    (1203307027639871, -154357433749522, 1779124028545358, -305551959910621, 6262442701886612, 3475630804768567, 7001082531806240, 1217795369862589, 8018376383273182, 978505092850217, 8518729471215353, 847017339592458),
    (1005646838946893, -276350741172950, 1556786558448151, -472861833557083, 2608639418087913, -773840629863024, 3333408173124892, -3114889820860550, 7632067620679781, 810836951529920, 8139586347243405, 725879750858231),
    (518968954757681, -28617337114998, 3308359591066624, -901865095161940, 3559679488440719, -889919804369632, 4948364104980945, -618983298078134, 9070954359786262, 56698255446714, 9470245874135766, 39013217449537),
    (370370378050854, -28056518829482, 2787618193613128, 447590868968873, 3185071865313538, 440668392574489, 3584669278252078, 486429967170687, 7893502870647050, 906147718554228, 8163093165549192, 916397554333314),
    (518968954757681, 28617337114998, 3308359591066624, 901865095161940, 3559679488440719, 889919804369632, 4948364104980945, 618983298078134, 9070954359786262, -56698255446714, 9470245874135766, -39013217449537),
    (370370378050854, 28056518829482, 2787618193613128, -447590868968873, 3185071865313538, -440668392574489, 3584669278252078, -486429967170687, 7893502870647050, -906147718554228, 8163093165549192, -916397554333314),
    (1148662502688496, 306775120831131, 3232205670671639, 1512576071457557, 4168770720070168, 1879289845858741, 5080980891184728, 2619853222539676, 5327144106275579, 3225580235666058, 7838586122547675, 776393769328836),
    (952474761991471, 484207894054673, 2559399944371478, 1914993597327617, 3322285481651452, 2372173635239592, 4140968133825968, 3076248820696910, 4532486977960206, 3854996975151596, 5036711367846719, 4771875061469253),
    (1148662502688496, -306775120831131, 3232205670671639, -1512576071457557, 4168770720070168, -1879289845858741, 5080980891184728, -2619853222539676, 5327144106275579, -3225580235666058, 7838586122547675, -776393769328836),
    (952474761991471, -484207894054673, 2559399944371478, -1914993597327617, 3322285481651452, -2372173635239592, 4140968133825968, -3076248820696910, 4532486977960206, -3854996975151596, 5036711367846719, -4771875061469253),
    (603063682791300, 62600270862418, 1099822345287059, -117229143595394, 7351605985919644, 3492990453580188, 7945353958410321, 562351195792602, 8489750774885216, 585416548530304, 8891436550386534, 455190557106542),
    (396219915404663, -71352754692530, 3669314177772874, -1813863756860743, 4060749140069862, -1902649761351042, 4619488686690748, -2758830910400060, 8432476914581950, 281476449855926, 8782579731625720, 242062513355892),
    (603063682791300, -62600270862418, 1099822345287059, 117229143595394, 7351605985919644, -3492990453580188, 7945353958410321, -562351195792602, 8489750774885216, -585416548530304, 8891436550386534, -455190557106542),
    (396219915404663, 71352754692530, 3669314177772874, 1813863756860743, 4060749140069862, 1902649761351042, 4619488686690748, 2758830910400060, 8432476914581950, -281476449855926, 8782579731625720, -242062513355892),
    (1195581739419472, -784403872119944, 2137793730159838, -1330394312036428, 3201407727362776, -2807797449529494, 3878000050592422, -3540348708740020, 3945946057993908, -4163121197967133, 6462013614506646, -4166193310463141),
    (1195581739419472, 784403872119944, 2137793730159838, 1330394312036428, 3201407727362776, 2807797449529494, 3878000050592422, 3540348708740020, 3945946057993908, 4163121197967133, 6462013614506646, 4166193310463141),
    (283257980799546, 2060779839716261, 313914591843048, -73003936892981, 4832575431023193, 514680449488256, 5288639050540248, 491907402037919, 5486816852036376, 476521843957036, 9583180959975078, 324409740414413),
    (350830373400513, -59823869487014, 1096282453555022, -186170493259621, 2950908983108000, -1125892813024431, 3149398252148226, -1102018278301971, 5852412940300571, 997571121680607, 6047877633929012, 985012178248608),
    (283257980799546, -2060779839716261, 313914591843048, 73003936892981, 4832575431023193, -514680449488256, 5288639050540248, -491907402037919, 5486816852036376, -476521843957036, 9583180959975078, -324409740414413),
    (350830373400513, 59823869487014, 1096282453555022, 186170493259621, 2950908983108000, 1125892813024431, 3149398252148226, 1102018278301971, 5852412940300571, -997571121680607, 6047877633929012, -985012178248608),
    (1928324014004443, 3823660133119792, 2401903417088202, 3482983145184012, 4407799112599998, 2016178475444068, 4852252318198269, 1701851642436946, 5599556553789676, 932715850750992, 6015887347141918, 787153222222750),
    (904970365356794, 94720008398132, 3508197732077511, 2235439134593720, 3891099648399987, 1891401088257906, 4986398014908985, 275530214039340, 5592083333077836, 196626304841651, 6038761920450884, 89944827602910),
    (1928324014004443, -3823660133119792, 2401903417088202, -3482983145184012, 4407799112599998, -2016178475444068, 4852252318198269, -1701851642436946, 5599556553789676, -932715850750992, 6015887347141918, -787153222222750),
    (904970365356794, -94720008398132, 3508197732077511, -2235439134593720, 3891099648399987, -1891401088257906, 4986398014908985, -275530214039340, 5592083333077836, -196626304841651, 6038761920450884, -89944827602910),
    (946501068964660, 146003561223320, 2593017179831008, 504064055397842, 3338775671360868, 632605455717164, 4112611067722566, 776057333118407, 5086438310101418, 1158787612838865, 5530388188091228, 1356512104505529),
    (946501068964660, -146003561223320, 2593017179831008, -504064055397842, 3338775671360868, -632605455717164, 4112611067722566, -776057333118407, 5086438310101418, -1158787612838865, 5530388188091228, -1356512104505529),
    (937950643517923, 165533619607150, 2500125960193936, 540550410825534, 3167779052326084, 659602790521103, 4261758537083946, 1007146286408754, 4938461273347485, 1218420111566657, 5378459975969053, 1459967490796389),
    (937950643517923, -165533619607150, 2500125960193936, -540550410825534, 3167779052326084, -659602790521103, 4261758537083946, -1007146286408754, 4938461273347485, -1218420111566657, 5378459975969053, -1459967490796389),
    (478272324296641, 151210051676427, 1027212574591897, 75720036890028, 5585849798182286, 3084972663795086, 8149707941165609, 51048564714439, 8581834910001297, 157403889330505, 9105141603135772, 81325151223848),
    (386957990954110, 22951235977249, 4848977716647777, -2074134478611014, 5330538397656810, -2199876832958824, 5900832871003632, -1929577521973701, 8863190123472683, -123850399407341, 9223408461596488, -93297538873041),
    (478272324296641, -151210051676427, 1027212574591897, -75720036890028, 5585849798182286, -3084972663795086, 8149707941165609, -51048564714439, 8581834910001297, -157403889330505, 9105141603135772, -81325151223848),
    (386957990954110, -22951235977249, 4848977716647777, 2074134478611014, 5330538397656810, 2199876832958824, 5900832871003632, 1929577521973701, 8863190123472683, 123850399407341, 9223408461596488, 93297538873041),
    (1294588184548092, 196611804479240, 2103463397976511, 233111506144549, 4087925444226367, 1121453649304772, 5521055546492041, 2274453948695790, 5959465541354704, 2555613187093234, 7837061231804290, 692019743131026),
    (1166861559039628, 351616374395662, 1909254716429305, 482389901311118, 3510574597721830, 1562387006899896, 4840099227269514, 2713860324052790, 5375826598018950, 3005459486356562, 6115624866628373, 3549108422399740),
    (1294588184548092, -196611804479240, 2103463397976511, -233111506144549, 4087925444226367, -1121453649304772, 5521055546492041, -2274453948695790, 5959465541354704, -2555613187093234, 7837061231804290, -692019743131026),
    (1166861559039628, -351616374395662, 1909254716429305, -482389901311118, 3510574597721830, -1562387006899896, 4840099227269514, -2713860324052790, 5375826598018950, -3005459486356562, 6115624866628373, -3549108422399740),
    (1149089122597526, -124462361242728, 4536376767679841, -434644452179872, 4646184859653051, -4224941748341646, 5548081492083868, -463801439162916, 6897369025205101, -379852581198345, 8347489124374760, -217687279062515),
    (1149089122597526, 124462361242728, 4536376767679841, 434644452179872, 4646184859653051, 4224941748341646, 5548081492083868, 463801439162916, 6897369025205101, 379852581198345, 8347489124374760, 217687279062515),
    (1265542841833534, 253048920459640, 2053683466606878, 286670681128369, 3610206842457480, 1553312451651078, 4160656993862366, 1797833283416782, 7871638142611228, 3169487326982728, 8445780909677171, 3417004704577902),
    (946005913592060, -13805165982991, 3984535206259008, -2612117344944988, 4495719791968399, -2383940210326868, 7152561135186987, -160131307039566, 7887019155848828, -122783206441591, 8756399738977424, -113201346494622),
    (1265542841833534, -253048920459640, 2053683466606878, -286670681128369, 3610206842457480, -1553312451651078, 4160656993862366, -1797833283416782, 7871638142611228, -3169487326982728, 8445780909677171, -3417004704577902),
    (946005913592060, 13805165982991, 3984535206259008, 2612117344944988, 4495719791968399, 2383940210326868, 7152561135186987, 160131307039566, 7887019155848828, 122783206441591, 8756399738977424, 113201346494622),
    (621802032892964, 124382870827438, 1050719037359895, -130036679582281, 8347372807376711, 3112913450693844, 8565088702961483, 1433011047139296, 8887210489529491, 344745889999177, 9240634761034778, 255017084612014),
    (369453334599763, -80299348436922, 3347122771986152, -3184930247022896, 3719291487502133, -3329630194544858, 4430533877310546, -4006789758487175, 8753120717489754, 179825297215415, 9130324722040794, 103760672197100),
    (621802032892964, -124382870827438, 1050719037359895, 130036679582281, 8347372807376711, -3112913450693844, 8565088702961483, -1433011047139296, 8887210489529491, -344745889999177, 9240634761034778, -255017084612014),
    (369453334599763, 80299348436922, 3347122771986152, 3184930247022896, 3719291487502133, 3329630194544858, 4430533877310546, 4006789758487175, 8753120717489754, -179825297215415, 9130324722040794, -103760672197100),
    (1130780450382086, -1115193135835431, 2054128423968817, -1845461702419974, 2660009430609648, -3856108695224114, 3038682130424164, -4659334777810185, 4705266944629397, -6650749604090220, 4905209499157850, -7837757458983164),
    (1405449450229223, 168792326725672, 3951309808297448, 2084318691925749, 5005141994106560, 3463928666242758, 5193980989830531, 2695608027890825, 7035254532784685, 756109709164324, 8346190796185033, 488460998505121),
    (1130780450382086, 1115193135835431, 2054128423968817, 1845461702419974, 2660009430609648, 3856108695224114, 3038682130424164, 4659334777810185, 4705266944629397, 6650749604090220, 4905209499157850, 7837757458983164),
    (1405449450229223, -168792326725672, 3951309808297448, -2084318691925749, 5005141994106560, -3463928666242758, 5193980989830531, -2695608027890825, 7035254532784685, -756109709164324, 8346190796185033, -488460998505121),
    (359548153080646, 4392396795347, 1117438607767584, 14218126896908, 3909672511733698, 599438365746729, 3935579076380651, -400059836837984, 4114024045712596, -469887981691470, 4129316009679770, 702730947354114),
    (411623762173141, -121857342332341, 1183220086627810, -796485917040347, 4271775953121830, -1576338521210946, 4680976721032834, -1722349849604945, 4859403581465410, -1785593232820096, 6769409305061773, -5990471118339473),
    (359548153080646, -4392396795347, 1117438607767584, -14218126896908, 3909672511733698, -599438365746729, 3935579076380651, 400059836837984, 4114024045712596, 469887981691470, 4129316009679770, -702730947354114),
    (411623762173141, 121857342332341, 1183220086627810, 796485917040347, 4271775953121830, 1576338521210946, 4680976721032834, 1722349849604945, 4859403581465410, 1785593232820096, 6769409305061773, 5990471118339473),
    (241285886383433, 0, 4897649019843168, -1302653321603664, 4897649019843167, 1302653321603664, 5810740225011779, 0, 9115784239065392, 0, 9332088182577132, 0),
    (1368168359049152, 32203385135200, 5114989225210094, -2565436270184990, 5217924717401451, -3327188535420000, 6008592974633231, -1830637755584820, 7184905315188451, -1162380064339024, 8488990060059555, -586476437070295),
    (1122705421628314, 1065706193437861, 2051264279081022, 2027269217593501, 2803649368683476, 2981680735125138, 3105800321043226, 3784248997345751, 5218872249872542, 5679643906589337, 5375439248085364, 6566970556167194),
    (1368168359049152, -32203385135200, 5114989225210094, 2565436270184990, 5217924717401451, 3327188535420000, 6008592974633231, 1830637755584820, 7184905315188451, 1162380064339024, 8488990060059555, 586476437070295),
    (1122705421628314, -1065706193437861, 2051264279081022, -2027269217593501, 2803649368683476, -2981680735125138, 3105800321043226, -3784248997345751, 5218872249872542, -5679643906589337, 5375439248085364, -6566970556167194),
    (966309312010280, -325652876398286, 1463570568848913, -510757937434609, 2628667180464076, -1385881339235571, 3248607293542552, -3405155241142988, 8277657445734853, 379170605024267, 8822853755842245, 212845616189383),
    (966309312010280, 325652876398286, 1463570568848913, 510757937434609, 2628667180464076, 1385881339235571, 3248607293542552, 3405155241142988, 8277657445734853, -379170605024267, 8822853755842245, -212845616189383),
    (3436918381613298, -922439365143986, 3856934192282519, -863834932881132, 4706594279776598, -793489046565258, 5293405720223402, -793489046565257, 6143065807717482, -863834932881132, 6563081618386702, -922439365143986),
    (320802639179094, -38771742659928, 4817667101674944, 2075250126166369, 4871208795325964, -49297737864481, 5081244552123929, 2004534875810458, 9153618521610216, 31922913970589, 9445880134132386, 277435532149),
    (270540761585007, 2056698164612770, 545458384464585, 1982025660567604, 5276665119507536, 2316664914636502, 8170115145098759, 965069501455242, 8435922548168326, 887954404844897, 9525065924049542, -21195753898210),
    (320802639179094, 38771742659928, 4817667101674944, -2075250126166369, 4871208795325964, 49297737864481, 5081244552123929, -2004534875810458, 9153618521610216, -31922913970589, 9445880134132386, -277435532149),
    (270540761585007, -2056698164612770, 545458384464585, -1982025660567604, 5276665119507536, -2316664914636502, 8170115145098759, -965069501455242, 8435922548168326, -887954404844897, 9525065924049542, 21195753898210),
    (3047604323325817, 5147416634462549, 3172029351013970, 4844578811488249, 3312170416496097, 4054481464298090, 3424132960780571, 2997267380159892, 4211287305078740, 2029200482827277, 4271675585152040, 1882831283455458),
    (445233528196907, 14320513134353, 4048277567700132, 284220027347376, 4136155701448022, 842833098167976, 4214106258451867, 1127525322299358, 4307607064503405, -151797544285678, 4451091030833566, -254183485492113),
    (3047604323325817, -5147416634462549, 3172029351013970, -4844578811488249, 3312170416496097, -4054481464298090, 3424132960780571, -2997267380159892, 4211287305078740, -2029200482827277, 4271675585152040, -1882831283455458),
    (445233528196907, -14320513134353, 4048277567700132, -284220027347376, 4136155701448022, -842833098167976, 4214106258451867, -1127525322299358, 4307607064503405, 151797544285678, 4451091030833566, 254183485492113),
    (1143894320396357, 257177392924299, 2004663385923958, 439821051795963, 3354731329434402, 878688451027926, 4101016191572799, 1081454627687179, 4851944207872762, 1378773524123848, 5284764846793052, 1663701524039325),
    (1143894320396357, -257177392924299, 2004663385923958, -439821051795963, 3354731329434402, -878688451027926, 4101016191572799, -1081454627687179, 4851944207872762, -1378773524123848, 5284764846793052, -1663701524039325),
    (242699941078042, 0, 5201746329310455, -1481614863804292, 5201746329310455, 1481614863804291, 5404670279471893, 0, 9225774363676718, 0, 9453737559095602, 0),
    (498393209982698, -142158869953727, 1265016142333462, -265776049176781, 3440206647013946, -2403910769199550, 3504307977747971, -1705732531610753, 4313781647407028, -513273519929803, 4542476115302581, -514077468093553),
    (483047943776476, 51828849896626, 3379036590601514, 971163258931451, 3916816321548125, 1113657376462208, 3940249866721795, 4063407353941022, 4721755411996301, 838456768165919, 4959699281462770, 821775059225952),
    (498393209982698, 142158869953727, 1265016142333462, 265776049176781, 3440206647013946, 2403910769199550, 3504307977747971, 1705732531610753, 4313781647407028, 513273519929803, 4542476115302581, 514077468093553),
    (483047943776476, -51828849896626, 3379036590601514, -971163258931451, 3916816321548125, -1113657376462208, 3940249866721795, -4063407353941022, 4721755411996301, -838456768165919, 4959699281462770, -821775059225952),
    (1188090803484287, 311325472799220, 2208556214483212, 592119934098040, 3148889857142184, 872301171012483, 4029497194395856, 1175563571635011, 4803483352872560, 1532231661395275, 5225122182571382, 1857440235860595),
    (1188090803484287, -311325472799220, 2208556214483212, -592119934098040, 3148889857142184, -872301171012483, 4029497194395856, -1175563571635011, 4803483352872560, -1532231661395275, 5225122182571382, -1857440235860595),
    (517694501658656, -16220623299628, 2948061777694526, 1489759822369138, 3244228540230961, 1451101371866544, 3686166572790956, 1528684640977166, 7820429547702485, 1202892210153734, 8112487559850700, 1244833936087760),
    (517694501658656, 16220623299629, 2948061777694528, -1489759822369136, 3244228540230964, -1451101371866543, 3686166572790958, -1528684640977164, 7820429547702488, -1202892210153736, 8112487559850702, -1244833936087762),
    (363376347905954, 87817704754602, 2751055824377628, 563974660651810, 3037010566690231, 614967851941394, 3833629789922670, 2103837977641563, 9116279364153808, -123600654848676, 9468379997148092, -45389405541017),
    (363376347905954, -87817704754602, 2751055824377628, -563974660651810, 3037010566690231, -614967851941394, 3833629789922670, -2103837977641563, 9116279364153808, 123600654848676, 9468379997148092, 45389405541017),
    (934562670098294, -186266504136173, 2568679057535937, -675491910669896, 3312031433473160, -847731591971304, 4139787729111551, -1093085551833964, 4889526840351164, -1394500722245184, 5316032936807734, -1677822211784356),
    (934562670098294, 186266504136173, 2568679057535937, 675491910669896, 3312031433473160, 847731591971304, 4139787729111551, 1093085551833964, 4889526840351164, 1394500722245184, 5316032936807734, 1677822211784356),
    (1496297572512136, 593801244193172, 2796716103629147, 1164427900176730, 4000697362800672, 1817806169106786, 4952617579784549, 2725611866852780, 5156729631613870, 3388867738651821, 7776953599046056, 774951295625990),
    (1191966547731663, 815217299211194, 2218483957419105, 1552277512402036, 3164572475803641, 2295521944520658, 4019831309529070, 3142781776818850, 4359881039003155, 4012088902937632, 4819162943892703, 5027565317522898),
    (1496297572512136, -593801244193172, 2796716103629147, -1164427900176730, 4000697362800672, -1817806169106786, 4952617579784549, -2725611866852780, 5156729631613870, -3388867738651821, 7776953599046056, -774951295625990),
    (1191966547731663, -815217299211194, 2218483957419105, -1552277512402036, 3164572475803641, -2295521944520658, 4019831309529070, -3142781776818850, 4359881039003155, -4012088902937632, 4819162943892703, -5027565317522898),
    (351785128867986, -36754939344177, 1086248005891882, -113328735763191, 3391917872661752, -344220054667524, 3512752716592084, -1947756599979770, 3720399827051238, -346568027387962, 3860623808987088, -344968941104369),
    (351785128867986, 36754939344177, 1086248005891882, 113328735763191, 3391917872661752, 344220054667524, 3512752716592086, 1947756599979770, 3720399827051238, 346568027387962, 3860623808987086, 344968941104369),
    (634523295784665, 21669621346395, 2541698645339196, 185038229715843, 4032621971557806, 322927682900367, 4532983362541196, 349421914129256, 5176918860320886, 409797444110698, 5622671295425201, 479865498588833),
    (634523295784665, -21669621346395, 2541698645339196, -185038229715843, 4032621971557806, -322927682900367, 4532983362541196, -349421914129256, 5176918860320886, -409797444110698, 5622671295425201, -479865498588833),
    (1155878612096976, 200267799278545, 2026080012675485, 344868062115459, 3372495371571552, 656901390472808, 4069961188714888, 779415340300736, 5037253916267828, 1156338606808113, 5484890334672278, 1357676730601306),
    (1155878612096976, -200267799278545, 2026080012675485, -344868062115459, 3372495371571552, -656901390472808, 4069961188714888, -779415340300736, 5037253916267828, -1156338606808113, 5484890334672278, -1357676730601306),
    (427469655545809, -61265682155723, 3369471820754651, -1167329435629628, 3658189288697190, -1152282123810671, 4161422787572653, -1151496037555929, 9082151799361608, 90530122990093, 9433708462040604, 49481654838769),
    (391791584621084, -51023461715291, 2113177595719006, 218483711667202, 2453589761627266, 192394180565388, 2894983484560142, 263142375849995, 8104999777822601, 1234510765887123, 8373985574068197, 1241072896989216),
    (427469655545809, 61265682155723, 3369471820754651, 1167329435629628, 3658189288697190, 1152282123810671, 4161422787572653, 1151496037555929, 9082151799361608, -90530122990093, 9433708462040604, -49481654838769),
    (391791584621084, 51023461715291, 2113177595719006, -218483711667202, 2453589761627266, -192394180565388, 2894983484560142, -263142375849995, 8104999777822601, -1234510765887123, 8373985574068197, -1241072896989216),
    (539551753420613, 0, 4526073972844754, -1761265327073823, 4526073972844754, 1761265327073823, 7287582407615411, 0, 7728691575318953, 0, 8924015505118532, 0),
    (450430362210929, 164506054986169, 3163313683068712, 810013784960056, 3491713243259560, 806023847040551, 3954778604688656, 735137650595086, 8251239905725034, -1586259935297070, 8551308772220568, -1558075418609528),
    (450430362210929, -164506054986169, 3163313683068712, -810013784960056, 3491713243259560, -806023847040551, 3954778604688656, -735137650595086, 8251239905725034, 1586259935297070, 8551308772220568, 1558075418609528),
    (1206933771397456, 240576421200622, 2241731906937848, 454959060535667, 3189132410417140, 661752296308734, 4016434234133216, 837198244757487, 5034715976337977, 1308925249893670, 5487048368792478, 1540246958662296),
    (1206933771397456, -240576421200622, 2241731906937848, -454959060535667, 3189132410417140, -661752296308734, 4016434234133216, -837198244757487, 5034715976337977, -1308925249893670, 5487048368792478, -1540246958662296),
    (466352524821642, -88712113330603, 3703878594367192, -1796258588815696, 4035776504155849, -1757943557327252, 5095744611991333, -1628553115668846, 8834058861206860, 90996870700900, 9195369954792520, 45330033354316),
    (815922042702583, -25414700296444, 1255735949379938, -80740029313424, 2135733954452410, -8289894586352, 2625834094337160, 164924063936114, 8296587734924639, 2049444059975324, 8640388591764120, 2088103324932418),
    (466352524821642, 88712113330603, 3703878594367192, 1796258588815696, 4035776504155849, 1757943557327252, 5095744611991333, 1628553115668846, 8834058861206860, -90996870700900, 9195369954792520, -45330033354316),
    (815922042702583, 25414700296444, 1255735949379938, 80740029313424, 2135733954452410, 8289894586352, 2625834094337160, -164924063936114, 8296587734924639, -2049444059975324, 8640388591764120, -2088103324932418),
]
# fmt: on


def escaping_multiplicity():
    """Labeled boundary charts, the simple minimum and the extra double zeros."""
    orders = admissible_orders([-1] * 3 + [1] * 3)
    assert len(orders) == 2
    assert all(tuple(-g for g in reversed(order)) == order for order in orders)
    assert admissible_orders([-1] * 3 + [3]) == [(-1, -1, -1, 3)]
    perms = list(permutations(range(3)))
    count = paired = 0
    for order, xplus, xminus, yplus, yminus in product(
        orders, perms, perms, perms, perms
    ):
        # Each x list is indexed by the three absolute values, in the same order.
        # Each y list maps a site to its y rank among the three negative loads.
        count += 1
        paired += all(yplus[a] == yminus[b] for a, b in zip(xplus, xminus))
    assert (count, paired) == (2592, 432)
    pairs = list(combinations(range(8), 2))
    weight = {p: (-27 if p == (0, 1) else 1) for p in pairs}
    assert sum(weight.values()) == 0
    flags = 0
    for small in pairs:
        large = [i for i in range(8) if i not in small]
        for triple in combinations(large, 3):
            first_col = {small[0], *triple}
            same_row = [p for p in pairs if (p[0] in small) == (p[1] in small)]
            cross_col = [p for p in pairs if (p[0] in first_col) != (p[1] in first_col)]
            assert len(same_row) == len(cross_col) == 16
            # With the perturbation on z only, the two flags under exchange
            # have residues -sum(alpha within the row), +sum(alpha across columns).
            assert sum(weight[p] for p in same_row) and sum(
                weight[p] for p in cross_col
            )
            flags += 2
    assert flags == 1120
    return flags * (count + paired)


def axial_incidences():
    boxes = []
    half_count = mirror_count = 0
    for center in AXIAL_SEEDS:
        region, _, half, mirrors = isolate_axial(center)
        assert not any(
            all(a <= d and c <= b for (a, b), (c, d) in zip(region, old))
            for old in boxes
        )
        boxes.append(region)
        half_count += half
        mirror_count += len(mirrors)
    return tuple(
        (factorial(8) // 2) * v for v in (len(boxes), half_count, mirror_count)
    )


def complex_incidences():
    shapes = []
    total = central = reflected = 0
    for seed in COMPLEX_SEEDS:
        shape, stabilizer_cap, half, mirrors = isolate_complex(seed)
        assert not any(shape.possible_maps_from(s) for s in shapes)
        shapes.append(shape)
        weight = factorial(8) // stabilizer_cap
        total += weight
        central += weight * half
        reflected += weight * mirrors
    return total, central, reflected


def main():
    if not __debug__:
        raise RuntimeError("Verification requires active assertions; run without -O.")
    check_partitions()
    check_second_derivative()
    physical = sorted(verify([Q(v, 10**14) for v in row]) for row in CENTERS)
    assert len(physical) == 19 and all(
        a[1] < b[0] for a, b in zip(physical, physical[1:])
    )
    print(
        "Verified the boundary critical systems and 19 distinct physical roots.",
        flush=True,
    )
    axial = axial_incidences()
    complex_counts = complex_incidences()
    assert axial == (9838080, 362880, 2459520)
    assert complex_counts == (56911680, 262080, 8225280)
    print(
        "Labeled nonphysical incidences (all, half-turn, reflection):",
        axial,
        complex_counts,
        flush=True,
    )
    full = ordinary_degree(8)
    half = half_turn_degree()
    reflection = [reflection_degree(8, j) for j in range(5)]
    null_end = escaping_multiplicity()
    assert (full, half, reflection, null_end) == (
        70732080,
        6960,
        [20160, 19440, 17472, 14592, 9984],
        3386880,
    )
    permutations_by_type = [
        factorial(8) // (2**r * factorial(r) * factorial(8 - 2 * r)) for r in range(5)
    ]
    identity = full - null_end - axial[0] - complex_counts[0]
    profiles, represented = physical_orbit_bounds()
    assert Counter(profiles) == Counter(
        {
            (1, False): 10,
            (1, True): 1,
            (2, False): 4,
            (4, False): 2,
            (7, False): 1,
            (8, False): 1,
        }
    )
    assert represented == identity == 595440
    print(
        "The 19 known boxes account for all",
        represented,
        "available physical labeled points.",
        flush=True,
    )
    half_turn = permutations_by_type[4] * half - axial[1] - complex_counts[1]
    higher = sum((factorial(8) // d) * (d - 1 - int(d % 2 == 0)) for d in (4, 4, 7, 8))
    reflections = (
        sum(n * d for n, d in zip(permutations_by_type, reflection))
        - axial[2]
        - complex_counts[2]
    )
    totals = (identity, half_turn, higher, reflections)
    assert totals == (595440, 105840, 105120, 725760)
    upper = sum(totals) // (2 * factorial(8))
    assert upper == len(physical)
    print("Burnside numerator terms:", totals, flush=True)
    print(json.dumps({"interval": [str(len(physical)), str(upper)]}))


if __name__ == "__main__":
    main()

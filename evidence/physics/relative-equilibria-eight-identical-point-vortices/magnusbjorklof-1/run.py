"""A finite upper bound and nineteen real-root certificates for eight equal vortices."""

import json
from itertools import permutations, product
from math import comb, factorial
import numpy as np

from fractions import Fraction as Q
from itertools import combinations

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


def bezout_coefficient(exponents, z_dimension):
    coeff = [1]
    degrees = [(1, 1)] + [(s, t) for k in exponents for s, t in [(k, 1), (1, k)]]
    for z_degree, w_degree in degrees:
        coeff = [w_degree * v + z_degree * u for v, u in zip(coeff + [0], [0] + coeff)]
    return coeff[z_dimension]


def bezout_upper():
    full = bezout_coefficient(range(2, 8), 6)
    paired = bezout_coefficient((3, 5, 7), 3)
    assert (full, paired) == (209194539, 24827)
    # The two square pairs, centered heptagon, and octagon have rotation
    # stabilizers of orders 4, 4, 7 and 8. The rest have orders 1 or 2.
    high_orders = (4, 4, 7, 8)
    signed_pair_labels = 2**4 * factorial(4)
    remaining_pairs = paired - sum(
        signed_pair_labels // k for k in high_orders if k % 2 == 0
    )
    half_turn_classes = remaining_pairs // (signed_pair_labels // 2)
    assert half_turn_classes == 128
    labels = factorial(8)
    remaining_full = full - sum(labels // k for k in high_orders)
    return (
        len(high_orders)
        + (remaining_full + (labels // 2) * half_turn_classes) // labels
    )


# Interleaved positions in units of 10^-14, with the final y coordinate zero.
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

if __name__ == "__main__":
    intervals = sorted(verify([Q(v, 10**14) for v in row]) for row in CENTERS)
    assert len(intervals) == 19
    assert all(a[1] < b[0] for a, b in zip(intervals, intervals[1:]))
    check_partitions()
    check_second_derivative()
    print(json.dumps({"interval": [str(len(intervals)), str(bezout_upper())]}))

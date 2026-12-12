from math import comb, lcm, factorial
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
import json
import numpy as np


# Sparse polynomials in three variables with exact rational coefficients.
class Poly(dict):
    @staticmethod
    def cast(a):
        return a if isinstance(a, Poly) else Poly({(0, 0, 0): Q(a)})

    def __add__(self, b):
        c = Poly(self)
        for i, v in Poly.cast(b).items():
            c[i] = c.get(i, 0) + v
            if not c[i]:
                del c[i]
        return c

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        c = defaultdict(int)
        b = Poly.cast(b)
        for (i, j, k), v in self.items():
            for (p, q, r), w in b.items():
                c[i + p, j + q, k + r] += v * w
        return Poly({k: v for k, v in c.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        a = Poly.cast(1)
        for _ in range(n):
            a = a * self
        return a

    def deriv(self, axis):
        c = Poly()
        for ijk, v in self.items():
            d = ijk[axis]
            if d:
                k = list(ijk)
                k[axis] -= 1
                c[tuple(k)] = d * v
        return c


# Local certificate. W and H are the two polynomial numerators.
C, K = 5, 10
beta = Q(9, 10)
scale = 10**7
terms = [
    (l, i, j, k)
    for l in (0, 1)
    for i in range(-1, 5)
    for j in range(4)
    for k in range(5)
    if i + j + k <= 7 and not (i == -1 and k == 4)
]
coef = [
    7588659,
    2999564,
    -1252827,
    466662,
    1554583,
    -2399426,
    712624,
    -592472,
    447019,
    -1272133,
    -168223,
    -1005544,
    -1068363,
    791537,
    -1218511,
    637963,
    -4380284,
    6010238,
    4747954,
    -2314853,
    405000,
    -3691848,
    3202300,
    -3963344,
    1848892,
    -970116,
    -451486,
    1286145,
    -1256880,
    1622322,
    -1278947,
    1561354,
    -3408914,
    2907125,
    -2956336,
    1582907,
    -12290732,
    -6684680,
    5196043,
    1919220,
    -87541,
    -6601890,
    19689371,
    -3632056,
    -4923626,
    1455591,
    1444726,
    523158,
    -4200535,
    6290190,
    -1805774,
    2873771,
    -4538621,
    3382419,
    -2090789,
    -2881835,
    -11544739,
    -817757,
    3917778,
    3077323,
    115147,
    5781618,
    8165478,
    -3277028,
    -2678490,
    -1098072,
    9542282,
    -9661836,
    4621480,
    1777900,
    -49379,
    -799283,
    851420,
    -2429017,
    497925,
    1777453,
    1718641,
    -6411285,
    4306247,
    -1477611,
    -4082973,
    -4132289,
    7909313,
    -3763084,
    735358,
    -47936,
    1800184,
    2124283,
    2002176,
    -1786043,
    -1113414,
    -2401753,
    -2783188,
    -1575993,
    503078,
    -326457,
    -358650,
    -584498,
    -167223,
    278786,
    -240431,
    535784,
    -1584342,
    -455247,
    5402,
    -567120,
    -1696178,
    1272581,
    581483,
    -836035,
    600277,
    71421,
    3254049,
    -2215152,
    -1096856,
    -1970792,
    788536,
    184263,
    -420614,
    2756875,
    153833,
    -1825798,
    -20295,
    244436,
    2439475,
    -2684824,
    3169913,
    -540452,
    1553612,
    -1630052,
    450725,
    50415,
    -1832522,
    3911093,
    -2156121,
    -2283161,
    1033422,
    618888,
    -1697196,
    3898780,
    -190453,
    -1090699,
    -67936,
    575126,
    265780,
    -776971,
    1974963,
    -2023720,
    2052012,
    1528153,
    -121612,
    -3351756,
    -8908787,
    13788576,
    4230671,
    -2427316,
    83461,
    -1558519,
    -2171741,
    -778334,
    829130,
    -362884,
    1752604,
    -3029990,
    -183582,
    -2248803,
    1814345,
    1829929,
    -1533860,
    8145607,
    -3291115,
    -2143155,
    2121415,
    754083,
    -386582,
    -3414758,
    1589195,
    1228698,
    -1325452,
    -36331,
    600844,
    -13685,
    9106415,
    -3315950,
    -5704426,
    301850,
    844016,
    1707289,
    526332,
    992131,
    -628654,
    832281,
]
assert len(terms) == len(coef)


def polynomial(g):
    U, M, T = [Poly({e: Q(1)}) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    mu = 2 * M - 1
    v = 1 - T
    P = U * (1 - U * Q(1, 2)) * (1 + mu)
    B = 1 - beta * P
    D = -5 * B**2
    R = B**2
    for sign in [1, -1]:
        x = U * Q(1, 2) if sign == 1 else 1 - U * Q(1, 2)
        y = 1 - x
        W, H = [
            sum(
                Q(a, scale)
                * (v if i < 0 else y * (2 * x - 1) ** i)
                * mu**j
                * (2 * T - 1) ** k
                for (l, i, j, k), a in zip(terms, coef)
                if l == h
            )
            for h in [0, 1]
        ]
        dW = sign * 2 * (B * W.deriv(0) - W * B.deriv(0))
        D += 2 * B * W + y * (B * W + x * dW) + x * T * v * B * W.deriv(2)
        D += (1 - mu**2) * Q(1, 2) * (B * H.deriv(1) - H * B.deriv(1)) - 2 * mu * H * B
        R -= (B * y + x * W) ** 2 + (1 - mu**2) * (x * H) ** 2
    Y = 1 - P
    E = sum(comb(K, 2 * j) * Y**j for j in range(K // 2 + 1))
    O = sum(comb(K, 2 * j + 1) * Y**j for j in range((K - 1) // 2 + 1))
    return (v * D + C * T * R) * E + 2 * g * v * O * B**2


# Convert each axis using the power-to-Bernstein matrix, up to positive scaling.
def bernstein(f):
    shape = tuple(max(i) + 1 for i in zip(*f))
    d = lcm(*(q.denominator for q in f.values()))
    a = np.zeros(shape, dtype=object)
    for k, q in f.items():
        assert (d * q).denominator == 1
        a[k] = int(d * q)
    for n in shape:
        m = n - 1
        h = lcm(*(comb(m, k) for k in range(n)))
        change = np.array(
            [[comb(i, k) * (h // comb(m, k)) for k in range(n)] for i in range(n)],
            dtype=object,
        )
        a = np.tensordot(a, change.T, axes=(0, 0))
    return a


@lru_cache(None)
def halves(n):
    m = n - 1
    left = np.array(
        [[comb(i, k) << (m - i) for k in range(n)] for i in range(n)], dtype=object
    )
    return left, left[::-1, ::-1]


def subdivide(a, depth=0, path=""):
    global count, maxdepth
    count += 1
    maxdepth = max(maxdepth, depth)
    if a.min() >= 0:
        return
    if (
        depth >= 42
        or a[:: a.shape[0] - 1, :: a.shape[1] - 1, :: a.shape[2] - 1].min() < 0
    ):
        raise AssertionError((depth, path, "unproved box"))
    for i, L in enumerate(halves(a.shape[0])):
        subdivide(np.tensordot(a, L.T, axes=(0, 0)), depth + 1, path + str(i))


# Exponential pairs. Only the exponents are divided by 10**9.
seeds = [
    (6030770, 917770667, 583474826, -50828829),
    (-5292017, 869967582, 541034174, 31178110),
    (1054918, 1034996481, 295807400, -48912700),
    (-1000000000, 1006161707, 1006231784, 218148384),
    (999379035, 1003277569, 1009816780, 217718713),
    (106600, 995107144, 92240874, 1988296),
    (767878, 1291191565, 280388125, 333012952),
    (-377391, 1179420551, 513718518, -221425507),
]


def trial_energy(gamma, data=seeds):
    X, Y, Z = [Poly({e: Q(1)}) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    r, s, u = X + Y, X + Z, Y + Z
    N = r * s * u
    R = (r * r + u * u - s * s) * s * Q(1, 2)
    S = (s * s + u * u - r * r) * r * Q(1, 2)
    V = N - 2 * u * (r + s) + 2 * gamma * r * s
    trial = []
    for w, a, b, c in data:
        a, b, c = Q(a, 10**9), Q(b, 10**9), Q(c, 10**9)
        assert min(a + b, a + c, b + c) > 0
        trial.extend([(w, a, b, c), (w, b, a, c)])
    total = Q(0)
    for w, a, b, c in trial:
        for f, d, e, h in trial:
            P = (
                V
                + (a * d + b * e + 2 * c * h) * N
                + (a * h + c * d) * R
                + (b * h + c * e) * S
            )
            rates = (a + d + b + e, a + d + c + h, b + e + c + h)
            for powers, coef in P.items():
                term = coef * w * f
                for k, t in zip(powers, rates):
                    term *= factorial(k) / t ** (k + 1)
                total += term
    return total


lo, hi = Q("0.904"), Q("0.91104")
count = maxdepth = 0
subdivide(bernstein(polynomial(1 / lo)))
# Known expectation on twice exp(-r-s) after division by 16*pi^2.
for gamma in (Q(0), Q(1)):
    test = trial_energy(gamma, [(1, 10**9, 10**9, 0)])
    assert test == -Q(1, 4) + Q(5, 16) * gamma
value = trial_energy(1 / hi)
if not -9145222 < value < -9145221:
    raise AssertionError("unexpected trial form")
print("Bernstein boxes and maximum depth", count, maxdepth)
print(json.dumps({"interval": [str(lo), str(hi)]}))

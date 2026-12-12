"""Full-space 2D plane Couette global stability certificate.

Verifies global L^2 stability of 2D plane Couette flow at L = 1659/1000
for all 0 < Re <= R using exact rational arithmetic and outward-rounded
integer-grid interval arithmetic (Box, grid unit 1/SCALE).
"""
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from time import perf_counter

SCALE = 1 << 96
DELTA = F(1, 10000)

R = F(300)
CHAIN = [
    {"w": ["0.516100", "-0.332800", "0.085800", "-0.011310", "-0.000464", "-0.033373"], "s": "19.65000", "h0": "0.0000", "c3": "0.00000", "p1": ["1.000000"], "h1": "0.000000", "p2": ["1.000000"], "h2": "0.000000", "out": "0.134330"},
    {"w": ["0.34967615", "-0.03781813", "-0.15000000", "-0.15000000", "0.02935985", "0.14547302"], "s": "14.41153975", "h0": "11.29258286", "c3": "1.03202644", "p1": ["1.000000", "0.136767", "-1.379996", "-1.278794", "0.216201", "0.165157"], "h1": "6.90067665", "p2": ["1.000000", "-0.100000", "1.100000", "-0.200000", "0.200000", "-0.200000"], "h2": "0.000000", "out": "0.116", "re": 300},
    {"w": ["0.2762308197", "-0.0488023565", "-0.3948533891", "0.2085560127", "0.2705961922", "-0.1983252331"], "s": "9.9339269110", "h0": "26.8449440398", "c3": "0.9925978189", "h1": "20.4165500715", "p1": ["1", "0.1628037255", "-1.4455257547", "-1.1229467583", "0.0287110412", "0.3413297886"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.1092000000"},
    {"w": ["0.2393881723", "-0.0732911892", "-0.3489076814", "0.2335499864", "0.2644454727", "-0.2276585776"], "s": "8.3832700657", "h0": "37.0806949344", "c3": "0.9188084001", "h1": "26.7939165103", "p1": ["1", "0.1973934331", "-1.2772432260", "-1.0280861279", "-0.0085371920", "0.2932784860"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.1050000000"},
    {"w": ["0.2166206692", "-0.0815062650", "-0.3195229629", "0.2405189036", "0.2564092300", "-0.2388593350"], "s": "7.6663551883", "h0": "43.1369087438", "c3": "0.8782120452", "h1": "30.3882409096", "p1": ["1", "0.2173655300", "-1.1813896560", "-0.9791524376", "-0.0303934489", "0.2882052690"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.1010000000"},
    {"w": ["0.1989956058", "-0.0827262030", "-0.2974956635", "0.2396796621", "0.2478588286", "-0.2415682870"], "s": "7.2509959920", "h0": "47.2442684693", "c3": "0.8545969514", "h1": "32.9890799054", "p1": ["1", "0.2297612412", "-1.1054504646", "-0.9338707802", "-0.0422377097", "0.2703105813"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0970000000"},
    {"w": ["0.1885666679", "-0.1295299832", "-0.1060756343", "0.0884376408", "0.1214779587", "-0.0970748876"], "s": "7.0687100221", "h0": "49.9952247843", "c3": "0.8369777440", "h1": "34.7832898934", "p1": ["1", "0.2472764111", "-1.0337113444", "-0.9278560288", "-0.0671587783", "0.3054971710"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0930000000"},
    {"w": ["0.1778183918", "-0.1217487602", "-0.1024088104", "0.0883420616", "0.1195508502", "-0.0996720971"], "s": "7.0842389213", "h0": "51.6488182772", "c3": "0.8205867045", "h1": "36.0779935287", "p1": ["1", "0.2571937800", "-0.9760559300", "-0.8979674978", "-0.0766912683", "0.3026048093"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0890000000"},
    {"w": ["0.1694029120", "-0.1144666870", "-0.0993937045", "0.0879422824", "0.1175879669", "-0.1021312337"], "s": "7.2294053721", "h0": "52.4636330462", "c3": "0.8067328449", "h1": "36.9490445161", "p1": ["1", "0.2706325912", "-0.9256358174", "-0.8839168235", "-0.0810407156", "0.3083365690"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0850000000"},
    {"w": ["0.1625607867", "-0.1076619420", "-0.0974328613", "0.0868387270", "0.1159876780", "-0.1030544306"], "s": "7.4615156254", "h0": "52.6477620736", "c3": "0.7945775732", "h1": "37.5343323539", "p1": ["1", "0.2820374921", "-0.8764541905", "-0.8652564600", "-0.0913768307", "0.3196858642"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0810000000"},
    {"w": ["0.1563778214", "-0.0983023777", "-0.0986238498", "0.0815831581", "0.1142269417", "-0.0987224540"], "s": "7.7630799777", "h0": "52.0782423021", "c3": "0.7838421328", "h1": "37.8630859182", "p1": ["1", "0.2965257840", "-0.8311827881", "-0.8587281555", "-0.1039597020", "0.3360505512"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0770000000"},
    {"w": ["0.1467935313", "-0.0902417227", "-0.0957979321", "0.0803566912", "0.1121347314", "-0.1000731416"], "s": "7.9135858265", "h0": "51.9844804175", "c3": "0.7837234585", "h1": "38.3833525104", "p1": ["1", "0.3174762767", "-0.7626936364", "-0.8367409334", "-0.1058818161", "0.3504415573"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0710000000"},
    {"w": ["0.1393272141", "-0.0797594525", "-0.0969397374", "0.0750339196", "0.1102435527", "-0.0959320208"], "s": "8.4172458749", "h0": "50.1568501056", "c3": "0.7762947514", "h1": "38.3214706966", "p1": ["1", "0.3452112673", "-0.6888500946", "-0.8218536741", "-0.1222177003", "0.3778737566"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0650000000"},
    {"w": ["0.1322494789", "-0.0722377076", "-0.0958721584", "0.0728923233", "0.1084048340", "-0.0960504082"], "s": "8.8528043585", "h0": "47.3759534557", "c3": "0.7819123113", "h1": "38.0056323937", "p1": ["1", "0.3788206476", "-0.6213783991", "-0.8017550940", "-0.1201672117", "0.3885825222"], "h2": "0.0000000000", "p2": ["1", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "out": "0.0590000000"},
    {"w": ["0.0361719637", "-0.0451363910", "-0.0307503447", "0.0472543127", "0.0748554776", "-0.0785091335"], "s": "6.0987118872", "h0": "65.1679903106", "c3": "0.6750269253", "h1": "56.4321436441", "p1": ["1", "0.1843257485", "-0.7988527287", "-0.7654231804", "0.0335125775", "0.1889830049"], "h2": "5.2936667340", "p2": ["1", "1.0499520370", "-1.3489311054", "-2.0214089460", "-0.6363510302", "-0.1970977403"], "out": "0.0540000000"},
    {"w": ["0.0291970993", "-0.0614787649", "0.0558418571", "-0.0268173109", "0.0139034141", "-0.0068086268"], "s": "8.0587662614", "h0": "73.7674137631", "c3": "0.5141696957", "h1": "57.3469915695", "p1": ["1", "0.1846944151", "-0.7670733370", "-0.7550448472", "0.0338874320", "0.2355790169"], "h2": "6.2493731415", "p2": ["1", "1.0057729365", "-1.3736682419", "-2.2187033771", "-0.2120548547", "0.9972031832"], "out": "0.0490000000"},
    {"w": ["0.0230751687", "-0.0529834029", "0.0542448900", "-0.0303477228", "0.0128382262", "-0.0042996671"], "s": "9.6669561668", "h0": "75.8502486295", "c3": "0.4214521494", "h1": "57.2816704509", "p1": ["1", "0.1940190994", "-0.7543334434", "-0.7810995952", "0.0032150177", "0.2089036318"], "h2": "6.6063925730", "p2": ["1", "0.9826341341", "-1.3281955301", "-2.2149598918", "-0.2099977168", "0.9956906679"], "out": "0.0440000000"},
    {"w": ["0.0178895172", "-0.0439285919", "0.0511806279", "-0.0346532417", "0.0120739517", "-0.0006478273"], "s": "11.2756228289", "h0": "75.6696830867", "c3": "0.3351229157", "h1": "56.8006943983", "p1": ["1", "0.2098132520", "-0.7484655724", "-0.8223653677", "-0.0442218645", "0.1699699823"], "h2": "6.9249694960", "p2": ["1", "0.9430926994", "-1.2807861311", "-2.2143982317", "-0.2051977177", "0.9938072656"], "out": "0.0390000000"},
    {"w": ["0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000", "0.0000000000"], "s": "0.0000000000", "h0": "0.0000000000", "c3": "0.0000000000", "h1": "49.1354298322", "p1": ["1", "0.3194550391", "-0.5992933344", "-1.8141859910", "-0.9935076725", "0.0805714130"], "h2": "7.4213914767", "p2": ["1", "0.6088508541", "-0.9095232850", "-1.2790439962", "-0.0318349447", "-0.6262991913"], "out": "0.0000000000"},
]
K = 10
N = 48
BUFFER = 16


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Box:
    """Closed interval [lo/SCALE, hi/SCALE] with exact integer endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        if not isinstance(b, Box):
            b = box(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Box):
            b = box(b)
        lo, hi = self.lo, self.hi
        l2, h2 = b.lo, b.hi
        p1 = lo * l2
        p2 = lo * h2
        p3 = hi * l2
        p4 = hi * h2
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        return Box(mn // SCALE, -((-mx) // SCALE))

    __rmul__ = __mul__


@lru_cache(None)
def box(q):
    q = F(q) * SCALE
    return Box(q.numerator // q.denominator, -((-q.numerator) // q.denominator))


ZERO = box(0)
ONE = box(1)


def atan_inv(d):
    terms = [F((-1) ** j, (2 * j + 1) * d ** (2 * j + 1)) for j in range(45)]
    return Box(box(sum(terms[:-1])).lo, box(sum(terms)).hi)


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
ALPHA = PI * F(2000, 1659)

# Exact rational octagon vertices enclosing the unit upper half-disk {x^2+y^2<=1, y>=0}:
OCT_A = F(1083, 1000)
OCT_B = F(766, 1000)
OCT_RADIUS = F(1084, 1000)
require(OCT_RADIUS**2 > max(OCT_A**2, 2*OCT_B**2), "octagon vertex radius")
require((OCT_A * OCT_B) ** 2 > OCT_B ** 2 + (OCT_A - OCT_B) ** 2, "octagon half-disk enclosure")
HALF_OCTAGON = (
    (OCT_A, F(0)),
    (OCT_B, OCT_B),
    (F(0), OCT_A),
    (-OCT_B, OCT_B),
    (-OCT_A, F(0)),
)


@lru_cache(None)
def leg(n):
    """Monomial coefficients of Legendre P_n(z)."""
    if n == 0:
        return (F(1),)
    if n == 1:
        return (F(0), F(1))
    a = [F(0)] + [v * F(2 * n - 1, n) for v in leg(n - 1)]
    for j, v in enumerate(leg(n - 2)):
        a[j] -= F(n - 1, n) * v
    return tuple(a)


@lru_cache(None)
def prim(n, r):
    """Legendre coefficients of I^r P_n for r=0,1,2, I in y."""
    if r == 0:
        return {n: F(1)}
    out = {}
    for j, c in prim(n, r - 1).items():
        require(j >= 1, "primitive touched P0")
        for m, sign in ((j + 1, 1), (j - 1, -1)):
            out[m] = out.get(m, F(0)) + sign * c / (4 * j + 2)
    return out


@lru_cache(None)
def zpower(n, r, d):
    if d == 0:
        return prim(n, r)
    out = {}
    for j, c in zpower(n, r, d - 1).items():
        for m, mul in ((j + 1, j + 1), (j - 1, j)):
            if mul:
                out[m] = out.get(m, F(0)) + c * mul / (2 * j + 1)
    return out


@lru_cache(None)
def moment(i, r, j, t, d=0):
    """Integral (I^r P_i) z^d (I^t P_j) dy."""
    a = zpower(i, r, d)
    return box(sum(a.get(n, 0) * c / (2 * n + 1) for n, c in prim(j, t).items()))


def truncated(i, r, j, t, cut):
    a = prim(i, r)
    return box(sum(a.get(n, 0) * c / (2 * n + 1) for n, c in prim(j, t).items() if n < cut))


def deriv(p):
    return [2 * j * p[j] for j in range(1, len(p))]


def norm2(p):
    return sum(
        a * b / F(i + j + 1)
        for i, a in enumerate(p)
        for j, b in enumerate(p)
        if (i + j) % 2 == 0
    )


def monomial(n, r):
    out = [F(0)] * (n + r + 1)
    for m, c in prim(n, r).items():
        for j, x in enumerate(leg(m)):
            out[j] += c * x
    return out


def horner(p, x):
    v = ZERO
    for c in reversed(p):
        v = x * v + c
    return v


def max_abs_on_unit_interval(poly, n_sub=512):
    """Rigorous rational upper bound on max_{|z|<=1} |poly(z)| via interval Horner."""
    mx = ZERO
    step = F(2, n_sub)
    for j in range(n_sub):
        a = F(-1) + j * step
        b = a + step
        x = Box(box(a).lo, box(b).hi)
        v = horner(poly, x)
        hi = max(-v.lo, v.hi)
        if hi > mx.hi:
            mx = Box(0, hi)
    return F(mx.hi, SCALE)


def build_W_poly(w_coeffs):
    """Construct odd polynomial W(z) = z*(1-z^2)*sum w_j z^{2j} and verify W(+-1)=0."""
    deg = 2 * len(w_coeffs) + 1
    W = [F(0)] * (deg + 1)
    for j, c in enumerate(w_coeffs):
        W[2 * j + 1] += c
        W[2 * j + 3] -= c
    require(sum(W) == 0, "W(1) != 0")
    require(all(W[k] == 0 for k in range(0, len(W), 2)), "W not odd")
    return W


@lru_cache(None)
def stream_polys(profile):
    deg = len(profile) + 3
    real, imag = [F(0)] * (deg + 1), [F(0)] * (deg + 1)
    for n, c in enumerate(profile, 2):
        poly = real if n % 2 == 0 else imag
        sign = (1, 1, -1, -1)[(n - 2) % 4]
        for j, v in enumerate(monomial(n, 2)):
            poly[j] += c * sign * v
    return real, imag


@lru_cache(None)
def strain_weights(k0, profile):
    fr, fi = stream_polys(profile)
    fp, fq = deriv(fr), deriv(fi)
    b0 = k0 * ALPHA
    d = ([-b0 * v for v in fq], [b0 * v for v in fp])

    def shear(p):
        pp = deriv(deriv(p)) + [F(0)] * 2
        return [(x + b0 * b0 * y) * F(1, 2) for x, y in zip(pp, p)]

    sr, si = shear(fr), shear(fi)
    return (
        (d, (sr, si)),
        ((sr, si), ([-v for v in d[0]], [-v for v in d[1]])),
    )


def freeze(p):
    return tuple(c if isinstance(c, Box) else box(c) for c in p)


@lru_cache(None)
def strainpoly(k0, profile):
    return tuple(
        tuple(tuple(freeze(p) for p in pair) for pair in row)
        for row in strain_weights(k0, profile)
    )


@lru_cache(None)
def profile_constants(k0, profile):
    fr, fi = stream_polys(profile)
    b0 = k0 * ALPHA
    mass = box(norm2(deriv(fr)) + norm2(deriv(fi))) + b0 * b0 * (norm2(fr) + norm2(fi))
    sw = strain_weights(k0, profile)
    mx_sq = 0
    for j in range(512):
        x = Box(box(F(j, 256) - 1).lo, box(F(j + 1, 256) - 1).hi)
        sq = ZERO
        for row in sw:
            for entry in row:
                for p in entry:
                    val = horner(p, x)
                    sq += val * val
        if sq.hi > mx_sq:
            mx_sq = sq.hi
    den = 10 ** 9
    strain_bound = F(1 + isqrt(mx_sq * den ** 2 // SCALE), den)
    require((box(strain_bound * strain_bound) - Box(mx_sq, mx_sq)).lo >= 0, "strain square root")
    root_half = F(1 + isqrt(mass.hi * den ** 2 // (2 * SCALE)), den)
    require((2 * root_half * root_half - mass).lo >= 0, "moment square root")
    return mass, root_half, strain_bound


@lru_cache(None)
def weighted(i, r, j, t, poly):
    return sum((c * moment(i, r, j, t, d) for d, c in enumerate(poly) if c.lo or c.hi), ZERO)


def signed_real(v, phase):
    phase %= 4
    return v if phase == 0 else -v if phase == 2 else ZERO


@lru_cache(None)
def basic(k, i, j):
    ph = j - i
    if k == 0:
        return (
            signed_real(moment(i, 1, j, 1), ph),
            signed_real(moment(i, 0, j, 0), ph),
            signed_real(moment(i, 0, j, 0), ph),
            ZERO,
            ZERO,
        )
    b = k * ALPHA
    b2 = b * b
    g = signed_real(moment(i, 1, j, 1) + b2 * moment(i, 2, j, 2), ph)
    d0 = moment(i, 0, j, 0)
    d = signed_real(d0 + 2 * b2 * moment(i, 1, j, 1) + b2 * b2 * moment(i, 2, j, 2), ph)
    dp = (
        d
        if max(i, j) < N - 4
        else signed_real(
            d0 + 2 * b2 * truncated(i, 1, j, 1, N - 1) + b2 * b2 * truncated(i, 2, j, 2, N - 2),
            ph,
        )
    )
    shear = signed_real(b * moment(i, 1, j, 2), ph - 1)
    shearT = signed_real(b * moment(j, 1, i, 2), -ph - 1)
    prod = (shear + shearT) * F(1, 2)
    adv = signed_real(b * F(1, 2) * (moment(i, 1, j, 1, 1) + b2 * moment(i, 2, j, 2, 1)), ph - 1)
    return g, d, dp, prod, adv - shear


@lru_cache(None)
def shear_weight(k, i, j, wpoly):
    ph = j - i
    b = k * ALPHA
    x = signed_real(b * weighted(i, 1, j, 2, wpoly), ph - 1)
    y = signed_real(b * weighted(j, 1, i, 2, wpoly), -ph - 1)
    return (x + y) * F(1, 2)


@lru_cache(None)
def odd_shear_imag(k, i, j, wpoly):
    """Imaginary part of the Hermitian shear matrix for a real odd weight."""
    phase = (j - i) % 4
    if i == j or phase % 2:
        return ZERO
    m_ij = weighted(i, 1, j, 2, wpoly)
    m_ji = weighted(j, 1, i, 2, wpoly)
    sign = 1 if phase == 0 else -1
    return (sign * k * ALPHA) * (m_ji - m_ij) * F(1, 2)


@lru_cache(None)
def rank_rows(k, re, profile):
    pp = [p * ((-1) ** (n - 2) if k < 0 else 1) for n, p in enumerate(profile, 2)]
    rows = {}
    for j in range(2, N):
        gj, lj = ZERO, ZERO
        for n, p in enumerate(pp, 2):
            g, d, _, _, a = basic(k, n, j)
            gj += p * g
            lj += p * (re * a - d)
        rows[j] = gj, lj
    return rows


@lru_cache(None)
def neighbor(k, k0, i, j, profile):
    """Real matrix entry (e_{k+k0, i}, S_{k0} e_{k, j})."""
    ph = j - i
    result = ZERO
    sp = strainpoly(k0, profile)
    for a in range(1 + (k + k0 != 0)):
        for b in range(1 + (k != 0)):
            scale = ONE
            if a:
                scale = scale * ((k + k0) * ALPHA)
            if b:
                scale = scale * (k * ALPHA)
            phase = (ph + a - b) % 4
            part = phase % 2
            sign = (1, -1, -1, 1)[phase]
            poly = sp[a][b][part]
            result += sign * scale * weighted(i, 1 + a, j, 1 + b, poly)
    return result


def eps(j):
    return (1 + F(4 * (K - 1), 2 * j - 3)) / (2 * j - 1)


class LowerMatrix:
    """Symmetric integer matrix stored as flat upper-row lists with bandwidth tracking."""
    def __init__(self, n, _blank=False):
        self.n = n
        if _blank:
            return
        self.diag = [0] * n
        self.loss = [0] * n
        self.rr = [[0] * n for _ in range(n)]
        self.rmax = list(range(n))

    def clone(self):
        c = LowerMatrix(self.n, _blank=True)
        c.diag = self.diag[:]
        c.loss = self.loss[:]
        c.rr = [r[:] for r in self.rr]
        c.rmax = self.rmax[:]
        return c

    def clone_complex(self):
        n = self.n
        c = ComplexLowerMatrix(n, _blank=True)
        c.diag = self.diag[:]
        c.loss = self.loss[:]
        c.rr = [r[:] for r in self.rr]
        c.ri = [[0] * n for _ in range(n)]
        c.rmax = self.rmax[:]
        return c

    def add(self, i, j, v):
        if j < i:
            i, j = j, i
        if i == j:
            if v.lo or v.hi:
                self.diag[i] += v.lo
                self.loss[i] += v.hi - v.lo
        elif v.lo or v.hi:
            self.rr[i][j] += v.lo
            if j > self.rmax[i]:
                self.rmax[i] = j
            loss = v.hi - v.lo
            self.loss[i] += loss
            self.loss[j] += loss

    def certify(self):
        n = self.n
        diag = self.diag
        rr = self.rr
        rmax = self.rmax
        loss = self.loss
        for i in range(n):
            diag[i] -= loss[i]
        smallest = None
        for i in range(n):
            pivot = diag[i]
            require(pivot > 0, f"nonpositive pivot at {i}: {pivot}/{SCALE}")
            if smallest is None or pivot < smallest:
                smallest = pivot
            rrow = rr[i]
            mx = rmax[i]
            links = [(j, rrow[j]) for j in range(i + 1, mx + 1) if rrow[j]]
            rr[i] = None
            nlinks = len(links)
            if nlinks:
                last_k = links[-1][0]
                for l in range(nlinks):
                    j, a = links[l]
                    diag[j] -= nlinks + (a * a) // pivot
                    if l + 1 < nlinks:
                        tr = rr[j]
                        if last_k > rmax[j]:
                            rmax[j] = last_k
                        for t in range(l + 1, nlinks):
                            k, b = links[t]
                            tr[k] -= (a * b) // pivot
        return smallest


class ComplexLowerMatrix:
    """Hermitian integer matrix stored as flat real/imag upper-row lists."""
    def __init__(self, n, _blank=False):
        self.n = n
        if _blank:
            return
        self.diag = [0] * n
        self.loss = [0] * n
        self.rr = [[0] * n for _ in range(n)]
        self.ri = [[0] * n for _ in range(n)]
        self.rmax = list(range(n))

    def add_real(self, i, j, v):
        if j < i:
            i, j = j, i
        if i == j:
            if v.lo or v.hi:
                self.diag[i] += v.lo
                self.loss[i] += v.hi - v.lo
        elif v.lo or v.hi:
            self.rr[i][j] += v.lo
            if j > self.rmax[i]:
                self.rmax[i] = j
            loss = v.hi - v.lo
            self.loss[i] += loss
            self.loss[j] += loss

    def add_complex(self, row, col, vr, vi):
        if row == col:
            require(vi.lo == 0 and vi.hi == 0, "imaginary diagonal")
            self.add_real(row, col, vr)
            return
        if col < row:
            row, col = col, row
            vi = -vi
        if vr.lo or vr.hi or vi.lo or vi.hi:
            self.rr[row][col] += vr.lo
            self.ri[row][col] += vi.lo
            if col > self.rmax[row]:
                self.rmax[row] = col
            loss = (vr.hi - vr.lo) + (vi.hi - vi.lo)
            self.loss[row] += loss
            self.loss[col] += loss

    def certify(self):
        n = self.n
        diag = self.diag
        rr = self.rr
        ri = self.ri
        rmax = self.rmax
        loss = self.loss
        for i in range(n):
            diag[i] -= loss[i]
        smallest = None
        for i in range(n):
            pivot = diag[i]
            require(pivot > 0, f"nonpositive complex pivot at {i}: {pivot}/{SCALE}")
            if smallest is None or pivot < smallest:
                smallest = pivot
            rrow = rr[i]
            irow = ri[i]
            mx = rmax[i]
            links = [(j, rrow[j], irow[j]) for j in range(i + 1, mx + 1) if rrow[j] or irow[j]]
            rr[i] = None
            ri[i] = None
            nlinks = len(links)
            if nlinks:
                dv2 = 2 * nlinks
                last_k = links[-1][0]
                for l in range(nlinks):
                    j, aj, bj = links[l]
                    diag[j] -= dv2 + (aj * aj + bj * bj) // pivot
                    if l + 1 < nlinks:
                        tr = rr[j]
                        ti = ri[j]
                        if last_k > rmax[j]:
                            rmax[j] = last_k
                        if bj == 0:
                            for t in range(l + 1, nlinks):
                                k, ak, bk = links[t]
                                tr[k] -= (aj * ak) // pivot
                                if bk:
                                    ti[k] -= (aj * bk) // pivot
                        else:
                            for t in range(l + 1, nlinks):
                                k, ak, bk = links[t]
                                tr[k] -= (aj * ak + bj * bk) // pivot
                                ti[k] -= (aj * bk - bj * ak) // pivot
        return smallest


def head_checks(re, ks, W_poly, slope_w, s, h0, c3_psi, m0, psi0_slope,
                p1, h1, m1, strain1, p2, h2, m2, strain2, endpoints,
                constant, delta):
    edge1 = re * m1 * strain1 if h1 else F(0)
    edge2 = re * m2 * OCT_RADIUS * strain2 if h2 else F(0)
    base_val = re * (1 + slope_w + 2 * m0 * psi0_slope) / 2 + s / 2 + delta
    norm = base_val + 3 * edge1 + 3 * edge2
    require(((K * ALPHA) * (K * ALPHA) - base_val - 2 * edge1 - 2 * edge2).lo > 0, "horizontal tail")
    require(norm * eps(N) ** 2 < F(1, 2), "vertical tail")
    buf = 2 * (norm * eps(N) * eps(N - BUFFER)) ** 2

    indices = {k: range(1 if k == 0 else 2, N) for k in ks}
    order = [(k, n) for k in ks for n in indices[k]]
    ix = {v: i for i, v in enumerate(order)}
    augmented = bool(any(W_poly) and 0 in ks)
    last = len(ix)
    base_mat = LowerMatrix(last + augmented)

    if augmented:
        base_mat.add(last, last, constant)

    WP = deriv(W_poly)
    wp_frozen = freeze(WP)
    has_wp = any(WP)
    psi0_d_frozen = freeze([F(0), 1 - F(3, 2) * c3_psi, F(0), F(5, 2) * c3_psi]) if (re and m0) else ()

    force = [s * v for v in W_poly]
    for j, v in enumerate(deriv(WP)):
        force[j] += v

    if h0 and 0 in ks:
        g0_vec = {j: basic(0, 1, j)[0] - c3_psi * basic(0, 3, j)[0] for j in range(1, 6)}
        d0_vec = {1: box(F(1, 3)), 3: box(-c3_psi / 7)}

    th0_terms = []
    th2_terms = []

    for k in ks:
        for i in indices[k]:
            idx_ki = ix[k, i]
            if k == 0 and augmented:
                fv = sum((v * moment(i, 1, 0, 0, j) for j, v in enumerate(force)), ZERO)
                base_mat.add(idx_ki, last, signed_real(-fv * F(1, 2), 2 - i))
            for j in range(i, min(N, i + BUFFER + 1)):
                idx_kj = ix[k, j]
                g, _, dp, prod, _ = basic(k, i, j)
                z = dp + re * prod - (s / 2 + delta) * g
                if re and k and has_wp:
                    z -= re * shear_weight(k, i, j, wp_frozen)
                if abs(k) == K - 1:
                    z -= (edge1 + edge2) * g
                elif abs(k) == K - 2:
                    z -= edge2 * g
                if k == 0 and h0 and i <= 5 and j <= 5:
                    gi = g0_vec.get(i, ZERO)
                    gj = g0_vec.get(j, ZERO)
                    di = d0_vec.get(i, ZERO)
                    dj = d0_vec.get(j, ZERO)
                    z += h0 * (gi * dj + gj * di - s * gi * gj)
                if h1 and abs(k) == 1:
                    gr, lr = rank_rows(k, re, p1)[i]
                    gs, ls = rank_rows(k, re, p1)[j]
                    z += h1 / 2 * (gr * ls + gs * lr + s * gr * gs)
                if h2 and abs(k) == 2:
                    gr, lr = rank_rows(k, re, p2)[i]
                    gs, ls = rank_rows(k, re, p2)[j]
                    z += h2 / 2 * (gr * ls + gs * lr + s * gr * gs)
                if i == j and i >= N - BUFFER:
                    z -= box(buf / F(2 * i + 1))
                base_mat.add(idx_ki, idx_kj, z)
                if re and k and m0:
                    sw0 = odd_shear_imag(k, i, j, psi0_d_frozen)
                    if sw0.lo or sw0.hi:
                        th0_terms.append((idx_ki, idx_kj, (-2 * re) * sw0))
            if m1 and re and k + 1 in indices:
                for j in indices[k + 1]:
                    if abs(i - j) <= BUFFER:
                        base_mat.add(idx_ki, ix[k + 1, j], re * m1 * neighbor(k, 1, j, i, p1))
            if h2 and m2 and re and k + 2 in indices:
                for j in indices[k + 2]:
                    if abs(i - j) <= BUFFER:
                        nb = re * neighbor(k, 2, j, i, p2)
                        if nb.lo or nb.hi:
                            th2_terms.append((ix[k + 2, j], idx_ki, nb))

    if len(endpoints) == 1 and endpoints[0] == (F(0), F(0), F(0)):
        return [base_mat.certify()]

    pivs = []
    for th0, th2_re, th2_im in endpoints:
        if th0 or th2_im:
            m = base_mat.clone_complex()
            if th0:
                for u, v, w in th0_terms:
                    m.add_complex(u, v, ZERO, th0 * w)
            if th2_re or th2_im:
                for u, v, nb in th2_terms:
                    m.add_complex(u, v, th2_re * nb, (-th2_im) * nb)
            pivs.append(m.certify())
        else:
            m = base_mat.clone()
            if th2_re:
                for u, v, nb in th2_terms:
                    m.add(u, v, th2_re * nb)
            pivs.append(m.certify())
    return pivs


def parameters(data):
    w, p1, p2 = (tuple(map(F, data[key])) for key in ("w", "p1", "p2"))
    s, h0, c3, h1, h2, out = (F(data[key]) for key in ("s", "h0", "c3", "h1", "h2", "out"))
    return w, s, h0, c3, p1, h1, p2, h2, out


def root_up(interval):
    require(interval.hi >= 0, "negative moment variance")
    den = 10**9
    root = F(1 + isqrt(interval.hi * den**2 // SCALE), den)
    require((box(root*root)-interval).lo >= 0, "moment square root")
    return root


def divide_positive(num, denom):
    require(denom.lo > 0, "positive denominator")
    reciprocal = cert["Box"](box(F(SCALE,denom.hi)).lo, box(F(SCALE,denom.lo)).hi)
    return num*reciprocal


def verify_stage(data, re, incoming=None, preceding=None):
    start = perf_counter()
    require(re > 0, "positive Reynolds endpoint")
    k, n, buffer = (cert[key] for key in ("K", "N", "BUFFER"))
    require(k >= 3 and buffer >= 16 and n-buffer >= 16, "cutoff hypotheses")
    require(cert["ALPHA"].hi < 4*SCALE and cert["PI"].lo > 3*SCALE, "pi range")
    w, s, h0, c, p1, h1, p2, h2, out = parameters(data)
    require(len(w) == 6 and 1 <= len(p1) <= 6 and 1 <= len(p2) <= 6, "polynomial degrees")
    require(min(s, h0, h1, h2, out) >= 0, "parameter signs")
    require((not (h0 or h1 or h2)) or incoming is not None, "corrections require incoming bound")
    require((out and s and out > SLACK) or (not out and not s and not any(w) and not h0),
            "absorption or decay stage")
    require(not out or any(w), "nonzero absorption profile")

    wpoly = cert["build_W_poly"](w)
    w_slope = cert["max_abs_on_unit_interval"](cert["freeze"](cert["deriv"](wpoly))) if any(w) else QZERO
    c_slope = cert["max_abs_on_unit_interval"](cert["freeze"]([QZERO,1-3*c/2,QZERO,5*c/2])) if h0 else QZERO
    mass0 = chi_inner(c, c) if h0 else box(0)
    m0 = h0*incoming*root_up(mass0) if h0 else QZERO
    mass1, root1, strain1 = cert["profile_constants"](1, p1) if h1 else (box(0), QZERO, QZERO)
    mass2, root2, strain2 = cert["profile_constants"](2, p2) if h2 else (box(0), QZERO, QZERO)
    gamma = F(max((h1*mass1).hi, (h2*mass2).hi), SCALE)
    require(gamma < 1, "coercivity")
    m1, m2 = (h1*incoming*root1 if h1 else QZERO), (h2*incoming*root2 if h2 else QZERO)
    if preceding is not None:
        _, _, g0, cp, pp1, g1, pp2, g2, _ = parameters(preceding)
        _, b, gp = bounds(preceding)
        # 2 Q <= (1-gp) b^2 after entering the previous invariant sublevel.
        level = (1-gp)*b*b
        if h0:
            overlap = chi_inner(c, cp)
            variance = mass0 - divide_positive(2*g0*overlap*overlap,1+2*g0*chi_inner(cp,cp))
            m0 = min(m0, h0*root_up(level*variance))
        if h1 or h2:
            smaller = [m1, m2]
            for mode, hh, pp, gm, pm, mass in ((1,h1,p1,g1,pp1,mass1),(2,h2,p2,g2,pp2,mass2)):
                if hh:
                    overlap = profile_inner(mode, pp, pm)
                    pmass = cert["profile_constants"](mode, pm)[0] if gm else box(0)
                    variance = mass + divide_positive(gm*overlap*overlap,1-gm*pmass)
                    smaller[mode-1] = min(smaller[mode-1], hh*root_up((level/2)*variance))
            m1, m2 = smaller
    constant = box(s/2*((1-gamma)*(out-SLACK)**2-cert["norm2"](wpoly))) if out else box(0)
    require(not out or constant.lo > 0, "positive forcing constant")
    delta = cert["DELTA"] if not out else QZERO
    ks = list(range(1-k,k))
    vertices = [(u, m2*a, m2*b)
                for u in ((-m0,m0) if m0 else (QZERO,))
                for a,b in (cert["HALF_OCTAGON"] if m2 else [(QZERO,QZERO)])]
    checks = []
    for r, b0, b1, b2, endpoints in (
        (QZERO,QZERO,QZERO,QZERO,[(QZERO,QZERO,QZERO)]), (re,m0,m1,m2,vertices)
    ):
        try:
            pivots = cert["head_checks"](
                r,ks,wpoly,w_slope,s,h0,c,b0,c_slope,p1,h1,b1,strain1,p2,h2,b2,strain2,
                endpoints,constant,delta)
        except ArithmeticError as error:
            raise ArithmeticError(f"Re={r}: {error}") from error
        checks.append(dict(re=str(r), vertices=len(pivots), min_integer_pivot=min(pivots)))
    return dict(incoming=str(incoming) if incoming is not None else None, out=str(out),
                gamma=str(gamma), theta=[str(m0),str(m1),str(m2)], constant_grid_lower=constant.lo,
                checks=checks, K=k, N=n, buffer=buffer, seconds=perf_counter()-start)


def chi_inner(c, d):
    basic = cert["basic"]
    return basic(0,1,1)[0]-(c+d)*basic(0,1,3)[0]+c*d*basic(0,3,3)[0]


def profile_inner(mode, a, b):
    return sum((x*y*cert["basic"](mode,i,j)[0]
                for i,x in enumerate(a,2) for j,y in enumerate(b,2)), box(0))


def bounds(data):
    _, _, _, _, p1, h1, p2, h2, out = parameters(data)
    gamma = max((h*cert["profile_constants"](k,p)[0]).hi if h else 0
                for k, p, h in ((1,p1,h1),(2,p2,h2)))
    return h1 or h2, out, F(gamma,SCALE)



cert = globals()
QZERO = F(0)
SLACK = F(1, 10**6)


def main():
    incoming, previous = None, None
    for i, stage in enumerate(CHAIN,1):
        outgoing = F(stage["out"])
        require(bool(outgoing) == (i<len(CHAIN)), "final decay stage required")
        require(incoming is None or outgoing < incoming, "decreasing radii")
        status = verify_stage(stage,R,incoming,previous)
        print(json.dumps({"stage":i,**status}),file=sys.stderr,flush=True)
        previous, incoming = stage, outgoing
    require(CHAIN and incoming == 0, "full chain required")
    print(json.dumps({"interval":["0",str(1/R)]}))


if __name__ == "__main__":
    main()

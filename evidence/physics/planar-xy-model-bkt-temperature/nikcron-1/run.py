"""Certificate for the planar rotor model. See README.md for the argument."""
import os
for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                 "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"

import json
import math
from fractions import Fraction as F
import numpy as np

K, Q = 88, 8
D = 2*K + 1
B = F(13, 12)
TILT = F(41, 40)                     # exp(t)
E = F(103494929, 10**8)               # below exp(D t^2 / pi)
H = F(106020297, 10**8)               # above exp(D B (cosh(t)-1))
LOW = F(80639, 10**5)                # lower bound for lambda_0
L = E * LOW
UNIT = F(1000001, 1000000)           # checked norm bound for trial vectors
S, WIDTH = 30, 27


def require(ok):
    if not ok:
        raise ArithmeticError("certificate condition failed")


def fac(n):
    return math.factorial(n)


def up(x):
    return F(-((-x.numerator * 10**10) // x.denominator), 10**10)


def root(x):
    require(x >= 0)
    return F(1 + math.isqrt((x.numerator << 120) // x.denominator), 1 << 60)


def constants():
    # log(1+x) by alternating series. Machin's formula bounds pi.
    x = TILT - 1
    t = sum((-1)**(n+1)*x**n/n for n in range(1, 17))

    def atan(y, length):
        return sum((-1)**i*y**(2*i+1)/(2*i+1) for i in range(length))

    pi_hi = 16*atan(F(1, 5), 13) - 4*atan(F(1, 239), 6)
    a = D*t*t/pi_hi
    b = D*B*((TILT+1/TILT)/2-1)
    require(a > 0 and E < sum(a**j/fac(j) for j in range(10)))
    require(0 < b < 1 and
            H > sum(b**j/fac(j) for j in range(10)) + 2*b**10/fac(10))


def coefficients(z):
    # Return binary64 approximations with relative error <= 2^-51.
    y = B/2
    sums = [F(0)]*Q
    tail = F(0)
    for n in range(31):
        part = sum(y**(n+2*j)/(fac(j)*fac(n+j)) for j in range(24))
        err = 2*y**(n+48)/(fac(24)*fac(n+24))
        for index in ({-n, n} if n else (0,)):
            sums[index % Q] += part*z**index
            tail += err*z**index
    tail += 8*(y*z)**31/fac(31)
    result = []
    for r in sums:
        x = float(F(7, 10)*r)
        delta = F(1, 2**51)
        require(F(1, 1000) < F(x)*(1-delta) <= F(7, 10)*r)
        require(F(7, 10)*(r+tail) <= F(x)*(1+delta) < 1)
        result.append(x)
    return np.array(result)


# A tensor train lists arrays indexed by (letter, left, right).
# A word's entry is the product of its selected matrices.
def product(x):
    return [x[:, None, None]]*K


def reverse(v):
    return [a.transpose(0, 2, 1) for a in v[::-1]]


def flip(v):
    return [a[-np.arange(Q)] for a in v]


def plain(v):
    yield np.ones((1, 1, 1))
    yield from v
    yield np.ones((1, 1, 1))


def transformed(v, w):
    """Cores for T_t v. Singleton letters carry the end weights."""
    yield np.ones((1, 1, Q))
    z, l, r = np.ogrid[:Q, :Q, :Q]
    index = (l-z-r) % Q
    factor = w[(z+r) % Q]*w[r]
    for g in v[::-1]:
        a = factor[..., None, None]*g[index]
        # Output reads z in reverse order. Row is (r, right), column (l, left).
        yield a.transpose(0, 2, 4, 1, 3).reshape(Q, Q*g.shape[2], Q*g.shape[1])
    yield w[None, :, None]


def combined(x, y, coefficient):
    # Cores for x + coefficient*y. Both first letter matrices start with ones.
    for j, (a, b) in enumerate(zip(x, y, strict=True)):
        if j == 0:
            yield np.concatenate((a, coefficient*b), axis=2)
        elif j == K+1:
            yield np.concatenate((a, b), axis=1)
        else:
            c = np.zeros((Q, a.shape[1]+b.shape[1], a.shape[2]+b.shape[2]))
            c[:, :a.shape[1], :a.shape[2]] = a
            c[:, a.shape[1]:, a.shape[2]:] = b
            yield c


def gram(cores, side=1):
    """Upper (+1) or lower (-1) Loewner enclosure of a squared norm."""
    x = np.ones((1, 1))
    count = 0
    for a in cores:
        q, m, n = a.shape
        require(a.dtype == np.float64 and q == (1 if count in (0, K+1) else Q))
        require(0 < n <= 1024 and x.shape == (m, m))
        v = np.abs(a)
        require(v.max() < 1.e15 and np.abs(x).max() < 1.e100)
        # Row sums of sum_z |A_z|^T |x| |A_z| bound all local errors.
        row = (v.transpose(0, 2, 1) @ (np.abs(x) @ v.sum(2)[:, :, None])).sum(0)
        pad = (m+32)*2.0**-51*row[:, 0] + 1.e-135
        y = (a.transpose(0, 2, 1) @ x @ a).sum(0)
        x = (y+y.T)*0.5
        x.flat[::n+1] += side*pad
        count += 1
    require(count == K+2 and x.shape == (1, 1) and np.isfinite(x.item()))
    return F(x.item())


def norm(v):
    return root(gram(plain(v)))


def distance(x, y, factor=1.):
    return root(gram(combined(plain(x), plain(y), -factor)))


def defect(v, w, u, factor):
    return root(gram(combined(transformed(v, w), plain(u), -factor)))


# Scalar product of the exact witnesses via polarization.
def scalar(v, u):
    plus = combined(plain(v), plain(u), 1.)
    minus = combined(plain(v), plain(u), -1.)
    lo = (gram(plus, -1) - gram(minus))/4
    plus = combined(plain(v), plain(u), 1.)
    minus = combined(plain(v), plain(u), -1.)
    hi = (gram(plus) - gram(minus, -1))/4
    return lo, hi


# Absorb the singleton ends for small images and positive contractions.
def image(v, w):
    cores = list(transformed(v, w))
    cores[1] = cores[0] @ cores[1]
    cores[-2] = cores[-2] @ cores[-1]
    return cores[1:-1]


def cap_seed(w, delta):
    # The first image of the flat input is an explicit product.
    b = np.array([w @ np.roll(w, j) for j in range(Q)]) * 0.5
    u = product(b)
    u[0] = u[0]*w.sum()
    a2 = image(image(delta, w), w)
    u2 = image(u, w)
    u3 = image(u2, w)

    def positive(y, sign):
        x = np.ones((1, 1))
        for g, h in zip(a2, y, strict=True):
            for m in (g, h):
                require(m.min() >= 0 and m.max() < 1.e10 and max(m.shape) <= 64)
            require(x.max() < 1.e100)
            x = (g.transpose(0, 2, 1) @ x @ h).sum(0)
            x = np.maximum(0., x*(1+sign*1.e-11) + sign*1.e-150)
        return F(x.item())

    return up(positive(u3, 1) / positive(u2, -1))


# Trial-vector generation only. No accuracy or convergence assumption is
# made about any of the factorizations or optimizations in this section.
def local_qr(a):
    x, _ = np.linalg.qr(a.reshape(-1, a.shape[2]))
    return x.reshape(Q, a.shape[1], -1)


def compress(v, rank):
    left = []
    carry = np.ones((1, 1))
    for g in v:
        a = carry @ g
        x, carry = np.linalg.qr(a.reshape(-1, a.shape[2]))
        left.append(x.reshape(Q, -1, x.shape[1]))
    right = []
    for g in left[:0:-1]:
        a = (g @ carry).transpose(1, 0, 2).reshape(g.shape[1], -1)
        u, s, vt = np.linalg.svd(a, full_matrices=False)
        carry = u[:, :rank]*s[:rank]
        right.append(vt[:rank].reshape(-1, Q, a.shape[1]//Q)
                     .transpose(1, 0, 2).copy())
    top = left[0] @ carry
    scale = np.linalg.norm(top)
    return [top/scale] + right[::-1], float(scale)


def balance(v):
    # Distribute the singular values over both neighboring matrices.
    t = np.ones((1, 1))
    right = []
    for a in v[::-1]:
        b = (a @ t).transpose(1, 0, 2).reshape(a.shape[1], -1)
        x, r = np.linalg.qr(b.T)
        t = r.T
        right.append(x.T.reshape(-1, Q, b.shape[1]//Q).transpose(1, 0, 2))
    prev = np.ones(1)
    result = []
    for a in right[::-1]:
        x = (t @ a).reshape(-1, a.shape[-1])
        u, s, vt = np.linalg.svd(x, full_matrices=False)
        t = s[:, None]*vt
        y = np.sqrt(s+1.e-14)
        result.append(u.reshape(Q, len(prev), -1)*y/prev[:, None])
        prev = y
    result[-1] *= t.item()/prev.item()
    return result


# Sequential least squares with a moving orthonormal basis. Contract
# the transition against either the left or the right environment,
# splitting the sum using x+z=l-r to save time in the large trial.
i, j = np.ogrid[:Q, :Q]
PLUS, SUB, REV = (i+j) % Q, (i-j) % Q, (j-i) % Q


def from_right(a, b, w):
    q, i, j = a.shape
    h = b.shape[2]
    m = a.reshape(q*i, j) @ (b*w[:, None, None]).transpose(1, 0, 2).reshape(j, q*h)
    n = m.reshape(q, i, q, h).transpose(0, 2, 1, 3)[SUB, np.arange(q)[None, :]]
    p = (w[PLUS] @ n.reshape(q, q, -1)).reshape(q, q, i, h)
    return p[REV, np.arange(q)[:, None]]


def from_left(a, c, w):
    q, i, j = a.shape
    h = c.shape[1]
    m = c.reshape(q*h, i) @ a.transpose(1, 0, 2).reshape(i, q*j)
    n = m.reshape(q, h, q, j).transpose(0, 2, 1, 3)[np.arange(q)[None, :], REV].sum(1)
    return (w[PLUS]*w[None, :])[:, :, None, None]*n[PLUS]


def fit(v, w, both=True, y=None):
    if y is None:
        y = reverse(v)
    right = [None]*(K+1)
    right[-1] = np.ones((Q, 1, 1))
    left = [None]*(K+1)
    left[0] = w[:, None, None]
    for j in range(K-1, 0, -1):
        a = from_right(v[j], right[j+1], w)
        right[j] = (a @ y[j].transpose(0, 2, 1)[:, None]).sum(0)
    for j in range(K-1):
        a = from_left(v[j], left[j], w)
        y[j] = local_qr((a @ right[j+1]).sum(1))
        left[j+1] = (y[j].transpose(0, 2, 1)[:, None] @ a).sum(0)
    if both:
        for j in range(K-1, 0, -1):
            a = from_right(v[j], right[j+1], w)
            b = (left[j] @ a).sum(1)
            y[j] = local_qr(b.transpose(0, 2, 1)).transpose(0, 2, 1)
            right[j] = (a @ y[j].transpose(0, 2, 1)[:, None]).sum(0)
        y[0] = (left[0] @ from_right(v[0], right[1], w)).sum(1)
        scale = np.linalg.norm(y[0])
        y[0] /= scale
    else:
        y[-1] = (from_left(v[-1], left[-2], w) @ right[-1]).sum(1)
        scale = np.linalg.norm(y[-1])
        y[-1] /= scale
    return reverse(y), float(scale)


def symmetrize(v):
    u = list(combined(plain(v), plain(flip(v)), 1.))
    u[1] = (u[0] @ u[1])*0.5
    u[-2] = u[-2] @ u[-1]
    return u[1:-1]


def forced(v, w, source, alpha):
    # Approximate T v + alpha source by one sweep.
    y = reverse(v)
    target = reverse(source)
    right = [None]*(K+1)
    right[-1] = np.ones((Q, 1, 1))
    other = [None]*(K+1)
    other[-1] = np.ones((1, 1))
    for j in range(K-1, 0, -1):
        a = from_right(v[j], right[j+1], w)
        tr = y[j].transpose(0, 2, 1)
        right[j] = (a @ tr[:, None]).sum(0)
        other[j] = (target[j] @ other[j+1] @ tr).sum(0)
    left = w[:, None, None]
    row = np.array([[alpha]])
    for j in range(K):
        a = from_left(v[j], left, w)
        b = row @ target[j]
        p = (a @ right[j+1]).sum(1) + b @ other[j+1]
        if j == K-1:
            scale = float(np.linalg.norm(p))
            y[j] = p/scale
        else:
            y[j] = local_qr(p)
            tr = y[j].transpose(0, 2, 1)
            left = (tr[:, None] @ a).sum(0)
            row = (tr @ b).sum(0)
    return reverse(y), scale


def eigen_trials(delta, w0, wt, source, alpha):
    v = delta
    for _ in range(2):
        v, _ = compress(image(v, wt), 36)
    for _ in range(150):
        v, _ = fit(v, wt, False)
    z = v
    for _ in range(64):
        z, _ = fit(z, w0, False)
    # Pad the virtual indices and refine at higher rank.
    dims = [min(103, Q**min(i, K-i)) for i in range(K+1)]
    ext = []
    for j, a in enumerate(v):
        b = np.zeros((Q, dims[j], dims[j+1]))
        b[:, :a.shape[1], :a.shape[2]] = a
        ext.append(b)
    v, _ = fit(v, wt, y=reverse(ext))
    v, _ = fit(v, wt, False)
    for _ in range(40):
        v, _ = forced(v, wt, source, alpha)
    return balance(z), balance(v)


# Back to the certificate. Short powers are checked by their residuals,
# keeping arbitrary trial-vector generation separate from every inequality.
def short_powers(initial, w, length):
    data = [(initial, F(1), F(0), F(1))]
    old = trial = initial
    size = F(1)
    for i in range(1, length+1):
        if i <= 2:
            trial, scale = compress(image(trial, w), WIDTH)
        else:
            trial, scale = fit(trial, w)
        require(0 < scale < 10)
        if i == 1:
            # Positive image. Use it as given, with a bound on relative error.
            require(scale > 1e-8)
            v = image(initial, w)
            v[0] /= scale
            error = F(1, 10**10)
        else:
            v = balance(trial)
            error = up(defect(old, w, v, scale)/F(scale))
        require(norm(v) <= UNIT)
        size *= F(scale)
        data.append((v, size, error, F(scale)))
        old = v
    return data


def accumulated(data, i, cap):
    e = F(0)
    for _, _, error, scale in data[1:i+1]:
        e = up(error + cap*e/scale)
    return e


def center(a, b, j, cap):
    # C_j = (T_0^j f)_0. Split it at the middle for a stable scalar product.
    r = j//2
    v, x = a[r][:2]
    u, y = b[j-r][:2]
    lo, hi = scalar(v, u)
    e = accumulated(a, r, cap)
    g = accumulated(b, j-r, cap)
    pad = UNIT*(e+g)+e*g
    return x*y*(lo-pad), x*y*(hi+pad)


def improve_cap(a, b, j, cap, target):
    # Test lambda_0 >= target by propagating the corresponding lower
    # bound on projections of a[i] onto the unit Perron vector of T_0.
    c, _ = center(a, b, j, cap)
    p = c / (b[j][1]*(UNIT+accumulated(b, j, cap)))
    for _, _, e, scale in a[1:]:
        require(p > 0)
        p = target*p/scale - e
    require(p > UNIT)
    return target


def source_bound(w0, wt, delta, free):
    # Bound a projection under the hypothesis lambda_t >= E lambda_0.
    cap = cap_seed(w0, delta)
    print("first norm cap", float(cap), flush=True)
    a = short_powers(delta, w0, S)
    b = short_powers(free, w0, S//2)
    cap = improve_cap(a, b, 9, cap, F(1))
    cap = improve_cap(a, b, 15, cap, F(86, 100))
    c = center(a, b, S, cap)[0]
    require(c > 0)
    u = short_powers(free, wt, S)
    # A bounds ||T_0^S delta|| / lambda_t^S. M scales the free vector.
    A = a[S][1]*(UNIT + accumulated(a, S, LOW))/L**S
    trial, M = u[S][:2]
    # The symmetrization is a direct sum followed by one exact halving.
    block = trial[0]
    nz = np.abs(block[block != 0])
    require(nz.size and nz.min() > 1.e-200)
    sym = symmetrize(trial)
    lower = c/(A*M) - accumulated(u, S, cap*H)
    require(lower > 0)
    print("projection on symmetrization", float(lower), flush=True)
    return sym, lower


def temperature_upper():
    constants()
    require(np.finfo(np.float64).eps == 2.0**-52)
    w0, wt = coefficients(F(1)), coefficients(TILT)
    delta = product(np.eye(Q)[0])
    free = product(np.full(Q, 0.5))
    source, lower = source_bound(w0, wt, delta, free)
    alpha, target = 0.000338, 0.834572
    z, v = eigen_trials(delta, w0, wt, source, alpha)
    # T_0 is symmetric with positive entries, so its 2-norm is lambda_0.
    z2 = gram(plain(z))
    y2 = gram(transformed(z, w0), -1)
    require(z2 > 0 and y2 > LOW**2*z2)
    print("untilted squared quotient lower", float(y2/z2), flush=True)
    dist = distance(source, v)
    require(dist < lower and F(target) < L)
    # Full norm of T_t v - target*v + alpha*source.
    two = combined(transformed(v, wt), plain(v), -target)
    err = root(gram(combined(two, plain(source), alpha)))
    print("distance upper", float(dist), "defect upper", float(err),
          "required deficit", float(F(alpha)*lower), flush=True)
    require(err < F(alpha)*lower)
    return "12/13"


# Low temperature. The two edge types are indexed by 0 (W), 1 (U).
def normalized_bounds(x, power):
    """I_j(x)/I_0(x), raised to power. Bounds for 0 <= j <= 24."""
    y = x/2
    sums, tails = [], []
    for j in range(25):
        sums.append(sum(y**(2*i+j)/(fac(i)*fac(i+j)) for i in range(20)))
        tails.append(2*y**(40+j)/(fac(20)*fac(20+j)))
    scale = 10**18
    lo = [F(1)]
    hi = [F(1)]
    for j in range(1, 25):
        l = (sums[j]/(sums[0]+tails[0]))**power
        h = ((sums[j]+tails[j])/sums[0])**power
        lo.append(F((l*scale)//1, scale))
        hi.append(F(-((-h*scale)//1), scale))
    return lo, hi


def temperature_lower():
    X, Y = F(32, 25), F(9, 5)
    w, W = normalized_bounds(X, 1)
    u, U = normalized_bounds(Y, 2)
    require(F("0.53686") < w[1] <= W[1] < F("0.53687"))
    require(F("0.43829") < u[1] <= U[1] < F("0.43830"))

    # Sum out a leaf with two zero exits. Its remaining weight is M(t).
    def leaf(t, a, b):
        return a[abs(t)]/4 + sum(a[j]*b[j]*a[abs(t-j)] for j in range(1, 23))

    alpha = W[1]*U[1]
    tail = alpha**23/(1-alpha)
    lo = {i: leaf(i, w, u) for i in range(-2, 4)}
    hi = {i: leaf(i, W, U)+tail for i in range(-2, 4)}
    for t, l, h in ((1, "0.99325", "0.99327"), (2, "0.47065", "0.47067"),
                    (-1, "0.45619", "0.45621"), (3, "0.13875", "0.13876"),
                    (-2, "0.12739", "0.12740")):
        require(F(l) < lo[t]/hi[0] and hi[t]/lo[0] < F(h))
    require((1-W[3])*w[2]*u[2] > (F(1, 4)-w[1]*u[1])*W[1])

    # Uniform sign field available at a strong vertex. An edge needed
    # to compensate two leaves must be U.
    q = F("0.99325")
    rho = F("0.0176")
    strength = (1+rho)/(1-rho)
    require(F("1.41")**2 < 2 and W[1]**2 < F(1, 2))
    reserve = min(2*w[1], 1/W[1], 1/U[1], F("1.41")*2*u[1],
                  F("1.41"), 2*u[1]/W[1])
    require(reserve > strength**2 and reserve*q**2 > strength)
    require((1-q)/(1+q) < rho*(1-W[1])/(1+W[1]))
    require((1-q**2)/(1+q**2) < rho*(1-U[1])/(1+U[1]))

    # Each row of the next tables is indexed by the plus and minus signs.
    def rows(*strings):
        return tuple(tuple(map(F, s.split())) for s in strings)

    r = rows("2.25 2.16", "4.59 3.10")
    f = rows("0.454 0.811", "0.353 0.655")
    g = rows("0.126 0.276", "0.052 0.114")
    h = rows("0.292 0.811", "0.182 0.655")
    kappa = F("0.032"), F("0.22")
    lift = [[1+t*z/(1+z) for t, z in zip(line, kappa)] for line in r]
    for e, (a, b) in enumerate(((w, W), (u, U))):
        # f, g give lower bounds at amplitudes 1, 2. The h bounds
        # are for kernels after passing a sign field across an edge.
        require((a[1]**2+a[2])/(1+b[1]) > h[e][0])
        require((1-b[3]/a[1])/(b[1]+b[2]/a[1]) > 1)
        for j in (0, 1):
            c = 1+a[1] if j == 0 else 1-b[1]
            C = 1+b[1] if j == 0 else 1-a[1]
            for i, t in ((1, f[e][j]), (2, g[e][j])):
                require((a[i]+(a[i+1] if j == 0 else -b[i+1]))/C > t)
            require(h[e][j] <= f[e][j])
            # Three cases in the two-amplitude bound. Both 1, only
            # the smaller 1, or both at least 2.
            v = b[1]+b[2] if j == 0 else b[1]-a[2]
            z = 1+b[3]/a[2] if j == 0 else F(1)
            require(c*(1+(a[3] if j == 0 else -b[3])) > (1+r[e][j])*v*v)
            require(c*(1-b[3])*a[1] > (1+r[e][j])*b[2]*z*v)
            require(c*(1-b[3]) > (1+r[e][j])*(b[2]*z)**2)

    # A site with no field and zero leaves. The root reverses parity
    # and has a relative amplitude-one factor of three.
    for a in range(8):
        signs = [(a >> j) & 1 for j in range(3)]
        ratio = math.prod(f[e][j] for e, j in zip((0, 0, 1), signs))
        if sum(signs) % 2:
            ratio *= 3
        require(ratio > max(kappa[j] for j in signs))

    # Even parity with one or two leaves, including a possible donor.
    for j in (0, 1):
        for e in (0, 1):
            require(F("0.456")*f[e][j]*h[1-e][j] > kappa[j])
    require(F("0.456")**2*f[1][0] > kappa[0])

    # Odd parity with no donor. Only amplitude zero gives a deficit.
    for j in (0, 1):
        low = lift[0][j]*lift[1][1-j]
        require(low > kappa[0]*kappa[1])
        gain = ((F("0.47065")-F("0.45621"))*f[0][j]*f[1][1-j]
                + (F("0.13875")-F("0.12740"))*g[0][j]*g[1][1-j])
        require(low*gain > 1-q)
    gain = ((F("0.47065")**2-F("0.45621")**2)*f[1][1]
            + (F("0.13875")**2-F("0.12740")**2)*g[1][1])
    require(lift[1][1]*gain > 1-q**2)
    require(1/(X+Y) == F(25, 77))
    return "25/77"


if __name__ == "__main__":
    print(json.dumps({"interval": [temperature_lower(), temperature_upper()]}))

"""Validate the Cartesian Pythagorean three-body orbit from its exact initial data."""

import math
import json
import time
from fractions import Fraction
import numpy as np


BITS = 505
ORDER = 103
FRACTION = 0.055
S = 1 << BITS


MASSES = (3, 4, 5)
BODY_PAIRS = ((0, 1), (0, 2), (1, 2))


UNIT = 1 << 40
LIMB = 1 << 20
IDENT = np.eye(12, dtype=np.int64) * UNIT
ZERO = np.zeros_like(IDENT)
DEGREE = 5


def mul(a, b):
    a0, a1 = a
    b0, b1 = b
    c = a0 * b0, a0 * b1, a1 * b0, a1 * b1
    return min(c) >> BITS, -((-max(c)) >> BITS)


def div(a, b):
    assert b[0] > 0
    return (a[0] << BITS) // (b[1] if a[0] >= 0 else b[0]), -(
        (-a[1] << BITS) // (b[0] if a[1] >= 0 else b[1])
    )


def divide(a, n):
    return a[0] // n, -((-a[1]) // n)


def diff(a, b):
    return a[0] - b[1], a[1] - b[0]


def square(a):
    low, high = a
    small = 0 if low <= 0 <= high else min(low * low, high * high)
    return small >> BITS, -((-max(low * low, high * high)) >> BITS)


def convolution(a, b, k):
    low = high = 0
    for j in range(k + 1):
        l, h = mul(a[j], b[k - j])
        low += l
        high += h
    return low, high


def coefficients(pos, vel, power, degree):
    hden = 1 << power
    series = [[p, divide(v, hden)] for p, v in zip(pos, vel)]
    histories = [([], [], [], []) for _ in BODY_PAIRS]
    for k in range(degree - 1):
        acc = [[0, 0] for _ in range(6)]
        for (i, j), (dx, dy, A, B) in zip(BODY_PAIRS, histories):
            dx.append(diff(series[2 * j][k], series[2 * i][k]))
            dy.append(diff(series[2 * j + 1][k], series[2 * i + 1][k]))
            if k == 0:
                ax, ay = square(dx[0]), square(dy[0])
            else:
                ax, ay = convolution(dx, dx, k), convolution(dy, dy, k)
            A.append((ax[0] + ay[0], ax[1] + ay[1]))
            if k == 0:
                assert A[0][0] > 0
                sqrt = (math.isqrt(A[0][0] * S), 1 + math.isqrt(A[0][1] * S))
                B.append(div((S, S), mul(A[0], sqrt)))
            else:
                low = high = 0
                for t in range(1, k + 1):
                    al, au = mul(A[t], B[k - t])
                    low += (2 * k + t) * al
                    high += (2 * k + t) * au
                B.append(div((-high, -low), (2 * k * A[0][0], 2 * k * A[0][1])))
            for axis, delta in enumerate((dx, dy)):
                lo, hi = convolution(delta, B, k)
                ai, aj = acc[2 * i + axis], acc[2 * j + axis]
                ai[0] += MASSES[j] * lo
                ai[1] += MASSES[j] * hi
                aj[0] -= MASSES[i] * hi
                aj[1] -= MASSES[i] * lo
        den = (k + 1) * (k + 2) * hden * hden
        for row, a in zip(series, acc):
            row.append(divide(a, den))
    return series


def distance_lower(pos):
    bounds = []
    for i, j in BODY_PAIRS:
        d2 = sum(square(diff(pos[2 * i + a], pos[2 * j + a]))[0] for a in range(2))
        bounds.append(math.isqrt(d2 * S))
    return min(bounds)


def inverse_cube(distance2):
    return math.isqrt(S**8 // distance2**3)


def pilot(center, den, degree):
    s = S
    q = [[x, v // den] for x, v in zip(center[:6], center[6:])]
    pairs = [([], [], [], []) for _ in BODY_PAIRS]
    for k in range(degree - 1):
        accel = [0] * 6
        for (i, j), (dx, dy, A, B) in zip(BODY_PAIRS, pairs):
            dx.append(q[2 * j][k] - q[2 * i][k])
            dy.append(q[2 * j + 1][k] - q[2 * i + 1][k])
            ak = 2 * sum(
                dx[t] * dx[k - t] + dy[t] * dy[k - t] for t in range((k + 1) // 2)
            )
            if k % 2 == 0:
                ak += dx[k // 2] ** 2 + dy[k // 2] ** 2
            A.append(ak)
            if k == 0:
                B.append(inverse_cube(ak))
            else:
                B.append(
                    -sum((2 * k + t) * A[t] * B[k - t] for t in range(1, k + 1))
                    // (2 * k * A[0])
                )
            for axis, delta in enumerate((dx, dy)):
                f = sum(delta[t] * B[k - t] for t in range(k + 1))
                accel[2 * i + axis] += MASSES[j] * f
                accel[2 * j + axis] -= MASSES[i] * f
        for coeff, force in zip(q, accel):
            coeff.append(force // (den**2 * (k + 1) * (k + 2) * s))
    return q, [(p[2], p[3]) for p in pairs]


def ceil_ratio(x, y):
    return -(-x // y)


def tail_weight(v, w, k):
    """Sum |v_i w_j| over i+j >= k, using suffix sums."""
    suffix = [0] * (len(w) + 1)
    for j in range(len(w) - 1, -1, -1):
        suffix[j] = suffix[j + 1] + abs(w[j])
    return sum(abs(x) * suffix[min(len(w), max(0, k - i))] for i, x in enumerate(v))


def endpoint(center, power, gap):
    den = 1 << power
    s = S
    q, guesses = pilot(center, den, ORDER)
    # Both the true solution and the polynomial remain in the product of
    # balls of radius gap/8 about their respective common initial positions.
    for i in range(3):
        move = sum(abs(c) for row in q[2 * i : 2 * i + 2] for c in row[1:])
        if 8 * move >= gap:
            return
    # Infinity norm of the scaled Jacobian is <= max(1/16, 2048*h^2/gap^3).
    # It accounts for 2 endpoints per force, the sqrt(2) change of norms,
    # the maximum external mass 9, and separations >= 3*gap/4.
    if 5 * 2048 * s**3 > 9 * den**2 * gap**3:
        return
    n = ORDER
    # Each retained force coefficient differs from q'' by at most one
    # integer division unit in the recurrence defining q.
    force_errors = [(n - 1) * n * (n + 1) // 3 * den**2 * s] * 6
    for (i, j), (A, B) in zip(BODY_PAIRS, guesses):
        dx, dy = ([v - u for u, v in zip(q[2 * i + k], q[2 * j + k])] for k in range(2))
        # 2*A*B' + 3*A'*B = 2/sqrt(A) * (A^(3/2)*B)'.
        # For k<=n-2 the kth B recursion leaves at most 2*k*A[0].
        # For i+j>=n-1 the derivative weight 3i+2j is at most 8n.
        high_A = tail_weight(dx, dx, n - 1) + tail_weight(dy, dy, n - 1)
        err = A[0] * (n - 2) * (n - 1) + 8 * n * (
            tail_weight(A, B, n - 1) + high_A * sum(map(abs, B))
        )
        dmin = math.isqrt(A[0]) - ceil_ratio(gap, 4)
        dmax = abs(dx[0]) + abs(dy[0]) + ceil_ratio(gap, 4)
        assert dmin > 0
        assert B[0] == inverse_cube(A[0])
        err_b = ceil_ratio(2 * dmax**3 + dmax * err, 2 * dmin**3)
        for axis, delta in enumerate((dx, dy)):
            tail = tail_weight(delta, B, n - 1)
            for src, dst in ((i, j), (j, i)):
                mass = MASSES[dst]
                force_errors[2 * src + axis] += mass * (tail + dmax * err_b)
    defect = max(force_errors)
    # Scaled velocity tau*v with tau=16/den. The initial slope was rounded
    # by less than den units. exp(1.8)<7 and (exp(1.8)-1)/1.8<3.
    width = 112 + ceil_ratio(48 * defect, den * den * s)
    pos = [sum(row) for row in q]
    vel = [den * sum(k * x for k, x in enumerate(row)) for row in q]
    vw = ceil_ratio(width * den, 16)
    return [(v - width, v + width) for v in pos], [(v - vw, v + vw) for v in vel]


def rounded_dot(x, y):
    """Entrywise floor of x@y / 2^40; each intermediate is signed int64."""
    assert max(int(abs(x).max()), int(abs(y).max())) <= 64 * UNIT
    a = x >> 20
    c = y >> 20
    b0 = x & (LIMB - 1)
    d = y & (LIMB - 1)
    return a @ c + ((a @ d + b0 @ c + ((b0 @ d) >> 20)) >> 20)


def multiply(x, rx, y, ry):
    z = rounded_dot(x, y)
    # Each nonnegative dot has a one-unit ceiling allowance.
    rz = rounded_dot(abs(x) + rx, ry) + rounded_dot(rx, abs(y)) + 3
    return z, rz


def apply_abs(x, v):
    return [
        ceil_ratio(int(y), UNIT) for y in x.astype(object) @ np.array(v, dtype=object)
    ]


def jacobian(pos, vel, power, degree):
    rows = coefficients(pos, vel, power, max(2, degree))
    low = np.zeros((degree + 1, 12, 12), dtype=np.int64)
    high = low.copy()
    low[0, :6, 6:] = IDENT[:6, :6] // 16
    high[0, :6, 6:] = low[0, :6, 6:]
    # Multiply the scaled time derivative by h*tau = 16/2^(2*power).
    den = S * (1 << (2 * power))
    num = 16 * UNIT
    for i, j in BODY_PAIRS:
        dx, dy = (
            [diff(rows[2 * j + a][k], rows[2 * i + a][k]) for k in range(degree + 1)]
            for a in range(2)
        )
        A = []
        B = []
        C = []
        G = [[], [], []]
        for k in range(degree + 1):
            for idx, (v, w) in enumerate(((dx, dx), (dx, dy), (dy, dy))):
                G[idx].append(
                    square(v[0]) if k == 0 and v is w else convolution(v, w, k)
                )
            A.append((G[0][k][0] + G[2][k][0], G[0][k][1] + G[2][k][1]))
            if k == 0:
                root = math.isqrt(A[0][0] * S), 1 + math.isqrt(A[0][1] * S)
                B.append(div((S, S), mul(A[0], root)))
            else:
                l = u = 0
                for t in range(1, k + 1):
                    vl, vu = mul(A[t], B[k - t])
                    l += (2 * k + t) * vl
                    u += (2 * k + t) * vu
                B.append(div((-u, -l), (2 * k * A[0][0], 2 * k * A[0][1])))
            l, u = B[k]
            for t in range(1, k + 1):
                vl, vu = mul(A[t], C[k - t])
                l -= vu
                u -= vl
            C.append(div((l, u), A[0]))
            for a in range(2):
                for c in range(2):
                    l, u = convolution(G[a + c], C, k)
                    ident = B[k] if a == c else (0, 0)
                    l, u = (
                        (ident[0] - 3 * u) * num // den,
                        ceil_ratio((ident[1] - 3 * l) * num, den),
                    )
                    assert max(abs(l), abs(u)) <= 16 * UNIT
                    for src, dst in ((i, j), (j, i)):
                        row = 6 + 2 * src + a
                        own = 2 * src + c
                        other = 2 * dst + c
                        low[k, row, own] -= MASSES[dst] * u
                        high[k, row, own] -= MASSES[dst] * l
                        low[k, row, other] += MASSES[dst] * l
                        high[k, row, other] += MASSES[dst] * u
    mid = (low + high) // 2
    return mid, high - mid


def derivatives(C, R):
    mean = [IDENT]
    error = [ZERO]
    for k in range(1, len(C) + 1):
        x = ZERO.copy()
        w = ZERO.copy()
        for j in range(k):
            z, rz = multiply(C[j], R[j], mean[k - 1 - j], error[k - 1 - j])
            assert max(int(abs(z).max()), int(rz.max())) < 1024 * UNIT
            x += z
            w += rz
        mean.append(x // k)
        error.append((w + k - 1) // k + 1)
    return mean, error


def transition(pos, vel, tube_p, tube_v, power):
    C, R = jacobian(tube_p, tube_v, power, DEGREE)
    norm = int((abs(C[0]) + R[0]).sum(axis=1).max())
    if 5 * norm > 9 * UNIT:
        return
    m, e = derivatives(C, R)
    tail = 7 * (abs(m[-1]) + e[-1]).sum(axis=1)[:, None]
    m, e = derivatives(*jacobian(pos, vel, power, DEGREE - 1))
    return sum(m), sum(e) + tail


def enclose(center, Q, r, p):
    w = apply_abs(abs(Q), r)
    w[6:] = [ceil_ratio(v * (1 << p), 16) for v in w[6:]]
    return [(v - e, v + e) for v, e in zip(center, w)]


def move(center, Q, r, prev, box, gap, vmax, p):
    den = 1 << p
    accel = ceil_ratio(18 * S**3, gap**2)
    if 8 * (2 * den * vmax + accel) >= 2 * den**2 * gap:
        return
    dp = ceil_ratio(accel, 2 * den**2)
    dv = ceil_ratio(accel, den)
    tube_p = [
        (l + min(0, vl) // den - dp, u + ceil_ratio(max(0, vu), den) + dp)
        for (l, u), (vl, vu) in zip(box[:6], box[6:])
    ]
    tube_v = [(l - dv, u + dv) for l, u in box[6:]]
    T = transition(box[:6], box[6:], tube_p, tube_v, p)
    if T is None:
        return
    basis = Q.copy()
    basiserr = ZERO.copy()
    if p > prev:
        basis[6:] = basis[6:] >> (p - prev)
        basiserr[6:] = 1
    else:
        assert prev - p <= 5
        basis[6:] *= 1 << (prev - p)
    M, E = multiply(*T, basis, basiserr)
    # Floating QR supplies a proposed basis; the following dyadic operations
    # certify it and would remain valid for any equally well-conditioned U.
    order = sorted(range(12), key=lambda j: -r[j])
    proposal = np.linalg.qr(M[:, order].astype(float) / UNIT)[0]
    assert np.isfinite(proposal).all() and abs(proposal).max() <= 2
    U = np.rint(proposal * UNIT).astype(np.int64)
    eta = int((abs(IDENT - rounded_dot(U.T, U)) + 1).sum(axis=1).max())
    assert eta < UNIT
    proj, bound = multiply(U.T, ZERO, M, E)
    ends = endpoint(center, p, distance_lower([(v, v) for v in center[:6]]))
    if ends is None:
        return
    q, v = ends
    mids = [(l + u) // 2 for l, u in q + v]
    rem = [u - m for (l, u), m in zip(q + v, mids)]
    rem[6:] = [ceil_ratio(16 * x, den) for x in rem[6:]]
    z = [
        x + y for x, y in zip(apply_abs(abs(proj) + bound, r), apply_abs(abs(U.T), rem))
    ]
    extra = ceil_ratio(eta * max(z), UNIT - eta)
    return mids, U, [x + extra for x in z]


def integrate(target):
    center = [v * S for v in (1, 3, -2, -1, 1, -1, 0, 0, 0, 0, 0, 0)]
    Q = IDENT
    r = [0] * 12
    prev = 0
    t = 0
    steps = 0
    last = 0
    min_gap = 10 * S
    start = time.monotonic()
    while t < target * S:
        box = enclose(center, Q, r, prev)
        gap = distance_lower(box[:6])
        assert gap > 0
        vmax = max(
            sum(max(abs(l), abs(u)) for l, u in box[6 + 2 * i : 8 + 2 * i])
            for i in range(3)
        )
        d = gap / S
        rough = min(FRACTION * math.sqrt(d**3 / 18), d / (18 * (vmax / S + 1e-30)))
        p = max(
            0,
            math.ceil(-math.log2(rough)),
            BITS - (target * S - t).bit_length() + 1,
            prev - 5,
        )
        while p < BITS:
            result = move(center, Q, r, prev, box, gap, vmax, p)
            if result is not None:
                break
            p += 1
        assert p < BITS
        center, Q, r = result
        prev = p
        t += S >> p
        steps += 1
        min_gap = min(min_gap, 3 * gap // 4)
        if t // S > last:
            last = t // S
            diameter = max(u - l for l, u in enclose(center, Q, r, p))
            print(
                f"T={t / S:.7f} steps={steps} diameter={diameter / S:.3e} seconds={time.monotonic() - start:.1f}",
                flush=True,
            )
            assert diameter < S // 1000
    assert t == target * S
    box = enclose(center, Q, r, prev)
    factor = 10**14
    bounds = [[l * factor // S, ceil_ratio(u * factor, S)] for l, u in box]
    print(
        json.dumps(
            {
                "T": target,
                "coordinate_denominator": factor,
                "boxes": bounds,
                "separation_lower_numerator": min_gap * factor // S,
            }
        ),
        flush=True,
    )
    return box


def escape(box, scale):
    a = [(Fraction(l, scale), Fraction(u, scale)) for l, u in box]

    def add(x, y):
        return x[0] + y[0], x[1] + y[1]

    def scalar(c, x):
        z = c * x[0], c * x[1]
        return min(z), max(z)

    def sub(x, y):
        return add(x, scalar(-1, y))

    def times(x, y):
        z = [v * w for v in x for w in y]
        return min(z), max(z)

    def dot(v, w):
        return add(times(v[0], w[0]), times(v[1], w[1]))

    def jacobi(k):
        return [
            sub(
                a[k + i],
                add(
                    scalar(Fraction(4, 9), a[k + 2 + i]),
                    scalar(Fraction(5, 9), a[k + 4 + i]),
                ),
            )
            for i in range(2)
        ]

    X = jacobi(0)
    U = jacobi(6)
    y = [sub(a[2 + i], a[4 + i]) for i in range(2)]
    w = [sub(a[8 + i], a[10 + i]) for i in range(2)]
    radius2 = dot(X, X)
    binary2 = dot(y, y)
    out = dot(X, U)
    angular = scalar(Fraction(20, 9), sub(times(y[0], w[1]), times(y[1], w[0])))
    assert radius2[0] >= 169 and binary2[1] < 4 and out[0] > 0
    assert out[0] ** 2 > Fraction(144, 25) * radius2[1]
    assert angular[0] > Fraction(1, 2) or angular[1] < -Fraction(1, 2)
    alpha = Fraction(11, 13)
    speed = Fraction(3, 2)
    assert Fraction(144, 25) - 24 / (13 * alpha**2) > speed**2
    assert Fraction(-769, 60) + Fraction(27, 11) < -10
    assert Fraction(80, 3) / (alpha**3 * speed * 13**2) < Fraction(1, 2)


if __name__ == "__main__":
    box = integrate(64)
    escape(box, S)
    print(json.dumps({"interval": ["1", "1"]}))

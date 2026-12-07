"""Exclude sinks by covering the possible maximum of a normalized Floquet solution.

Run with Python 3.12 -IBO. Stdout is deterministic. Timings and resident memory
are diagnostics on stderr. All interval arrays store time along the first axis.
"""
import json
import sys
import resource
import time

sys.dont_write_bytecode = True
import numpy as np

D = 1 << 22
LEFT = -((133 * D + 99) // 100)
RIGHT = (132 * D + 99) // 100
LIMIT = 56
CHUNK = 4096
S = 1 << 21
T = 16


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def roots():
    # Index is 10D + 3 prev - 10 next, with coordinates in grid units.
    n = 30 * D + 1
    result = np.empty(n, dtype=np.int32)
    for start in range(0, n, 65536):
        stop = min(n, start + 65536)
        value = np.arange(start, stop, dtype=np.int64) * D // 14
        estimate = np.sqrt(value)
        require(np.all(np.isfinite(estimate) & (estimate >= 0) & (estimate < 2*D)), "square root estimate")
        candidate = estimate.astype(np.int64)
        require(np.all((candidate * candidate <= value) &
                       (value < (candidate + 1) * (candidate + 1))), "integer square root")
        result[start:stop] = candidate
    return result


def narrow(l, h, positive, prev, mid, nxt, root):
    """One Gauss-Seidel triple update, batched across columns."""
    v, w = (l[mid], h[mid])
    near = np.maximum(np.maximum(v, -w), 0).astype(np.int64)
    far = np.maximum(-v, w).astype(np.int64)
    # lo/hi may already cross in rejected columns. Clamp all iterates
    # to a bounded sentinel outside X before using them again.
    small = 14 * near * near
    big = 14 * far * far
    unit = 10 * D * D
    def intersect(i, a, b):
        l[i] = np.maximum(l[i], np.minimum(a, RIGHT + 1))
        h[i] = np.minimum(h[i], np.maximum(b, LEFT - 1))
    intersect(nxt, (unit + (3*D)*l[prev].astype(np.int64)-big)//(10*D),
              -((-unit - (3*D)*h[prev].astype(np.int64)+small)//(10*D)))
    intersect(prev, ((10*D)*l[nxt].astype(np.int64)-unit+small)//(3*D),
              -((unit-(10*D)*h[nxt].astype(np.int64)-big)//(3*D)))
    a = 10 * D + 3 * l[prev] - 10 * h[nxt]
    b = 10 * D + 3 * h[prev] - 10 * l[nxt]
    near = root[np.maximum(0, a)]
    far = root[np.maximum(0, b)] + 1
    sign = positive[mid]
    intersect(mid, np.where(sign, near, -far), np.where(sign, far, -near))
    # Negative upper radicand is an explicit contradiction.
    l[mid] = np.where(b < 0, RIGHT + 1, l[mid])


def sweeps(l, h, signs, root, cyclic, n):
    p = len(l)
    indices = range(p) if cyclic else range(1, p - 1)
    for k in range(n):
        for i in indices if k % 2 == 0 else reversed(indices):
            narrow(l, h, signs, (i - 1) % p, i, (i + 1) % p, root)


def signs_of(words, p):
    return (words >> np.arange(p - 1, -1, -1)[:, None] & 1).astype(bool)


def windows(root, size):
    codes = np.arange(2, dtype=np.int64)
    l = np.array([[LEFT, 0]], dtype=np.int32)
    h = np.array([[0, RIGHT]], dtype=np.int32)
    for p in range(2, size + 1):
        ext = (codes[:, None] * 2 + np.arange(2)).ravel()
        rows = np.full(1 << (p - 1), -1, dtype=np.int32)
        rows[codes] = np.arange(len(codes))
        suffix = rows[ext & (1 << p - 1) - 1]
        ok = suffix >= 0
        codes, a, b = (ext[ok], ext[ok] >> 1, suffix[ok])
        a = rows[a]
        low = np.vstack((l[0, a], l[:, b]))
        high = np.vstack((h[0, a], h[:, b]))
        low[:-1] = np.maximum(low[:-1], l[:, a])
        high[:-1] = np.minimum(high[:-1], h[:, a])
        l, h = (np.ascontiguousarray(low), np.ascontiguousarray(high))
        sweeps(l, h, signs_of(codes, p), root, False, 4)
        ok = np.all(l <= h, axis=0)
        l, h = (np.ascontiguousarray(l[:, ok]), np.ascontiguousarray(h[:, ok]))
        codes = codes[ok]
    return (codes, l, h)


def rotation_codes(words, p, width, offset):
    # For a periodic word return a width-bit substring starting at offset.
    shift = offset % p
    low_bits = p - shift
    rolled = ((words & ((1 << low_bits) - 1)) << shift) | (words >> low_bits)
    if p >= width:
        return rolled >> p - width
    repeated = rolled
    length = p
    while length < width:
        count = min(p, width - length)
        repeated = repeated << count | rolled >> p - count
        length += count
    return repeated


def imul(a, b, c, d):
    ac, ad, bc, bd = (a * c, a * d, b * c, b * d)
    return (np.nextafter(np.minimum(np.minimum(ac, ad), np.minimum(bc, bd)), -np.inf),
            np.nextafter(np.maximum(np.maximum(ac, ad), np.maximum(bc, bd)), np.inf))


def mm(A, B):
    out = []
    for i, k in ((0, 0), (0, 1), (2, 0), (2, 1)):
        l, h = imul(*A[i], *B[k])
        v, w = imul(*A[i + 1], *B[k + 2])
        out.append((np.nextafter(l + v, -np.inf), np.nextafter(h + w, np.inf)))
    return out


def product(l, h, unit):
    n, cols = l.shape
    length = 1 << (n - 1).bit_length()
    entries = []
    for low,high,identity in ((-28*h.astype(float)/unit,-28*l.astype(float)/unit,1),
                              (3,3,0),(10,10,0),(0,0,1)):
        a = np.empty((length, cols))
        b = np.empty_like(a)
        a[:n] = low
        b[:n] = high
        a[n:] = identity
        b[n:] = identity
        entries.append((a, b))
    while length > 1:
        later = [(a[1::2], b[1::2]) for a, b in entries]
        earlier = [(a[::2], b[::2]) for a, b in entries]
        entries = mm(later, earlier)
        length //= 2
    return [(a[0], b[0]) for a, b in entries]


def trace(l, h, unit=D):
    M = product(l, h, unit)
    lo = np.nextafter(M[0][0] + M[3][0], -np.inf)
    hi = np.nextafter(M[0][1] + M[3][1], np.inf)
    p = len(l)
    target = np.nextafter(float(10 ** p + 3 ** p), np.inf)
    require(np.all(np.isfinite(lo) & np.isfinite(hi) & (lo <= hi)) and np.isfinite(target), 'invalid trace enclosure')
    return (lo >= target) | (hi <= -target)


def down(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


def add(x, y):
    return (down(x[0] + y[0]), up(x[1] + y[1]))


def sub(x, y):
    return (down(x[0] - y[1]), up(x[1] - y[0]))


def mul(x, y):
    return imul(*x, *y)


def div(x, y):
    return mul(x, (down(1 / y[1]), up(1 / y[0])))


def cyclic_solve(diag, rhs):
    """Interval cyclic reduction of a tridiagonal system, with all odd pivots independent."""
    n, cols = diag.shape
    z = np.zeros_like(diag)
    a = (z - 3.0, z - 3.0)
    b = (diag, diag)
    c = (z + 10.0, z + 10.0)
    valid = np.ones(cols, dtype=bool)
    def slice_(v, s):
        return (v[0][s], v[1][s])
    def checked(v):
        require(np.all(np.isfinite(v[0]) & np.isfinite(v[1]) & (v[0] <= v[1])), "invalid pivot enclosure")
        passing = (v[0] > 0) | (v[1] < 0)
        valid[:] &= np.all(passing, axis=0)
        return tuple(np.where(passing, x, 1.0) for x in v)
    def neg(v):
        return (-v[1], -v[0])
    levels = []
    while n > 2:
        odd = np.arange(1, n, 2)
        even = np.arange(0, n, 2)
        pivot = checked(slice_(b, odd))
        m = div(neg(slice_(a, odd)), pivot)
        q = div(neg(slice_(c, odd)), pivot)
        t = div(slice_(rhs, odd), pivot)
        levels.append((n, m, q, t))
        ne = len(even)
        # Left/right neighbor odd unless the odd-sized cycle wraps even-to-even.
        le = even if n % 2 == 0 else even[1:]
        re = even if n % 2 == 0 else even[:-1]
        dstL = le // 2
        dstR = re // 2
        ixL = (le - 1) % n // 2
        ixR = (re + 1) % n // 2
        al, cr = (slice_(a, le), slice_(c, re))
        na, nb, nc, nr = (slice_(v, even) for v in (a, b, c, rhs))
        def assign(v, i, other):
            v[0][i] = other[0]
            v[1][i] = other[1]
        assign(na, dstL, mul(al, slice_(m, ixL)))
        assign(nc, dstR, mul(cr, slice_(q, ixR)))
        assign(nb, dstL, add(slice_(nb, dstL), mul(al, slice_(q, ixL))))
        assign(nb, dstR, add(slice_(nb, dstR), mul(cr, slice_(m, ixR))))
        assign(nr, dstL, sub(slice_(nr, dstL), mul(al, slice_(t, ixL))))
        assign(nr, dstR, sub(slice_(nr, dstR), mul(cr, slice_(t, ixR))))
        a, b, c, rhs = (na, nb, nc, nr)
        n = ne
    require(n == 2, 'cyclic reduction dimension')
    off = add(a, c)
    d = sub(mul(slice_(b, 0), slice_(b, 1)), mul(slice_(off, 0), slice_(off, 1)))
    d = checked((d[0][None, :], d[1][None, :]))
    x = div(sub(mul(rhs, slice_(b, [1, 0])), mul(off, slice_(rhs, [1, 0]))), d)
    for n, m, q, t in reversed(levels):
        h = np.arange(n // 2)
        odd = add(t, add(mul(m, slice_(x, h)), mul(q, slice_(x, (h + 1) % len(x[0])))))
        both = (np.empty((n, cols)), np.empty((n, cols)))
        for dst, ev, od in zip(both, x, odd):
            dst[::2] = ev
            dst[1::2] = od
        x = both
    return (x[0], x[1], valid)


def newton(l, h, unit=D):
    """Interval elimination of the cyclic, midpoint-linearized equations."""
    p = len(l)
    if p < 3 or l.shape[1] == 0:
        return
    # c / (2D); d = x - c/(2D). Linear system is
    # (28*c/(2D)) d[i] + 10 d[i+1] - 3 d[i-1] = rhs.
    c = l.astype(np.int64) + h
    width = h.astype(np.int64) - l
    scale = 2 * unit
    if unit != D:
        c = c.astype(object)
        width = width.astype(object)
    res = 10 * scale ** 2 + scale * (3 * np.roll(c, 1, axis=0) - 10 * np.roll(c, -1, axis=0)) - 14 * c * c
    rhs=(down((res-14*width*width).astype(float)/scale**2),
         up(res.astype(float)/scale**2))
    diag = 28 * c.astype(float) / scale
    tl, th, valid = cyclic_solve(diag, rhs)
    lo = down(c.astype(float) * 0.5 + down(tl * unit))
    hi = up(c.astype(float) * 0.5 + up(th * unit))
    require(np.all(np.isfinite(lo) & np.isfinite(hi)), 'nonfinite elimination')
    l[:] = np.where(valid, np.maximum(l, np.floor(np.clip(lo, -2 * unit, 2 * unit)).astype(l.dtype)), l)
    h[:] = np.where(valid, np.minimum(h, np.ceil(np.clip(hi, -2 * unit, 2 * unit)).astype(h.dtype)), h)


# Strip coefficients in units S, with right side c; unknowns both in [-1,1].
def strip(l, h, peak):
    n = l.shape[1]
    def sweep(ids, past):
        # t_prev bounded at left boundary; t_next bounded at right.
        a = np.zeros(n, dtype=np.int64) + (0 if past else S)
        b = S - a
        c = np.zeros(n, dtype=np.int64) + S
        for i in ids:
            # Past coefficients before clearing denominators: t[i+1] = -5.6*x*t[i]+1.2*t[i-1].
            k = 56 if past else 28
            e = (12 if past else 3) * D
            mid = (l[i] + h[i]).astype(np.int64)  # twice grid midpoint
            diff = (h[i] - l[i]).astype(np.int64)
            if past:
                A = 20 * D * b
                B = 2 * e * a + k * mid * b
                C = 2 * e * c + k * diff * np.abs(b)
            else:
                A = 20 * D * b - k * mid * a
                B = 2 * e * a
                C = 20 * D * c + k * diff * np.abs(a)
            # Rescale the homogeneous inequality before computing the new normal.
            A = A >> 10
            B = B >> 10
            C = (C >> 10) + 3
            norm = np.maximum(np.abs(A), np.abs(B))
            require(np.all(norm > 0), 'zero strip normal')
            # Each coefficient costs <1 unit; +3 also covers flooring the bound.
            a = A * S // norm
            b = B * S // norm
            c = np.minimum(np.abs(a) + np.abs(b), C * S // norm + 3)
        return (a, b, c)
    a, b, c = sweep(range(1, peak), True)
    f, g, hf = sweep(range(len(l) - 2, peak, -1), False)
    def unit(A, B, C):
        # bounds for variable z in [-1,1] with |A*z+B|<=C.
        flip = A < 0
        B = np.where(flip, -B, B)
        A = np.abs(A)
        den = np.maximum(1, A)
        lo = np.where(A > 0, (-C - B) * D // den, -D)
        hi = np.where(A > 0, -((B - C) * D // den), D)
        ok = ((A != 0) | (np.abs(B) <= C)) & (lo <= D) & (hi >= -D)
        return (np.clip(lo, -D, D), np.clip(hi, -D, D), ok)
    pl, ph, pok = unit(b, a, c)
    fl, fh, fok = unit(f, g, hf)
    l[peak] = np.maximum(l[peak], (6 * pl - 10 * fh) // 28)
    h[peak] = np.minimum(h[peak], -((10 * fl - 6 * ph) // 28))
    return pok & fok & (pl <= ph) & (fl <= fh) & (l[peak] <= h[peak])

def take(arr, sel):
    return np.ascontiguousarray(arr[:, sel])

def arc(l, h):
    """Past affine restrictions on pairs; then intersect in reverse."""
    k, n = l.shape
    if k < 3 or n == 0:
        return
    scale = 1024
    c = (l.astype(np.int64) + h) // 2
    rad = np.maximum(h - c, c - l)
    m = np.zeros(n, dtype=np.int64)
    lo, hi = (l[0] - c[0], h[0] - c[0])
    slopes = []
    lows = []
    highs = []
    for i in range(1, k - 1):
        t = 3 * D * m - 28 * scale * c[i]
        use = np.abs(t) >= 2 * D * scale
        den = np.where(use, t, 1)
        # Approximate slope, in units 1/scale.
        m = 10 * D * scale ** 2 // den
        R = 10 * D * D + 3 * D * c[i - 1] - 14 * c[i] * c[i] - 10 * D * c[i + 1]
        a = -scale * R - 3 * D * scale * hi
        b = -scale * R - 3 * D * scale * lo + 14 * scale * rad[i] * rad[i]
        pad = (rad[i + 1] + scale - 1) // scale
        lo = np.where(den > 0, a, b) // den - pad
        hi = -(-np.where(den > 0, b, a) // den) + pad
        m = np.where(use, m, 0)
        # The full box also bounds the offset for the chosen slope.
        boxlo = l[i] - c[i] - (np.abs(m) * rad[i + 1] + scale - 1) // scale
        boxhi = h[i] - c[i] + (np.abs(m) * rad[i + 1] + scale - 1) // scale
        lo = np.where(use, np.clip(lo, boxlo, boxhi), boxlo)
        hi = np.where(use, np.clip(hi, boxlo, boxhi), boxhi)
        slopes.append(m)
        lows.append(lo)
        highs.append(hi)
    for i in range(k - 2, 0, -1):
        m = slopes[i - 1]
        a = m * (l[i + 1] - c[i + 1])
        b = m * (h[i + 1] - c[i + 1])
        l[i] = np.maximum(l[i], np.minimum(RIGHT + 1, c[i] + lows[i - 1] + np.minimum(a, b) // scale))
        h[i] = np.minimum(h[i], np.maximum(LEFT - 1, c[i] + highs[i - 1] - -np.maximum(a, b) // scale))


def refine(words, l, h, peak, root, k, rounds=8):
    for step in range(rounds):
        arc(l, h)
        ok = np.all(l <= h, axis=0)
        if not ok.all():
            words = words[ok]
            l = take(l, ok)
            h = take(h, ok)
        ok = strip(l, h, peak)
        if not ok.all():
            words = words[ok]
            l = take(l, ok)
            h = take(h, ok)
        signs = signs_of(words, k)
        sweeps(l, h, signs, root, False, 2)
        ok = np.all(l <= h, axis=0)
        if not ok.all():
            words = words[ok]
            l = take(l, ok)
            h = take(h, ok)
        if step == rounds-1:
            break
        # Focus subdivision near peak; progressively sharpen these boxes.
        rad = 4
        sl = slice(peak - rad, peak + rad + 1)
        j = np.arange(len(words))
        i = (h[sl] - l[sl]).argmax(axis=0) + peak - rad
        split = h[i, j] - l[i, j] > D // 20000
        js = j[split]
        ind = i[split]
        mid = (l[ind, js] + h[ind, js]) // 2
        lv = take(l, js)
        hv = take(h, js)
        lv[ind, np.arange(len(js))] = mid
        h[ind, js] = mid
        l = np.concatenate((l, lv), axis=1)
        h = np.concatenate((h, hv), axis=1)
        words = np.concatenate((words, words[js]))
    return (words, l, h)

def merge(words, l, h):
    if not len(words):
        return (words, l, h)
    # Group by sign word only, using the hull of each coordinate.
    order = np.argsort(words, kind='stable')
    words = words[order]
    start = np.r_[0, np.flatnonzero(words[1:] != words[:-1]) + 1]
    return (words[start],np.minimum.reduceat(take(l,order),start,axis=1),
            np.maximum.reduceat(take(h,order),start,axis=1))


def fine_check(l, h):
    """Refine a batch on the 2^-40 grid; integer midpoint residuals are exact."""
    unit = 1 << 40
    factor = unit // D
    stack = [(l.astype(np.int64) * factor, h.astype(np.int64) * factor, 0)]
    while stack:
        l, h, depth = stack.pop()
        for _ in range(4):
            newton(l, h, unit)
            nonempty = np.all(l <= h, axis=0)
            l, h = (take(l, nonempty), take(h, nonempty))
            if not l.shape[1]:
                break
            keep = ~trace(l, h, unit)
            if not keep.any():
                break
            l, h = (np.roll(take(l, keep), 1, axis=0), np.roll(take(h, keep), 1, axis=0))
        else:
            i = np.argmax(h - l, axis=0)
            j = np.arange(len(i))
            mid = (l[i, j] + h[i, j]) // 2
            require(depth < 32 and np.all((l[i, j] < mid) & (mid < h[i, j])), 'unresolved high-precision box')
            nl, nh = (np.tile(l, 2), np.tile(h, 2))
            nh[i, j] = nl[i, len(j) + j] = mid
            for off in range(0, 2 * len(i), CHUNK):
                stack.append((nl[:, off:off + CHUNK], nh[:, off:off + CHUNK], depth + 1))


def cycle(words, l, h, peak, root, table, stats, p):
    """Discharge every marked cyclic box, counting its splits and terminal leaves."""
    # Initial window may exceed p. Fold all its copies to their common box.
    rows, lo, hi, width = table
    k = len(l)
    if p < k:
        w = words >> k - p
        ok = (words ^ words >> p) & (1 << k - p) - 1 == 0
        w = w[ok]
        l = take(l, ok)
        h = take(h, ok)
        low = l[:p].copy()
        high = h[:p].copy()
        for i in range(p, k):
            low[i % p] = np.maximum(low[i % p], l[i])
            high[i % p] = np.minimum(high[i % p], h[i])
        l, h, words = (low, high, w)
        peak %= p
    stats[0] += len(words)
    if not len(words):
        return
    # Check all seams and intersect central-coordinate enclosures.
    for i in range(p):
        r = rows[rotation_codes(words, p, width, i - width // 2)]
        l[i] = np.where(r < 0, RIGHT + 1, np.maximum(l[i], lo[width // 2, r]))
        h[i] = np.minimum(h[i], hi[width // 2, r])
    signs = signs_of(words, p)
    stack = [(l, h, signs, 0)]
    while stack:
        l, h, signs, depth = stack.pop()
        for rounds in (1, 3, 4) if depth == 0 else (2, 4):
            if rounds:
                sweeps(l, h, signs, root, True, rounds)
            ok = np.all(l <= h, axis=0)
            stats[1] += int(np.count_nonzero(~ok))
            l, h, signs = (take(a, ok) for a in (l, h, signs))
            if l.shape[1] == 0:
                break
            # Use short tangent windows first; the last pass covers a period per side.
            span = min(p, 16) if rounds < 4 else p
            idx = np.arange(peak - span, peak + span + 1) % p
            pl, ph = (l[idx], h[idx])
            ok = strip(pl, ph, span)
            l[peak] = pl[span]
            h[peak] = ph[span]
            stats[2] += int(np.count_nonzero(~ok))
            l, h, signs = (take(a, ok) for a in (l, h, signs))
            if l.shape[1] == 0:
                break
            if rounds >= 2:
                newton(l, h)
                ok = np.all(l <= h, axis=0)
                stats[1] += int(np.count_nonzero(~ok))
                l, h, signs = (take(a, ok) for a in (l, h, signs))
                if l.shape[1] == 0:
                    break
                good = trace(l, h)
                stats[3] += int(np.count_nonzero(good))
                l, h, signs = (take(a, ~good) for a in (l, h, signs))
                if l.shape[1] == 0:
                    break
        else:
            require(depth < 60, 'inconclusive cyclic box')
            i, j = (np.argmax(h - l, axis=0), np.arange(l.shape[1]))
            mid = (l[i, j] + h[i, j]) // 2
            small = h[i, j] - l[i, j] < 8
            if small.any():
                fine_check(take(l, small), take(h, small))
                stats[5] += int(np.count_nonzero(small))
                l, h, signs = (take(a, ~small) for a in (l, h, signs))
                if l.shape[1] == 0:
                    continue
                i, j = (np.argmax(h - l, axis=0), np.arange(l.shape[1]))
                mid = (l[i, j] + h[i, j]) // 2
            require(np.all((l[i, j] < mid) & (mid < h[i, j])), 'inconclusive at grid precision')
            nl, nh, ns = (np.tile(a, 2) for a in (l, h, signs))
            nh[i, j] = nl[i, len(j) + j] = mid
            stats[4] += len(j)
            for off in range(0, 2 * len(j), CHUNK):
                stack.append((nl[:, off:off + CHUNK], nh[:, off:off + CHUNK], ns[:, off:off + CHUNK], depth + 1))


def arm_step(words, l, h, peak, left, root, table):
    rows, lo, hi, t = table
    k = len(l)
    ext = np.concatenate((words, words + (1 << k))) if left else np.concatenate((words * 2, words * 2 + 1))
    ends = ext >> k + 1 - t if left else ext & (1 << t) - 1
    ids = rows[ends]
    ix = np.flatnonzero(ids >= 0)
    j = ids[ix]
    l, h = (take(l, ix % len(words)), take(h, ix % len(words)))
    if left:
        l = np.vstack((lo[0, j], l))
        h = np.vstack((hi[0, j], h))
        l[:t] = np.maximum(l[:t], lo[:, j])
        h[:t] = np.minimum(h[:t], hi[:, j])
        peak += 1
    else:
        l = np.vstack((l, lo[-1, j]))
        h = np.vstack((h, hi[-1, j]))
        l[-t:] = np.maximum(l[-t:], lo[:, j])
        h[-t:] = np.minimum(h[-t:], hi[:, j])
    w = ext[ix]
    sweeps(l, h, signs_of(w, k + 1), root, False, 2)
    ok = np.all(l <= h, axis=0)
    return (w[ok], take(l, ok), take(h, ok), peak)


def grow_arm(words, l, h, peak, directions, root, table):
    """Cover every indicated extension of a marked open segment."""
    def work(w, l, h, q, d):
        if not len(w):
            return
        k = len(l)
        if k in (17, 20, 23, 26, 29) or (k == 33 and q < 16):
            w, l, h = refine(w, l, h, q, root, k)
            w, l, h = merge(w, l, h)
        ok = strip(l, h, q)
        w = w[ok]
        l = take(l, ok)
        h = take(h, ok)
        if d == len(directions) and k > 35 and len(w):
            w,l,h = refine(w,l,h,q,root,k,rounds=4)
            w,l,h = merge(w,l,h)
        if d == len(directions):
            if len(w):
                yield (w, l, h)
            return
        if not len(w):
            return
        w, l, h, q = arm_step(w, l, h, q, directions[d], root, table)
        for i in range(0, len(w), 1024):
            yield from work(w[i:i + 1024], l[:, i:i + 1024], h[:, i:i + 1024], q, d + 1)
    pieces = list(work(words, l.copy(), h.copy(), peak, 0))
    size = len(l) + len(directions)
    if not pieces:
        return (np.array([], dtype=np.int64), np.empty((size, 0), dtype=np.int32), np.empty((size, 0), dtype=np.int32))
    return tuple(np.concatenate(v, axis=-1) for v in zip(*pieces))


def matching_pairs(left_key, right_key, block_size=32768):
    """Yield every index pair with the same key, including repeated keys."""
    order = np.argsort(right_key, kind='stable')
    sorted_keys = right_key[order]
    first = np.searchsorted(sorted_keys, left_key)
    count = np.searchsorted(sorted_keys, left_key, side='right') - first
    require(len(left_key) * len(right_key) < 2 ** 63, 'pair index overflow')
    stop = np.cumsum(count, dtype=np.int64)
    start = stop - count
    for off in range(0, int(stop[-1]), block_size):
        serial = np.arange(off, min(off + block_size, int(stop[-1])))
        left = np.searchsorted(stop, serial, side='right')
        right = order[first[left] + (serial - start[left])]
        yield (left, right)


def meet(left, right, center, peak, p, root, table, join_counts, counts):
    """Join left = U S and right = S V into a marked p-periodic word."""
    u, low_u, high_u = left
    v, low_v, high_v = right
    a = len(low_u) - center
    b = len(low_v) - center
    overlap = a + center + b - p
    require(0 <= overlap <= min(a, b), 'invalid cyclic overlap')
    if not len(u) or not len(v):
        return

    # Key = central word S followed by the bits overlapping after wraparound.
    left_key = (u & (1 << center) - 1) << overlap | u >> len(low_u) - overlap
    right_key = v >> b << overlap | v & (1 << overlap) - 1
    central_order = sorted(range(center), key=lambda i: abs(i - peak))
    shared_coords = [(a + i, i) for i in central_order]
    shared_coords += [(i, len(low_v) - overlap + i) for i in range(overlap)]
    gap = b - overlap
    for i, j in matching_pairs(left_key, right_key):
        join_counts[0] += len(i)
        for x, y in shared_coords:
            keep = (low_u[x, i] <= high_v[y, j]) & (high_u[x, i] >= low_v[y, j])
            i, j = (i[keep], j[keep])
            if not len(i):
                break
        join_counts[1] += len(i)
        for off in range(0, len(i), CHUNK):
            it, jt = (i[off:off + CHUNK], j[off:off + CHUNK])
            words = u[it] << gap | v[jt] >> overlap & (1 << gap) - 1
            l = np.vstack((take(low_u, it), low_v[center:center + gap, jt]))
            h = np.vstack((take(high_u, it), high_v[center:center + gap, jt]))
            for x, y in shared_coords:
                l[x] = np.maximum(l[x], low_v[y, jt])
                h[x] = np.minimum(h[x], high_v[y, jt])
            cycle(words, l, h, a + peak, root, table, counts, p)


def main():
    limit = LIMIT
    require(30 * D < 2**31 and 600 * D**2 < 2**63, "base integer range")
    require(200 * 1024 * D**2 + 2*D < 2**63, "affine contractor integer range")
    np.seterr(over='raise', invalid='raise', divide='raise', under='ignore')
    require(((210 * D * S) // 1024 + 3) * S < 2**63, "tangent integer range")
    root = roots()
    w, l, h = windows(root, T)
    rows = np.full(1 << T, -1, dtype=np.int32)
    rows[w] = np.arange(len(w))
    table = (rows, l.copy(), h.copy(), T)
    shared, peak = (25, 11)
    directions = [True, False] * 4 + [False]
    require(T + len(directions) == shared and 7 + sum(directions) == peak, 'initial marked window')
    seed = grow_arm(w, l, h, 7, directions, root, table)
    counts = [[0] * 6 for _ in range(limit + 1)]
    joins = [[0, 0] for _ in range(limit + 1)]
    timing = [0.0] * (limit + 1)
    lengths = [0, 0]
    alen = 17
    blen = 22
    require(max(shared + alen, shared + blen) <= limit <= shared + alen + blen and limit < 63, 'word or join length')
    print('seeds', len(seed[0]), flush=True)
    for s in range(0, len(seed[0]), 96):
        block = tuple(v[..., s:s + 96] for v in seed)
        left = grow_arm(*block, peak, [True] * alen, root, table)
        right = grow_arm(*block, peak, [False] * blen, root, table)
        lengths[0] += len(left[0])
        lengths[1] += len(right[0])
        for p in range(1, limit + 1):
            now = time.monotonic()
            if p <= shared + blen:
                v, ll, hh = right
                if p < len(ll):
                    m = len(ll) - p
                    ok = ((v ^ (v >> p)) & ((1 << m) - 1)) == 0
                    v = v[ok]
                    ll = take(ll, ok)
                    hh = take(hh, ok)
                for k in range(0, len(v), CHUNK):
                    cycle(v[k:k + CHUNK], ll[:, k:k + CHUNK].copy(), hh[:, k:k + CHUNK].copy(), peak, root, table, counts[p], p)
            else:
                meet(left, right, shared, peak, p, root, table, joins[p], counts[p])
            timing[p] += time.monotonic() - now
    print('arms', *lengths, flush=True)
    print("p matched overlap_ok boxes empty peak_excluded trace_excluded splits fine")
    for p in range(1, limit + 1):
        st = counts[p]
        require(st[0] + st[4] == sum(st[1:4]) + st[5], 'incomplete cover')
        if p > shared + blen:
            require(joins[p][1] == st[0], 'cyclic join accounting')
        print(p, *joins[p], *st, flush=True)
        print('period_seconds', p, round(timing[p], 3), file=sys.stderr)
    print("peak_rss_native", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, file=sys.stderr)
    print(json.dumps({'interval': ['0', f'1/{limit + 1}']}))


if __name__ == '__main__':
    main()

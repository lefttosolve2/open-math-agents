"""Hénon sink exclusion. Interval fallback adapted from PR #219982. See README.md."""

import json
import math
from fractions import Fraction
import numpy as np

N_MAX = 40
X_MIN = -1.33
X_MAX = 1.32

# Exact rational-verified outward float64 brackets for a = 7/5, b = 3/10, 2a = 14/5.
A_LO = math.nextafter(1.4, -math.inf)
A_HI = math.nextafter(1.4, math.inf)
B_LO = math.nextafter(0.3, -math.inf)
B_HI = math.nextafter(0.3, math.inf)
TWOA_LO = math.nextafter(2.8, -math.inf)
TWOA_HI = math.nextafter(2.8, math.inf)

assert Fraction(A_LO) <= Fraction(7, 5) <= Fraction(A_HI)
assert Fraction(B_LO) <= Fraction(3, 10) <= Fraction(B_HI)
assert Fraction(TWOA_LO) <= Fraction(14, 5) <= Fraction(TWOA_HI)

# Verify trapping quadrilateral Q vertices lie strictly inside x in [X_MIN, X_MAX].
Q_VERTICES = (
    (Fraction(-133, 100), Fraction(42, 100)),
    (Fraction(132, 100), Fraction(133, 1000)),
    (Fraction(1245, 1000), Fraction(-14, 100)),
    (Fraction(-106, 100), Fraction(-5, 10)),
)
assert all(Fraction(X_MIN) <= vx <= Fraction(X_MAX) for vx, _ in Q_VERTICES)

# Rigorous IEEE-754 outward-rounding helpers.
# For every finite float64 result r = fl(x op y), the exact real result z satisfies
# |z - r| <= 0.5 * ulp(r) <= 2^-53 * |r| + 2^-1074 < 1e-15 * |r| + 1e-300.
R_EPS = 1e-15
A_EPS = 1e-300


def down(x):
    return x - (R_EPS * np.abs(x) + A_EPS)


def up(x):
    return x + (R_EPS * np.abs(x) + A_EPS)


def iadd(alo, ahi, blo, bhi):
    return down(alo + blo), up(ahi + bhi)


def isub(alo, ahi, blo, bhi):
    return down(alo - bhi), up(ahi - blo)


def imul(alo, ahi, blo, bhi):
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return down(lo), up(hi)


def imul_pos_const(alo, ahi, clo, chi):
    return down(np.minimum(alo * clo, alo * chi)), up(np.maximum(ahi * clo, ahi * chi))


def idiv_pos_const(alo, ahi, clo, chi):
    return down(np.minimum(alo / chi, alo / clo)), up(np.maximum(ahi / clo, ahi / chi))


def contract_periodic(lo, hi, signs, iters=6):
    """Outward-rounded periodic interval contraction on x_{k+1} = 1 + b x_{k-1} - a x_k^2."""
    N, p = signs.shape
    if N == 0:
        return lo, hi, signs
    alive = np.ones(N, dtype=bool)
    for _ in range(iters):
        lo_m = np.roll(lo, 1, axis=1)
        hi_m = np.roll(hi, 1, axis=1)
        lo_p = np.roll(lo, -1, axis=1)
        hi_p = np.roll(hi, -1, axis=1)
        x2_lo = np.maximum(down(np.minimum(lo * lo, hi * hi)), 0.0)
        x2_hi = up(np.maximum(lo * lo, hi * hi))

        bx_lo, bx_hi = imul_pos_const(lo_m, hi_m, B_LO, B_HI)
        ax2_lo, ax2_hi = imul_pos_const(x2_lo, x2_hi, A_LO, A_HI)
        t_lo, t_hi = iadd(1.0, 1.0, bx_lo, bx_hi)
        f_lo, f_hi = isub(t_lo, t_hi, ax2_lo, ax2_hi)
        lo = np.maximum(lo, np.roll(f_lo, 1, axis=1))
        hi = np.minimum(hi, np.roll(f_hi, 1, axis=1))

        t1_lo, t1_hi = isub(lo_p, hi_p, 1.0, 1.0)
        t2_lo, t2_hi = iadd(t1_lo, t1_hi, ax2_lo, ax2_hi)
        b1_lo, b1_hi = idiv_pos_const(t2_lo, t2_hi, B_LO, B_HI)
        lo = np.maximum(lo, np.roll(b1_lo, -1, axis=1))
        hi = np.minimum(hi, np.roll(b1_hi, -1, axis=1))

        lo_m = np.roll(lo, 1, axis=1)
        hi_m = np.roll(hi, 1, axis=1)
        lo_p = np.roll(lo, -1, axis=1)
        hi_p = np.roll(hi, -1, axis=1)
        bx_lo, bx_hi = imul_pos_const(lo_m, hi_m, B_LO, B_HI)
        t_lo, t_hi = iadd(1.0, 1.0, bx_lo, bx_hi)
        num_lo, num_hi = isub(t_lo, t_hi, lo_p, hi_p)
        r_lo, r_hi = idiv_pos_const(num_lo, num_hi, A_LO, A_HI)
        alive &= np.all(r_hi >= 0.0, axis=1)
        s_lo = np.maximum(down(np.sqrt(np.maximum(r_lo, 0.0))), 0.0)
        s_hi = up(np.sqrt(np.maximum(r_hi, 0.0)))
        lo = np.maximum(lo, np.where(signs > 0, s_lo, -s_hi))
        hi = np.minimum(hi, np.where(signs > 0, s_hi, -s_lo))

        alive &= np.all(lo <= hi, axis=1)
        if not np.all(alive):
            lo = lo[alive]
            hi = hi[alive]
            signs = signs[alive]
            alive = np.ones(len(lo), dtype=bool)
            if len(lo) == 0:
                return lo, hi, signs
    return lo, hi, signs


def centered_step(lo, hi):
    """Centered quadratic inclusion. README bounds the binary64 evaluation error."""
    batch, period = lo.shape
    idx = np.arange(period)
    prev, nxt = (idx - 1) % period, (idx + 1) % period
    m = 0.5 * (lo + hi)
    r = np.maximum(up(m - lo), up(hi - m))
    assert np.max(np.abs(m)) <= 2 and np.max(r) <= 2 and period <= 40
    slopes = 2.8 * m
    J = np.zeros((batch, period, period))
    J[:, idx, idx] += slopes
    J[:, idx, nxt] += 1
    J[:, idx, prev] -= 0.3
    try:
        C = np.linalg.inv(J)
    except np.linalg.LinAlgError:
        return lo, hi
    if not np.isfinite(C).all():
        return lo, hi
    largest = np.max(np.abs(C), axis=(1, 2))
    if largest.max() > 1e40:
        return lo, hi

    quad = 0.7 * r * r
    shifted = m[:, nxt] + 1.4 * m * m - 0.3 * m[:, prev] - 1 + quad
    mid = m - np.einsum("nij,nj->ni", C, shifted)
    e = np.eye(period) - (C * slopes[:, None, :] + C[:, :, prev] - 0.3 * C[:, :, nxt])
    rad = np.einsum("nij,nj->ni", np.abs(e), r) + np.einsum(
        "nij,nj->ni", np.abs(C), quad
    )
    padding = 1e-8 * (1 + largest[:, None])
    return np.maximum(lo, down(mid - rad - padding)), np.minimum(
        hi, up(mid + rad + padding)
    )


def rational_step(lo, hi):
    """Refine a stubborn box with an exact evaluation of the centered identity."""
    result_lo, result_hi = lo.copy(), hi.copy()
    a, b = Fraction(7, 5), Fraction(3, 10)
    p = lo.shape[1]
    idx = np.arange(p)
    for k in range(len(lo)):
        mid = (lo[k] + hi[k]) * 0.5
        J = np.diag(2 * float(a) * mid)
        J[idx, (idx + 1) % p] += 1
        J[idx, (idx - 1) % p] -= float(b)
        try:
            inverse = np.linalg.inv(J)
        except np.linalg.LinAlgError:
            continue
        if not np.isfinite(inverse).all():
            continue
        m = list(map(Fraction, mid))
        r = [max(x - Fraction(l), Fraction(h) - x) for x, l, h in zip(m, lo[k], hi[k])]
        q = [a * t * t / 2 for t in r]
        f = [m[(i + 1) % p] + a * m[i] ** 2 - b * m[i - 1] - 1 + q[i] for i in range(p)]
        for i, row in enumerate(inverse):
            c = list(map(Fraction, row))
            center = m[i] - sum(t * v for t, v in zip(c, f))
            radius = sum(abs(t) * v for t, v in zip(c, q))
            radius += sum(
                abs(int(i == j) - 2 * a * m[j] * c[j] - c[j - 1] + b * c[(j + 1) % p])
                * r[j]
                for j in range(p)
            )
            result_lo[k, i] = max(
                lo[k, i], math.nextafter(float(center - radius), -math.inf)
            )
            result_hi[k, i] = min(
                hi[k, i], math.nextafter(float(center + radius), math.inf)
            )
    return result_lo, result_hi


def cq_krawczyk(lo, hi, signs, chunk=96, exact=False):
    refine = rational_step if exact else centered_step
    lows, highs = [], []
    for i in range(0, len(lo), chunk):
        l, h = refine(lo[i : i + chunk], hi[i : i + chunk])
        lows.append(l)
        highs.append(h)
    lo, hi = np.concatenate(lows), np.concatenate(highs)
    keep = np.all(lo <= hi, axis=1)
    return lo[keep], hi[keep], signs[keep]


def trace_filter(lo, hi):
    """Enclose a cyclic derivative trace by a balanced tree of short products."""
    n, period = lo.shape
    if not n:
        return np.zeros(0, dtype=bool)
    xlo, xhi = imul_pos_const(lo, hi, TWOA_LO, TWOA_HI)
    lower = np.zeros((n, period, 2, 2))
    upper = np.zeros_like(lower)
    lower[:, :, 0, 0], upper[:, :, 0, 0] = -xhi, -xlo
    lower[:, :, 0, 1] = upper[:, :, 0, 1] = 1
    lower[:, :, 1, 0], upper[:, :, 1, 0] = B_LO, B_HI
    while lower.shape[1] > 1:
        width = lower.shape[1]
        even = width - width % 2
        left = (
            lower[:, 1:even:2].reshape(-1, 2, 2),
            upper[:, 1:even:2].reshape(-1, 2, 2),
        )
        right = (
            lower[:, :even:2].reshape(-1, 2, 2),
            upper[:, :even:2].reshape(-1, 2, 2),
        )
        l, h = interval_product(left, right)
        l, h = l.reshape(n, -1, 2, 2), h.reshape(n, -1, 2, 2)
        if even < width:
            l = np.concatenate((l, lower[:, -1:]), axis=1)
            h = np.concatenate((h, upper[:, -1:]), axis=1)
        lower, upper = l, h
    l, h = iadd(
        lower[:, 0, 0, 0], upper[:, 0, 0, 0], lower[:, 0, 1, 1], upper[:, 0, 1, 1]
    )
    # For a sink |trace| < 1+det <= 1+(3/10)^period.
    bound = 1 + 2**-30 if period >= 20 else 2
    return (l <= bound) & (h >= -bound)


def exclude_boxes(lo, hi, signs):
    """Exhaustively prove no sink lies in any box (lo, hi); raises AssertionError on failure."""
    lo, hi, signs = contract_periodic(lo, hi, signs, iters=6)
    for step in range(40):
        if len(lo) == 0:
            return
        if step == 0:
            keep = trace_filter(lo, hi)
            lo, hi, signs = lo[keep], hi[keep], signs[keep]
            if not len(lo):
                return
        lo, hi, signs = cq_krawczyk(
            lo, hi, signs, chunk=128, exact=(step in (5, 10, 20, 30))
        )
        if len(lo) == 0:
            return
        keep = trace_filter(lo, hi)
        lo = lo[keep]
        hi = hi[keep]
        signs = signs[keep]
        if len(lo) == 0:
            return
        if step == 0:
            continue
        new_w = np.max(hi - lo, axis=1)
        need_b = (new_w > 0.01) if step == 1 else (new_w > 1e-4)
        if np.any(need_b):
            b_lo = lo[need_b]
            b_hi = hi[need_b]
            b_s = signs[need_b]
            k_lo = lo[~need_b]
            k_hi = hi[~need_b]
            k_s = signs[~need_b]
            w = b_hi - b_lo
            j = np.argmax(w, axis=1)
            idx = np.arange(len(b_lo))
            mid = 0.5 * (b_lo[idx, j] + b_hi[idx, j])
            lo1 = b_lo.copy()
            hi1 = b_hi.copy()
            hi1[idx, j] = mid
            lo2 = b_lo.copy()
            hi2 = b_hi.copy()
            lo2[idx, j] = mid
            lo = np.vstack([k_lo, lo1, lo2])
            hi = np.vstack([k_hi, hi1, hi2])
            signs = np.vstack([k_s, b_s, b_s])
            lo, hi, signs = contract_periodic(lo, hi, signs, iters=4)
    assert len(lo) == 0, f"Unresolved sink candidates remaining: {len(lo)}"


def grid_cells(scale):
    # A state (u,v) is the pair of floor bins of consecutive x values.
    first = -((133 * scale + 99) // 100)
    last = 132 * scale // 100
    # Refine only recurrent coarse boxes. Each fine orbit projects to a
    # coarse orbit, so no periodic point can be lost at the refinement.
    if scale > 256:
        coarse_u, coarse_v, _, _ = grid_cells(scale // 2)
        du, dv = np.array([[0, 0], [0, 1], [1, 0], [1, 1]]).T
        u = (2 * coarse_u[:, None] + du).ravel()
        v = (2 * coarse_v[:, None] + dv).ravel()
        keep = (u >= first) & (u <= last) & (v >= first) & (v <= last)
        u, v = u[keep], v[keep]
    else:
        axis = np.arange(first, last + 1, dtype=np.int64)
        u, v = np.repeat(axis, len(axis)), np.tile(axis, len(axis))
    size = last - first + 1
    keys = (u - first) * size + v - first
    order = np.argsort(keys)
    keys, u, v = keys[order], u[order], v[order]
    a = np.minimum(v * v, (v + 1) ** 2)
    b = np.maximum(v * v, (v + 1) ** 2)
    low = np.maximum(
        (10 * scale * scale + 3 * u * scale - 14 * b) // (10 * scale), first
    )
    high = np.minimum(
        (10 * scale * scale + 3 * (u + 1) * scale - 14 * a) // (10 * scale), last
    )
    src, dst = [], []
    for off in range(int((high - low).max()) + 1):
        ix = np.flatnonzero(low + off <= high)
        target = (v[ix] - first) * size + low[ix] + off - first
        hit = np.minimum(np.searchsorted(keys, target), len(keys) - 1)
        found = keys[hit] == target
        src.append(ix[found])
        dst.append(hit[found])
    src, dst = np.concatenate(src), np.concatenate(dst)
    while True:
        live = (np.bincount(src, minlength=len(u)) > 0) & (
            np.bincount(dst, minlength=len(u)) > 0
        )
        keep = live[src] & live[dst]
        if keep.all():
            break
        src, dst = src[keep], dst[keep]
    rename = np.cumsum(live) - 1
    return u[live], v[live], rename[src], rename[dst]


def edges_by_slot(src, dst, n):
    perm = src.argsort(kind="stable")
    src, dst = src[perm], dst[perm]
    degree = np.bincount(src, minlength=n)
    beginnings = np.cumsum(degree) - degree
    slots = np.arange(len(src)) - beginnings[src]
    edges = []
    for i in range(degree.max()):
        arr = np.full(n, -1, dtype=np.int32)
        mask = slots == i
        arr[src[mask]] = dst[mask]
        edges.append(arr)
    return edges


def languages(bins, edges, depths, backward):
    # Codes keyed by cell. Backward pass prepends predecessor's sign;
    # forward pass prepends current sign to the old successor language.
    n = len(bins)
    bits = (bins >= 0).astype(np.int64)
    items = np.arange(n, dtype=np.int64)
    snapshots = {0: items}
    for t in range(1, max(depths) + 1):
        cell = items % n
        word = items // n
        pieces = []
        for edge in edges:
            dest = edge[cell]
            use = dest >= 0
            # Moving earlier on forward-language propagation: prepend dest sign.
            # Moving later on backward-language propagation: append source sign.
            newword = (
                2 * word[use] + bits[cell[use]]
                if backward
                else word[use] + (bits[dest[use]] << (t - 1))
            )
            pieces.append(newword * n + dest[use])
        items = np.unique(np.concatenate(pieces))
        if t in depths:
            snapshots[t] = items
    return snapshots


def grid_windows(length, scale, positions):
    bins, _, src, dst = grid_cells(scale)
    n = len(bins)
    print("grid", n, "cells", len(src), "edges", flush=True)
    past = languages(bins, edges_by_slot(src, dst, n), positions, True)
    future = languages(
        bins, edges_by_slot(dst, src, n), [length - i for i in positions], False
    )
    intervals = {}
    for i in positions:
        left = past[i]
        right = future[length - i]
        cells = right % n
        order = cells.argsort(kind="stable")
        degree = np.bincount(cells, minlength=n)
        beginning = np.cumsum(degree) - degree
        right = right[order] // n
        lo = np.full(1 << length, 2 * scale, dtype=np.int32)
        hi = -lo.copy()
        cells = left % n
        prefix = (left // n) << (length - i)
        for j in range(degree.max()):
            use = degree[cells] > j
            c = cells[use]
            words = prefix[use] + right[beginning[c] + j]
            np.minimum.at(lo, words, bins[c])
            np.maximum.at(hi, words, bins[c] + 1)
        intervals[i] = (lo, hi)
        print(
            "position",
            i,
            "words",
            np.count_nonzero(lo <= hi),
            "pairs",
            len(left),
            len(right),
            flush=True,
        )
    return intervals


def cyclic_bits(words, period, start, count):
    """The first bit of an itinerary is its most significant bit."""
    start %= period
    end = start + count
    if end <= period:
        return (words >> (period - end)) & ((1 << count) - 1)
    tail = (words & ((1 << (period - start)) - 1)) << (end - period)
    return tail | (words >> (2 * period - end))


def interval_product(left, right):
    """Enclose a batch of products of two 2-by-2 interval matrices."""
    l, h = left
    a, b = right
    first = imul(l[:, :, 0, None], h[:, :, 0, None], a[:, None, 0, :], b[:, None, 0, :])
    second = imul(
        l[:, :, 1, None], h[:, :, 1, None], a[:, None, 1, :], b[:, None, 1, :]
    )
    return iadd(*first, *second)


def tangent_frames(codes, lo, hi, length):
    """Choose a dyadic basis from the ten signs straddling an iterate."""
    # The grid bounds on x at position 5 allow estimating all 10 positions
    # of a short word by sliding that word across the long window. Missing
    # estimates just use the midpoint of the corresponding signed domain.
    index = np.arange(1024)
    centers = np.where((index[:, None] >> np.arange(9, -1, -1)) & 1, 0.7, -0.7)
    for j in range(10):
        pos = 9
        short = (codes >> (length - (pos - j) - 10)) & 1023
        mid = (lo[:, pos - 5] + hi[:, pos - 5]) * 0.5
        count = np.bincount(short, minlength=1024)
        nonempty = count > 0
        centers[nonempty, j] = (
            np.bincount(short, weights=mid, minlength=1024)[nonempty] / count[nonempty]
        )
    u, v = np.ones(1024), np.zeros(1024)
    for j in range(5):
        u, v = -2.8 * centers[:, j] * u + v, 0.3 * u
    s, t = np.zeros(1024), np.ones(1024)
    for j in range(9, 4, -1):
        s, t = t, 0.3 * s + 2.8 * centers[:, j] * t
    um, sm = np.maximum(np.abs(u), np.abs(v)), np.maximum(np.abs(s), np.abs(t))
    u, v, s, t = [
        np.rint(1024 * x / y) / 1024 for x, y in ((u, um), (v, um), (s, sm), (t, sm))
    ]
    parallel = np.abs(u * t - v * s) < 0.2
    s[parallel], t[parallel] = -v[parallel], u[parallel]
    det = u * t - v * s
    assert np.all(np.abs(det) > 0.15)
    basis = np.stack((u, s, v, t), axis=1).reshape(-1, 2, 2)
    inv = np.stack((t, -s, -v, u), axis=1).reshape(-1, 2, 2) / det[:, None, None]
    return (basis, basis), (down(inv), up(inv))


def framed_blocks(codes, lo, hi, length):
    basis, inverse = tangent_frames(codes, lo, hi, length)
    blocks = {}
    product = None
    for j in range(4):
        # B_i uses signs i-5,...,i+4. Adjacent blocks share exactly
        # the same boundary basis, independently of the longer window.
        before = (codes >> (length - j - 10)) & 1023
        after = (codes >> (length - j - 11)) & 1023
        xl, xh = imul_pos_const(lo[:, j], hi[:, j], TWOA_LO, TWOA_HI)
        zeros = np.zeros(len(codes))
        ones = np.ones(len(codes))
        jac = (
            np.stack((-xh, ones, ones * B_LO, zeros), axis=1).reshape(-1, 2, 2),
            np.stack((-xl, ones, ones * B_HI, zeros), axis=1).reshape(-1, 2, 2),
        )
        step = interval_product(
            tuple(x[after] for x in inverse),
            interval_product(jac, tuple(x[before] for x in basis)),
        )
        product = step if j == 0 else interval_product(step, product)
        blocks[j + 1] = product
    return blocks


def cone_tables(blocks):
    """Certified slope and longitudinal expansion for nested symmetric cones."""
    radii = np.array([1 / 64, 1 / 32, 1 / 16, 1 / 8, 1 / 4, 1 / 2, 1, 2, 4, 8, 16])
    tables = {}
    for count, (lo, hi) in blocks.items():
        magnitude = np.maximum(np.abs(lo), np.abs(hi))
        diagonal = np.maximum(0, np.maximum(lo[:, 0, 0], -hi[:, 0, 0]))
        gain = down(diagonal[:, None] - up(magnitude[:, 0, 1, None] * radii))
        vertical = up(magnitude[:, 1, 0, None] + up(magnitude[:, 1, 1, None] * radii))
        ratio = up(vertical / np.where(gain > 0, gain, 1))
        following = np.where(gain > 0, np.searchsorted(radii, ratio), len(radii))
        # The last column is a permanent failure state with zero gain.
        tables[count] = (
            np.pad(following, ((0, 0), (0, 1)), constant_values=len(radii)),
            np.pad(np.maximum(gain, 0), ((0, 0), (0, 1))),
        )
    return tables


def cone_remaining(indices, tables):
    # Begin with slopes in [-1,1] in the frame at the first iterate.
    initial = 6
    cone = np.full(len(indices[0][1]), initial, dtype=np.intp)
    gain = np.ones(len(cone))
    for count, idx in indices:
        target, expansion = tables[count]
        gain = np.maximum(0, down(gain * expansion[idx, cone]))
        cone = target[idx, cone]
    return (cone > initial) | (gain <= 1)


def table_for(length):
    center = 5
    scale = 2048
    bounds = grid_windows(length, scale, range(center, center + 5))
    left, right = bounds[center]
    codes = np.flatnonzero(left <= right)
    lo = np.column_stack([bounds[j][0][codes] for j in bounds]) / scale
    hi = np.column_stack([bounds[j][1][codes] for j in bounds]) / scale
    lookup = np.full(1 << length, -1, dtype=np.int32)
    lookup[codes] = np.arange(len(codes), dtype=np.int32)
    next_code = (2 * codes) & ((1 << length) - 1)
    edges = np.array([lookup[next_code], lookup[next_code + 1]])
    matrices = framed_blocks(codes, lo, hi, length)
    return length, codes, lookup, edges, matrices, lo, hi, cone_tables(matrices)


def possible_cycles(period, data):
    length, codes, lookup, edges = data[:4]
    # Start with a lexicographically minimal length-L window. Ties may
    # duplicate a candidate but cannot remove the entire rotation class.
    for start in range(0, len(codes), 128):
        first = np.arange(start, min(start + 128, len(codes)), dtype=np.int32)
        current = first.copy()
        words = codes[first].copy()
        for _ in range(period - length):
            left, right = edges[:, current]
            take0, take1 = left >= first, right >= first
            first = np.concatenate((first[take0], first[take1]))
            current = np.concatenate((left[take0], right[take1]))
            words = np.concatenate((2 * words[take0], 2 * words[take1] + 1))
        # Check wraparound windows. Filtering as soon as a word fails
        # bounds the amount of work on noncyclic suffixes.
        for j in range(1, length):
            if not len(words):
                break
            valid = (
                lookup[cyclic_bits(words, period, period - length + j, length)] >= first
            )
            words, first = words[valid], first[valid]
        for i in range(0, len(words), 12000):
            yield words[i : i + 12000]


def leftover(words, period, data):
    length, _, lookup, _, matrices, center_lo, center_hi, tables = data
    indices = []
    # Pairwise multiplication controls interval wrapping at tangencies. Keep
    # both endpoints, since wide products of positive factors stay positive.
    for start in range(0, period, 4):
        count = min(4, period - start)
        idx = lookup[cyclic_bits(words, period, start - 5, length)]
        assert np.all(idx >= 0)
        indices.append((count, idx))
    keep = cone_remaining(indices, tables)
    if not np.any(keep):
        return 0
    words = words[keep]
    blocks = [tuple(v[idx[keep]] for v in matrices[count]) for count, idx in indices]
    while len(blocks) > 1:
        following = []
        for i in range(0, len(blocks) - 1, 2):
            following.append(interval_product(blocks[i + 1], blocks[i]))
        if len(blocks) % 2:
            following.append(blocks[-1])
        blocks = following
    low, high = blocks[0]
    tlo = down(low[:, 0, 0] + low[:, 1, 1])
    thi = up(high[:, 0, 0] + high[:, 1, 1])
    maybe = (tlo <= 2) & (thi >= -2)
    words = words[maybe]
    for start in range(0, len(words), 384):
        batch = words[start : start + 384]
        indices = np.column_stack(
            [lookup[cyclic_bits(batch, period, k - 5, length)] for k in range(period)]
        )
        assert np.all(indices >= 0)
        bits = batch[:, None] >> np.arange(period - 1, -1, -1)
        signs = np.where(bits & 1, 1, -1).astype(np.int8)
        lo, hi = center_lo[indices, 0], center_hi[indices, 0]
        for j in (2, 4):
            other = np.roll(indices, j, axis=1)
            lo = np.maximum(lo, center_lo[other, j])
            hi = np.minimum(hi, center_hi[other, j])
        keep = np.all(lo <= hi, axis=1)
        if np.any(keep):
            exclude_boxes(lo[keep], hi[keep], signs[keep])
    return len(words)


def main():
    # Every p <= floor(N/2) has a multiple in (floor(N/2), N].
    np.seterr(over="raise", invalid="raise", divide="raise", under="ignore")
    data = table_for(20)
    for period in range(N_MAX // 2 + 1, N_MAX + 1):
        if period == 22:
            data = table_for(22)
        total = residual = 0
        for batch in possible_cycles(period, data):
            total += len(batch)
            residual += leftover(batch, period, data)
        print(
            f"period {period}: {total} cyclic words, {residual} fallback boxes",
            flush=True,
        )
    print(json.dumps({"interval": ["0", f"1/{N_MAX + 1}"]}))


if __name__ == "__main__":
    main()

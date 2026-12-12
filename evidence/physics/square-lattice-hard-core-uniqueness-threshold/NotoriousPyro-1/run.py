# Modified for NotoriousPyro: local ordering, partial mask recovery, in-place
# refinement and exact certification with row-dependent multipliers.
# Based on MoistGavin PR 267469, commit 19c174d06573f1969cb71534bb0d98f245bb5850.
# Adapted from nikcron, PR 261465, Apache-2.0
# https://github.com/lefttosolve2/open-math-agents/pull/261465
# Changes by MoistGavin: two-resolution iteration, revised graph and
# spatial-mixing certificate with a prescribed uniform contraction rate.
"""Hard-core model on the square lattice. See README.md for the
spatial-mixing argument and the error analysis.
"""
import json
from fractions import Fraction as R
from functools import lru_cache
from math import ceil, exp, floor, log1p
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


# The x axis points forward. The three slot indices represent
# straight, right, left. The previous vertex is always excluded.
radius = 15
side = 2*radius + 5


def bit(x, y):
    return 1 << (side*side//2 + x + side*y)


cells = [(x, y) for x in range(-radius, radius+1)
         for y in range(-radius, radius+1) if abs(x)+abs(y) <= radius]
window = sum(bit(x, y) for x, y in cells)
center = bit(0, 0)
behind = bit(-1, 0)
moves = [bit(1, 0), bit(0, -1), bit(0, 1)]
reflect = {bit(x, y): bit(x, -y) for x, y in cells}


def change_frame(x, y, direction):
    return [(x-1, y), (-y-1, x), (y-1, -x)][direction]


table = [{bit(x, y): bit(*change_frame(x, y, j)) & window for x, y in cells}
         for j in range(3)]


def permute(z, lookup):
    out = 0
    while z:
        a = z & -z
        out |= lookup[a]
        z -= a
    return out


# Slot enumeration uses
# forward, right, left because the order inside the product is immaterial.
# The earlier siblings for each slot must use this geometry-dependent order.
heading = [(1, 0), (0, -1), (0, 1)]
cones = [(sum(bit(x, y) for x, y in cells
              if abs(x)+abs(y) == 2 and x*X+y*Y > 0),
          sum(bit(x, y) for x, y in cells
              if abs(x)+abs(y) == 3 and x*X+y*Y > 0),
          sum(bit(x, y) for x, y in cells
              if abs(x)+abs(y) == 4 and x*X+y*Y > 0),
          sum(bit(x, y) for x, y in cells
              if abs(x)+abs(y) == 5 and x*X+y*Y > 0),
          bit(2*X, 2*Y)) for X, Y in heading]


@lru_cache(maxsize=16384)
def earlier_siblings(mask):
    scores = [(10*(mask & a).bit_count() - 3*bool(mask & t))*4096
              + 2560*(mask & b).bit_count()
              + 160*(mask & c).bit_count()
              + 10*(mask & d).bit_count()
              for a, b, c, d, t in cones]
    i, j, k = sorted(range(3), key=scores.__getitem__)
    require(sorted((i,j,k)) == [0, 1, 2])
    prior = [0, 0, 0]
    prior[j] = moves[i]
    prior[k] = moves[i] | moves[j]
    return tuple(prior)


def successor(mask, j):
    z = mask | center | earlier_siblings(mask)[j]
    return permute(z, table[j])


def audit(masks, adj):
    # Independent of the selection of masks. No estimate used in
    # constructing the graph occurs in this check.
    require(masks[0] == behind and adj.shape == (len(masks), 3))
    require(adj.min() >= -1 and adj.max() < len(masks))
    mirrors = [permute(mask, reflect) for mask in masks]
    for i, mask in enumerate(masks):
        require((mask & ~window) == 0 and mask & behind and not (mask & center))
        k = 0
        for j, site in enumerate(moves):
            if mask & site:
                continue
            dst = int(adj[i, k])
            require(dst >= 0)
            z = successor(mask, j)
            require(masks[dst] & ~z == 0 or mirrors[dst] & ~z == 0)
            k += 1
        for j in range(k, 3):
            require(adj[i, j] == -1)


# Graph search. Allocate longer records preferentially to frequently
# visited states. The proof uses only the result of audit above.
# Speed up discovery with dense lookups and incremental reflections.
# The mask audit separately reconstructs each exact child from coordinates.
def linear_lookup(mapping):
    return [None] + [(1 << i, mapping.get(1 << i, 0)) for i in range(side*side)]

fast_reflect = linear_lookup(reflect)
fast_table = [linear_lookup(t) for t in table]


def fast_permute(z, lookup):
    out = 0
    while z:
        a, b = lookup[z.bit_length()]
        out |= b
        z ^= a
    return out


def layers(z):
    reached = center
    seen = mirrored = 0
    for r in range(1, radius+1):
        nbr = (reached << 1) | (reached >> 1) | (reached << side) | (reached >> side)
        added = nbr & z & ~seen
        if added:
            seen |= added
            mirrored |= fast_permute(added, fast_reflect)
            yield r, min(seen, mirrored)
            if seen == z:
                return
        reached |= nbr & ~z


def fast_successor(mask, j):
    z = mask | center | earlier_siblings(mask)[j]
    return fast_permute(z, fast_table[j]) if j else (z >> 1) & window

def discover(count):
    # Transitions store a current destination and an optional proposal
    # to retain the next layer of exclusions. Use linked lists to revisit
    # only transitions whose proposals have just been accepted.
    size = 4*count + 32
    first = np.full(size, -1, np.int32)
    link = np.empty((count, 3), np.int32)
    wanted = np.zeros((count, 3), np.int32)
    direction = np.empty((count, 3), np.int8)
    weight = np.zeros(size)
    pool = [0]
    index = {}
    label = np.full(size, -1, np.int32)
    masks = []
    adj = np.full((count, 3), -1, np.int32)

    def intern(mask, r):
        k = index.get(mask)
        if k is None:
            k = len(pool)
            index[mask] = k
            pool.append(mask)
            weight[k] = .39**r
        return k

    def install(k):
        label[k] = len(masks)
        masks.append(pool[k])
        weight[k] = 0

    for w in range(8):
        f = behind + sum(a for i, a in enumerate(moves) if (w >> i) & 1)
        k = intern(min(f, permute(f, reflect)), 1)
        if label[k] < 0:
            install(k)

    def reveal(i, slot, j):
        z = fast_successor(masks[i], j)
        current = -1
        wanted[i, slot] = 0
        for r, f in layers(z):
            k = intern(f, r)
            dest = int(label[k])
            if dest < 0:
                wanted[i, slot] = k
                link[i, slot] = first[k]
                first[k] = 3*i + slot
                break
            current = dest
        require(current >= 0)
        adj[i, slot] = current

    old, additions = 0, []
    goals = [500, 1500, 3000, 6000, 10000, 20000, 30000, 50000,
             80000, 120000, 180000, 250000, 350000, 575000, 850000, count]
    while True:
        for k in additions:
            h = int(first[k])
            while h >= 0:
                i, j = divmod(h, 3)
                h = int(link[i, j])
                reveal(i, j, int(direction[i, j]))
        n = len(masks)
        for i in range(old, n):
            slot = 0
            for j, step in enumerate(moves):
                if not masks[i] & step:
                    direction[i, slot] = j
                    reveal(i, slot, j)
                    slot += 1
        if n == count:
            # Rank installed masks by a path-count proxy. The audit verifies
            # each resulting destination against the full successor.
            y = adj[:n]
            r = np.ones(n+1)
            r[-1] = 0
            for _ in range(25):
                w = r[y].sum(axis=1)
                r[:-1] = w / w.mean()
            near = behind | moves[0] | moves[1] | moves[2]
            for k in range(1, len(pool)):
                h = int(first[k])
                if h < 0 or label[k] >= 0:
                    continue
                i, j = divmod(h, 3)
                mask = pool[k]
                current = int(adj[i, j])
                bits = mask & ~near
                mirrored = fast_permute(mask, fast_reflect)
                best = current
                value = r[current]
                while bits:
                    b = bits & -bits
                    key = min(mask ^ b, mirrored ^ reflect[b])
                    dst = int(label[index.get(key, 0)])
                    if dst >= 0 and r[dst] < value:
                        best = dst
                        value = r[best]
                    bits -= b
                if best != current:
                    while h >= 0:
                        i, j = divmod(h, 3)
                        adj[i, j] = best
                        h = int(link[i, j])
            return masks, adj

        old = n
        y = adj[:n]
        l, r = np.ones(n), np.ones(n+1)
        r[-1] = 0
        to = y.ravel()+1
        for _ in range(19):
            l = np.bincount(to, weights=l.repeat(3), minlength=n+1)[1:]
            l /= l.sum()
            z = r[y].sum(axis=1)
            r[:-1] = z / z.mean()
        priority = (l.repeat(3)+1.e-10) * (r[y.ravel()]+.02)
        score = np.bincount(wanted[:n].ravel(), weights=priority, minlength=len(pool))
        score *= weight[:len(pool)]
        k = min(max(int(.183*n), 8), min(g for g in goals if g > n)-n, np.count_nonzero(score))
        require(k > 0)
        additions = np.argpartition(score, -k)[-k:]
        require(score[additions].min() > 0)
        for k in additions:
            install(int(k))


def live_graph():
    masks, adj = discover(1830000)
    audit(masks, adj)
    del masks
    # Delete unreachable states, then discard states whose recursion
    # necessarily terminates. Retain all original slots in each live row.
    reach = np.zeros(len(adj)+1, bool)
    reach[0] = True
    while True:
        old = reach.sum()
        reach[adj[reach[:-1]]] = True
        reach[-1] = False
        if reach.sum() == old:
            break
    live = reach
    while True:
        new = np.any(live[adj], axis=1) & live[:-1]
        if np.array_equal(new, live[:-1]):
            break
        live[:-1] = new
    require(live[0])
    rows = np.flatnonzero(live[:-1])
    deg = (adj[rows] >= 0).sum(axis=1)
    perm = np.argsort(deg, kind="stable")
    rows = rows[perm]
    labels = np.full(len(adj)+1, len(rows), np.int32)
    labels[rows] = np.arange(len(rows))
    return [(int((deg < d).sum()), labels[adj[rows[deg[perm] == d], :d]])
            for d in (1, 2, 3)]

knots = 144
scale = 1 << 25
margin = 64
cap = 1 << 35


def propose(groups, lam):
    """Estimate a potential for each live state. The proof uses
    verify(), which checks the resulting integers from scratch.
    """
    K = knots // 3
    require(K*3 == knots)

    def fixed_data(d, dtype):
        def p(x):
            return -np.expm1(-h*x)

        def s(x):
            return np.log(lam/np.expm1(h*x)) / h

        first = floor(log1p(lam / (1+lam)**d) / h)
        a = np.arange(first, K)
        m = a + .5
        pm = p(m)
        qm = pm*s(m)
        dp = h*(1-pm)
        dq = dp*s(m) - 1
        k = np.minimum(s(m).astype(np.int32), K*d - 1)
        pl, pr = pm - .5*dp, pm + .5*dp
        ql, qr = qm - .5*dq, qm + .5*dq
        bounds = [pl, pr, ql-pl*k, qr-pr*k, p(a)*s(a)-pl*k, p(a+1)*s(a+1)-pr*k]
        return first, k, [x.astype(dtype) for x in bounds]

    n = sum(len(y) for _, y in groups)
    C = np.ones((n+1, K), np.float32)/K
    C[-1] = 0
    # Start with a coarser grid. On refinement split each linear piece
    # into three equal parts, with the same total change in potential.
    for target, dtype, rounds in [(K, np.float32, 30),
                                  (knots, np.float32, 19)]:
        if target != K:
            C = np.repeat(C, 3, axis=1)
            C /= 3
            K = target
        h = log1p(float(lam)) / K
        C = C.astype(dtype, copy=False)
        tables = [fixed_data(d, dtype) for d in (1, 2, 3)]
        positions = np.arange(1, K+1, dtype=dtype)
        for _ in range(rounds):
            V = C if K == knots else np.empty_like(C)
            V[-1] = 0
            norm = 0
            for (base, children), (first, k, data) in zip(groups, tables):
                pl, pr, ql, qr, zl, zr = data
                for j in range(0, len(children), 144):
                    ids = children[j:j+144]
                    g = C[ids].reshape(len(ids), -1)
                    g.sort(axis=1)
                    g = g[:, ::-1]
                    b = g[:, k].copy()
                    value = g.cumsum(axis=1)[:, k] - b
                    a = value*pl + b*np.where(b < 0, zl, ql)
                    z = value*pr + b*np.where(b < 0, zr, qr)
                    w = np.zeros((len(ids), K+1), dtype=dtype)
                    w[:, first:-1] = a
                    right = w[:, first+1:]
                    np.maximum(right, z, out=right)
                    norm = max(norm, w.max())
                    # Make the ratios to the knot positions nonincreasing,
                    # then sort the resulting slopes to enforce concavity.
                    y = w[:, 1:]
                    y /= positions
                    np.maximum.accumulate(y[:, ::-1], axis=1, out=y[:, ::-1])
                    y *= positions
                    slopes = np.diff(w, axis=1)
                    slopes.sort(axis=1)
                    dest = V[base+j:base+j+len(ids)]
                    if K == knots:
                        # Relax the fine grid in place. Incoming slots read
                        # only estimates, never the proof of contraction.
                        dest *= .15
                        dest += slopes[:, ::-1] * .85
                    else:
                        dest[:] = slopes[:, ::-1]
            if K == knots:
                continue
            V /= norm
            # A small fraction of the preceding iterate suppresses
            # alternate-step oscillations. Only the certificate is trusted.
            C *= .085
            V *= .915
            V += C
            C = V
            del V
    C *= 2**34
    np.rint(C, out=C)
    return C


def as_integers(C, n, ids):
    # Recreate the same integer slopes anywhere the row occurs.
    rows = C[ids].astype(np.int64)
    # Small lifts protect tiny proposed endpoint values from cancellation.
    rows[..., 0] += (ids < n) * 500
    rows += (ids < n)[..., None] * 18
    return rows


# Exact bounds for the supporting lines
def series(t):
    require(0 <= t <= R(1, 3))
    total = R(0)
    v = t
    for i in range(19):
        total += 2*v / (2*i+1)
        v *= t*t
    return total, total + 2*v/(39*(1-t*t))


log2lo, log2hi = series(R(1, 3))


def lg(x):
    require(type(x) is R and x > 0)
    n = 0
    while x > 2:
        n += 1
        x /= 2
    while x < 1:
        n -= 1
        x *= 2
    a, b = series((x-1)/(x+1))
    return a + min(n*log2lo, n*log2hi), b + max(n*log2lo, n*log2hi)


def supports(lam):
    """Rational certificates for tangents to P,Q and chords of Q."""
    K = knots
    h, u = (a/K for a in lg(1+lam))
    B = 1 << 46

    @lru_cache(None)
    def point(z):
        # z is a doubled knot coordinate.
        require(0 < z <= 2*K)
        m = round(B * exp(-log1p(float(lam))*z/(2*K)))
        lo, hi = R(m-8, B), R(m+8, B)
        v = (1+lam)**z
        require(0 < lo and hi < 1 and lo**(2*K)*v <= 1 <= hi**(2*K)*v)
        pl, pu = 1-hi, 1-lo
        sl = max(R(0), lg(lam*lo/pu)[0] / u)
        su = max(R(0), lg(lam*hi/pl)[1] / h)
        return pl, pu, sl, su

    def constants(j, d):
        p, q, s, t = point(2*j+1)
        k = max(0, min(K*d - 1, floor((s+t)/2)))
        plo = h*(1-q)
        phi = u*(1-p)
        qlo, qhi = plo*s - 1, phi*t - 1
        row = [k]
        for side in (-1, 1):
            high = q + (phi if side > 0 else -plo)/2
            low = p + (plo if side > 0 else -phi)/2
            qh = q*t + (qhi if side > 0 else -qlo)/2
            pl, _, sl, _ = point(2*j+1+side)
            row.extend([ceil(high*scale), ceil((qh - low*k)*scale),
                        floor((pl*sl - high*k)*scale)])
        return row

    result = []
    for d in (1, 2, 3):
        first = floor(lg(1 + lam/(1+lam)**d)[0] / u)
        require(1 <= first < K)
        rows = [constants(j, d) for j in range(first, K)]
        for row in rows:
            require(0 <= row[0] < K*d)
            require(all(abs(a) <= 3*scale for a in row[1:]))
            require(all(0 <= row[j] <= scale for j in (1, 4)))
        result.append((first, *np.array(rows, np.int64).T))
    return result


def rescale_rows(groups, h):
    """Find and verify positive integer multipliers for entire rows."""
    target = scale - margin
    require(0 < target < scale and scale <= 1 << 25)
    require(h.dtype == np.int64 and h.min() >= 1 and h.max() <= 2*scale)
    u = np.full(len(h)+1, 1 << 30, dtype=np.int64)
    u[-1] = 0
    child = np.empty_like(h)
    for _ in range(80):
        # p is at most 2^26 * 2^34 = 2^60, target <= 2^25.
        require(u.max() <= 1 << 34)
        for start, ids in groups:
            dest = child[start:start+len(ids)]
            dest[:] = u[ids[:, 0]]
            for j in range(1, ids.shape[1]):
                np.maximum(dest, u[ids[:, j]], out=dest)
        p = h * child
        if np.all(p <= target * u[:-1]):
            return
        np.maximum(u[:-1], (p + target - 1) // target, out=u[:-1])
    raise ArithmeticError("row multipliers did not certify contraction")


def verify(groups, C, lam):
    """Strict contraction for every state and every admissible message."""
    n = sum(len(t) for _, t in groups)
    require(C.shape == (n+1, knots) and C.dtype == np.float32)
    require(not C[-1].any())
    require(np.isfinite(C).all() and C.min() >= -cap and C.max() <= cap)
    for i in range(0, n, 2048):
        rows = as_integers(C, n, np.arange(i, min(i+2048, n)))
        require(rows.min() >= -cap and rows.max() <= cap)
        require(np.all(rows[:, 1:] <= rows[:, :-1]))
        v = rows.cumsum(axis=1)
        require(v.min() > 0 and v.max() <= cap)
    h = np.zeros(n, dtype=np.int64)
    for (base, children), data in zip(groups, supports(lam)):
        first, k, p1, a1, b1, p2, a2, b2 = data
        for j in range(0, len(children), 160):
            ids = children[j:j+160]
            g = as_integers(C, n, ids).reshape(len(ids), -1)
            g.sort(axis=1)
            g = g[:, ::-1]
            slope = g[:, k]
            m = g.cumsum(axis=1)[:, k] - slope
            v = as_integers(C, n, np.arange(base+j, base+j+len(ids))).cumsum(axis=1)
            neg = slope < 0
            # Denominators are positive. One plus the floor gives a strict
            # upper bound at the endpoint, including an exact integer ratio.
            left = (p1*m + np.where(neg, b1, a1)*slope) // v[:, first-1:-1]
            right = (p2*m + np.where(neg, b2, a2)*slope) // v[:, first:]
            h[base+j:base+j+len(ids)] = 1 + np.maximum(
                0, np.maximum(left.max(axis=1), right.max(axis=1)))
    rescale_rows(groups, h)

def lower_bound(lam):
    groups = live_graph()
    C = propose(groups, float(lam))
    verify(groups, C, lam)

if __name__ == "__main__":
    endpoint = R("2.824")
    lower_bound(endpoint)
    print(json.dumps({"interval": [str(endpoint), "5.3506"]}))


"""Hard-core model on the square lattice. See README.md for the two
reductions to finite inequalities and the error analysis.
"""
import json
from fractions import Fraction as R
from functools import lru_cache
from math import ceil, exp, floor, isqrt, log1p
import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


# The x axis points forward. The three possible moves, in order, are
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


def successor(mask, j):
    # Delete the current vertex and every earlier sibling.
    z = mask | center
    for earlier in moves[:j]:
        z |= earlier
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
def layers(z):
    reached = center
    seen = 0
    for r in range(1, radius+1):
        nbr = (reached << 1) | (reached >> 1) | (reached << side) | (reached >> side)
        if nbr & z & ~seen:
            seen |= nbr & z
            yield r, min(seen, permute(seen, reflect))
            if seen == z:
                return
        reached |= nbr & ~z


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
        z = successor(masks[i], j)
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
             80000, 120000, 180000, 250000, 350000, count]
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
            return masks, adj
        old = n
        y = adj[:n]
        l, r = np.ones(n), np.ones(n+1)
        r[-1] = 0
        to = y.ravel()+1
        for _ in range(28):
            l = np.bincount(to, weights=l.repeat(3), minlength=n+1)[1:]
            l /= l.sum()
            z = r[y].sum(axis=1)
            r[:-1] = z / z.mean()
        priority = (l.repeat(3)+1.e-10) * (r[y.ravel()]+.02)
        score = np.bincount(wanted[:n].ravel(), weights=priority, minlength=len(pool))
        score *= weight[:len(pool)]
        k = min(max(int(.15*n), 8), min(g for g in goals if g > n)-n, np.count_nonzero(score))
        require(k > 0)
        additions = np.argpartition(score, -k)[-k:]
        require(score[additions].min() > 0)
        for k in additions:
            install(int(k))


def live_graph():
    masks, adj = discover(560000)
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

knots = 100
scale = 1 << 25
cap = 1 << 35


def propose(groups, lam):
    """Estimate a potential for each live state. The proof uses
    verify(), which checks the resulting integers from scratch.
    """
    K = knots
    h = log1p(float(lam)) / K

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
    for dtype, rounds in [(np.float32, 62), (np.float64, 4)]:
        C = C.astype(dtype, copy=False)
        tables = [fixed_data(d, dtype) for d in (1, 2, 3)]
        positions = np.arange(1, K+1, dtype=dtype)
        for _ in range(rounds):
            V = np.zeros_like(C)
            norm = 0
            for (base, children), (first, k, data) in zip(groups, tables):
                pl, pr, ql, qr, zl, zr = data
                for j in range(0, len(children), 576):
                    ids = children[j:j+576]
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
                    V[base+j:base+j+len(ids)] = slopes[:, ::-1]
            V /= norm
            C = V
    C *= 2**34
    np.rint(C, out=C)
    result = C.astype(np.int64)
    result[:-1, 0] += 500
    return result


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


def verify(groups, C, lam):
    """Strict contraction for every state and every admissible message."""
    n = sum(len(t) for _, t in groups)
    require(C.shape == (n+1, knots) and C.dtype == np.int64)
    require(not C[-1].any())
    for i in range(0, n, 2048):
        rows = C[i:min(i+2048, n)]
        require(rows.min() >= -cap and rows.max() <= cap)
        require(np.all(rows[:, 1:] <= rows[:, :-1]))
        v = rows.cumsum(axis=1)
        require(v.min() > 0 and v.max() <= cap)
    for (base, children), data in zip(groups, supports(lam)):
        first, k, p1, a1, b1, p2, a2, b2 = data
        for j in range(0, len(children), 768):
            ids = children[j:j+768]
            # Sorted slopes give the exact maximum at fixed child sum.
            g = C[ids].reshape(len(ids), -1)
            g.sort(axis=1)
            g = g[:, ::-1]
            slope = g[:, k]
            m = g.cumsum(axis=1)[:, k] - slope
            v = C[base+j:base+j+len(ids)].cumsum(axis=1)
            neg = slope < 0
            require(np.all(p1*m + np.where(neg, b1, a1)*slope < v[:, first-1:-1]*scale))
            require(np.all(p2*m + np.where(neg, b2, a2)*slope < v[:, first:]*scale))


def lower_bound(lam):
    groups = live_graph()
    C = propose(groups, float(lam))
    verify(groups, C, lam)



# Non-uniqueness. Walk on the grid of odd sites, with A cells
# (interior even sites) on the left. V, S, C are encoded by 0, 1, 2.

P_MAX = 23
N_MAX = 19


def automaton(words):
    """Prefix trie with suffix links. A transition to -1 is forbidden."""
    trie = [[0, 0, 0]]
    for s in words:
        v = 0
        for c in s[:-1]:
            u = trie[v][c]
            if u == 0:
                u = len(trie)
                trie[v][c] = u
                trie.append([0, 0, 0])
            require(u > 0)
            v = u
        require(not trie[v][s[-1]])
        trie[v][s[-1]] = -1
    suffix = [0]*len(trie)
    queue = [0]
    for v in queue:
        for c, u in enumerate(trie[v]):
            f = trie[suffix[v]][c] if v else 0
            if u > 0:
                require(f >= 0)
                suffix[u] = f
                queue.append(u)
            elif not u:
                trie[v][c] = f
    require(len(queue) == len(trie))
    return trie


W = 33


def squarebit(x, y):
    require(-15 <= x <= 15 and -15 <= y <= 15)
    return 1 << (x+16+(y+16)*W)


BOX = sum(squarebit(x, y) for y in range(-13, 14) for x in range(-13, 14))


def enclose(obstacles):
    # Start with every site outside BOX accessible. At each step
    # a non-obstacle becomes accessible from any accessible king neighbour.
    f = BOX
    obstacles &= BOX
    while True:
        t = f & (f >> 1) & (f << 1)
        z = obstacles | (t & (t >> W) & (t << W))
        if z == f:
            return z
        f = z


def impossible(a, b, pos):
    if a & b:
        return True
    # Every A cell touches an interior corner. No such corner touches B.
    block = b | (b << 1)
    block |= block << W
    c = block & (block >> 1)
    if a & c & (c >> W):
        return True
    # Either obstruction suffices. Use the accumulated turn to decide
    # which test to spend time on.
    if pos:
        f = enclose(block)
        c = f & (f >> 1)
        return bool(a & c & (c >> W))
    return bool(b & enclose(a))


# Search only at selected displacements of the last turn from the
# first, indexed by signed total turn in quarter-turns. These are
# search parameters. No completeness of this list is needed.
targets = {
    2: [(0, 1)],
    3: [(-2, 1), (-1, 2)],
    4: [(-3, -1), (-3, 0), (-3, 1), (-2, -2), (-2, 2)],
    5: [(0, -3), (-3, 0), (-2, -2), (-1, -3), (-3, -1)],
    6: [(0, -3), (1, -3), (-1, -3), (2, -2), (-2, -2), (3, -1), (-3, -1)],
    -3: [(0, -1), (-1, 0), (1, -1), (-1, 1)],
    -4: [(-1, -2), (-1, 2), (-2, 0), (-1, -1), (-1, 1), (-1, 0), (0, -2), (0, 2)],
    -5: [(-2, 1), (-1, 2), (-1, 1), (-2, -1), (1, 2), (-2, 0), (0, 2), (-1, -2), (2, 1)],
    -6: [(-1, 2), (1, 2), (0, 2), (-2, 1), (2, 1)],
    -7: [(1, 2), (2, 1)]
}
dx = (1, 0, -1, 0)
dy = (0, 1, 0, -1)
# A cell is labelled by its lower left corner.
left = ((0, 0), (-1, 0), (-1, -1), (0, -1))
right = ((0, -1), (0, 0), (-1, 0), (-1, -1))


def generate():
    neg = True

    @lru_cache(None)
    def branches(h, x, y, k):
        # h letters still to use, facing in direction k modulo 4.
        if abs(x)+abs(y) > h+3 or (not neg and k+(h+1)//2 < 2):
            return ()
        result = []
        for c in (0, 1, 2):
            r = k+1-c
            d = r % 4
            if h == 1:
                if (r < 0 and not neg) or (x, y) not in targets.get(r, ()):
                    continue
                more = (r > 0, x == -1 and y == 0 and d == 0)
            else:
                more = branches(h-1, x+dx[d], y+dy[d], r)
                if not more:
                    continue
            u, v = left[d]
            a = squarebit(x+u, y+v)
            u, v = right[d]
            b = squarebit(x+u, y+v)
            if c == 2:
                # The third A cell at a concave turn.
                u, v = left[k % 4]
                a |= squarebit(x+u, y+v)
            result.append((c, a, b, more))
        return result

    def visit(i, p, q, a, b):
        # One prefix with forced cells a,b and automaton state q.
        for c, u, v, more in p:
            t = g[q][c]
            if t < 0:
                continue
            if i == n-1 and c < word[0]:
                continue
            word[i] = c
            if i < n-1:
                visit(i+1, more, t, a | u, b | v)
            else:
                s = bytes(word)
                rev = s[::-1]
                if rev < s:
                    continue
                pos, repeat = more
                if repeat or impossible(a | u, b | v, pos):
                    bans.append(s)
                    if rev > s:
                        bans.append(rev)

    bans = []
    for n in range(2, P_MAX+1):
        if n == N_MAX+1:
            neg = False
            branches.cache_clear()
        word = bytearray(n)
        g = automaton(bans)
        visit(0, branches(n, 0, 0, 0), 0, squarebit(-1, 0), squarebit(-1, -1))
        del g
    branches.cache_clear()
    return bans


Q = 1 << 23


def price(g, lam, tilt, z):
    # Modes 0..6: neutral, lone V, VC, other C, VS (except VSVS),
    # VSV, VSVS. Check that the trie already remembers this information.
    n = len(g)
    require(n < 2**31)
    mem = bytearray([7])*n
    mem[0] = 0
    queue = [0]
    tag = [(1, 0, 3), (1, 4, 2), (1, 0, 3), (1, 0, 3),
           (5, 0, 3), (1, 6, 2), (5, 0, 3)]
    for i in queue:
        for j, k in zip(g[i], tag[mem[i]]):
            if j < 0:
                continue
            if mem[j] == 7:
                mem[j] = k
                queue.append(j)
            require(mem[j] == k)
    require(len(queue) == n)
    del queue
    to = np.array(g, dtype=np.int32, order='C')
    require(to.min() >= -1 and to.max() < n)
    t = lam/(1+lam)
    weights = []
    # Doubled charges on V and S in each mode. C carries zero.
    for p, r in ((0, 0), (0, 0), (1, 2), (2, 2), (2, 0), (0, 0), (0, 0)):
        row = []
        for a, b in zip((p, r, 0), (tilt, 1, 1/tilt)):
            s = t**a*(b/z)**2/(1+lam)
            w = isqrt(int(s*Q**2))+1
            require(0 < w <= Q and w*w >= s*Q**2)
            row.append(w)
        weights.append(row)
    return to, np.array(weights, dtype=np.int64)[np.frombuffer(mem, dtype=np.uint8)]


def block_test(g, w):
    n = len(g)
    x = np.full(n+1, 1 << 34, np.int64)
    x[-1] = 0
    for i in range(1, 73):
        require(x.max() < 1 << 38 and x.min() >= 0)
        v = w[:, 0]*x[g[:, 0]]
        v += w[:, 1]*x[g[:, 1]]
        v += w[:, 2]*x[g[:, 2]]
        v += Q-1
        x[:-1] = v >> 23
        if i == 64:
            prev = x.copy()
    require(np.all(x <= prev))
    return int(prev[0])


def upper_bound(lam):
    tilt, z = R(153, 100), R(19999, 20000)
    t = lam/(1+lam)
    words = generate()
    require(len(words) == 1614115)
    g = automaton(words)
    del words
    require(len(g) == 3843828)
    to, weight = price(g, lam, tilt, z)
    del g
    root = block_test(to, weight)
    require(root == 28632341542)
    # Explicit bound on the contour sum from length L onwards.
    factor = 36*(1+lam)*tilt**(-4)*t**(-4)*3**7*root / (1 << 34)
    k = ceil(z/(1-z))
    require(k*(1/z-1) >= 1)
    r = 96
    L = r*k
    require(L > max(64, P_MAX+1))
    tail = (L**2*(1-z)**2 + 2*L*z*(1-z) + z*(1+z))/(1-z)**3
    require(factor*tail / (1 << r) < R(1, 4))


if __name__ == "__main__":
    lo, hi = R(14, 5), R(116, 25)
    lower_bound(lo)
    upper_bound(hi)
    print(json.dumps({"interval": [str(lo), str(hi)]}))

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product


# Upper bound.  Arcs in lexicographic order, first arc in the low bit.
# Each row fixes the four arcs with tail 1 or 2.  Column bits encode 01, 02.
MILLION = 10**6
ARC_LAW = {
    0: (126933, 83786, 83786, 0),
    2: (1815, 0, 0, 1629),
    3: (58056, 12931, 27359, 36354),
    5: (111145, 23555, 23555, 97337),
    8: (1815, 0, 0, 1629),
    10: (56572, 12600, 12600, 49484),
    12: (58056, 27359, 12931, 36354),
    15: (18257, 12051, 12051, 0),
}


def closure(seed, arcs):
    reached = seed
    for _ in range(3):
        for i, j in arcs:
            if reached & (1 << i):
                reached |= 1 << j
    return reached


def compare_laws(empty, pair, full, h, b):
    edges = list(permutations(range(3), 2))
    partitions = [(empty, []), (full, edges)]
    for i, j in edges:
        if i < j:
            partitions.append((pair, [(i, j), (j, i)]))
    assert min(empty, pair, full) > 0 and full > empty
    assert empty + 3*pair + full == 1
    directed = []
    for row, weights in ARC_LAW.items():
        assert 0 <= row < 16 and len(weights) == 4 and min(weights) >= 0
        for mask, w in enumerate(weights):
            code = 4*row + mask
            arcs = [arc for i, arc in enumerate(edges) if (code >> i) & 1]
            directed.append((F(w, MILLION), arcs))
        for mask, bound in [(1, h), (2, h), (3, b)]:
            closed = sum(w for j, w in enumerate(weights) if j & mask == 0)
            assert closed >= bound * sum(weights)
    assert sum(w for w, _ in directed) == 1
    for seed in range(8):
        def law(distribution):
            out = Counter()
            for w, arcs in distribution:
                out[closure(seed, arcs)] += w
            return out
        assert law(partitions) == law(directed)


def duplicate_gain(p, t, u):
    # Independent forward and backward runs on a line. Five already
    # supplies both duplicates, so lump the whole geometric tail there.
    q = 1-p
    runs = [q*p**i for i in range(5)] + [p**5]
    assert sum(runs) == 1
    prob = Counter()
    gain = F(0)
    for r, s in product(range(6), repeat=2):
        ny = (r+2)//3 + (s+1)//3
        nz = (r+1)//3 + (s+2)//3
        w = runs[r]*runs[s]
        prob[ny > 0, nz > 0] += w
        if ny and nz:
            gain += w*(1-q**(t*(ny >= 2) + u*(nz >= 2)))
    assert prob[False, False] == q*q
    assert prob[False, True] == prob[True, False] == p*q*q
    return gain


def upper_bound():
    p = F(6869, 20000)
    q = 1-p
    a, d = F(432649, MILLION), F(134700, MILLION)
    empty = a-d
    full = 1-empty-3*d
    h, b = F(527, 1000), F(431, 1000)
    compare_laws(empty, d, full, h, b)
    assert a >= q*q >= b >= h*h and q >= h > 0
    ymin = [F(1), h, h*h, b*h, b*b]
    margins = []
    for t, u in product(range(5), repeat=2):
        # The two degree-four exterior lists have one common neighbour.
        if abs(t-u) == 4:
            continue
        for m in (1, 2):
            diff_none = (a-q*q) * q**(2*m-2)
            diff_one = (d + empty*(1-q**(m-1))) * q**(m-1)
            diff_one -= (1-q**m)*q**(m+1)
            assert diff_one <= 0 <= diff_none
            if m == 1:
                gain = duplicate_gain(p, t, u)
            else:
                gain = (1-q*q)**2 - (p*p*q**t + 2*p*q)*(p*p*q**u + 2*p*q)
            assert gain >= 0
            for x, z in product([1, 1/ymin[t]], [1, 1/ymin[u]]):
                margin = diff_none*(x*z-1) + diff_one*(x+z-2) + gain
                assert margin >= 0
                if t + u:
                    margins.append(margin)
    assert len(margins) == 22*2*4 and min(margins) > F(95, 10**6)
    return p


# Lower bound. Prices are integer millionths of a natural logarithm.
import numpy as np


P = F(229, 1000)
Q = 1-P
SPAN = 7
CHORD = 15
BASE = 11
ALL_LIMIT = 99500
TRIPLE_LIMIT = 30500
SCALE = 1 << 28
PAIR_GUARDS = {2: (4, 5), 4: (6, 1), 6: (4, 1), 8: (2, 1),
               10: (1, 1), 12: (0, 0), 14: (0, 0)}
TRIPLE_GUARDS = {3: (5, 3), 5: (3, 3), 7: (3, 1)}
STEP = np.array([1, -1, 64, -64, 4096, -4096], np.int32)
MOVES = np.array([0, 2, 3, 4, 5], np.int32)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def price(d, singles, doubles):
    # log(1 + x) bounded below by the even alternating sum.
    x = P**d * Q**singles * (1-P*P)**doubles / (1-P**d)
    assert 0 < x < 1
    return floor(MILLION * sum((-1)**(k+1) * x**k/k for k in range(1, 9)))


def prices():
    chord = floor(MILLION * sum(P**k/k for k in range(1, 25)))
    assert chord >= 2*(ALL_LIMIT+TRIPLE_LIMIT)
    delta = ceil(MILLION * P**5/(1-P**3))
    # A true two-arc shortcut with gap >=16 pays for at most 3x3
    # outstanding intersections of triples at its centre.
    for r in range(5):
        old = min(12, 6*(4-r))
        assert price(2, 2*r, old) >= 9*delta

    tables, budgets = {}, {}
    for d, limit in [(2, ALL_LIMIT), (3, TRIPLE_LIMIT)]:
        tables[d] = np.array([[price(d, i, j) for j in range(13)]
                              for i in range(19)], dtype=np.int32)
        sums = [0]
        for k in range(12):
            val = tables[d][k, 0] if d == 2 else tables[d][0, k]
            sums.append(min(limit, sums[-1]+int(val)))
        assert sums[-1] == limit
        budgets[d] = np.array(sums, dtype=np.int32)
    return chord, delta, tables, budgets


COST_CHORD, CORRECTION, PRICE, BUDGET = prices()


def distance(x):
    # Signed base-64 digits, each coordinate in [-31,31].
    a = ((x+32) & 63)-32
    b = (((x+32*65) >> 6) & 63)-32
    c = (x+32*65) >> 12
    return abs(a)+abs(b)+abs(c)


def adjacent(x):
    ax = abs(x)
    return (ax == 1) | (ax == 64) | (ax == 4096)


def prefer(V, i, w):
    """+1 if w surely beats the actual next step, -1 if worse, else 0."""
    actual = V[i+1]
    aa, bb = abs(w-V[i]), abs(actual-V[i])
    value = np.zeros_like(aa)
    if i < 2:
        return value
    for k in range(min(i, 4), 0, -1):
        axis = abs(V[i-k+1]-V[i-k])
        value = np.where(axis == bb, 1, np.where(axis == aa, -1, value))
    value = np.where(aa == bb, 0, value)
    a, b = adjacent(w-V[i-2]), adjacent(actual-V[i-2])
    return np.where(a != b, np.where(b, 1, -1), value).astype(np.int32)


def neighbours(x, y):
    """Each common neighbour and its input row. All arrays are batched."""
    a = x[:, None]+STEP
    r, l = np.nonzero(adjacent(a-y[:, None]))
    return r, a[r, l]


def candidates(V, i, j, d):
    """Simple bypasses, excluding all vertices of the supplied window."""
    a = V[i][:, None]+STEP
    r, l = np.nonzero(distance(a-V[j][:, None]) == d-1)
    w = a[r, l]
    good = np.ones(len(r), bool)
    for k in range((i+1) % 2, len(V), 2):
        good &= w != V[k][r]
    if j-i == d:
        good &= prefer([x[r] for x in V[:i+2]], i, w) > 0
    r, w = r[good], w[good]
    if d == 2:
        return r, w, w
    pos, z = neighbours(w, V[j][r])
    r, w = r[pos], w[pos]
    good = np.ones(len(r), bool)
    for k in range(i % 2, len(V), 2):
        good &= z != V[k][r]
    return r[good], w[good], z[good]


def leg(V, i, j, w, z, reverse, d):
    """Earlier possible bypasses sharing the specified outer arc."""
    pairs, triples, shared = (np.zeros_like(w) for _ in range(3))
    a, step = (j, -1) if reverse else (i, 1)
    for gap in range(2, j-i, 2):
        k = a + gap*step
        hit = adjacent(V[k]-w)
        if gap == 2:
            hit &= prefer(V, min(k, a), w) >= 0
        pairs += hit
    for gap, (left, right) in TRIPLE_GUARDS.items():
        if gap > j-i:
            continue
        k = a + gap*step
        r, m = neighbours(w, V[k])
        if not len(r):
            continue
        good = np.ones(len(m), bool)
        start, stop = min(a, k), max(a, k)
        for t in range(max(0, start-left), min(len(V), stop+right+1)):
            if (t-a) % 2 == 0:
                good &= m != V[t][r]
        if gap == 3:
            if reverse:
                good &= prefer([v[r] for v in V[:k+2]], k, m) >= 0
            else:
                good &= prefer(V, a, w)[r] >= 0
        same_middle = (m == z[r]) if d == 3 else np.zeros(len(m), bool)
        if gap == j-i:
            # Remove the current triple. At equal span prefer the most
            # recent axis within [i,j] for the differing radial direction.
            good &= ~same_middle
            aa, bb = abs(m-V[k][r]), abs(z[r]-V[k][r])
            worse = np.zeros(len(m), bool)
            for s in range(i, j):
                axis = abs(V[s+1]-V[s])[r]
                worse = np.where(axis == aa, False, np.where(axis == bb, True, worse))
            good &= ~worse
        np.add.at(triples, r[good], 1)
        np.add.at(shared, r[good & same_middle], 1)
    return pairs, triples, shared


def charge(V, i, j, d):
    rows, w, z = candidates(V, i, j, d)
    out = np.zeros_like(V[0])
    if not len(rows):
        return out
    X = [x[rows] for x in V]
    m, n, a = leg(X, i, j, w, z, False, d)
    r, t, b = leg(X, i, j, z, w, True, d)
    assert np.all((a <= n) & (b <= t))
    val = PRICE[d][m+r+a+b, n+t-a-b]
    for u, v in [(m, n), (r, t)]:
        # Keep the cumulative charge of every leg within both limits.
        h = u if d == 2 else v
        val = np.minimum(val, BUDGET[d][h+1]-BUDGET[d][h])
        room = ALL_LIMIT - BUDGET[2][u] - BUDGET[3][v]
        val = np.minimum(val, np.maximum(room, 0))
    np.add.at(out, rows, val)
    return out


def chords(V):
    """Chord cost minus refunds for shorter intervals inside this chord."""
    n = len(V)-1
    result = np.zeros_like(V[0])
    rows = np.flatnonzero(adjacent(V[0]-V[-1]))
    if not len(rows):
        return result
    X = [x[rows] for x in V]
    cost = np.full(len(rows), COST_CHORD, np.int32)
    for rev, Y in enumerate([X, X[::-1]]):
        # A provisional shortcut uses Y[n] as the internal vertex next
        # to Y[0]. It cannot have seen Y[n] in its guard.
        pairs = np.zeros_like(cost)
        triples = np.zeros_like(cost)
        for g, guards in PAIR_GUARDS.items():
            if n-g <= guards[0 if rev else 1]:
                continue
            possible = adjacent(Y[n]-Y[g])
            if g == 2 and rev:
                possible &= prefer(X, n-g, Y[n]) >= 0
            pairs += possible
        for g, guards in TRIPLE_GUARDS.items():
            guard = guards[0 if rev else 1]
            if n-g <= guard:
                continue
            r, u = neighbours(Y[n], Y[g])
            good = np.ones(len(r), bool)
            for k in range(0, g+guard+1, 2):
                good &= u != Y[k][r]
            if g == 3 and rev:
                good &= prefer([v[r] for v in X[:n-g+2]], n-g, u) >= 0
            np.add.at(triples, r[good], 1)
        cost -= np.minimum(ALL_LIMIT, BUDGET[2][pairs]+BUDGET[3][triples])
    # Reserve both reverse radial budgets when the other end of the
    # provisional interval may be more than 14 steps from this chord.
    if n > 7:
        cost -= 2*TRIPLE_LIMIT
    assert np.all(cost >= 0)
    result[rows] = cost
    return result


def reverse_refunds(V):
    """Triples using one of the reverse legs of a chord of gap <=7."""
    n = len(V)-1
    rows, u = neighbours(V[0], V[n])
    X = [x[rows] for x in V]
    out = np.zeros_like(V[0])
    for g, (left, right) in TRIPLE_GUARDS.items():
        for Y, guard in [(X, right), (X[::-1], left)]:
            if not guard < n-g <= 7:
                continue
            good = adjacent(Y[n]-Y[g])
            for k in range(1, g+guard+1, 2):
                good &= u != Y[k]
            np.add.at(out, rows[good], BUDGET[3][1])
    return out


def nearby(V):
    """Two genuine triples with a common middle arc and union span <=13."""
    n = len(V)-1
    rows, w, z = candidates(V, 0, n, 3)
    count = np.zeros_like(V[0])
    if not len(rows):
        return count
    X = [x[rows] for x in V]
    pairs = np.zeros_like(w)
    for k in range(n-3, 1, -2):
        if n-k > SPAN:
            break
        possible = adjacent(X[k]-w)
        if n-k == 3:
            possible &= prefer(X, k, w) >= 0
        for j in range(3, min(k+3, SPAN, n-2)+1, 2):
            pairs += possible & adjacent(X[j]-z)
    np.add.at(count, rows, pairs)
    return count*CORRECTION


def distant(V):
    """Union span >=15 and source separation g in {8,10,12,14}."""
    g = len(V)-1
    count = np.zeros_like(V[0])
    rows, w = neighbours(V[0], V[g])
    good = np.ones(len(w), bool)
    for k in range(1, g, 2):
        good &= w != V[k][rows]
    rows, w = rows[good], w[good]
    if not len(w):
        return count
    X = [x[rows] for x in V]
    z = w[:, None]+STEP
    valid = np.ones_like(z, dtype=bool)
    for k in range(0, g+1, 2):
        valid &= z != X[k][:, None]
    seen = np.zeros_like(z)
    possible = np.zeros_like(w)
    for j in TRIPLE_GUARDS:
        via = adjacent(z-X[j][:, None])
        seen += via
        possible += np.any(via & valid, axis=1)
    later = sum(g+t >= 15 for t in TRIPLE_GUARDS)
    multi = np.sum(seen*np.minimum(later, 5-seen)*valid, axis=1)
    np.add.at(count, rows, np.minimum(possible*later, multi).astype(np.int32))
    return count*CORRECTION


def incremental_cost(n, V):
    """Contributions using this full window of n steps, charged at its end."""
    out = np.zeros_like(V[0])
    for d, rules in [(2, PAIR_GUARDS), (3, TRIPLE_GUARDS)]:
        for gap, (left, right) in rules.items():
            if left+gap+right == n:
                out += charge(V, left, n-right, d)
    if n % 2:
        out += chords(V)
        if 5 <= n <= 13:
            out -= nearby(V)
    elif n >= 6:
        out -= reverse_refunds(V)
        if n >= 8:
            out -= distant(V)
    return out


def recoding_table():
    # The canonical basis scans the word from newest to oldest. A fresh
    # last step selects and possibly reverses the new first coordinate.
    tab = np.arange(4096, dtype=np.uint64)
    out = []
    for s in map(int, MOVES):
        block = 0
        for k in range(0, 12, 3):
            old = (tab >> k) & 7
            shifted = np.where(old//2 == s//2, (old ^ s) & 1,
                               np.where(old//2 < s//2, old+2, old))
            block = block + (shifted << k)
        out.append(block)
    return np.array(out, dtype=np.uint64)


def extend(w, j, length, recode):
    new = np.zeros_like(w)
    for k in range(0, 3*length, 12):
        new |= recode[j, (w >> k) & 4095] << k
    # The newest direction is 0 and takes the low three bits.
    return (new & ((1 << (3*length))-1)) << 3


def walk(w, length):
    origin = np.zeros(len(w), dtype=np.int32)
    sites = [origin]
    used = np.zeros_like(origin)
    for k in range(3*length-3, -1, -3):
        s = ((w >> k) & 7).astype(np.int32)
        sites.append(sites[-1]+STEP[s])
        used = np.maximum(used, (s >> 1)+1)
    return sites, used


def transfer():
    # Row 0 kills invalid continuations. Row 1 is the one-step walk.
    size = 13498766
    chunk = 1 << 15
    dest = np.zeros((size, 5), np.int32)
    cost = np.zeros_like(dest)
    word = np.array([0], np.uint64)
    parent = np.array([0], np.int32)
    left, right = 1, 2
    recode = recoding_table()
    for length in range(1, CHORD+1):
        if length == BASE:
            first = left
        n = length+1
        words, parents = [], []
        end = right
        for t in range(left, right, chunk):
            stop = min(t+chunk, right)
            sl = slice(t, stop)
            w = word[t-left:stop-left]
            f = parent[t-left:stop-left]  # remove the oldest step
            sites, used = walk(w, length)
            dest[sl] = dest[f]
            cost[sl] = cost[f]
            land = sites[-1][:, None]+STEP[MOVES]
            dest[sl][land == 0] = 0
            active = (land != 0)
            if length > 1:
                active &= dest[sl] != 0
            if n > BASE:
                active &= distance(land) <= CHORD+2-n

            # Generate just one representative for steps on unused axes.
            canon = ((MOVES[None, :]//2 < used[:, None]) |
                     (MOVES[None, :] == 2*used[:, None]))
            i, j = np.nonzero(active & canon)
            if len(i) and n <= CHORD:
                V = [x[i] for x in sites]+[land[i, j]]
                cost[t+i, j] += incremental_cost(n, V)
                prev = dest[f[i], j]
                if n == 2:
                    prev[:] = 1
                else:
                    assert np.all((prev >= left) & (prev < right))
                words.append(extend(w[i], j, length, recode))
                parents.append(prev)
                assert end+len(i) <= size
                dest[t+i, j] = np.arange(end, end+len(i), dtype=np.int32)
                end += len(i)

            # These directions still contribute separately to the sum.
            for line in (cost, dest):
                seg = line[sl]
                for a in (1, 2):
                    ix = (used == a)
                    seg[ix, 2*a:] = seg[ix, 2*a-1, None]
        if n > CHORD:
            break
        word, parent = np.concatenate(words), np.concatenate(parents)
        del words, parents
        left, right = right, end
    assert right == size and first == 236747
    return first, dest, cost


def exp_upper(x):
    # Upper bound on exp(-x) on [-1,2].
    def series(y, n):
        value = F(1)
        for k in range(n, 0, -1):
            value = 1-y*value/k
        return value

    if x >= 0:
        return series(x, 18)
    den = series(-x, 17)
    assert den > 0
    return 1/den


def make_weights(cost):
    # Split c into 1000*h+l, l in [0,999]. Round each factor upwards.
    hi = np.array([ceil(SCALE*P*exp_upper(F(h, 1000)))
                   for h in range(-1000, 2001)], dtype=np.int64)
    lo = np.array([ceil(SCALE*exp_upper(F(l, MILLION)))
                   for l in range(1000)], dtype=np.int64)
    assert min(hi.min(), lo.min()) > 0 and max(hi.max(), lo.max()) <= SCALE
    assert -MILLION <= cost.min() and cost.max() <= 2*MILLION
    for t in range(0, len(cost), 1 << 17):
        b = cost[t:t+(1 << 17)]
        h, l = np.divmod(b, 1000)
        b[:] = (hi[h+1000]*lo[l]+SCALE-1)//SCALE


def lower_bound():
    first, dest, weight = transfer()
    make_weights(weight)
    # A positive integer vector is proposed by rounded sweeps. The actual
    # certificate is the final strict inequality on every active row.
    v = np.full(len(dest), 1 << 30, dtype=np.int64)
    v[:first] = 0
    u = v.copy()
    rows = 1 << 16
    for iteration in range(60):
        assert v[first:].min() > 0 and v.max() < (1 << 32)
        passed = True
        for t in range(first, len(dest), rows):
            sl = slice(t, t+rows)
            ids = dest[sl]
            if iteration == 0:
                assert np.all((ids == 0) | ((ids >= first) & (ids < len(dest))))
            total = (weight[sl]*v[ids]).sum(axis=1, dtype=np.int64)
            if not np.all(total < SCALE*v[sl]):
                passed = False
            u[sl] = 1 + total//SCALE
        if passed:
            return P
        u, v = v, u
    raise AssertionError("no strict contraction")


if __name__ == "__main__":
    import json
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    high = upper_bound()
    low = lower_bound()
    print(json.dumps({"interval": [str(low), str(high)]}))

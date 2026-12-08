"""Exact lower bound for the spin-1/2 kagome Heisenberg antiferromagnet.

A 16-site cluster operator h (a rational combination of products of disjoint
spin swaps) is checked to reproduce the lattice Hamiltonian per site when summed
over all lattice placements, and h - a*I is proved positive definite in exact
integer arithmetic.  Floating point only proposes Cholesky witnesses.
"""
import os
for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
              "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS",
              "GOTO_NUM_THREADS", "OMP_THREAD_LIMIT"):
    os.environ[_name] = "1"
os.environ["OMP_DYNAMIC"] = "FALSE"
import sys
sys.dont_write_bytecode = True
from collections import defaultdict
from fractions import Fraction
import itertools, json, math, time

import numpy as np

F53 = 1 << 53
I64 = 1 << 63
GRID = 58
NS = 16                      # sites of the cluster
HALF = NS // 2
STEPS = ((1, 0), (0, 1), (1, -1), (-1, 0), (0, -1), (-1, 1))
CELL = ((1, 0), (0, 1), (1, 1))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def magnitude(array):
    return max(abs(int(array.min(initial=0))), abs(int(array.max(initial=0))))


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])


def even(a):
    return a[0] % 2 == 0 and a[1] % 2 == 0


def site(a):
    # Kagome lattice: triangular lattice (axial coordinates) minus the sublattice (2Z)^2.
    return not even(a)


def nn(a, b):
    return site(a) and site(b) and sub(b, a) in STEPS


def point(p, k, t):
    # Reflection (x,y)->(y,x) if t, followed by k rotations (x,y)->(-y,x+y) by 60 degrees.
    if t:
        p = (p[1], p[0])
    for _ in range(k):
        p = (-p[1], p[0]+p[1])
    return p


def canon(word):
    return tuple(sorted(tuple(sorted(edge)) for edge in word))


def word_key(edges):
    # Representative of a word of lattice edges modulo translations in (2Z)^2.
    if not edges:
        return ()
    p = min(v for edge in edges for v in edge)
    shift = (-2*(p[0]//2), -2*(p[1]//2))
    require(add(p, shift) in ((0, 1), (1, 0), (1, 1)), "translation coset")
    return canon([(add(x, shift), add(y, shift)) for x, y in edges])


def geometry():
    ops = [(k, t) for t in range(2) for k in range(6)]
    # The twelve linear maps permute the six steps and preserve (2Z)^2: lattice isometries.
    for k, t in ops:
        require(sorted(point(d, k, t) for d in STEPS) == sorted(STEPS), "point operation")
        require(all(even(point(p, k, t)) for p in ((2, 0), (0, 2))) and
                all(site(point(p, k, t)) for p in CELL), "sublattice preserved")
    require(len({tuple(point(p, k, t) for p in ((1, 0), (0, 1))) for k, t in ops}) == 12,
            "twelve distinct point operations")
    hexagon = list(STEPS)
    require(all(site(p) for p in hexagon) and
            all(sum(nn(a, b) for b in hexagon) == 2 for a in hexagon), "hexagon")
    points = set(hexagon)
    for a, b in itertools.combinations(hexagon, 2):
        if nn(a, b):
            tip = [q for d in STEPS if nn(a, q := add(a, d)) and nn(b, q)]
            require(len(tip) == 1, "triangle on a hexagon edge")
            points.add(tip[0])
    require(len(points) == 12, "star")
    for tip in ((1, 1), (-1, -1)):
        require(tip in points, "tip")
        extra = [q for d in STEPS if site(q := add(tip, d)) and q not in points]
        require(len(extra) == 2 and nn(*extra), "outer triangle")
        points.update(extra)
    pts = sorted(points)
    require(len(pts) == NS, "cluster size")
    placements, stabilizer = [], []
    for k, t in ops:
        placed = [point(p, k, t) for p in pts]
        require(all(site(p) for p in placed), "placement on lattice sites")
        placements.append(placed)
        if set(placed) == points:
            stabilizer.append(tuple(pts.index(p) for p in placed))
    identity = tuple(range(NS))
    require(len(set(stabilizer)) == 4 and stabilizer[0] == identity, "cluster symmetries")
    a, b = stabilizer[1], stabilizer[2]
    group = [identity, a, b, compose(a, b)]
    require(set(group) == set(stabilizer) and
            all(compose(g, g) == identity for g in group) and
            compose(a, b) == compose(b, a), "elementary abelian group")
    bonds = {word_key(((p, add(p, d)),)) for p in CELL for d in STEPS if site(add(p, d))}
    require(len(bonds) == 6, "bonds per primitive cell")
    return pts, group, placements, bonds


def compose(g, h):
    return tuple(g[i] for i in h)


def operator(pts, group, placements, bonds, data, den, claim):
    # data lists integer numerators of orbit means of swap words, in per-site units:
    #   h = -1/2 + sum_(w,n) n/(den*|O(w)|) * sum_{v in O(w)} P_v .
    scale = 4*den
    require(den % 2 == 0, "denominator")
    weights = {(): -scale//2}
    for term, num in data:
        w = canon(term)
        ids = [i for edge in w for i in edge]
        require(1 <= len(w) <= 4 and all(len(edge) == 2 for edge in w) and
                all(type(i) == int and 0 <= i < NS for i in ids) and
                len(ids) == len(set(ids)) and type(num) == int, "word")
        orb = {canon((g[i], g[j]) for i, j in w) for g in group}
        require(4 % len(orb) == 0 and not set(weights).intersection(orb), "word orbit")
        for v in orb:
            weights[v] = num*(4//len(orb))
    for g in group:
        require(all(weights.get(canon((g[i], g[j]) for i, j in w)) == v
                    for w, v in weights.items()), "operator commutation")
    # Twelve placements per primitive cell of three sites:
    #   sum of the 12 copies of h  =  4 * (H per cell) = 2*sum_bonds P - 6.
    sums = defaultdict(int)
    for placement in placements:
        for w, val in weights.items():
            sums[word_key([(placement[i], placement[j]) for i, j in w])] += val
    target = {w: 2*scale for w in bonds}
    target[()] = -6*scale
    require({w: v for w, v in sums.items() if v} == target, "lattice identity")
    shifted = math.ceil(Fraction(claim)*scale)
    require(Fraction(shifted, scale) >= Fraction(claim), "endpoint rounding")
    weights[()] -= shifted
    return weights, scale, shifted


def image(x, g):
    y = np.zeros_like(x)
    for i, j in enumerate(g):
        y |= ((x >> i) & 1) << j
    return y


def mask_orbits(group):
    full = (1 << NS)-1
    all_masks = np.arange(full+1, dtype=np.int32)
    masks = all_masks[np.bitwise_count(all_masks) == HALF]
    require(len(masks) == math.comb(NS, HALF), "middle sector")
    spatial = np.array([image(masks, g) for g in group]).T
    # Column 2*k+f is the image under group[k] followed by f global spin flips.
    images = np.empty((len(masks), 8), dtype=np.int32)
    images[:, 0::2] = spatial
    images[:, 1::2] = full ^ spatial
    require(np.array_equal(images[:, 0], masks), "identity image")
    reps = images[np.min(images, axis=1) == masks]
    require(np.array_equal(np.unique(reps), masks), "mask orbit cover")
    return reps, len(masks)


def characters():
    # Elements are (k, f) with k = a-bit + 2*b-bit and f the spin flip; index 2*k+f.
    def product(i, j):
        return 2*((i >> 1) ^ (j >> 1)) + ((i ^ j) & 1)
    chars = []
    for sa, sb, sf in itertools.product((1, -1), repeat=3):
        chi = [(sa if (i >> 1) & 1 else 1)*(sb if (i >> 2) & 1 else 1)*(sf if i & 1 else 1)
               for i in range(8)]
        require(all(chi[product(i, j)] == chi[i]*chi[j] for i in range(8) for j in range(8)),
                "character")
        chars.append(chi)
    for i, c in enumerate(chars):
        for j, d in enumerate(chars):
            require(sum(x*y for x, y in zip(c, d)) == (8 if i == j else 0), "orthogonality")
    require([sum(c[i] for c in chars) for i in range(8)] == [8]+[0]*7, "completeness")
    return chars


def check_action(group, reps):
    # The eight mask maps multiply as (Z/2)^3 with index 2*k+f, k = a-bit + 2*b-bit.
    full = (1 << NS)-1
    probe = np.unique(reps[:, 0])
    def act(i, x):
        y = image(x, group[i >> 1])
        return full ^ y if i & 1 else y
    for i in range(8):
        for j in range(8):
            k = 2*((i >> 1) ^ (j >> 1)) + ((i ^ j) & 1)
            require(np.array_equal(act(i, act(j, probe)), act(k, probe)), "group action")
    require(compose(group[1], group[2]) == group[3], "group indexing")


def sector(reps, chi):
    """Orthogonal integer basis of the range of sum_g chi(g) g on the middle sector.

    For a representative m the vector v = sum over distinct images m' of sigma(m')|m'>,
    sigma(g m) = chi(g), exists exactly when chi is trivial on the stabiliser of m.
    """
    chi = np.array(chi, dtype=np.int64)
    fixed = reps == reps[:, :1]
    valid = ~np.any(fixed & (chi[None, :] == -1), axis=1)
    rows = reps[valid]
    n = len(rows)
    loc = np.full(1 << NS, -1, dtype=np.int32)
    val = np.zeros(1 << NS, dtype=np.int32)
    size = np.zeros(n, dtype=np.int64)
    for i in range(8):
        m = rows[:, i]
        new = loc[m] == -1
        # A mask reached twice must receive the same sign (chi trivial on the stabiliser).
        require(np.all(loc[m[~new]] == np.arange(n)[~new]) and
                np.all(val[m[~new]] == chi[i]), "well defined signs")
        loc[m[new]] = np.arange(n)[new]
        val[m[new]] = chi[i]
        size += new
    require(np.all(size >= 1) and np.all(8 % size == 0) and
            int(size.sum()) == int(np.count_nonzero(loc >= 0)), "orbit sizes")
    return rows[:, 0].copy(), size, loc, val


def swap_tables(weights):
    words = sorted(weights)
    lo = HALF
    tables = []
    for shift in (0, lo):
        small = np.arange(1 << lo, dtype=np.int32)
        table = np.empty((1 << lo, len(words)), dtype=np.int32)
        for j, w in enumerate(words):
            m = small << shift
            for a, b in w:
                bit = ((m >> a) ^ (m >> b)) & 1
                m = m ^ ((bit << a) | (bit << b))
            table[:, j] = m
        require(np.all(np.bitwise_count(table) == np.bitwise_count(small)[:, None]),
                "magnetization of a partial mask")
        # Complementing the partial mask complements its image: words commute with spin flip.
        require(np.all((table ^ table[::-1]) == table[-1]), "partial-mask complement")
        tables.append(table)
    require(np.all(tables[0][-1] ^ tables[1][-1] == (1 << NS)-1), "swap word of the full mask")
    ints = [weights[w] for w in words]
    absolute = sum(map(abs, ints))
    require(absolute < F53, "weight range")
    return *tables, np.array(ints, dtype=np.float64), absolute


def congruence(block, tables):
    """J[i,j] = <v_i| A |v_j> = |orbit_i| * sum_w a_w <P_w m_i | v_j>, an integer matrix."""
    seeds, size, loc, val = block
    low, high, weights, absolute = tables
    n = len(seeds)
    # Every partial sum is an integer of absolute value at most 8*sum|a_w| < 2^53.
    require(8*absolute < F53 and n < 2**15, "exact integer accumulation")
    J = np.empty((n, n), dtype=np.int64)
    chunk = 64
    for start in range(0, n, chunk):
        stop = min(start+chunk, n)
        s = seeds[start:stop]
        # A swap word acts on a bit mask through its action on single set bits.
        target = low[s & ((1 << HALF)-1)] | high[s >> HALF]
        index = loc[target]
        amp = val[target].astype(np.float64)
        require(np.all((index >= 0) | (amp == 0)), "missing slot amplitude")
        offsets = np.arange(stop-start, dtype=np.int64)[:, None]*n
        factors = size[start:stop, None].astype(np.float64)*weights
        bins = np.bincount((np.maximum(index, 0)+offsets).ravel(),
                           weights=(amp*factors).ravel(), minlength=(stop-start)*n)
        J[start:stop] = bins.reshape(stop-start, n)
    require(np.array_equal(J, J.T), "symmetric integer congruence")
    return J


def scaled_floor(a, power):
    """Exact floor of an integer array times a signed power of two."""
    if power < 0:
        require(-power < 63, "right shift width")
        return a >> (-power)
    require(power < 63 and (magnitude(a) << power) < I64, "left shift overflow")
    return a << power


def witness_limbs(z, radix, precision):
    """Split a strip of quantized, exactly integral doubles into signed limbs."""
    rest = z.astype(np.int64)
    B = 1 << radix
    limbs = []
    for _ in range(1 if precision == 40 else 2):
        require(magnitude(rest)+B < I64, "limb carry")
        low = ((rest+B//2) & (B-1))-B//2
        rest = (rest-low) >> radix
        limbs.append(low.astype(np.float64))
    limbs.append(rest.astype(np.float64))
    if precision == 40:
        require(magnitude(limbs[0])+magnitude(limbs[1]) < F53, "sum of limbs")
        limbs.append(limbs[0]+limbs[1])
    return limbs


def verify_factor(J, s, Z, precision):
    r = len(J)
    radix = 20 if precision == 40 else 16
    # Each term floor is less than one grid unit below its exact value.
    parts = 3 if precision == 40 else 9
    guard = parts+1
    row_abs = [0]*r
    diagonal = [0]*r
    tile = 384
    for i in range(0, r, tile):
        a = slice(i, min(i+tile, r))
        require(not np.any(Z[a, a.stop:]), "nonzero omitted witness tail")
        left = witness_limbs(Z[a, :a.stop], radix, precision)
        left_bound = max(magnitude(x) for x in left)
        for j in range(i, r, tile):
            b = slice(j, min(j+tile, r))
            right = left if i == j else witness_limbs(Z[b, :a.stop], radix, precision)
            right_bound = max(magnitude(x) for x in right)
            require(a.stop*left_bound*right_bound < F53, "witness dot-product bound")
            residual = scaled_floor(J[a, b], GRID-s)
            def dot(u, v):
                return (left[u] @ right[v].T).astype(np.int64)
            def subtract(product, shift):
                value = scaled_floor(product, shift)
                require(magnitude(residual)+magnitude(value) < I64, "residual subtraction")
                np.subtract(residual, value, out=residual)
            if precision == 40:
                low2 = dot(0, 0)
                high2 = dot(1, 1)
                # Three integer dot products, each strictly below 2^53.
                require(3*F53 < I64, "Karatsuba subtraction")
                cross = dot(2, 2)-high2-low2
                subtract(high2, GRID-2*precision+2*radix)
                subtract(cross, GRID-2*precision+radix)
                subtract(low2, GRID-2*precision)
            else:
                for u, v in itertools.product(range(3), repeat=2):
                    subtract(dot(u, v), GRID-2*precision+radix*(u+v))
            require(tile*magnitude(residual) < I64, "absolute row sum overflow")
            absolute = np.abs(residual)
            for t, value in enumerate(np.sum(absolute, axis=1)):
                row_abs[i+t] += int(value)
            if i != j:
                for t, value in enumerate(np.sum(absolute, axis=0)):
                    row_abs[j+t] += int(value)
            else:
                diagonal[i:a.stop] = map(int, np.diag(residual))
    return min(2*d-t-r*guard for d, t in zip(diagonal, row_abs))


def cholesky_proposal(J, s, gap):
    """Floating-point proposal only: a shifted Cholesky factor of 2^-s J."""
    L = J.astype(np.float64)
    np.ldexp(L, -s, out=L)
    L[np.diag_indices_from(L)] -= gap
    for i in range(0, len(J), 160):
        j = min(i+160, len(J))
        part = L[i:j, i:j]
        diagonal = np.linalg.cholesky(part - L[i:j, :i] @ L[i:j, :i].T)
        part[:] = diagonal
        if j < len(J):
            below = L[j:, i:j]
            rhs = below - L[j:, :i] @ L[i:j, :i].T
            below[:] = np.linalg.solve(diagonal, rhs.T).T
            L[i:j, j:] = 0
    return L


def positive(J):
    require(len(J) and magnitude(J) < I64, "congruence integer range")
    s = magnitude(J).bit_length()+3
    last = ""
    for gap, precision in ((2.0**-30, 40), (2.0**-37, 46), (2.0**-40, 46)):
        try:
            L = cholesky_proposal(J, s, gap)
        except np.linalg.LinAlgError:
            last = "Cholesky failed"
            continue
        np.ldexp(L, precision, out=L)
        np.rint(L, out=L)
        require(np.isfinite(L).all() and -F53 < L.min() and L.max() < F53, "witness integer range")
        slack = verify_factor(J, s, L, precision)
        del L
        if slack > 0:
            return slack, precision
        last = f"nonpositive exact residual margin {slack}"
    raise ArithmeticError(last)


LOWER = "-0.45212"
UPPER = "-3/8"
DEN = 67108864
DATA = [
    (((0, 1),), -1046090),
    (((0, 2),), 2857970),
    (((0, 3),), 11324134),
    (((0, 4),), 1223365),
    (((0, 5),), -723019),
    (((0, 6),), -438311),
    (((0, 7),), -516247),
    (((0, 9),), 120022),
    (((0, 10),), -1286039),
    (((0, 11),), 438311),
    (((1, 3),), 210917),
    (((1, 4),), 11739782),
    (((1, 5),), 9397940),
    (((1, 6),), -176430),
    (((1, 7),), -27037),
    (((1, 8),), 1368284),
    (((1, 9),), -67149),
    (((1, 10),), 157934),
    (((1, 11),), -438920),
    (((1, 12),), 1353188),
    (((1, 14),), -123757),
    (((3, 4),), 12927822),
    (((3, 5),), -825000),
    (((3, 8),), 883983),
    (((3, 12),), 123757),
    (((4, 5),), 14809045),
    (((4, 7),), 4052171),
    (((4, 8),), -42430),
    (((4, 10),), -1215422),
    (((4, 11),), 972056),
    (((5, 10),), 74034),
    (((0, 1), (2, 3)), -332441),
    (((0, 1), (2, 4)), -251171),
    (((0, 1), (2, 5)), -506081),
    (((0, 1), (2, 6)), -45298),
    (((0, 1), (2, 7)), -168803),
    (((0, 1), (2, 8)), -85808),
    (((0, 1), (2, 9)), 54864),
    (((0, 1), (2, 10)), -138837),
    (((0, 1), (3, 4)), 1406179),
    (((0, 1), (3, 5)), 152636),
    (((0, 1), (3, 6)), 70735),
    (((0, 1), (3, 7)), 103290),
    (((0, 1), (3, 8)), 94206),
    (((0, 1), (3, 9)), 30415),
    (((0, 1), (3, 10)), -258971),
    (((0, 1), (4, 5)), -322662),
    (((0, 1), (4, 6)), 64504),
    (((0, 1), (4, 7)), -33036),
    (((0, 1), (4, 8)), 106333),
    (((0, 1), (4, 9)), 314485),
    (((0, 1), (4, 10)), 254077),
    (((0, 1), (5, 6)), -389169),
    (((0, 1), (5, 7)), -456162),
    (((0, 1), (5, 8)), -289225),
    (((0, 1), (5, 9)), 67866),
    (((0, 1), (5, 10)), -54864),
    (((0, 1), (6, 7)), 91068),
    (((0, 1), (6, 8)), -194345),
    (((0, 1), (7, 9)), -174160),
    (((0, 1), (7, 10)), 265951),
    (((0, 1), (9, 10)), -129988),
    (((0, 2), (1, 3)), -369788),
    (((0, 2), (1, 4)), 1050525),
    (((0, 2), (1, 5)), 308968),
    (((0, 2), (1, 6)), -311232),
    (((0, 2), (1, 7)), -376132),
    (((0, 2), (1, 8)), -248657),
    (((0, 2), (1, 9)), -271520),
    (((0, 2), (1, 10)), 90125),
    (((0, 2), (3, 4)), -874287),
    (((0, 2), (3, 5)), -619161),
    (((0, 2), (3, 6)), -384773),
    (((0, 2), (3, 8)), -411252),
    (((0, 2), (4, 5)), 1218326),
    (((0, 2), (4, 6)), -333153),
    (((0, 2), (4, 7)), 186298),
    (((0, 2), (4, 8)), -211702),
    (((0, 2), (4, 10)), -407306),
    (((0, 2), (4, 11)), 194345),
    (((0, 2), (4, 14)), 141793),
    (((0, 2), (5, 6)), -187881),
    (((0, 2), (5, 8)), 316703),
    (((0, 2), (5, 10)), 129988),
    (((0, 3), (1, 2)), -173626),
    (((0, 3), (1, 4)), 296834),
    (((0, 3), (1, 5)), 378031),
    (((0, 3), (1, 6)), -617369),
    (((0, 3), (1, 7)), -111807),
    (((0, 3), (1, 8)), -659945),
    (((0, 3), (1, 9)), -526860),
    (((0, 3), (1, 10)), 20852),
    (((0, 3), (2, 4)), -842656),
    (((0, 3), (2, 5)), -76491),
    (((0, 3), (2, 6)), -365230),
    (((0, 3), (2, 7)), -669096),
    (((0, 3), (2, 8)), -265755),
    (((0, 3), (2, 10)), -373374),
    (((0, 3), (2, 11)), -108398),
    (((0, 3), (2, 14)), -75858),
    (((0, 3), (4, 5)), -215682),
    (((0, 3), (4, 6)), -373537),
    (((0, 3), (4, 7)), 2845731),
    (((0, 3), (4, 8)), -170751),
    (((0, 3), (4, 9)), -288534),
    (((0, 3), (4, 10)), -677094),
    (((0, 3), (4, 11)), 389169),
    (((0, 3), (4, 14)), 382226),
    (((0, 3), (5, 6)), -707245),
    (((0, 3), (5, 7)), -922611),
    (((0, 3), (5, 9)), -79212),
    (((0, 3), (5, 10)), -91791),
    (((0, 3), (6, 7)), 172142),
    (((0, 3), (6, 8)), -316703),
    (((0, 3), (7, 8)), 289225),
    (((0, 3), (7, 9)), -546630),
    (((0, 3), (7, 10)), -604901),
    (((0, 3), (7, 11)), 147022),
    (((0, 3), (7, 14)), -214753),
    (((0, 3), (9, 10)), 710591),
    (((0, 3), (9, 11)), -568127),
    (((0, 3), (9, 14)), -652969),
    (((0, 3), (10, 11)), 707245),
    (((0, 3), (11, 14)), 187881),
    (((0, 4), (1, 2)), -757676),
    (((0, 4), (1, 3)), -1393177),
    (((0, 4), (1, 5)), -808947),
    (((0, 4), (1, 6)), -71025),
    (((0, 4), (1, 7)), 557708),
    (((0, 4), (1, 8)), -100178),
    (((0, 4), (1, 9)), 45089),
    (((0, 4), (1, 10)), 95719),
    (((0, 4), (2, 5)), -245379),
    (((0, 4), (2, 6)), -23723),
    (((0, 4), (2, 7)), 43639),
    (((0, 4), (2, 8)), -57447),
    (((0, 4), (2, 10)), 15968),
    (((0, 4), (2, 11)), -35270),
    (((0, 4), (2, 14)), -172662),
    (((0, 4), (3, 5)), -717339),
    (((0, 4), (3, 6)), -47855),
    (((0, 4), (3, 7)), -63761),
    (((0, 4), (3, 8)), 124936),
    (((0, 4), (3, 9)), -15968),
    (((0, 4), (3, 10)), 688208),
    (((0, 4), (3, 11)), 304994),
    (((0, 4), (3, 14)), 34634),
    (((0, 4), (5, 6)), -147022),
    (((0, 4), (5, 7)), -639254),
    (((0, 4), (5, 8)), 170751),
    (((0, 4), (5, 9)), -217298),
    (((0, 4), (5, 10)), -284492),
    (((0, 4), (6, 7)), 120872),
    (((0, 4), (6, 8)), 211702),
    (((0, 4), (7, 8)), -106333),
    (((0, 4), (7, 9)), -330259),
    (((0, 4), (7, 10)), 82757),
    (((0, 4), (7, 11)), 71025),
    (((0, 4), (7, 14)), -1881),
    (((0, 4), (9, 10)), 263484),
    (((0, 4), (9, 11)), -60690),
    (((0, 4), (10, 11)), 617369),
    (((0, 4), (10, 14)), 652969),
    (((0, 4), (11, 14)), 311232),
    (((0, 5), (1, 2)), -763865),
    (((0, 5), (1, 3)), -59764),
    (((0, 5), (1, 4)), -295438),
    (((0, 5), (1, 6)), -304994),
    (((0, 5), (1, 7)), 510313),
    (((0, 5), (1, 8)), -374216),
    (((0, 5), (1, 9)), 73699),
    (((0, 5), (1, 10)), 9168),
    (((0, 5), (2, 4)), 123265),
    (((0, 5), (2, 6)), 32667),
    (((0, 5), (2, 8)), -6790),
    (((0, 5), (2, 10)), -64679),
    (((0, 5), (3, 4)), 1950032),
    (((0, 5), (3, 6)), -62015),
    (((0, 5), (3, 7)), 388615),
    (((0, 5), (3, 9)), -300896),
    (((0, 5), (3, 10)), -210187),
    (((0, 5), (4, 6)), 106454),
    (((0, 5), (4, 7)), 43957),
    (((0, 5), (4, 8)), -124936),
    (((0, 5), (4, 9)), -106227),
    (((0, 5), (4, 10)), -16490),
    (((0, 5), (6, 7)), 313162),
    (((0, 5), (6, 8)), 411252),
    (((0, 5), (7, 8)), -94206),
    (((0, 5), (7, 9)), -300386),
    (((0, 5), (7, 10)), 124309),
    (((0, 5), (9, 10)), -3812),
    (((0, 6), (1, 2)), -178964),
    (((0, 6), (1, 3)), 43397),
    (((0, 6), (1, 4)), 19839),
    (((0, 6), (1, 5)), 324080),
    (((0, 6), (1, 7)), 10088),
    (((0, 6), (1, 8)), -32735),
    (((0, 6), (2, 4)), 145593),
    (((0, 6), (2, 5)), 132755),
    (((0, 6), (3, 4)), 531880),
    (((0, 6), (3, 5)), 209747),
    (((0, 6), (3, 7)), -37879),
    (((0, 6), (3, 8)), 6790),
    (((0, 6), (4, 5)), 101720),
    (((0, 6), (4, 7)), 176903),
    (((0, 6), (4, 8)), 57447),
    (((0, 6), (5, 7)), 226477),
    (((0, 6), (5, 8)), 265755),
    (((0, 6), (7, 8)), 85808),
    (((0, 7), (1, 2)), -126271),
    (((0, 7), (1, 3)), 186459),
    (((0, 7), (1, 4)), 134667),
    (((0, 7), (1, 5)), 95593),
    (((0, 7), (1, 6)), 60690),
    (((0, 7), (1, 9)), 73370),
    (((0, 7), (1, 10)), -130143),
    (((0, 7), (2, 4)), -283830),
    (((0, 7), (2, 5)), 155952),
    (((0, 7), (2, 6)), -40562),
    (((0, 7), (2, 8)), 32735),
    (((0, 7), (2, 11)), -151919),
    (((0, 7), (3, 4)), -636190),
    (((0, 7), (3, 5)), 628859),
    (((0, 7), (3, 6)), 149296),
    (((0, 7), (3, 8)), 374216),
    (((0, 7), (3, 9)), -1433062),
    (((0, 7), (3, 10)), -489626),
    (((0, 7), (3, 11)), -106454),
    (((0, 7), (3, 14)), 61938),
    (((0, 7), (4, 5)), 954483),
    (((0, 7), (4, 6)), 212245),
    (((0, 7), (4, 8)), 100178),
    (((0, 7), (4, 9)), 534479),
    (((0, 7), (4, 10)), -47074),
    (((0, 7), (4, 11)), -64504),
    (((0, 7), (4, 14)), 229851),
    (((0, 7), (5, 6)), 568127),
    (((0, 7), (5, 8)), 659945),
    (((0, 7), (5, 9)), 274105),
    (((0, 7), (5, 10)), -55514),
    (((0, 7), (6, 8)), 248657),
    (((0, 7), (9, 10)), -698548),
    (((0, 7), (9, 11)), -212245),
    (((0, 7), (9, 14)), 1881),
    (((0, 7), (10, 11)), 373537),
    (((0, 7), (10, 14)), 214753),
    (((0, 7), (11, 14)), 333153),
    (((0, 8), (1, 2)), -269706),
    (((0, 8), (1, 3)), -198448),
    (((0, 8), (1, 4)), -200112),
    (((0, 8), (1, 5)), 208132),
    (((0, 8), (1, 6)), 35270),
    (((0, 8), (2, 5)), 117294),
    (((0, 8), (3, 4)), 104451),
    (((0, 8), (3, 6)), -117294),
    (((0, 8), (3, 7)), -208132),
    (((0, 8), (4, 5)), -104451),
    (((0, 8), (4, 6)), 151919),
    (((0, 8), (4, 7)), 200112),
    (((0, 8), (5, 6)), 108398),
    (((0, 8), (5, 7)), 198448),
    (((0, 8), (6, 7)), 269706),
    (((0, 9), (1, 2)), -9168),
    (((0, 9), (1, 3)), -79229),
    (((0, 9), (1, 4)), -145161),
    (((0, 9), (1, 5)), -86313),
    (((0, 9), (1, 7)), 340330),
    (((0, 9), (1, 10)), 64679),
    (((0, 9), (2, 5)), -260642),
    (((0, 9), (3, 4)), 123686),
    (((0, 9), (3, 5)), -167878),
    (((0, 9), (3, 7)), 1655985),
    (((0, 9), (3, 10)), -199324),
    (((0, 9), (3, 11)), -313162),
    (((0, 9), (3, 14)), -175335),
    (((0, 9), (4, 5)), 379598),
    (((0, 9), (4, 7)), 521103),
    (((0, 9), (4, 10)), -314763),
    (((0, 9), (4, 11)), -91068),
    (((0, 9), (5, 7)), 518194),
    (((0, 9), (5, 10)), 70971),
    (((0, 9), (7, 10)), -209468),
    (((0, 9), (7, 11)), -120872),
    (((0, 9), (7, 14)), -229851),
    (((0, 9), (10, 11)), -172142),
    (((0, 9), (10, 14)), -382226),
    (((0, 9), (11, 14)), -141793),
    (((0, 10), (1, 3)), -370366),
    (((0, 10), (1, 4)), -2021),
    (((0, 10), (1, 5)), 271520),
    (((0, 10), (1, 7)), 25514),
    (((0, 10), (1, 9)), 126318),
    (((0, 10), (2, 5)), -126318),
    (((0, 10), (3, 4)), 231848),
    (((0, 10), (3, 5)), -98884),
    (((0, 10), (3, 7)), 1962466),
    (((0, 10), (3, 9)), -171673),
    (((0, 10), (3, 11)), 62015),
    (((0, 10), (4, 5)), 528881),
    (((0, 10), (4, 7)), 666243),
    (((0, 10), (4, 9)), 730967),
    (((0, 10), (4, 11)), -70735),
    (((0, 10), (4, 14)), 175335),
    (((0, 10), (5, 7)), 325277),
    (((0, 10), (5, 9)), 186943),
    (((0, 10), (7, 9)), 118181),
    (((0, 10), (7, 11)), 47855),
    (((0, 10), (7, 14)), -61938),
    (((0, 10), (9, 11)), -149296),
    (((0, 10), (9, 14)), -34634),
    (((0, 10), (11, 14)), 384773),
    (((0, 11), (3, 4)), -324080),
    (((0, 11), (3, 7)), -101720),
    (((0, 11), (3, 9)), -226477),
    (((0, 11), (3, 10)), -209747),
    (((0, 11), (3, 14)), -132755),
    (((0, 11), (4, 7)), -19839),
    (((0, 11), (4, 9)), -10088),
    (((0, 11), (4, 10)), -43397),
    (((0, 11), (4, 14)), 178964),
    (((0, 11), (7, 9)), -176903),
    (((0, 11), (7, 10)), -531880),
    (((0, 11), (7, 14)), -145593),
    (((0, 11), (9, 10)), 37879),
    (((0, 11), (9, 14)), 172662),
    (((0, 11), (10, 14)), 75858),
    (((0, 14), (3, 4)), -315626),
    (((0, 14), (3, 7)), 123114),
    (((0, 14), (3, 9)), -75150),
    (((0, 14), (3, 11)), -32667),
    (((0, 14), (4, 7)), -22983),
    (((0, 14), (4, 10)), 75150),
    (((0, 14), (4, 11)), 45298),
    (((0, 14), (7, 9)), 22983),
    (((0, 14), (7, 10)), -123114),
    (((0, 14), (7, 11)), 23723),
    (((0, 14), (9, 10)), 315626),
    (((0, 14), (9, 11)), 40562),
    (((0, 14), (10, 11)), 365230),
    (((1, 3), (4, 5)), 938972),
    (((1, 3), (4, 6)), -634512),
    (((1, 3), (4, 7)), 1226409),
    (((1, 3), (4, 8)), 329654),
    (((1, 3), (4, 9)), -8445),
    (((1, 3), (4, 10)), 202417),
    (((1, 3), (4, 11)), 111139),
    (((1, 3), (4, 12)), 253963),
    (((1, 3), (4, 14)), -335140),
    (((1, 3), (5, 6)), 142954),
    (((1, 3), (5, 7)), 246593),
    (((1, 3), (5, 8)), 614723),
    (((1, 3), (5, 9)), -141083),
    (((1, 3), (5, 10)), -137331),
    (((1, 3), (5, 11)), -383592),
    (((1, 3), (5, 12)), -92497),
    (((1, 3), (5, 14)), -102126),
    (((1, 3), (6, 7)), 122645),
    (((1, 3), (6, 8)), 13378),
    (((1, 3), (6, 9)), -93463),
    (((1, 3), (6, 10)), -31068),
    (((1, 3), (6, 11)), -5725),
    (((1, 3), (6, 12)), 77838),
    (((1, 3), (6, 14)), 82365),
    (((1, 3), (7, 8)), 101947),
    (((1, 3), (7, 9)), -5587),
    (((1, 3), (7, 10)), 178140),
    (((1, 3), (7, 11)), 367819),
    (((1, 3), (7, 12)), -18939),
    (((1, 3), (7, 14)), 136743),
    (((1, 3), (8, 9)), -226610),
    (((1, 3), (8, 10)), -170714),
    (((1, 3), (8, 11)), 615815),
    (((1, 3), (8, 12)), 542972),
    (((1, 3), (8, 14)), -44900),
    (((1, 3), (9, 10)), 22043),
    (((1, 3), (9, 11)), 211460),
    (((1, 3), (9, 12)), 44232),
    (((1, 3), (9, 14)), -77838),
    (((1, 3), (10, 11)), 87127),
    (((1, 3), (10, 12)), 213655),
    (((1, 3), (10, 14)), 150472),
    (((1, 3), (11, 12)), 517753),
    (((1, 3), (11, 14)), 370063),
    (((1, 3), (12, 14)), 52017),
    (((1, 4), (3, 5)), -1068725),
    (((1, 4), (3, 6)), -6279),
    (((1, 4), (3, 7)), 297736),
    (((1, 4), (3, 8)), -222245),
    (((1, 4), (3, 10)), -831287),
    (((1, 4), (3, 11)), -271874),
    (((1, 4), (3, 12)), -189635),
    (((1, 4), (3, 14)), -166710),
    (((1, 4), (5, 6)), -216885),
    (((1, 4), (5, 7)), -1050740),
    (((1, 4), (5, 8)), -219353),
    (((1, 4), (5, 9)), -44797),
    (((1, 4), (5, 10)), 356664),
    (((1, 4), (5, 11)), 530369),
    (((1, 4), (5, 12)), 997263),
    (((1, 4), (5, 14)), -254779),
    (((1, 4), (6, 7)), -238926),
    (((1, 4), (6, 8)), -531302),
    (((1, 4), (6, 9)), -436413),
    (((1, 4), (6, 10)), -352119),
    (((1, 4), (6, 11)), 188102),
    (((1, 4), (6, 14)), 63106),
    (((1, 4), (7, 8)), -328916),
    (((1, 4), (7, 9)), 24529),
    (((1, 4), (7, 10)), -133220),
    (((1, 4), (7, 11)), -75543),
    (((1, 4), (7, 12)), -417156),
    (((1, 4), (7, 14)), -741687),
    (((1, 4), (8, 9)), -170688),
    (((1, 4), (8, 10)), -237799),
    (((1, 4), (8, 11)), -524283),
    (((1, 4), (8, 12)), -740161),
    (((1, 4), (8, 14)), 152220),
    (((1, 4), (9, 10)), -146147),
    (((1, 4), (9, 11)), -678456),
    (((1, 4), (9, 12)), -195912),
    (((1, 4), (9, 14)), -693444),
    (((1, 4), (10, 11)), 862531),
    (((1, 4), (10, 12)), 265423),
    (((1, 4), (10, 14)), 289588),
    (((1, 4), (11, 12)), -512143),
    (((1, 4), (11, 14)), 157166),
    (((1, 5), (3, 4)), -775641),
    (((1, 5), (3, 6)), 261402),
    (((1, 5), (3, 7)), 345004),
    (((1, 5), (3, 8)), 37893),
    (((1, 5), (3, 10)), 28773),
    (((1, 5), (3, 11)), -35579),
    (((1, 5), (3, 12)), 202446),
    (((1, 5), (3, 14)), -255990),
    (((1, 5), (4, 6)), -548276),
    (((1, 5), (4, 7)), 122615),
    (((1, 5), (4, 8)), -1010404),
    (((1, 5), (4, 9)), 143892),
    (((1, 5), (4, 10)), 70970),
    (((1, 5), (4, 11)), -1405336),
    (((1, 5), (4, 12)), -750262),
    (((1, 5), (4, 14)), -284337),
    (((1, 5), (6, 7)), 232234),
    (((1, 5), (6, 9)), -58689),
    (((1, 5), (6, 10)), 68115),
    (((1, 5), (6, 11)), 283578),
    (((1, 5), (6, 14)), 79475),
    (((1, 5), (7, 8)), 65936),
    (((1, 5), (7, 10)), -49595),
    (((1, 5), (7, 11)), -802518),
    (((1, 5), (7, 12)), -403184),
    (((1, 5), (7, 14)), -528577),
    (((1, 5), (8, 9)), 195086),
    (((1, 5), (8, 10)), -293526),
    (((1, 5), (8, 11)), 78857),
    (((1, 5), (8, 12)), 580372),
    (((1, 5), (8, 14)), 307240),
    (((1, 5), (9, 10)), 203175),
    (((1, 5), (9, 11)), -998600),
    (((1, 5), (9, 12)), -319279),
    (((1, 5), (9, 14)), -887816),
    (((1, 5), (10, 11)), -652103),
    (((1, 5), (10, 12)), -538474),
    (((1, 5), (10, 14)), -242684),
    (((1, 5), (11, 12)), -1042609),
    (((1, 6), (3, 4)), 456970),
    (((1, 6), (3, 5)), 1823),
    (((1, 6), (3, 7)), 108401),
    (((1, 6), (3, 8)), 317233),
    (((1, 6), (3, 10)), -205735),
    (((1, 6), (3, 11)), 257678),
    (((1, 6), (3, 12)), 93463),
    (((1, 6), (3, 14)), -126597),
    (((1, 6), (4, 5)), 997270),
    (((1, 6), (4, 7)), 460007),
    (((1, 6), (4, 8)), -290232),
    (((1, 6), (4, 9)), -44246),
    (((1, 6), (4, 10)), 15773),
    (((1, 6), (4, 11)), 660349),
    (((1, 6), (4, 14)), 121065),
    (((1, 6), (5, 7)), 123151),
    (((1, 6), (5, 9)), 81177),
    (((1, 6), (5, 10)), -111139),
    (((1, 6), (7, 10)), -702942),
    (((1, 6), (7, 11)), 170714),
    (((1, 6), (7, 14)), -168755),
    (((1, 6), (9, 14)), -52017),
    (((1, 7), (3, 4)), 563024),
    (((1, 7), (3, 5)), 274527),
    (((1, 7), (3, 6)), 29861),
    (((1, 7), (3, 8)), 282936),
    (((1, 7), (3, 10)), -673746),
    (((1, 7), (3, 11)), -10090),
    (((1, 7), (3, 12)), 410432),
    (((1, 7), (3, 14)), 28546),
    (((1, 7), (4, 5)), 515949),
    (((1, 7), (4, 6)), -191224),
    (((1, 7), (4, 8)), 456981),
    (((1, 7), (4, 9)), -387781),
    (((1, 7), (4, 10)), -781229),
    (((1, 7), (4, 11)), 112127),
    (((1, 7), (4, 12)), 500554),
    (((1, 7), (4, 14)), -537924),
    (((1, 7), (5, 8)), 930688),
    (((1, 7), (5, 9)), -265225),
    (((1, 7), (5, 10)), -260032),
    (((1, 7), (5, 11)), -433526),
    (((1, 7), (5, 12)), 147646),
    (((1, 7), (5, 14)), -51861),
    (((1, 7), (6, 9)), -222952),
    (((1, 7), (6, 10)), -136376),
    (((1, 7), (6, 11)), -146603),
    (((1, 7), (6, 14)), -73686),
    (((1, 7), (8, 9)), -618308),
    (((1, 7), (8, 10)), -212418),
    (((1, 7), (8, 11)), 653068),
    (((1, 7), (8, 12)), 1216930),
    (((1, 7), (8, 14)), 111953),
    (((1, 7), (9, 11)), -470410),
    (((1, 7), (9, 12)), -658470),
    (((1, 7), (10, 11)), -407123),
    (((1, 7), (10, 12)), -323102),
    (((1, 7), (11, 12)), 733177),
    (((1, 8), (3, 4)), -118240),
    (((1, 8), (3, 5)), -298368),
    (((1, 8), (3, 6)), 627472),
    (((1, 8), (3, 7)), 63664),
    (((1, 8), (3, 10)), 146603),
    (((1, 8), (3, 11)), 123230),
    (((1, 8), (3, 12)), 211713),
    (((1, 8), (3, 14)), 110173),
    (((1, 8), (4, 5)), -201633),
    (((1, 8), (4, 6)), 9303),
    (((1, 8), (4, 7)), -374401),
    (((1, 8), (4, 10)), 376378),
    (((1, 8), (4, 11)), 153179),
    (((1, 8), (4, 12)), -50947),
    (((1, 8), (4, 14)), -13965),
    (((1, 8), (5, 7)), -1013498),
    (((1, 8), (5, 9)), -504521),
    (((1, 8), (5, 10)), -445150),
    (((1, 8), (5, 11)), 1206430),
    (((1, 8), (5, 12)), 877407),
    (((1, 8), (5, 14)), 170596),
    (((1, 8), (6, 7)), 512900),
    (((1, 8), (6, 9)), -24169),
    (((1, 8), (6, 10)), -101740),
    (((1, 8), (6, 14)), 24560),
    (((1, 8), (7, 10)), -365971),
    (((1, 8), (7, 11)), 328300),
    (((1, 8), (7, 12)), 682254),
    (((1, 8), (7, 14)), 170542),
    (((1, 8), (9, 11)), 323102),
    (((1, 8), (9, 12)), 374915),
    (((1, 8), (10, 11)), -466461),
    (((1, 8), (10, 12)), 322764),
    (((1, 8), (11, 12)), 176554),
    (((1, 9), (3, 4)), -1153214),
    (((1, 9), (3, 5)), -1544252),
    (((1, 9), (3, 6)), -314863),
    (((1, 9), (3, 8)), -623010),
    (((1, 9), (3, 12)), 49145),
    (((1, 9), (4, 5)), -736219),
    (((1, 9), (4, 7)), 80019),
    (((1, 9), (4, 8)), 496927),
    (((1, 9), (4, 10)), 53664),
    (((1, 9), (4, 11)), 253191),
    (((1, 9), (4, 12)), 590401),
    (((1, 9), (4, 14)), -75534),
    (((1, 9), (5, 8)), 336620),
    (((1, 9), (5, 10)), -180664),
    (((1, 9), (5, 11)), 193541),
    (((1, 9), (5, 12)), 283555),
    (((1, 9), (5, 14)), -80596),
    (((1, 9), (6, 14)), -24472),
    (((1, 9), (8, 11)), 195420),
    (((1, 9), (8, 12)), 515191),
    (((1, 10), (3, 4)), -177632),
    (((1, 10), (3, 5)), -1179878),
    (((1, 10), (3, 6)), -107803),
    (((1, 10), (3, 7)), -708685),
    (((1, 10), (3, 8)), -258500),
    (((1, 10), (3, 11)), -152370),
    (((1, 10), (3, 12)), -107020),
    (((1, 10), (3, 14)), 331563),
    (((1, 10), (4, 5)), -825816),
    (((1, 10), (4, 7)), 787274),
    (((1, 10), (4, 8)), -76178),
    (((1, 10), (4, 11)), -320408),
    (((1, 10), (4, 12)), -146437),
    (((1, 10), (4, 14)), -422899),
    (((1, 10), (5, 7)), 162165),
    (((1, 10), (5, 8)), 14804),
    (((1, 10), (5, 9)), -52760),
    (((1, 10), (5, 11)), 232428),
    (((1, 10), (5, 12)), -63946),
    (((1, 10), (5, 14)), 97301),
    (((1, 10), (6, 7)), -123680),
    (((1, 10), (6, 9)), -179593),
    (((1, 10), (7, 8)), -361857),
    (((1, 10), (7, 11)), 210220),
    (((1, 10), (7, 12)), -79879),
    (((1, 10), (8, 9)), -423737),
    (((1, 10), (8, 11)), 553680),
    (((1, 10), (8, 12)), 573872),
    (((1, 10), (9, 12)), -499126),
    (((1, 10), (11, 12)), 222070),
    (((1, 11), (3, 4)), 203759),
    (((1, 11), (3, 5)), 111830),
    (((1, 11), (3, 6)), 730813),
    (((1, 11), (3, 7)), 387698),
    (((1, 11), (3, 8)), 276050),
    (((1, 11), (3, 10)), 13146),
    (((1, 11), (3, 12)), 184843),
    (((1, 11), (3, 14)), 259780),
    (((1, 11), (4, 5)), -315097),
    (((1, 11), (4, 7)), 800),
    (((1, 11), (4, 8)), 797012),
    (((1, 11), (4, 10)), -489567),
    (((1, 11), (4, 12)), 816625),
    (((1, 11), (4, 14)), -442425),
    (((1, 11), (5, 7)), -291510),
    (((1, 11), (5, 8)), -1343104),
    (((1, 11), (5, 10)), -388475),
    (((1, 11), (5, 12)), 392231),
    (((1, 11), (6, 7)), 258500),
    (((1, 11), (6, 9)), 211180),
    (((1, 11), (7, 8)), 184847),
    (((1, 11), (7, 10)), 15647),
    (((1, 11), (7, 12)), 570174),
    (((1, 11), (8, 9)), 79879),
    (((1, 11), (8, 10)), -529565),
    (((1, 11), (8, 12)), 1377901),
    (((1, 11), (9, 12)), -91275),
    (((1, 11), (10, 12)), 3967),
    (((1, 12), (3, 4)), 87235),
    (((1, 12), (3, 5)), -53106),
    (((1, 12), (3, 6)), 314863),
    (((1, 12), (3, 7)), 192884),
    (((1, 12), (3, 8)), -256029),
    (((1, 12), (3, 10)), -36487),
    (((1, 12), (3, 11)), -179184),
    (((1, 12), (3, 14)), 24472),
    (((1, 12), (4, 5)), -279915),
    (((1, 12), (4, 7)), -40070),
    (((1, 12), (4, 8)), 296875),
    (((1, 12), (4, 10)), -80831),
    (((1, 12), (4, 11)), 686745),
    (((1, 12), (5, 7)), -255504),
    (((1, 12), (5, 8)), -2042485),
    (((1, 12), (5, 10)), -173312),
    (((1, 12), (5, 11)), 66513),
    (((1, 12), (6, 9)), -49145),
    (((1, 12), (7, 8)), -79879),
    (((1, 12), (7, 10)), -195420),
    (((1, 12), (7, 11)), -112710),
    (((1, 12), (8, 10)), -241423),
    (((1, 12), (8, 11)), 974444),
    (((1, 12), (10, 11)), -296550),
    (((1, 14), (3, 4)), 248324),
    (((1, 14), (3, 5)), -386263),
    (((1, 14), (3, 7)), 233967),
    (((1, 14), (3, 8)), -104160),
    (((1, 14), (3, 10)), 11239),
    (((1, 14), (3, 11)), -5250),
    (((1, 14), (3, 12)), -12780),
    (((1, 14), (4, 5)), -210058),
    (((1, 14), (4, 7)), 492321),
    (((1, 14), (4, 8)), 316845),
    (((1, 14), (4, 10)), 104251),
    (((1, 14), (4, 11)), 14401),
    (((1, 14), (5, 7)), -379642),
    (((1, 14), (5, 8)), -135171),
    (((1, 14), (5, 10)), -18267),
    (((1, 14), (6, 9)), 12780),
    (((1, 14), (7, 8)), -34234),
    (((3, 4), (5, 7)), -368650),
    (((3, 4), (5, 8)), 816675),
    (((3, 4), (5, 10)), 192726),
    (((3, 4), (5, 11)), 369069),
    (((3, 4), (5, 12)), 434447),
    (((3, 4), (7, 8)), 1703775),
    (((3, 4), (7, 10)), -1179916),
    (((3, 4), (7, 11)), 577396),
    (((3, 4), (7, 12)), 539116),
    (((3, 4), (8, 10)), 1040317),
    (((3, 4), (8, 11)), -210428),
    (((3, 4), (8, 12)), -289588),
    (((3, 4), (10, 11)), -854678),
    (((3, 4), (10, 12)), 376357),
    (((3, 4), (11, 12)), 85518),
    (((3, 5), (4, 7)), 2218507),
    (((3, 5), (4, 8)), 1725200),
    (((3, 5), (4, 10)), -187650),
    (((3, 5), (4, 11)), 333023),
    (((3, 5), (4, 12)), 367328),
    (((3, 5), (7, 8)), 205388),
    (((3, 5), (7, 10)), -579147),
    (((3, 5), (7, 11)), 57148),
    (((3, 5), (7, 12)), 65826),
    (((3, 5), (8, 10)), -115882),
    (((3, 5), (8, 11)), 873584),
    (((3, 5), (10, 11)), -287097),
    (((3, 5), (10, 12)), -282495),
    (((3, 8), (4, 5)), -3050187),
    (((3, 8), (4, 7)), 1609977),
    (((3, 8), (4, 10)), 367688),
    (((3, 8), (4, 11)), 708883),
    (((3, 8), (4, 12)), 422899),
    (((3, 8), (5, 7)), -141737),
    (((3, 8), (5, 10)), 177010),
    (((3, 8), (5, 11)), 319345),
    (((3, 8), (7, 10)), -15604),
    (((3, 8), (7, 11)), 257139),
    (((3, 8), (7, 12)), 345124),
    (((3, 8), (10, 11)), -569327),
    (((3, 12), (4, 5)), -357150),
    (((3, 12), (4, 7)), 210058),
    (((3, 12), (4, 8)), -104251),
    (((3, 12), (4, 10)), 62797),
    (((3, 12), (4, 11)), 3866),
    (((3, 12), (5, 10)), 34234),
    (((4, 5), (7, 8)), -2090274),
    (((4, 5), (7, 10)), -76252),
    (((4, 5), (7, 11)), -115822),
    (((4, 5), (8, 10)), -332845),
    (((4, 5), (8, 11)), -220582),
    (((4, 5), (10, 11)), -22514),
    (((4, 7), (5, 10)), 684095),
    (((4, 7), (5, 11)), 448667),
    (((4, 7), (8, 11)), 22514),
    (((4, 8), (5, 7)), 1393342),
    (((4, 8), (5, 10)), -181415),
    (((4, 8), (7, 11)), 4628),
    (((4, 10), (5, 7)), -165),
    (((4, 10), (5, 11)), -4628),
    (((4, 10), (7, 8)), 181415),
    (((4, 11), (5, 10)), -272283),
    (((4, 11), (7, 8)), 272283),
    (((0, 2), (1, 3), (4, 5)), -1246616),
    (((0, 2), (1, 3), (4, 7)), 90208),
    (((0, 2), (1, 3), (4, 8)), -71291),
    (((0, 2), (1, 3), (4, 10)), -107061),
    (((0, 2), (1, 3), (5, 6)), -399034),
    (((0, 2), (1, 3), (5, 7)), -143386),
    (((0, 2), (1, 3), (5, 8)), -254296),
    (((0, 2), (1, 3), (6, 8)), -12477),
    (((0, 2), (1, 3), (7, 9)), 48378),
    (((0, 2), (1, 3), (7, 10)), 197880),
    (((0, 2), (1, 3), (9, 10)), -60661),
    (((0, 2), (1, 4), (3, 7)), -643495),
    (((0, 2), (1, 4), (5, 6)), -158198),
    (((0, 2), (1, 4), (5, 7)), -765773),
    (((0, 2), (1, 4), (5, 8)), 50594),
    (((0, 2), (1, 4), (6, 8)), 152325),
    (((0, 2), (1, 4), (7, 9)), 218613),
    (((0, 2), (1, 4), (7, 10)), 194163),
    (((0, 2), (1, 4), (9, 10)), 48834),
    (((0, 2), (1, 5), (3, 4)), 377407),
    (((0, 2), (1, 5), (3, 7)), -230141),
    (((0, 2), (1, 5), (4, 7)), -677993),
    (((0, 2), (1, 5), (4, 8)), 134286),
    (((0, 2), (1, 5), (4, 10)), 271947),
    (((0, 2), (1, 5), (6, 8)), -162763),
    (((0, 2), (1, 5), (7, 10)), -145048),
    (((0, 2), (1, 6), (3, 4)), 111241),
    (((0, 2), (1, 6), (3, 7)), 267135),
    (((0, 2), (1, 6), (4, 5)), -43026),
    (((0, 2), (1, 6), (4, 7)), 118905),
    (((0, 2), (1, 6), (4, 8)), 33785),
    (((0, 2), (1, 6), (5, 7)), -146513),
    (((0, 2), (1, 6), (5, 8)), -277052),
    (((0, 2), (3, 4), (5, 6)), 572833),
    (((0, 2), (3, 4), (5, 7)), 141965),
    (((0, 2), (3, 4), (5, 8)), 976865),
    (((0, 2), (3, 4), (6, 8)), 487637),
    (((0, 2), (3, 4), (7, 10)), -517552),
    (((0, 2), (3, 4), (7, 11)), -129774),
    (((0, 2), (3, 4), (10, 11)), 804377),
    (((0, 2), (3, 4), (10, 14)), 566052),
    (((0, 2), (3, 4), (11, 14)), 162763),
    (((0, 2), (4, 5), (6, 8)), -487637),
    (((0, 2), (4, 5), (7, 10)), -153302),
    (((0, 2), (4, 7), (5, 6)), -259753),
    (((0, 2), (4, 7), (5, 8)), 161031),
    (((0, 2), (4, 7), (6, 8)), -152325),
    (((0, 2), (4, 8), (5, 6)), 717050),
    (((0, 2), (4, 8), (5, 7)), 302563),
    (((0, 2), (4, 10), (5, 7)), 147154),
    (((0, 2), (4, 10), (11, 14)), 12477),
    (((0, 3), (1, 4), (2, 7)), 322791),
    (((0, 3), (1, 4), (5, 6)), 130107),
    (((0, 3), (1, 4), (5, 7)), 192551),
    (((0, 3), (1, 4), (5, 8)), 210319),
    (((0, 3), (1, 4), (6, 8)), -161031),
    (((0, 3), (1, 4), (7, 9)), 164123),
    (((0, 3), (1, 4), (7, 10)), 75991),
    (((0, 3), (1, 4), (9, 10)), 153302),
    (((0, 3), (1, 5), (2, 7)), 405329),
    (((0, 3), (1, 5), (4, 7)), -1304510),
    (((0, 3), (1, 5), (4, 8)), 130252),
    (((0, 3), (1, 5), (4, 10)), 24424),
    (((0, 3), (1, 5), (6, 8)), -804377),
    (((0, 3), (1, 5), (7, 9)), 173914),
    (((0, 3), (1, 5), (7, 10)), -218613),
    (((0, 3), (1, 5), (9, 10)), 96214),
    (((0, 3), (1, 6), (2, 7)), -165411),
    (((0, 3), (1, 6), (4, 5)), -35357),
    (((0, 3), (1, 6), (4, 7)), 82267),
    (((0, 3), (1, 6), (4, 8)), 237630),
    (((0, 3), (1, 6), (5, 7)), -177951),
    (((0, 3), (1, 6), (5, 8)), -362562),
    (((0, 3), (2, 7), (4, 5)), 454551),
    (((0, 3), (2, 7), (4, 8)), 101579),
    (((0, 3), (2, 7), (4, 10)), -98146),
    (((0, 3), (2, 7), (5, 6)), 338794),
    (((0, 3), (2, 7), (5, 8)), 362562),
    (((0, 3), (2, 7), (6, 8)), 277052),
    (((0, 3), (2, 7), (9, 10)), -685627),
    (((0, 3), (2, 7), (9, 14)), 49965),
    (((0, 3), (2, 7), (10, 11)), -747970),
    (((0, 3), (2, 7), (10, 14)), -759848),
    (((0, 3), (2, 7), (11, 14)), -717050),
    (((0, 3), (4, 5), (6, 8)), -976865),
    (((0, 3), (4, 5), (7, 10)), -240114),
    (((0, 3), (4, 5), (9, 10)), -368077),
    (((0, 3), (4, 7), (5, 6)), -274614),
    (((0, 3), (4, 7), (5, 8)), -210319),
    (((0, 3), (4, 7), (6, 8)), -50594),
    (((0, 3), (4, 7), (9, 10)), -1431714),
    (((0, 3), (4, 7), (9, 14)), 183443),
    (((0, 3), (4, 7), (10, 11)), -130107),
    (((0, 3), (4, 7), (10, 14)), -219218),
    (((0, 3), (4, 7), (11, 14)), 158198),
    (((0, 3), (4, 8), (5, 6)), 747970),
    (((0, 3), (4, 8), (5, 7)), -229800),
    (((0, 3), (4, 10), (5, 7)), 176125),
    (((0, 3), (4, 10), (7, 9)), 358060),
    (((0, 3), (4, 10), (7, 11)), -292844),
    (((0, 3), (4, 10), (9, 14)), -160561),
    (((0, 3), (4, 10), (11, 14)), 399034),
    (((0, 3), (5, 7), (6, 8)), 254296),
    (((0, 3), (5, 7), (9, 10)), -48304),
    (((0, 3), (7, 9), (10, 11)), 274614),
    (((0, 3), (7, 9), (10, 14)), 219218),
    (((0, 3), (7, 9), (11, 14)), 259753),
    (((0, 3), (7, 10), (9, 14)), 11912),
    (((0, 3), (7, 10), (11, 14)), -572833),
    (((0, 3), (7, 11), (9, 10)), 182969),
    (((0, 3), (7, 11), (9, 14)), 205607),
    (((0, 3), (7, 11), (10, 14)), 759848),
    (((0, 3), (9, 10), (11, 14)), -566052),
    (((0, 3), (9, 14), (10, 11)), -338794),
    (((0, 4), (1, 3), (2, 7)), -11760),
    (((0, 4), (1, 3), (5, 6)), 292844),
    (((0, 4), (1, 3), (5, 7)), -192114),
    (((0, 4), (1, 3), (5, 8)), 229800),
    (((0, 4), (1, 3), (6, 8)), -302563),
    (((0, 4), (1, 3), (7, 9)), -155127),
    (((0, 4), (1, 3), (7, 10)), -20998),
    (((0, 4), (1, 3), (9, 10)), -147154),
    (((0, 4), (1, 5), (2, 7)), -301510),
    (((0, 4), (1, 5), (3, 7)), 110144),
    (((0, 4), (1, 5), (3, 9)), 83065),
    (((0, 4), (1, 5), (6, 8)), 129774),
    (((0, 4), (1, 5), (7, 9)), -149576),
    (((0, 4), (1, 5), (7, 10)), -72802),
    (((0, 4), (1, 5), (9, 10)), -211286),
    (((0, 4), (1, 6), (2, 7)), -17810),
    (((0, 4), (1, 6), (3, 7)), 9584),
    (((0, 4), (1, 6), (5, 7)), 57456),
    (((0, 4), (1, 6), (5, 8)), -101579),
    (((0, 4), (2, 7), (5, 6)), -205607),
    (((0, 4), (2, 7), (5, 8)), -237630),
    (((0, 4), (2, 7), (6, 8)), -33785),
    (((0, 4), (3, 7), (5, 6)), -182969),
    (((0, 4), (3, 7), (5, 8)), -130252),
    (((0, 4), (3, 7), (6, 8)), -134286),
    (((0, 4), (3, 7), (9, 10)), -156956),
    (((0, 4), (3, 7), (9, 14)), -98447),
    (((0, 4), (3, 7), (10, 11)), 35357),
    (((0, 4), (3, 7), (10, 14)), -11912),
    (((0, 4), (3, 7), (11, 14)), 43026),
    (((0, 4), (3, 9), (7, 10)), 203635),
    (((0, 4), (3, 9), (7, 11)), -57456),
    (((0, 4), (3, 9), (10, 11)), 177951),
    (((0, 4), (3, 9), (10, 14)), 160561),
    (((0, 4), (3, 9), (11, 14)), 146513),
    (((0, 4), (5, 7), (6, 8)), 71291),
    (((0, 4), (5, 7), (9, 10)), 23996),
    (((0, 4), (7, 9), (10, 11)), -82267),
    (((0, 4), (7, 9), (10, 14)), -183443),
    (((0, 4), (7, 9), (11, 14)), -118905),
    (((0, 4), (7, 10), (9, 14)), 98447),
    (((0, 4), (7, 10), (11, 14)), -111241),
    (((0, 4), (7, 11), (9, 10)), -9584),
    (((0, 4), (7, 11), (9, 14)), 17810),
    (((0, 4), (7, 11), (10, 14)), -49965),
    (((0, 4), (9, 10), (11, 14)), -267135),
    (((0, 4), (9, 14), (10, 11)), 165411),
    (((1, 3), (4, 5), (6, 8)), -482538),
    (((1, 3), (4, 5), (6, 12)), -264170),
    (((1, 3), (4, 5), (7, 9)), -27478),
    (((1, 3), (4, 5), (7, 10)), -134883),
    (((1, 3), (4, 5), (7, 11)), 265655),
    (((1, 3), (4, 5), (8, 10)), 180547),
    (((1, 3), (4, 5), (8, 11)), 127358),
    (((1, 3), (4, 5), (8, 12)), -22303),
    (((1, 3), (4, 5), (9, 10)), 778266),
    (((1, 3), (4, 5), (9, 14)), 3907),
    (((1, 3), (4, 5), (10, 11)), 316500),
    (((1, 3), (4, 5), (10, 14)), 172512),
    (((1, 3), (4, 5), (11, 12)), 373897),
    (((1, 3), (4, 5), (11, 14)), -14928),
    (((1, 3), (4, 5), (12, 14)), 245484),
    (((1, 3), (4, 7), (5, 6)), 313209),
    (((1, 3), (4, 7), (5, 8)), 606409),
    (((1, 3), (4, 7), (5, 11)), -399642),
    (((1, 3), (4, 7), (6, 8)), -698546),
    (((1, 3), (4, 7), (6, 12)), 53195),
    (((1, 3), (4, 7), (8, 10)), -87324),
    (((1, 3), (4, 7), (8, 11)), 178450),
    (((1, 3), (4, 7), (8, 12)), 357470),
    (((1, 3), (4, 7), (9, 10)), 275555),
    (((1, 3), (4, 7), (9, 14)), 66929),
    (((1, 3), (4, 7), (10, 11)), 152811),
    (((1, 3), (4, 7), (10, 14)), 276274),
    (((1, 3), (4, 7), (11, 12)), 519564),
    (((1, 3), (4, 7), (11, 14)), -174683),
    (((1, 3), (4, 7), (12, 14)), -171158),
    (((1, 3), (4, 8), (5, 6)), -251324),
    (((1, 3), (4, 8), (5, 7)), -363770),
    (((1, 3), (4, 8), (5, 11)), 397152),
    (((1, 3), (4, 8), (6, 12)), -34424),
    (((1, 3), (4, 8), (7, 9)), -47504),
    (((1, 3), (4, 8), (7, 10)), 236768),
    (((1, 3), (4, 8), (7, 11)), -83776),
    (((1, 3), (4, 8), (9, 10)), 115810),
    (((1, 3), (4, 8), (9, 14)), -128485),
    (((1, 3), (4, 8), (10, 11)), 42932),
    (((1, 3), (4, 8), (10, 14)), 56016),
    (((1, 3), (4, 8), (11, 12)), 317491),
    (((1, 3), (4, 8), (11, 14)), 8374),
    (((1, 3), (4, 8), (12, 14)), 45556),
    (((1, 3), (4, 10), (5, 6)), -295835),
    (((1, 3), (4, 10), (5, 7)), 73942),
    (((1, 3), (4, 10), (5, 8)), -319355),
    (((1, 3), (4, 10), (5, 11)), -69774),
    (((1, 3), (4, 10), (6, 8)), -227384),
    (((1, 3), (4, 10), (6, 12)), -35877),
    (((1, 3), (4, 10), (7, 9)), -375304),
    (((1, 3), (4, 10), (7, 11)), -384866),
    (((1, 3), (4, 10), (8, 11)), -236185),
    (((1, 3), (4, 10), (8, 12)), -343617),
    (((1, 3), (4, 10), (9, 14)), 34424),
    (((1, 3), (4, 10), (11, 12)), -173974),
    (((1, 3), (4, 10), (11, 14)), -595694),
    (((1, 3), (4, 10), (12, 14)), -105118),
    (((1, 3), (5, 6), (7, 9)), -229639),
    (((1, 3), (5, 6), (7, 10)), -248028),
    (((1, 3), (5, 6), (7, 11)), -32610),
    (((1, 3), (5, 6), (8, 10)), 125860),
    (((1, 3), (5, 6), (8, 11)), 369607),
    (((1, 3), (5, 6), (8, 12)), 407090),
    (((1, 3), (5, 6), (9, 10)), -238537),
    (((1, 3), (5, 6), (9, 14)), -47055),
    (((1, 3), (5, 6), (10, 11)), 49113),
    (((1, 3), (5, 6), (10, 14)), -115391),
    (((1, 3), (5, 6), (11, 12)), 187994),
    (((1, 3), (5, 6), (11, 14)), 4458),
    (((1, 3), (5, 6), (12, 14)), 139393),
    (((1, 3), (5, 7), (6, 8)), -265014),
    (((1, 3), (5, 7), (6, 12)), 60427),
    (((1, 3), (5, 7), (8, 10)), 178595),
    (((1, 3), (5, 7), (8, 11)), 756729),
    (((1, 3), (5, 7), (8, 12)), 539112),
    (((1, 3), (5, 7), (9, 10)), 274069),
    (((1, 3), (5, 7), (9, 14)), -344539),
    (((1, 3), (5, 7), (10, 11)), 132725),
    (((1, 3), (5, 7), (10, 14)), 104265),
    (((1, 3), (5, 7), (11, 12)), 587053),
    (((1, 3), (5, 7), (11, 14)), 108230),
    (((1, 3), (5, 7), (12, 14)), 29760),
    (((1, 3), (5, 8), (7, 9)), 41616),
    (((1, 3), (5, 8), (7, 10)), -42804),
    (((1, 3), (5, 8), (7, 11)), -150902),
    (((1, 3), (5, 8), (9, 10)), -28080),
    (((1, 3), (5, 8), (9, 14)), 260362),
    (((1, 3), (5, 8), (10, 11)), -109470),
    (((1, 3), (5, 8), (10, 14)), -14557),
    (((1, 3), (5, 8), (11, 12)), 114246),
    (((1, 3), (5, 8), (11, 14)), -105818),
    (((1, 3), (5, 8), (12, 14)), -53030),
    (((1, 3), (5, 11), (6, 8)), 112427),
    (((1, 3), (5, 11), (7, 9)), -71359),
    (((1, 3), (5, 11), (7, 10)), -233318),
    (((1, 3), (5, 11), (8, 10)), -9865),
    (((1, 3), (5, 11), (8, 12)), -133855),
    (((1, 3), (5, 11), (9, 10)), -98969),
    (((1, 3), (5, 11), (9, 14)), 7618),
    (((1, 3), (5, 11), (10, 14)), -256385),
    (((1, 3), (6, 8), (7, 9)), 36983),
    (((1, 3), (6, 8), (7, 10)), 97128),
    (((1, 3), (6, 8), (7, 11)), 7401),
    (((1, 3), (6, 8), (9, 10)), 204031),
    (((1, 3), (6, 8), (9, 14)), 95793),
    (((1, 3), (6, 8), (10, 11)), 494350),
    (((1, 3), (6, 8), (10, 14)), 358655),
    (((1, 3), (6, 8), (11, 12)), 140925),
    (((1, 3), (6, 8), (11, 14)), 413096),
    (((1, 3), (6, 8), (12, 14)), -9127),
    (((1, 3), (6, 12), (7, 9)), 106789),
    (((1, 3), (6, 12), (7, 10)), -124624),
    (((1, 3), (6, 12), (7, 11)), -7618),
    (((1, 3), (6, 12), (9, 10)), -172955),
    (((1, 3), (7, 9), (8, 10)), 36631),
    (((1, 3), (7, 9), (8, 11)), -98206),
    (((1, 3), (7, 9), (8, 12)), -105933),
    (((1, 3), (7, 9), (10, 11)), -232838),
    (((1, 3), (7, 9), (10, 14)), -343424),
    (((1, 3), (7, 9), (11, 12)), 82518),
    (((1, 3), (7, 9), (11, 14)), -238163),
    (((1, 3), (7, 10), (8, 11)), 141305),
    (((1, 3), (7, 10), (8, 12)), 117830),
    (((1, 3), (7, 10), (9, 14)), 197241),
    (((1, 3), (7, 10), (11, 12)), 479021),
    (((1, 3), (7, 10), (11, 14)), -137198),
    (((1, 3), (7, 11), (8, 10)), 87132),
    (((1, 3), (7, 11), (8, 12)), 91397),
    (((1, 3), (7, 11), (9, 10)), 207759),
    (((1, 3), (7, 11), (9, 14)), 284112),
    (((1, 3), (7, 11), (10, 14)), 406579),
    (((1, 3), (8, 10), (9, 14)), 164362),
    (((1, 3), (8, 10), (11, 12)), -162279),
    (((1, 3), (8, 10), (11, 14)), 105140),
    (((1, 3), (8, 11), (9, 10)), -357015),
    (((1, 3), (8, 11), (9, 14)), -135738),
    (((1, 3), (8, 11), (10, 14)), -84577),
    (((1, 3), (8, 12), (9, 10)), -210195),
    (((1, 3), (8, 12), (9, 14)), 77162),
    (((1, 3), (8, 12), (10, 11)), 210370),
    (((1, 3), (8, 12), (10, 14)), -76140),
    (((1, 3), (8, 12), (11, 14)), 7925),
    (((1, 3), (9, 10), (11, 12)), -73131),
    (((1, 3), (9, 10), (11, 14)), -51926),
    (((1, 3), (9, 14), (10, 11)), -57102),
    (((1, 3), (9, 14), (11, 12)), -59734),
    (((1, 3), (10, 14), (11, 12)), 56246),
    (((1, 4), (3, 7), (5, 6)), 628585),
    (((1, 4), (3, 7), (5, 8)), 1069205),
    (((1, 4), (3, 7), (5, 11)), 102729),
    (((1, 4), (3, 7), (6, 8)), 1220337),
    (((1, 4), (3, 7), (8, 10)), -17106),
    (((1, 4), (3, 7), (8, 11)), 474387),
    (((1, 4), (3, 7), (8, 12)), 328937),
    (((1, 4), (3, 7), (9, 10)), -313574),
    (((1, 4), (3, 7), (9, 14)), -63666),
    (((1, 4), (3, 7), (10, 11)), -477871),
    (((1, 4), (3, 7), (10, 14)), -471315),
    (((1, 4), (3, 7), (11, 12)), 409058),
    (((1, 4), (3, 7), (11, 14)), 53614),
    (((1, 4), (5, 6), (7, 9)), -252814),
    (((1, 4), (5, 6), (7, 10)), -360988),
    (((1, 4), (5, 6), (7, 11)), -169734),
    (((1, 4), (5, 6), (8, 10)), -120521),
    (((1, 4), (5, 6), (8, 11)), 927227),
    (((1, 4), (5, 6), (8, 12)), 1634255),
    (((1, 4), (5, 6), (9, 10)), -626121),
    (((1, 4), (5, 6), (9, 14)), -64171),
    (((1, 4), (5, 6), (10, 11)), -882782),
    (((1, 4), (5, 6), (10, 14)), -780070),
    (((1, 4), (5, 6), (11, 12)), 144775),
    (((1, 4), (5, 6), (11, 14)), -942182),
    (((1, 4), (5, 7), (6, 8)), -378910),
    (((1, 4), (5, 7), (8, 10)), 78768),
    (((1, 4), (5, 7), (8, 11)), 155850),
    (((1, 4), (5, 7), (8, 12)), -29888),
    (((1, 4), (5, 7), (9, 10)), 938486),
    (((1, 4), (5, 7), (9, 14)), -272724),
    (((1, 4), (5, 7), (10, 11)), -309780),
    (((1, 4), (5, 7), (10, 14)), -220006),
    (((1, 4), (5, 7), (11, 12)), -178868),
    (((1, 4), (5, 7), (11, 14)), 75780),
    (((1, 4), (5, 8), (7, 9)), 41590),
    (((1, 4), (5, 8), (7, 10)), 2694),
    (((1, 4), (5, 8), (7, 11)), -254095),
    (((1, 4), (5, 8), (9, 10)), -717779),
    (((1, 4), (5, 8), (9, 14)), -125793),
    (((1, 4), (5, 8), (10, 11)), -553095),
    (((1, 4), (5, 8), (10, 14)), -930044),
    (((1, 4), (5, 8), (11, 12)), 43720),
    (((1, 4), (5, 8), (11, 14)), -847923),
    (((1, 4), (5, 11), (7, 9)), 200626),
    (((1, 4), (5, 11), (7, 10)), 329133),
    (((1, 4), (5, 11), (8, 10)), 537971),
    (((1, 4), (5, 11), (8, 12)), -179970),
    (((1, 4), (5, 11), (9, 10)), 488400),
    (((1, 4), (5, 11), (9, 14)), 164988),
    (((1, 4), (5, 11), (10, 14)), -273620),
    (((1, 4), (6, 8), (7, 9)), 220813),
    (((1, 4), (6, 8), (7, 10)), 832903),
    (((1, 4), (6, 8), (7, 11)), -41257),
    (((1, 4), (6, 8), (9, 10)), 374311),
    (((1, 4), (6, 8), (9, 14)), 76140),
    (((1, 4), (7, 9), (8, 11)), 94409),
    (((1, 4), (7, 9), (8, 12)), 174901),
    (((1, 4), (7, 10), (8, 11)), 489694),
    (((1, 4), (7, 10), (8, 12)), 426254),
    (((1, 4), (7, 10), (9, 14)), -253971),
    (((1, 4), (7, 10), (11, 12)), 353674),
    (((1, 4), (7, 11), (8, 10)), -141592),
    (((1, 4), (7, 11), (8, 12)), -41086),
    (((1, 4), (7, 11), (9, 10)), 200004),
    (((1, 4), (7, 11), (9, 14)), -643377),
    (((1, 4), (7, 11), (10, 14)), 214900),
    (((1, 4), (8, 10), (9, 14)), 287601),
    (((1, 4), (8, 10), (11, 12)), -8637),
    (((1, 4), (8, 11), (9, 10)), 28706),
    (((1, 4), (8, 11), (9, 14)), -103273),
    (((1, 4), (8, 11), (10, 14)), 295181),
    (((1, 4), (8, 12), (9, 14)), -148460),
    (((1, 4), (8, 12), (10, 11)), 114921),
    (((1, 4), (8, 12), (10, 14)), -6614),
    (((1, 4), (9, 10), (11, 12)), 100369),
    (((1, 4), (9, 14), (10, 11)), -529982),
    (((1, 4), (9, 14), (11, 12)), 221324),
    (((1, 4), (10, 14), (11, 12)), 371012),
    (((1, 5), (3, 4), (7, 10)), -48427),
    (((1, 5), (3, 4), (7, 11)), 17792),
    (((1, 5), (3, 4), (8, 10)), 186840),
    (((1, 5), (3, 4), (8, 11)), 838859),
    (((1, 5), (3, 4), (8, 12)), 724129),
    (((1, 5), (3, 4), (9, 10)), -456978),
    (((1, 5), (3, 4), (9, 14)), -88999),
    (((1, 5), (3, 4), (10, 11)), 408395),
    (((1, 5), (3, 4), (10, 14)), 613245),
    (((1, 5), (3, 4), (11, 12)), 572507),
    (((1, 5), (3, 7), (4, 8)), 249754),
    (((1, 5), (3, 7), (4, 10)), -71196),
    (((1, 5), (3, 7), (8, 10)), 41257),
    (((1, 5), (3, 7), (8, 11)), -349751),
    (((1, 5), (3, 7), (8, 12)), -295521),
    (((1, 5), (3, 7), (9, 14)), 50169),
    (((1, 5), (3, 7), (10, 11)), -483152),
    (((1, 5), (3, 7), (10, 14)), 74708),
    (((1, 5), (3, 7), (11, 12)), -367697),
    (((1, 5), (4, 7), (8, 10)), 63320),
    (((1, 5), (4, 7), (8, 11)), 461508),
    (((1, 5), (4, 7), (8, 12)), 766962),
    (((1, 5), (4, 7), (9, 10)), -421127),
    (((1, 5), (4, 7), (9, 14)), 22952),
    (((1, 5), (4, 7), (10, 11)), -118429),
    (((1, 5), (4, 7), (10, 14)), 451177),
    (((1, 5), (4, 7), (11, 12)), 602858),
    (((1, 5), (4, 8), (7, 10)), 222438),
    (((1, 5), (4, 8), (7, 11)), 7658),
    (((1, 5), (4, 8), (9, 10)), 187505),
    (((1, 5), (4, 8), (9, 14)), 57139),
    (((1, 5), (4, 8), (10, 11)), 383253),
    (((1, 5), (4, 8), (10, 14)), 165916),
    (((1, 5), (4, 8), (11, 12)), 1173727),
    (((1, 5), (4, 10), (7, 11)), -158719),
    (((1, 5), (4, 10), (8, 11)), -380008),
    (((1, 5), (4, 10), (8, 12)), 81181),
    (((1, 5), (4, 10), (9, 14)), 278203),
    (((1, 5), (4, 10), (11, 12)), -447314),
    (((1, 5), (7, 10), (8, 11)), -668474),
    (((1, 5), (7, 10), (8, 12)), -94409),
    (((1, 5), (7, 10), (9, 14)), -199214),
    (((1, 5), (7, 10), (11, 12)), -454960),
    (((1, 5), (7, 11), (8, 10)), -23760),
    (((1, 5), (7, 11), (8, 12)), -281807),
    (((1, 5), (7, 11), (9, 14)), -695283),
    (((1, 5), (8, 10), (9, 14)), 165600),
    (((1, 5), (8, 10), (11, 12)), -170116),
    (((1, 5), (8, 11), (9, 10)), -353674),
    (((1, 5), (8, 11), (9, 14)), -373203),
    (((1, 5), (8, 12), (9, 10)), -275270),
    (((1, 5), (8, 12), (9, 14)), -339965),
    (((1, 5), (8, 12), (10, 11)), -808552),
    (((1, 5), (9, 14), (10, 11)), -504636),
    (((1, 5), (9, 14), (11, 12)), -86976),
    (((1, 6), (3, 4), (5, 7)), 521139),
    (((1, 6), (3, 4), (5, 8)), -1098342),
    (((1, 6), (3, 4), (5, 11)), 343339),
    (((1, 6), (3, 4), (7, 10)), -136769),
    (((1, 6), (3, 4), (7, 11)), -162491),
    (((1, 6), (3, 4), (8, 10)), 103969),
    (((1, 6), (3, 4), (8, 11)), 206412),
    (((1, 6), (3, 4), (8, 12)), 229639),
    (((1, 6), (3, 4), (9, 14)), -130266),
    (((1, 6), (3, 4), (10, 11)), 49093),
    (((1, 6), (3, 4), (11, 12)), 201554),
    (((1, 6), (3, 7), (4, 5)), 221974),
    (((1, 6), (3, 7), (4, 8)), 435841),
    (((1, 6), (3, 7), (4, 10)), -320186),
    (((1, 6), (3, 7), (5, 8)), 280724),
    (((1, 6), (3, 7), (5, 11)), 111574),
    (((1, 6), (3, 7), (8, 10)), 91568),
    (((1, 6), (3, 7), (8, 11)), -69048),
    (((1, 6), (3, 7), (10, 11)), -137335),
    (((1, 6), (3, 7), (11, 12)), -204031),
    (((1, 6), (4, 5), (7, 10)), -280169),
    (((1, 6), (4, 5), (7, 11)), -93223),
    (((1, 6), (4, 5), (8, 10)), 133987),
    (((1, 6), (4, 5), (8, 11)), -986868),
    (((1, 6), (4, 5), (9, 14)), -74326),
    (((1, 6), (4, 5), (10, 11)), -494950),
    (((1, 6), (4, 7), (5, 11)), 82587),
    (((1, 6), (4, 7), (8, 10)), 384220),
    (((1, 6), (4, 7), (8, 11)), 42804),
    (((1, 6), (4, 7), (9, 14)), 53030),
    (((1, 6), (4, 7), (10, 11)), -31835),
    (((1, 6), (4, 8), (5, 7)), 493702),
    (((1, 6), (4, 8), (7, 10)), -889454),
    (((1, 6), (4, 8), (7, 11)), -178595),
    (((1, 6), (4, 8), (9, 14)), -29760),
    (((1, 6), (4, 10), (5, 7)), -12286),
    (((1, 6), (4, 10), (5, 11)), 153550),
    (((1, 6), (4, 10), (7, 11)), -77267),
    (((1, 6), (4, 10), (9, 14)), 59562),
    (((1, 6), (5, 7), (10, 11)), 193253),
    (((3, 4), (5, 7), (8, 10)), -86426),
    (((3, 4), (5, 7), (8, 11)), -73473),
    (((3, 4), (5, 7), (8, 12)), 5106),
    (((3, 4), (5, 7), (10, 11)), -378288),
    (((3, 4), (5, 7), (11, 12)), -241696),
    (((3, 4), (5, 8), (7, 10)), -464202),
    (((3, 4), (5, 8), (7, 11)), 50875),
    (((3, 4), (5, 8), (10, 11)), 178780),
    (((3, 4), (5, 8), (11, 12)), 396746),
    (((3, 4), (5, 11), (7, 10)), 190775),
    (((3, 4), (5, 11), (8, 10)), 165352),
    (((3, 4), (7, 10), (8, 11)), 671524),
    (((3, 4), (7, 10), (8, 12)), 634863),
    (((3, 4), (7, 11), (8, 10)), -379252),
    (((3, 4), (7, 11), (8, 12)), 273620),
    (((4, 5), (7, 11), (8, 10)), -266841),
    (((4, 7), (5, 11), (8, 10)), 266841),
]


def finish():
    start = time.monotonic()
    info = np.finfo(np.float64)
    require(sys.float_info.radix == 2 and info.nmant == 52 and info.maxexp == 1024, "binary64")
    require(np.iinfo(np.int64).max == I64-1 and np.iinfo(np.int32).max == 2**31-1,
            "integer widths")
    pts, group, placements, bonds = geometry()
    weights, scale, shifted = operator(pts, group, placements, bonds, DATA, DEN, LOWER)
    tables = swap_tables(weights)
    reps, total = mask_orbits(group)
    check_action(group, reps)
    covered = 0
    margins = []
    for chi in characters():
        block = sector(reps, chi)
        n = len(block[0])
        covered += n
        J = congruence(block, tables)
        margin, precision = positive(J)
        margins.append(margin)
        print("character", chi, "dimension", n, "residual margin", margin, "precision", precision,
              file=sys.stderr, flush=True)
        del J, block
    require(covered == math.comb(NS, HALF) == total, "middle sector coverage")
    # Sixteen spins 1/2 carry integer total spin only; multiplicity of spin 8-k:
    highest = [math.comb(NS, k)-(math.comb(NS, k-1) if k else 0) for k in range(HALF+1)]
    require(all(m > 0 for m in highest) and sum(highest) == covered and
            sum((NS+1-2*k)*m for k, m in enumerate(highest)) == 2**NS, "full spin coverage")
    require(all(m > 0 for m in margins) and Fraction(shifted, scale) >= Fraction(LOWER),
            "lower endpoint")
    # Upper end: nearest-neighbour singlets tiling the doubled cell with periods (4,0),(0,2).
    cell = [(1, 0), (0, 1), (1, 1), (3, 0), (2, 1), (3, 1)]
    pairs = (((1, 0), (0, 1)), ((1, 1), (2, 1)), ((3, 0), (3, 1)))
    require(sorted(p for e in pairs for p in e) == sorted(cell) and
            all(nn(a, b) for a, b in pairs) and
            len({(p[0] % 4, p[1] % 2) for p in cell}) == 6 and
            sum(1 for x in range(4) for y in range(2) if site((x, y))) == 6, "singlet covering")
    require(Fraction(-3, 4)*len(pairs)/len(cell) == Fraction(UPPER) and
            Fraction(LOWER) < Fraction(UPPER), "upper endpoint")
    print("covered", covered, 2**NS, "words", len(weights), "smallest margin", min(margins),
          "seconds", round(time.monotonic()-start, 2), file=sys.stderr)
    print(json.dumps({"interval": [LOWER, UPPER]}))


if __name__ == "__main__":
    finish()

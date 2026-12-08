"""Desk 5 -- THE WASH-OUT LEMMA (W).  Shared primitives.

Encoding (tl.py convention): poset of order n = tuple `rows` of n ints;
bit j of rows[i]  <=>  j < i.   Element indices 0..n-1.

Everything here is exact integer arithmetic.
"""
import struct, sys, time

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def read_bin(path, n):
    rec = 2 * n
    data = open(path, 'rb').read()
    assert len(data) % rec == 0, (path, len(data), rec)
    return [struct.unpack('<%dH' % n, data[o:o + rec]) for o in range(0, len(data), rec)]


def up_masks(rows):
    n = len(rows)
    up = [0] * n
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            up[j] |= 1 << i
            r ^= b
    return up


def down_masks(rows):
    """transitive closure of the down-set rows (rows are assumed closed)."""
    n = len(rows)
    d = list(rows)
    changed = True
    while changed:
        changed = False
        for i in range(n):
            m = d[i]
            extra = 0
            r = m
            while r:
                b = r & -r
                j = b.bit_length() - 1
                extra |= d[j]
                r ^= b
            if extra | m != m:
                d[i] = m | extra
                changed = True
    return tuple(d)


def is_closed(rows):
    n = len(rows)
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            j = b.bit_length() - 1
            if (rows[j] | r) != r:
                return False
            r ^= b
    return True


def ideals(rows):
    """All down-sets (ideals) of the poset, as bitmasks; sorted by popcount then value."""
    n = len(rows)
    seen = {0}
    frontier = [0]
    out = [0]
    while frontier:
        new = []
        for I in frontier:
            comp = ((1 << n) - 1) ^ I
            m = comp
            while m:
                b = m & -m
                x = b.bit_length() - 1
                m ^= b
                if rows[x] & comp == 0:          # x minimal among the remaining
                    J = I | b
                    if J not in seen:
                        seen.add(J)
                        new.append(J)
                        out.append(J)
        frontier = new
    out.sort(key=lambda S: (bin(S).count('1'), S))
    return out


def filter_masks(rows):
    """All up-sets (filters) of the poset, as bitmasks."""
    n = len(rows)
    full = (1 << n) - 1
    return [full ^ I for I in ideals(rows)]


def e_ideals(rows, idl=None):
    """e(J) for every ideal J (dict mask -> count), via 'sum over maximal elements'."""
    n = len(rows)
    if idl is None:
        idl = ideals(rows)
    up = up_masks(rows)
    e = {0: 1}
    for J in idl:
        if J == 0:
            continue
        t = 0
        m = J
        while m:
            b = m & -m
            x = b.bit_length() - 1
            m ^= b
            if up[x] & J == 0:                    # x maximal in J
                t += e[J ^ b]
        e[J] = t
    return e


def e_filters(rows, flt=None):
    """e(U) for every up-set U (dict mask -> count), via 'sum over minimal elements'."""
    n = len(rows)
    if flt is None:
        flt = filter_masks(rows)
    e = {0: 1}
    for U in sorted(flt, key=lambda S: (bin(S).count('1'), S)):
        if U == 0:
            continue
        t = 0
        m = U
        while m:
            b = m & -m
            x = b.bit_length() - 1
            m ^= b
            if rows[x] & U == 0:                  # x minimal in U
                t += e[U ^ b]
        e[U] = t
    return e


def mu_all(rows):
    """For every ideal D of P return

         mu[D]  = sum_{J ideal, J subset D} e(J) e(P\\J)          = e(P + z below P\\D)
         nu[D][r] = sum_{J ideal, J subset D, r in J} e(J) e(P\\J)

    Computed by one pass over the nested pairs (J subset D); exact.
    """
    n = len(rows)
    full = (1 << n) - 1
    idl = ideals(rows)
    ei = e_ideals(rows, idl)
    ef = e_filters(rows)
    f = {J: ei[J] * ef[full ^ J] for J in idl}
    mu = {}
    nu = {}
    for D in idl:
        m = 0
        nv = [0] * n
        for J in idl:
            if J & ~D:
                continue
            v = f[J]
            if not v:
                continue
            m += v
            r = J
            while r:
                b = r & -r
                nv[b.bit_length() - 1] += v
                r ^= b
        mu[D] = m
        nu[D] = nv
    return idl, mu, nu


def tower_split(rows):
    """Decompose into ordinal-sum blocks (list of lists of element indices), greedy cut scan."""
    n = len(rows)
    R = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            R.add((b.bit_length() - 1, i))
            r ^= b
    remaining = list(range(n))
    blocks = []
    while remaining:
        m = len(remaining)
        best = None
        for mask in range(1, 1 << m):
            if mask == (1 << m) - 1:
                continue
            D = [remaining[k] for k in range(m) if mask >> k & 1]
            Dset = set(D)
            ok = True
            for i in remaining:
                if i in Dset:
                    continue
                # no predecessor of i inside D
                for j in Dset:
                    if (j, i) in R:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            if all((d, e) in R for d in D for e in remaining if e not in Dset):
                best = D
                break
        if best is None:
            blocks.append(remaining)
            break
        blocks.append(best)
        bs = set(best)
        remaining = [x for x in remaining if x not in bs]
    return blocks


def is_tower(rows):
    """True iff ordinal sum of blocks each a point or V3 (exactly one relation)."""
    n = len(rows)
    R = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            R.add((b.bit_length() - 1, i))
            r ^= b
    blocks = tower_split(rows)
    types = []
    for B in blocks:
        if len(B) == 1:
            types.append(1)
            continue
        if len(B) == 3:
            rel = [(a, b) for a in B for b in B if (a, b) in R]
            if len(rel) == 1:
                types.append(3)
                continue
        return False, None
    # blocks must be totally ordered by the relation and pairwise comparable
    for i in range(len(blocks)):
        for j in range(i + 1, len(blocks)):
            for a in blocks[i]:
                for b in blocks[j]:
                    if (a, b) not in R:
                        return False, None
    return True, types


def minima(rows):
    n = len(rows)
    return [i for i in range(n) if rows[i] == 0]


def maxima(rows):
    n = len(rows)
    up = up_masks(rows)
    return [i for i in range(n) if up[i] == 0]


def insert_below(rows, C):
    """Q = P + z (index n) below exactly the up-set C (bitmask over P)."""
    n = len(rows)
    q = list(rows) + [0]
    for j in range(n):
        if C >> j & 1:
            q[j] |= 1 << n
    return tuple(q)


def pair_counts(rows):
    """Exact e(Q) and N[x][y] = #LE with x before y (criterion.py ideal/filter DP)."""
    n = len(rows)
    size = 1 << n
    full = size - 1
    up = up_masks(rows)
    ordD = [0] * size
    ordU = [0] * size
    IDP = [0]
    IDQ = [0]
    for S in range(1, size):
        b = S & -S
        i = b.bit_length() - 1
        prev = S ^ b
        od = ordD[prev] | rows[i]
        ordD[S] = od
        if od & (full ^ S) == 0:
            IDP.append(S)
        ou = ordU[prev] | up[i]
        ordU[S] = ou
        if ou & (full ^ S) == 0:
            IDQ.append(S)
    P = [0] * size
    P[0] = 1
    for I in IDP[1:]:
        t = 0
        s = I
        while s:
            b = s & -s
            i = b.bit_length() - 1
            s ^= b
            if up[i] & I == 0:
                t += P[I ^ b]
        P[I] = t
    F = [0] * size
    F[0] = 1
    for U in IDQ[1:]:
        t = 0
        s = U
        while s:
            b = s & -s
            i = b.bit_length() - 1
            s ^= b
            if rows[i] & U == 0:
                t += F[U ^ b]
        F[U] = t
    total = P[full]
    N = [[0] * n for _ in range(n)]
    IDQset = set(IDQ)
    for Dm in IDP:
        Cm = full ^ Dm
        if Cm not in IDQset:
            continue
        v = P[Dm]
        if not v:
            continue
        s = Cm
        while s:
            b = s & -s
            i = b.bit_length() - 1
            s ^= b
            if rows[i] & Cm:
                continue
            w = v * F[Cm ^ b]
            if w:
                xx = Dm
                while xx:
                    bb = xx & -xx
                    x = bb.bit_length() - 1
                    xx ^= bb
                    N[x][i] += w
    return total, N


def classify(rows):
    """exact: e, naive, tight, interior pairs, fair pairs."""
    n = len(rows)
    T, N = pair_counts(rows)
    rel = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            rel.add((b.bit_length() - 1, i))
            r ^= b
    interior = []
    fair = []
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in rel or (y, x) in rel:
                continue
            c = 3 * N[x][y]
            if T <= c <= 2 * T:
                if c == T or c == 2 * T:
                    fair.append((x, y, N[x][y], T))
                else:
                    interior.append((x, y, N[x][y], T))
    naive = (len(interior) == 0)
    tight = naive and T >= 3 and T % 3 == 0 and len(fair) > 0
    return dict(T=T, naive=naive, tight=tight, fair=fair, interior=interior, N=N)


# ---------------------------------------------------------------- linear extensions
def lin_exts(rows):
    """All linear extensions of a small poset, as tuples (brute force)."""
    n = len(rows)
    out = []
    def rec(prefix, mask):
        if mask == (1 << n) - 1:
            out.append(tuple(prefix))
            return
        for x in range(n):
            if mask >> x & 1:
                continue
            if rows[x] & ~mask == 0:
                prefix.append(x)
                rec(prefix, mask | (1 << x))
                prefix.pop()
    rec([], 0)
    return out


def mu_bruteforce(rows, D):
    """sum over L in LE(P) of max{t : L[0..t-1] subset D} + 1  (== mu(D))."""
    n = len(rows)
    tot = 0
    for L in lin_exts(rows):
        g = 0
        for x in L:
            if D >> x & 1:
                g += 1
            else:
                break
        tot += g + 1
    return tot


def classify_bruteforce(rows):
    """pair probabilities by direct enumeration of LE (small n only)."""
    n = len(rows)
    LE = lin_exts(rows)
    T = len(LE)
    N = [[0] * n for _ in range(n)]
    for L in LE:
        pos = {x: i for i, x in enumerate(L)}
        for x in range(n):
            for y in range(n):
                if pos[x] < pos[y]:
                    N[x][y] += 1
    return T, N, LE

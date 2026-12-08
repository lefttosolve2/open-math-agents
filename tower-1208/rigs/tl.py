"""Tower-lemma workbench: bin decode, exact pair probabilities, tight/naive/tower tests, faces.
No external deps. Posets are tuples of down-set rows (bit j of row i  <=>  j < i).
"""
import struct, json, itertools, os

def read_bin(path, n):
    rec = 2 * n
    data = open(path, 'rb').read()
    assert len(data) % rec == 0, (path, len(data), rec)
    out = []
    for off in range(0, len(data), rec):
        out.append(struct.unpack('<%dH' % n, data[off:off + rec]))
    return out

def relset(rows):
    n = len(rows)
    return {(j, i) for i in range(n) for j in range(n) if rows[i] >> j & 1}

def closure(rows):
    n = len(rows)
    R = relset(rows)
    C = set(R)
    changed = True
    while changed:
        changed = False
        for (a, b) in list(C):
            for (c, d) in list(C):
                if b == c and (a, d) not in C:
                    C.add((a, d)); changed = True
    return C

def up_masks(rows):
    n = len(rows)
    up = [0] * n
    for i in range(n):
        for j in range(n):
            if rows[i] >> j & 1:
                up[j] |= 1 << i
    return up

def pair_counts(rows):
    """Exact T and N[x][y] = #LE with x before y, via ideals x filters (criterion.py method)."""
    n = len(rows); size = 1 << n; full = size - 1
    up = up_masks(rows)
    ordD = [0] * size; ordU = [0] * size; IDP = [0]; IDQ = [0]
    for S in range(1, size):
        b = S & -S; i = b.bit_length() - 1; prev = S ^ b
        od = ordD[prev] | rows[i]; ordD[S] = od
        if od & (full ^ S) == 0: IDP.append(S)
        ou = ordU[prev] | up[i]; ordU[S] = ou
        if ou & (full ^ S) == 0: IDQ.append(S)
    P = [0] * size; P[0] = 1
    for I in IDP[1:]:
        t = 0; s = I
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if up[i] & I == 0: t += P[I ^ b]
        P[I] = t
    F = [0] * size; F[0] = 1
    for U in IDQ[1:]:
        t = 0; s = U
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if rows[i] & U == 0: t += F[U ^ b]
        F[U] = t
    total = P[full]
    N = [[0] * n for _ in range(n)]
    IDQset = set(IDQ)
    for Dm in IDP:
        C = full ^ Dm
        if C not in IDQset: continue
        v = P[Dm]
        if not v: continue
        s = C
        while s:
            b = s & -s; i = b.bit_length() - 1; s ^= b
            if rows[i] & C: continue          # i must be minimal in C
            w = v * F[C ^ b]
            if w:
                xx = Dm
                while xx:
                    bb = xx & -xx; x = bb.bit_length() - 1; xx ^= bb
                    N[x][i] += w
    return total, N

def classify(rows):
    """Return dict with T, naive (no open-band pair), tight (rig), fair/interior pairs, min value."""
    n = len(rows)
    T, N = pair_counts(rows)
    interior = []; fair = []
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in relset(rows) or (y, x) in relset(rows):
                continue
            c = 3 * N[x][y]
            if T <= c <= 2 * T:
                if c == T or c == 2 * T: fair.append((x, y, N[x][y], T))
                else: interior.append((x, y, N[x][y], T))
    naive = (len(interior) == 0)
    tight = naive and T >= 3 and T % 3 == 0 and len(fair) > 0
    return dict(T=T, naive=naive, tight=tight, fair=fair, interior=interior, N=N)

def decomposition(rows):
    """Greedy ordinal-sum decomposition into indecomposable factors (as element-index lists)."""
    n = len(rows)
    full = (1 << n) - 1
    R = relset(rows)
    remaining = list(range(n))
    factors = []
    while remaining:
        m = len(remaining)
        # find smallest nonempty proper prefix ideal D (within 'remaining') that is a cut
        best = None
        for mask in range(1, 1 << m):
            if mask == (1 << m) - 1: continue
            D = [remaining[k] for k in range(m) if mask >> k & 1]
            Dset = set(D)
            # ideal within remaining: no edge from outside into D
            ok = True
            for (a, b) in R:
                if b in Dset and a not in Dset and a in set(remaining):
                    ok = False; break
            if not ok: continue
            # cut: every d in D below every e outside
            cut = all((d, e) in R for d in D for e in remaining if e not in Dset)
            if cut:
                best = D; break
        if best is None:
            factors.append(remaining); break
        factors.append(best)
        bs = set(best)
        remaining = [x for x in remaining if x not in bs]
    return factors

def is_tower(rows):
    """True iff Q is an ordinal sum of blocks each a point or V3 (2-chain + isolated point)."""
    n = len(rows)
    R = relset(rows)
    par = list(range(n))
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    for a in range(n):
        for b in range(a + 1, n):
            if (a, b) not in R and (b, a) not in R:
                par[find(a)] = find(b)
    blocks = {}
    for i in range(n):
        blocks.setdefault(find(i), []).append(i)
    blocks = list(blocks.values())
    for B in blocks:
        for C in blocks:
            if B is C: continue
            for a in B:
                for b in C:
                    if (a, b) not in R and (b, a) not in R: return False, None
    types = []
    for B in blocks:
        if len(B) == 1:
            types.append(1); continue
        if len(B) == 3:
            rel = [(a, b) for a in B for b in B if (a, b) in R]
            if len(rel) == 1: types.append(3); continue
        return False, None
    return True, types

def minmax(rows):
    n = len(rows); R = relset(rows)
    mn = [i for i in range(n) if not any((j, i) in R for j in range(n))]
    mx = [i for i in range(n) if not any((i, j) in R for j in range(n))]
    return mn, mx

def width_of(rows):
    n = len(rows); R = relset(rows)
    best = 1
    for mask in range(1 << n):
        c = bin(mask).count('1')
        if c <= best: continue
        el = [i for i in range(n) if mask >> i & 1]
        if all((a, b) not in R and (b, a) not in R for a in el for b in el if a != b):
            best = c
    return best

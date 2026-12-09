"""Desk 5 -- fast exact primitives: ideals-only pair counts for Q = P + z.

`fast_has_interior(rows)` decides naive-tightness exactly, using only the ideal
lattice (never a 2^n array):  N(x<i) = sum over ideals D with x in D and i minimal
in Q\\D of e(D) e(Q\\D\\{i}).

Validated against tl.classify (which uses the full 2^n ideal/filter DP) on every
poset of order <= 8 by w5_validate.py.
"""


def closure_up(rows):
    n = len(rows)
    up = [0] * n
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            up[b.bit_length() - 1] |= 1 << i
            r ^= b
    changed = True
    while changed:
        changed = False
        for x in range(n):
            m = up[x]
            t = m
            while t:
                b = t & -t
                y = b.bit_length() - 1
                t ^= b
                add = up[y] & ~m
                if add:
                    m |= add
                    changed = True
            up[x] = m
    return up


def ideals(rows):
    n = len(rows)
    full = (1 << n) - 1
    seen = {0}
    frontier = [0]
    out = [0]
    while frontier:
        new = []
        for I in frontier:
            comp = full ^ I
            m = comp
            while m:
                b = m & -m
                x = b.bit_length() - 1
                m ^= b
                if rows[x] & comp == 0:
                    J = I | b
                    if J not in seen:
                        seen.add(J)
                        new.append(J)
                        out.append(J)
        frontier = new
    out.sort(key=lambda S: (bin(S).count('1'), S))
    return out


def e_of_ideals(rows, idl, up):
    e = {0: 1}
    for J in idl:
        if not J:
            continue
        t = 0
        m = J
        while m:
            b = m & -m
            x = b.bit_length() - 1
            m ^= b
            if up[x] & J == 0:
                t += e[J ^ b]
        e[J] = t
    return e


def e_of_filters(rows, flt):
    n = len(rows)
    e = {0: 1}
    for U in sorted(flt, key=lambda S: (bin(S).count('1'), S)):
        if not U:
            continue
        t = 0
        m = U
        while m:
            b = m & -m
            x = b.bit_length() - 1
            m ^= b
            if rows[x] & U == 0:
                t += e[U ^ b]
        e[U] = t
    return e


def pair_counts_fast(rows):
    n = len(rows)
    full = (1 << n) - 1
    up = closure_up(rows)
    idl = ideals(rows)
    e = e_of_ideals(rows, idl, up)
    flt = [full ^ D for D in idl]
    ef = e_of_filters(rows, flt)
    N = [[0] * n for _ in range(n)]
    for D in idl:
        C = full ^ D
        w = e[D]
        m = C
        while m:
            b = m & -m
            i = b.bit_length() - 1
            m ^= b
            if rows[i] & C:
                continue
            ww = w * ef[C ^ b]
            if not ww:
                continue
            xx = D
            while xx:
                bb = xx & -xx
                x = bb.bit_length() - 1
                xx ^= bb
                N[x][i] += ww
    return e[full], N, idl, e


def fast_has_interior(rows, want_pairs=False):
    n = len(rows)
    T, N, idl, e = pair_counts_fast(rows)
    rel = set()
    for i in range(n):
        r = rows[i]
        while r:
            b = r & -r
            rel.add((b.bit_length() - 1, i))
            r ^= b
    interior = []
    for x in range(n):
        for y in range(x + 1, n):
            if (x, y) in rel or (y, x) in rel:
                continue
            c = 3 * N[x][y]
            if T < c < 2 * T:
                interior.append((x, y, N[x][y], T))
                if not want_pairs:
                    return False, interior, T, N
    return (len(interior) == 0), interior, T, N

"""Cubic ice Ic: an exact rational enclosure of the configuration constant.

The upper certificate uses a 31-bond helical cut with a ternary state.
Float32 powers only propose candidates. The exhaustive inequality is checked
on integer vectors. The separate lower calculation uses rational weights.
See README.md for the graph reductions and arithmetic bounds.
"""

import json
from collections import Counter, defaultdict
from fractions import Fraction
import math
import sys
import time
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np


def C(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


BLOCK = 1 << 17


def maps(h, scratch):
    """Fixed-weight bit reversal plus the final-bit partition of each list.
    Use only the lower half of the weights. Complement reverses the order.
    The work arrays reuse space that later holds the power vector.
    """
    assert h % 2 == 1 and h < 31
    size = 1 << h
    rank = scratch[:size].view(np.uint32)
    weight = scratch[size : size + size // 4].view(np.uint8)
    rank[0] = weight[0] = 0
    for j in range(h):
        half = 1 << j
        extra = np.array([C(j, k + 1) for k in range(j + 1)], dtype=np.uint32)
        for b in range(0, half, BLOCK):
            r = min(half, b + BLOCK)
            weight[half + b : half + r] = weight[b:r] + np.uint8(1)
            rank[half + b : half + r] = rank[b:r] + extra[weight[b:r]]
    low = (h + 1) // 2
    tab = np.array(
        [int(format(i, "0%db" % low)[::-1], 2) for i in range(1 << low)], dtype=np.uint32
    )
    starts = [0]
    for k in range(low):
        starts.append(starts[-1] + C(h, k))
    assert starts[-1] == size // 2
    offsets = np.array(starts, dtype=np.uint32)
    rev = np.empty(size // 2, dtype=np.uint32)
    parity = np.empty(size // 2, dtype=np.uint8)
    for b in range(0, size, BLOCK):
        r = min(b + BLOCK, size)
        m = weight[b:r]
        keep = m < low
        indices = offsets[m[keep]] + rank[b:r][keep]
        a = np.arange(b, r, dtype=np.uint32)[keep]
        ar = (tab[a & ((1 << low) - 1)] << (h - low)) | (tab[a >> low] >> (2 * low - h))
        rev[indices] = rank[ar]
        parity[indices] = a & 1
    return [
        (rev[starts[k] : starts[k + 1]], parity[starts[k] : starts[k + 1]]) for k in range(low)
    ]


def rules(a):
    # State (i,z,long); the next long queue removes y and appends Y.
    # The first queue is a bits, the middle pair has total z.
    A = 1 << a
    rt = {}
    for i in range(A):
        x = i >> (a - 1)
        for z in range(3):
            for y in range(2):
                edges = []
                for e in range(2):
                    for Y in range(2):
                        X = y + z - Y - e
                        if 0 <= z - Y <= 1 and 0 <= X <= 1:
                            edges.append(((2 * i) % A + X, x + e, Y))
                rt[i, z, y] = edges
    return rt


def layout(a, h, k, t):
    # Each block uses lex order on the t-bit prefix and reverse-string
    # lex order on the remaining h-t bits, both at fixed weight.
    out = {}
    offset = 0
    for i in range(1 << a):
        for z in range(3):
            m = k - i.bit_count() - z
            for p in range(max(0, m - (h - t)), min(m, t) + 1):
                q = m - p
                nr, nc = C(t, p), C(h - t, q)
                out[i, z, p] = (offset, nr, nc)
                offset += nr * nc
    return out, offset


def view(buf, block):
    pos, rows, cols = block
    return buf[pos : pos + rows * cols].reshape(rows, cols)


def plan(a, h, k, rt):
    """Rectangle copies from suffix starts Y to prefix starts y, with no sparse matrix."""
    layouts = [layout(a, h, k, t) for t in range(h + 1)]
    n = layouts[0][1]
    assert all(m == n for d, m in layouts)
    plans = []
    for t in range(h):
        old = layouts[t][0]
        ops = []
        coverage = 0
        for (i, z, p1), db in layouts[t + 1][0].items():
            q = k - i.bit_count() - z - p1
            for y in (0, 1):
                p = p1 - y
                nr = C(t, p)
                if nr == 0:
                    continue
                start = C(t, p1) if y else 0
                dest = (db[0] + start * db[2], nr, db[2])
                src = []
                for j, Z, Y in rt[i, z, y]:
                    sb = old[j, Z, p]
                    left = C(h - t - 1, q + 1) if Y else 0
                    assert sb[1] == nr and left + db[2] <= sb[2]
                    src.append((sb, left))
                assert 1 <= len(src) <= 3
                ops.append((dest, src))
                coverage += nr * db[2]
        assert coverage == n
        plans.append(ops)
    return n, layouts[0][0], plans


def apply_step(v, w, ops):
    for dst, src in ops:
        target = view(w, dst)
        width = dst[2]
        b, j = src[0]
        x = view(v, b)[:, j : j + width]
        if len(src) == 1:
            target[:] = x
        else:
            b, j = src[1]
            np.add(x, view(v, b)[:, j : j + width], out=target)
            if len(src) == 3:
                b, j = src[2]
                target += view(v, b)[:, j : j + width]


def reverse_end(v, w, lay, k, perms):
    # The last layout has a fully forward prefix. Restart with a
    # fully reversed suffix. The outer (i,z) blocks are in the same order.
    for (i, z, _), (pos, _, n) in lay.items():
        m = k - i.bit_count() - z
        comp = m >= len(perms)
        r = perms[2 * len(perms) - 1 - m if comp else m][0]
        assert n == len(r)
        s = v[pos : pos + n]
        d = w[pos : pos + n]
        if comp:
            s, d = s[::-1], d[::-1]
        for b in range(0, n, BLOCK):
            d[b : b + BLOCK] = s[r[b : b + BLOCK]]


def to_integer(v):
    largest = float(v.max())
    if not 0 < float(v.min()) <= largest < math.inf:
        raise ArithmeticError("invalid candidate")
    # Each row has at most three terms. All later sums fit in uint32.
    limit = (2**32 - 1) // 3
    q = v.view(np.uint32)
    for b in range(0, len(v), BLOCK):
        a = np.rint(v[b : b + BLOCK].astype(np.float64) * (limit / largest))
        q[b : b + BLOCK] = np.clip(a, 1, limit).astype(np.uint32)
    return q


def compare_exact(q, s, plans, lay, k, perms, h, a, numer, denom):
    # Rows in q are in suffix-reversed order. In s they are in layout 1,
    # grouped first by the physical front bit y and then by reversed tail.
    if not (1 <= int(q.min()) and 3 * int(q.max()) < (1 << 32)):
        raise ArithmeticError("witness out of range")
    assert 0 < denom < (1 << 32) and 0 < numer < (1 << 32)
    # A snapshot is essential. The product stays fixed throughout this sweep.
    apply_step(q, s, plans[0])
    one, _ = layout(a, h, k, 1)
    seen = 0
    failed = 0
    for (i, z, _), (pos, _, n) in lay.items():
        m = k - i.bit_count() - z
        comp = m >= len(perms)
        parity = perms[h - m if comp else m][1]
        assert len(parity) == n
        if comp:
            parity = parity[::-1]
        u = q[pos : pos + n]
        for y in (0, 1):
            if (i, z, y) not in one:
                continue
            dest = view(s, one[i, z, y]).ravel()
            start = 0
            for b in range(0, n, BLOCK):
                idx = np.flatnonzero(parity[b : b + BLOCK] == (y ^ int(comp))) + b
                end = start + len(idx)
                if end > start:
                    dv = dest[start:end].astype(np.uint64)
                    vv = u[idx].astype(np.uint64)
                    bad = dv * np.uint64(denom) > vv * np.uint64(numer)
                    if np.any(bad):
                        failed += int(bad.sum())
                        fixes = (
                            dv[bad] * np.uint64(denom) + np.uint64(numer - 1)
                        ) // np.uint64(numer)
                        if 3 * int(fixes.max()) >= 1 << 32:
                            raise ArithmeticError("repaired entry out of range")
                        u[idx[bad]] = fixes.astype(np.uint32)
                start = end
            assert start == len(dest)
            seen += start
    assert seen == len(q)
    # A repaired vector must pass a fresh entire sweep before it can be used.
    return failed


def upper():
    """Verify Tq <= (22814768 / 10000000) q in one sector from each reversal pair."""
    a, h = 4, 25
    rt = rules(a)
    nmax = sum(C(a + h, 15 - z) for z in range(3))
    assert nmax == 222981435
    left = np.empty(nmax, np.float32)
    right = np.empty_like(left)
    perms = maps(h, left)
    checked = 0
    start = time.monotonic()
    num, den = 22814768, 10000000
    for k in range(15, -1, -1):
        n, lay, plans = plan(a, h, k, rt)
        assert n == sum(C(a + h, k - z) for z in range(3))
        v, w = left[:n], right[:n]
        v.fill(1)
        cycles = {15: 12, 14: 6, 13: 5, 12: 4, 0: 0}.get(k, 3)
        for _ in range(cycles):
            for ops in plans:
                apply_step(v, w, ops)
                v, w = w, v
            reverse_end(v, w, lay, k, perms)
            v, w = w, v
            v *= np.float32(1.0 / float(v.max()))
        q = to_integer(v)
        for step in range(48):
            count = compare_exact(q, w.view(np.uint32), plans, lay, k, perms, h, a, num, den)
            print(
                "sector",
                k,
                "size",
                n,
                "round",
                step,
                "violations",
                count,
                "elapsed",
                round(time.monotonic() - start, 2),
                file=sys.stderr,
                flush=True,
            )
            if count == 0:
                break
        else:
            raise ArithmeticError("integer inequality failed")
        checked += n
    assert checked == 3 * (1 << 28)
    assert 1510455826**2 * den >= num * 10**18
    return "1.510455826"


from functools import lru_cache
from itertools import permutations
from math import comb, factorial


LIMIT = 24


def diamond_ball(radius):
    # The A and B sublattices have coordinate sum 0 and 1, respectively.
    coords = [(0, 0, 0, 0)]
    index = {coords[0]: 0}
    neighbors = []
    for v in coords:
        sign = 1 - 2 * sum(v)
        row = []
        for i in range(4):
            w = tuple(x + (sign if i == k else 0) for k, x in enumerate(v))
            if sum(map(abs, w)) > radius:
                continue
            if w not in index:
                index[w] = len(coords)
                coords.append(w)
            u = index[w]
            # An edge is named by its A endpoint and coordinate direction.
            edge = 4 * (index[v] if sign == 1 else u) + i
            row.append((u, edge))
        neighbors.append(row)
    return coords, neighbors


def target_table(coords, neighbors, dest):
    distances = [sum(abs(a-b) for a,b in zip(v, coords[dest])) for v in coords]
    # Store only edges that can still reach the chosen endpoint in time.
    return [[[(w,e) for w,e in row if e not in (0,1) and distances[w] < r]
             for row in neighbors] for r in range(LIMIT//2)]


def half_paths(table, mid, steps):
    vertices, bonds, used = [mid], [], set()
    def visit(v, r):
        if r == 0:
            yield tuple(vertices), tuple(bonds)
            return
        for w, e in table[r][v]:
            if e in used:
                continue
            vertices.append(w)
            bonds.append(e)
            used.add(e)
            yield from visit(w, r-1)
            used.remove(e)
            bonds.pop()
            vertices.pop()
    yield from visit(mid, steps)


def path_masks(paths):
    # Lists of row numbers are packed into Python integer bitsets once.
    by_vertex, by_edge, by_repeats = defaultdict(list), defaultdict(list), defaultdict(list)
    for i, (vertices, edges) in enumerate(paths):
        distinct = set(vertices)
        by_repeats[len(vertices) - len(distinct)].append(i)
        for v in distinct:
            by_vertex[v].append(i)
        for e in edges:
            by_edge[e].append(i)
    def pack(rows):
        bits = bytearray(rows[-1]//8+1)
        for i in rows:
            bits[i//8] |= 1 << (i % 8)
        return int.from_bytes(bits, 'little')
    return [{key:pack(rows) for key,rows in tab.items()}
            for tab in (by_vertex, by_edge, by_repeats)]


def add_hits(bins, mask):
    """Move each indexed item containing this feature to the next count bin."""
    carry = 0
    for k, group in enumerate(bins):
        hits = group & mask
        bins[k] = (group ^ hits) | carry
        carry = hits
    if carry:
        bins.append(carry)


def count_at_midpoint(mid, steps, left, right):
    right_vertices, right_edges, repeated = path_masks(half_paths(right, mid, steps))
    counts = Counter()
    if not repeated:
        return counts
    for vertices, edges in half_paths(left, mid, steps):
        forbidden = 0
        for e in edges:
            forbidden |= right_edges.get(e, 0)
        # For each possible right half, count repeated vertex visits within it
        # and its shared vertices with the left half, excluding the join.
        bins = [repeated.get(k, 0) & ~forbidden for k in range(max(repeated)+1)]
        seen = set(vertices)
        seen.add(0)
        base = len(seen) + steps
        seen.remove(mid)
        for v in seen:
            mask = right_vertices.get(v,0)
            if not mask:
                continue
            add_hits(bins, mask)
        for k, group in enumerate(bins):
            if group:
                repeats = 2*steps+2 - (base-k)
                counts[repeats] += group.bit_count()
    return counts


def trail_census(coords, neighbors):
    start, end = neighbors[0][0][0], neighbors[0][1][0]
    left = target_table(coords, neighbors, start)
    right = target_table(coords, neighbors, end)
    # Stabilizer of the unordered pair of specified root bonds.
    perms = [p+q for p in permutations((0,1)) for q in permutations((2,3))]
    reps = []
    for mid, v in enumerate(coords):
        orbit = {tuple(v[i] for i in p) for p in perms}
        if v != min(orbit):
            continue
        d0 = sum(abs(a-b) for a,b in zip(v, coords[start]))
        d1 = sum(abs(a-b) for a,b in zip(v, coords[end]))
        reps.append((mid, len(orbit), max(d0,d1)))
    census = {}
    for length in range(6, LIMIT+1, 2):
        steps = length//2-1
        totals = Counter()
        for mid, orbit, distance in reps:
            if steps < distance or (steps-distance)%2:
                continue
            for j, count in count_at_midpoint(mid, steps, left, right).items():
                totals[j] += orbit*count
        # There are six possible local pairs per vertex. A length-L circuit
        # has L passages, including two at each repeated vertex.
        for j, n in totals.items():
            census[length,j] = Fraction(6*n, length)
        print('counted', length, 'bonds;', sum(totals.values()), 'anchored passages', flush=True)
    return census


def short_conflicts(coords, neighbors, density):
    """Mean conflicts from rooted-edge pairs, with source label symmetry."""
    from array import array
    limit = 20
    first, anchor = neighbors[0][0]
    distance = [sum(map(abs, v)) for v in coords]
    trails = defaultdict(lambda: array('H'))
    representatives = defaultdict(list)
    used = bytearray(4*len(coords))
    visits = bytearray(len(coords))
    path = [anchor]
    used[anchor] = visits[0] = visits[first] = 1

    def visit(v, length, repeats, next_label, canonical):
        if v == 0:
            key = length, repeats-1   # the final return is the closing visit
            trails[key].extend(path)
            if canonical:
                representatives[key].append(tuple(path))
        for w, e in neighbors[v]:
            if used[e] or length+1+distance[w] > limit:
                continue
            old = visits[w]
            used[e] = 1
            visits[w] = old+1
            path.append(e)
            label = e % 4
            visit(w, length+1, repeats+(old>0),
                  next_label+(label==next_label), canonical and label<=next_label)
            path.pop()
            visits[w] = old
            used[e] = 0

    visit(first,1,0,1,True)
    ordered = sorted(trails, key=lambda group: len(trails[group])//group[0])
    averages = {}
    for index, target in enumerate(ordered):
        k = target[0]
        partners = trails[target]
        n = len(partners)//k
        if n != 6*len(representatives[target]) or Fraction(2*n,k)!=density[target]:
            raise ValueError(('root edge and label symmetry',target))
        rows = defaultdict(lambda: bytearray((n+7)//8))
        for i in range(n):
            pos, bit = i//8, 1 << (i%8)
            for e in partners[i*k:(i+1)*k]:
                if e != anchor:
                    rows[e][pos] |= bit
        masks = {e:int.from_bytes(bits,'little') for e,bits in rows.items()}
        del rows
        full = (1<<n)-1
        for src in ordered[:index+1]:
            if max(src[0],k)>18 and min(src[0],k)>16:
                continue
            histogram = Counter()
            for source in representatives[src]:
                bins = [full]
                for e in source:
                    mask = masks.get(e)
                    if mask:
                        add_hits(bins,mask)
                for j, group in enumerate(bins,1):
                    histogram[j] += group.bit_count()
            pairs = 12*sum(Fraction(number,h) for h,number in histogram.items())
            averages[src,target] = averages[target,src] = pairs/(density[src]*density[target])
        del masks
    return averages


def max_refinements(k):
    """Maximum number of one-circuit pairings on k four-valent junctions."""
    def words(word, unclosed, next_label):
        if len(word) == 2*k:
            yield word
            return
        if next_label < k:
            yield from words(word+(next_label,), unclosed+(next_label,), next_label+1)
        for v in unclosed:
            yield from words(word+(v,), tuple(w for w in unclosed if w != v), next_label)

    @lru_cache(None)
    def completions(edges):
        n = len(edges)//2
        if n == 1:
            return 2
        last = n-1
        keep = [(a,b) for a,b in edges if b != last]
        neighbors = [a for a,b in edges if b == last and a != last]
        def reduced(pairs):
            added = [tuple(sorted(pair)) for pair in pairs]
            return completions(tuple(sorted(keep+added)))
        if not neighbors:
            return 0
        if len(neighbors) == 2:
            return 2*reduced([neighbors])
        a,b,c,d = neighbors
        return sum(reduced(pairs) for pairs in
                   [((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))])

    best = 0
    for word in words((), (), 0):
        edges = tuple(sorted(tuple(sorted((word[i-1], v))) for i,v in enumerate(word)))
        best = max(best, completions(edges))
    return best


@lru_cache(None)
def refinement_bound(k):
    if k > 6:
        return 3**(k-6)*refinement_bound(6)
    return max_refinements(k) if k else 1


@lru_cache(None)
def contact_factor(j):
    return sum(Fraction(comb(j,k)*6**k, refinement_bound(k)) for k in range(j+1))


def weight(length, j):
    return contact_factor(j) / 3**length


def directed_conflict(src, target, masses, caps):
    l, j = src
    k, g = target
    adjacent = Fraction(k+4*g, 6)
    if k < l or g < j or (k == l and g != j):
        cover = 0
    elif k == l:
        # Same-size containment forces identical edge sets.
        refinements = refinement_bound(g)
        cover = refinements * caps[target] / masses[target]
    elif g == 0:
        cover = 0  # a connected even proper subset of a simple cycle is impossible
    else:
        cover = adjacent
    return l*(Fraction(k,2)-adjacent) + min(cover, adjacent)


def integral_monomial(m, power, b):
    if b == 0:
        return Fraction(1,m+1)
    return sum(Fraction(comb(m,k)*(-1)**(m-k), k+1-power)*
               ((1+b)**(k+1-power)-1) for k in range(m+1))/b**(m+1)

def pressure_bound(masses,caps,exact):
    """Integrate the exact two-clique and self-exclusion pressure correction."""
    edge_mass=sum(mass*Fraction(key[0],2) for key,mass in masses.items())
    pair_mass=sum(mass*Fraction(key[0]+4*key[1],6) for key,mass in masses.items())
    answer=Fraction(0);scale=10**24
    for src,activity in masses.items():
        bound=sum(mass*exact.get((src,target),
                    min(directed_conflict(src,target,masses,caps),
                        directed_conflict(target,src,masses,caps)))
                  for target,mass in masses.items())
        length=src[0]
        # Longer tours have a symmetry-averaged activity. Using zero here
        # upper bounds the denominator for every possible source activity.
        z = caps[src] if length<=LIMIT else Fraction(0)
        # First clique excludes the source itself; the second excludes
        # every tour already assigned to the first edge.
        a=edge_mass-z;b=edge_mass-pair_mass
        c=(bound-2*edge_mass+pair_mass)/(length-2)
        if not 0<=z<=1 or min(a,b,c)<0:
            raise ValueError(('clique hypotheses',src,a,b,c,z))
        old_integral=(1-(1+bound/length)**(1-length))*length/((length-1)*bound)
        correction=Fraction(0)
        for m in range(2,length+1):
            coeff=sum(v*comb(length-2,m-j)*c**(m-j)
                      for j,v in enumerate([Fraction(1),a+b,a*b]) if 0<=m-j<=length-2)
            # Delta = equal-mass product minus the refined denominator.
            # Its constant and linear terms vanish.
            delta=comb(length,m)*(bound/length)**m-coeff
            if delta<0:raise ValueError(('negative polynomial difference',src,m))
            correction+=delta*integral_monomial(m,2*length,bound/length)
        answer+=Fraction(scale*activity*(old_integral+correction)//1,scale)
    return answer


def polygon_shapes(maximum):
    """Simple polygons modulo primitive translations, in cyclic bond order."""
    coords, adj = diamond_ball(maximum // 2)
    # A primitive-cell translation has code x + 128*y + 128^2*z.
    # All local coordinate differences in this calculation are below 64.
    def bond_code(edge):
        _, x, y, z = coords[edge // 4]
        return 4 * (x + 128*y + 128**2*z) + edge % 4

    found = set()
    seen = {0}
    path = []
    def walk(v):
        for w, edge in adj[v]:
            if len(path) + 1 + sum(map(abs, coords[w])) > maximum:
                continue
            if w == 0 and len(path) >= 5:
                bonds = path + [bond_code(edge)]
                shift = 4 * (min(bonds) // 4)
                bonds = [e - shift for e in bonds]
                k = bonds.index(min(bonds))
                cycle = tuple(bonds[k:] + bonds[:k])
                found.add(min(cycle, (cycle[0],) + cycle[:0:-1]))
            elif w not in seen:
                seen.add(w)
                path.append(bond_code(edge))
                walk(w)
                path.pop()
                seen.remove(w)
    walk(0)
    return sorted(found, key=lambda s: (len(s), s))


def local_pair_counts(density, maximum=12):
    """Count incompatible pairs in different groups and outside blockers."""
    shapes = polygon_shapes(maximum)
    lengths = sorted(set(map(len, shapes)))
    shape_counts = Counter(map(len, shapes))
    if any(n != 2*density[k, 0] for k, n in shape_counts.items()):
        raise ValueError('polygon census disagrees with midpoint count')
    stride = 1 << (len(shapes)-1).bit_length()
    # Placed polygon id = stride * translation + shape index.
    on_edge = [[] for _ in range(4)]
    for i, shape in enumerate(shapes):
        for e in shape:
            on_edge[e % 4].append(i - stride*(e // 4))

    def edge_groups(shape):
        assigned = {}
        for group, e in enumerate(shape):
            offset = stride*(e // 4)
            for relative in on_edge[e % 4]:
                assigned.setdefault(relative + offset, group)
        return assigned

    all_neighbors = []
    for shape in shapes:
        total = Counter(len(shapes[h % stride]) for h in edge_groups(shape))
        all_neighbors.append(total)

    cross, exterior = Counter(), Counter()
    for i, source in enumerate(shapes):
        groups = edge_groups(source)
        placed = list(groups)
        rows = defaultdict(int)
        group_bits = defaultdict(int)
        length_bits = defaultdict(int)
        bonds = []
        for j, h in enumerate(placed):
            off, idx = divmod(h, stride)
            edges = tuple(e + 4*off for e in shapes[idx])
            bonds.append(edges)
            bit = 1 << j
            for e in edges:
                rows[e] |= bit
            group_bits[groups[h]] |= bit
            length_bits[len(edges)] |= bit

        source_bit = 1 << placed.index(i)
        for h, edges in zip(placed, bonds):
            if h == i:
                continue
            neighbors = 0
            for e in edges:
                neighbors |= rows[e]
            # Each outside q is counted once for this h by subtracting
            # its neighbors in the closed neighborhood of the source.
            foreign_group = neighbors & ~(group_bits[groups[h]] | source_bit)
            for k in lengths:
                inside = (neighbors & length_bits[k]).bit_count()
                outside = all_neighbors[h % stride][k] - inside
                if outside < 0:
                    raise ValueError('negative outside count')
                key = len(source), len(edges), k
                exterior[key] += outside
                cross[key] += (foreign_group & length_bits[k]).bit_count()
    for (l, k, j), n in cross.items():
        if cross[l, j, k] != n or (k == j and n % 2):
            raise ValueError('incompatible ordered pairs are not symmetric')
    return shape_counts, cross, exterior


def local_pressure_correction(density, edge_mass):
    _, cross, exterior = local_pair_counts(density)
    scale = 10**20
    # Lower sums for the positive t^2-weighted integrals. The numerator is
    # integrated exactly and the denominator evaluated at each right endpoint.
    @lru_cache(None)
    def integral(power, length=0):
        result = Fraction()
        pieces = 32
        for i in range(1, pieces+1):
            t = Fraction(i, pieces)
            area = Fraction(i**3 - (i-1)**3, 3 * pieces**3)
            lower = area / ((1+t*edge_mass)**power * (1+t*length*edge_mass))
            result += Fraction(lower*scale//1, scale)
        return result

    correction = Fraction()
    for (l, k, j), pairs in cross.items():
        # A primitive cell has two sites. The outer sum runs over the
        # translation classes of the source; the source activity remains.
        coeff = Fraction(1, 2 * 3**(l+k+j))
        correction += coeff * pairs * integral(2*l) / 2
        correction += coeff * exterior[l,k,j] * integral(2*l+j, k)
    return correction


def halfspace_paths(max_length):
    """Edge-simple paths from an A site, on or above its height plane."""
    coords, adj = diamond_ball(max_length)
    height = [a+b-c-d for a,b,c,d in coords]
    # One two-step move starts and ends on the A sublattice. Store the
    # height layers of its upward crossings, using a spare slot for down.
    spare = max_length
    moves = []
    for v, row in enumerate(adj):
        options = []
        if not sum(coords[v]) and height[v]>=0:
            for w,e in row:
                if height[w]<0:
                    continue
                for u,f in adj[w]:
                    if e!=f and height[u]>=0:
                        first = height[v] if height[w]>height[v] else spare
                        second = height[w] if height[u]>height[w] else spare
                        options.append((u,w,e,f,first,second))
        moves.append(options)
    # Prune whenever the remaining time is shorter than the return in H.
    layers = [[tuple(x for x in options if height[x[0]]<=max_length-l)
               for options in moves] for l in range(2,max_length+1,2)]

    result = defaultdict(Counter)
    result[0][(coords[0],0,-1)] = 1
    # A bin is indexed by endpoint, double visits, and the length on
    # the far side of the largest eligible internal excursion.
    bins = [defaultdict(int) for _ in range(max_length//2+1)]
    used = bytearray(4*len(coords))
    visits = bytearray(len(coords))
    ups = [0]*(spare+1)
    visits[0] = 1
    pitch = max_length+2
    def walk(v, depth, repeats):
        if not height[v]:
            remaining = depth
            far_code = 0
            for number in ups:
                remaining -= number
                if number == 1:
                    far_code = remaining+1
                    break
                if remaining == 0:
                    break
            bins[depth][(v*pitch+repeats)*pitch+far_code] += 1
        if depth == max_length//2:
            return
        for u,w,e,f,first,second in layers[depth][v]:
            if used[e] or used[f]:
                continue
            used[e] = used[f] = 1
            r,s = visits[w],visits[u]
            visits[w],visits[u] = r+1,s+1
            ups[first] += 1
            ups[second] += 1
            walk(u,depth+1,repeats+(r>0)+(s>0))
            ups[first] -= 1
            ups[second] -= 1
            visits[w],visits[u] = r,s
            used[e] = used[f] = 0

    # A first upward crossing can use either direction 0 or 1. Enumerate
    # the former and reflect its endpoint to account for the latter.
    for u,w,e,f,first,second in layers[0][0]:
        if e != 0:
            continue
        used[e] = used[f] = visits[w] = visits[u] = 1
        ups[first] += 1
        ups[second] += 1
        walk(u,1,0)
        ups[first] -= 1
        ups[second] -= 1
        used[e] = used[f] = visits[w] = visits[u] = 0
    for depth, entries in enumerate(bins):
        for key, n in entries.items():
            site_and_repeats, code = divmod(key,pitch)
            site, repeats = divmod(site_and_repeats,pitch)
            a,b,c,d = coords[site]
            far = 2*(code-1) if code else -1
            result[2*depth][(a,b,c,d),repeats,far] += n
            result[2*depth][(b,a,c,d),repeats,far] += n
    return result


def two_crossing_census(paths):
    """Minimum eligible half-integer cut with both path lengths bounded."""
    maximum = max(paths)
    densities = Counter()
    upper = {}
    for k, entries in paths.items():
        collapsed = Counter()
        for (u,j,far), count in entries.items():
            collapsed[u,j] += count
        upper[k] = collapsed

    for length in range(6,2*maximum+3,2):
        least = length-2-maximum
        # The lower path's 'far' is the largest possible path length
        # beyond a lower two-crossing cut of that same closed trail.
        for n in range(max(least,0),min(maximum,length-2)+1,2):
            k = length-2-n
            lower = defaultdict(Counter)
            for (endpoint,j,far), count in paths[n].items():
                if far == -1 or far < least:
                    lower[endpoint][j] += count
            for (u,j), count in upper[k].items():
                a,b,c,d = u
                ends = [(-a,-b,1-c,-1-d)]
                if any(u):     # otherwise the first choice reuses the anchor bond
                    ends.append((-a,-b,-c,-d))
                for v in ends:
                    for m, number in lower.get(v,{}).items():
                        densities[length,j,m] += count*number
    return densities


def tour_masses(density, split_counts):
    masses = {key: n*weight(*key) for key,n in density.items()}
    caps = {key: weight(*key) for key in masses}
    short_check = Counter()
    for (length,j,k), number in split_counts.items():
        key = length,j+k
        if length<=LIMIT:
            short_check[key] += number
            continue
        activity = contact_factor(j)*contact_factor(k)/3**length
        masses[key] = masses.get(key,0) + number*activity
        caps[key] = max(caps.get(key,0),activity)
    if any(n>density.get(key,0) for key,n in short_check.items()):
        raise ValueError('cut census exceeds full census')
    return masses, caps


def main():
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    coords, adj = diamond_ball(LIMIT//2)
    density = trail_census(coords,adj)
    overlaps = short_conflicts(coords,adj,density)
    print('Short overlap table complete',flush=True)
    split = two_crossing_census(halfspace_paths(18))
    masses, caps = tour_masses(density,split)
    print('Two-crossing census complete',flush=True)
    edge_mass = sum(mass*Fraction(l,2) for (l,j),mass in masses.items())
    pressure = pressure_bound(masses,caps,overlaps) + local_pressure_correction(density,edge_mass)
    if pressure<=0:
        raise ValueError('nonpositive pressure')
    lower = Fraction(3,2)*sum(pressure**k/factorial(k) for k in range(7))
    scaled = (10**12*lower)//1
    upper_bound = upper()
    print(json.dumps({'interval': [f'{scaled//10**12}.{scaled%10**12:012d}',upper_bound]}))


if __name__ == '__main__':
    main()

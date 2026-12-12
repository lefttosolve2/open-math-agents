#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Modified from MoistGavin #267660 (f8f2940841fb35a17c67c632c28f859babd72cda).
New open-wedge enumeration and a double charge for external competitors.
Apache-2.0. Original attribution follows.

Cubic-ice lower bound via weighted passage windows and conditional pressure.
Adapted from rgoldman73-dev #263654 at d78df90622d028a23ba55a28454e855b8a90cf8a
(Apache-2.0). New window census, pressure bounds and trial checks.

Original attribution from #263654:
A lower bound for cubic ice using isolated marks and repeated slabs.
Adapted by rgoldman73-dev with OpenAI Codex from green87945 #262185,
revision 3d6101602bec778c1a5f7b0d643203f098ada1ee, Apache-2.0.
Changes: mark allocation, complementary joins, slab renewal, stage bounds.

Original attribution from green87945:

Census, kernels, conflict and splice routines adapted from jangsa
(#262064, 76bcf2a37a27), ipt01titus (#248836, 8f6368d2c4fb and #240691)
and rgoldman73-dev (#247466), under Apache-2.0. This version adds
two-cut slabs, balanced cuts, staged interpolation with bidirectional
group deletion, and bit-parallel contact propagation.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from functools import lru_cache
from math import comb, factorial
import json

LIMIT = 32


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


def canonical_window(labels):
    # Keep the order in which the four edge labels first appear.
    names = {}
    return tuple(names.setdefault(k, len(names)) for k in labels)


def count_at_midpoint(mid, steps, left, right, record):
    right_vertices, right_edges, repeated = path_masks(half_paths(right, mid, steps))
    if not repeated:
        return {}, {}
    # In bit plane p, bit i is digit p of the contact count of right path i.
    init = [0,0,0,0,0]
    for k,mask in repeated.items():
        for p in range(5):
            if (k>>p)&1:
                init[p] |= mask
    all_paths = sum(repeated.values())
    counts = [0]*32
    rv, re = right_vertices.get, right_edges.get
    def addone(a,b,c,d,e,q):
        b0 = a&q
        c0 = b&b0
        d0 = c&c0
        return a^q, b^b0, c^c0, d^d0, e^(d&d0)
    if mid:
        init = addone(*init, rv(0,0))
    # Implement a depth-first tree, traversing only viable suffixes.
    seen={0,mid}
    used=set()
    final = [0]*6
    bins_by_word = defaultdict(lambda: [0]*32)
    def descend(v,r,mask,planes,extra):
        if not r:
            a,b,c,d,e=planes
            h=[(mask,extra)]
            for p,group in enumerate((a,b,c,d,e)):
                if group:
                    for u in range(len(h)):
                        g,y=h[u]
                        both = group&g
                        if both:
                            if g==both:
                                h[u]=(both,y+(1<<p))
                            else:
                                h[u]=(g^both,y)
                                h.append((both,y+(1<<p)))
            if record:
                key = canonical_window((1, 0, *final))
                count_list = bins_by_word[key]
            else:
                count_list = counts
            for g,k in h:
                count_list[k] += g.bit_count()
            return
        for w,f in left[r][v]:
            if f in used:continue
            old=mask & ~re(f,0)
            if not old:continue
            used.add(f)
            if record and r <= 6:
                final[r-1] = f % 4
            if w in seen:
                descend(w,r-1,old,planes,extra+1)
            else:
                seen.add(w)
                q=rv(w,0)
                descend(w,r-1,old,addone(*planes,q) if q else planes,extra)
                seen.remove(w)
            used.remove(f)
    descend(mid,steps,all_paths,init,int(mid==0))
    for row in bins_by_word.values():
        for j, n in enumerate(row):
            counts[j] += n
    return {k:m for k,m in enumerate(counts) if m}, bins_by_word


def trail_census(coords, neighbors):
    start, end = neighbors[0][0][0], neighbors[0][1][0]
    left = target_table(coords, neighbors, start)
    right = target_table(coords, neighbors, end)
    # Stabilizer of the unordered pair of specified root bonds.
    perms = [p+q for p in permutations((0,1)) for q in permutations((2,3))]
    reps = []
    ordered = []
    for mid, v in enumerate(coords):
        orbit = {tuple(v[i] for i in p) for p in perms}
        if v[2] > v[3]:
            continue
        d0 = sum(abs(a-b) for a,b in zip(v, coords[start]))
        d1 = sum(abs(a-b) for a,b in zip(v, coords[end]))
        ordered.append((mid, 1+int(v[2]!=v[3]), max(d0,d1)))
        if v == min(orbit):
            reps.append((mid, len(orbit), max(d0,d1)))
    census = {}
    windows_by_class = defaultdict(Counter)
    for length in range(6, LIMIT+1, 2):
        steps = length//2-1
        totals = Counter()
        keep_order = 18 <= length <= 28
        for mid, orbit, distance in (ordered if keep_order else reps):
            if steps < distance or (steps-distance)%2:
                continue
            record = 18 <= length <= 30
            counts, samples = count_at_midpoint(mid, steps, left, right, record)
            for j, count in counts.items():
                totals[j] += orbit*count
            # Swapping the two specified bonds preserves the midpoint
            # precisely when its first two coordinates agree.
            v = coords[mid]
            mult = orbit*(1 + int(keep_order or v[0] == v[1]))
            for word, row in samples.items():
                for j, n in enumerate(row):
                    if n:
                        windows_by_class[length,j][word] += mult*n
        # There are six possible local pairs per vertex. A length-L circuit
        # has L passages, including two at each repeated vertex.
        for j, n in totals.items():
            census[length,j] = Fraction(6*n, length)
        print('counted', length, 'bonds;', sum(totals.values()), 'anchored passages', flush=True)
    return census, windows_by_class


def gap_windows(adj, depth):
    """All edge-simple windows starting with bond zero, up to label symmetry."""
    path = [0]
    def grow(v, fresh):
        if len(path) == depth + 2:
            yield tuple(path)
            return
        for w, e in adj[v]:
            label = e % 4
            if e not in path and label <= fresh:
                path.append(e)
                yield from grow(w, fresh + (label == fresh))
                path.pop()
    yield from grow(adj[0][0][0], 1)


def gap_discounts(windows, masks, full, lengths, density, shapes, all_density, target, improved):
    """Least gain from seeing the next 10 within the same window."""
    # Accumulate the counts and sum of distances to that next transition.
    lookup = {}
    costs = set()
    for window in windows:
        remaining = full ^ masks.get(window[1], 0)
        number = total = 0
        for d in range(2, len(window)-1):
            hit = remaining & masks.get(window[d], 0) & ~masks.get(window[d+1], 0)
            n = hit.bit_count()
            number += n
            total += d*n
            remaining ^= hit
        costs.add((number, total))
        name = canonical_window(tuple(e % 4 for e in window))
        lookup[name] = number, total
    least = {l:min(l*n - t for n,t in costs) for l in lengths}
    for source, freq in shapes.items():
        length, j = source
        if length < target[0]:
            continue
        den = all_density[source] * length / 3
        assert den.denominator == 1 and sum(freq.values()) <= den
        if length <= 28:
            assert sum(freq.values()) == den
        gain = sum(m*(length*lookup[key][0]-lookup[key][1]-least[length])
                   for key,m in freq.items())
        assert gain >= 0
        improved[source,target] = gain / (den*density)
    return {l: least[l]/density for l in lengths}


def side_trails(coords, adj, limit):
    """One passage at zero via bonds 2 and 3, in that order."""
    result = defaultdict(list)
    used = {2}
    seen = Counter([0, adj[0][2][0]])
    distance = [sum(map(abs, v)) for v in coords]
    def visit(v, j):
        for w, e in adj[v]:
            if e in used or len(used)+1+distance[w] > limit:
                continue
            if w == 0:
                if e == 3:
                    result[len(used)+1, j].append(tuple(used - {2}))
                continue
            used.add(e)
            seen[w] += 1
            visit(w, j + (seen[w] == 2))
            seen[w] -= 1
            used.remove(e)
    visit(adj[0][2][0], 0)
    return result


def splice_counts(side, masks, target):
    """Combine two edge-disjoint tours with complementary root passages."""
    k, b = target
    eligible = masks.get(1, 0) & ~(masks.get(2, 0) | masks.get(3, 0))
    counts = {}
    for (l, a), paths in side.items():
        if l > k or l+k > LIMIT or a+b == 0:
            continue
        n = 0
        for edges in paths:
            forbidden = 0
            for e in edges:
                forbidden |= masks.get(e, 0)
            n += (eligible & ~forbidden).bit_count()
        counts[l,a,k,b] = (6 if l == k else 12)*n
    return counts


def window_minima(windows, masks, full, density):
    # Root each possible first hit of a prefix at edge 0. The other
    # edges run backwards from the hit, so reverse and canonicalize.
    fresh = {}
    words = set()
    for edges in windows:
        code = tuple(e % 4 for e in edges)
        words.add(code)
        active = full
        for i,e in enumerate(edges,1):
            if i > 1:
                active &= ~masks.get(e,0)
            fresh[code[:i]] = active.bit_count()
    out = {}
    for length in (6,8):
        best = min(sum(fresh[canonical_window(word[:i][::-1])]
                       for i in range(1,length+1)) for word in words)
        out[length] = best / density
    return out


def short_conflicts(coords, neighbors, density, shapes):
    """Mean conflicts from rooted-edge pairs, with source label symmetry."""
    from array import array
    limit = 20
    windows = list(gap_windows(neighbors, 6))
    lengths = range(8, 63, 2)
    sides = side_trails(coords, neighbors, LIMIT//2)
    splices, discounts = {}, {}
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
    improved = {}
    lower = {}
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
        splices.update(splice_counts(sides, masks, target))
        for length, amount in window_minima(windows, masks, full, density[target]).items():
            lower[length,target] = amount
        discounts[target] = gap_discounts(windows, masks, full, lengths, density[target], shapes, density, target, improved)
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
    return averages, discounts, splices, improved, lower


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


@lru_cache(None)
def witness_bonus(r):
    """Allocate the gain for d isolated marked chords, without knowing d."""
    raw = min((Fraction(1, 2**d * refinement_bound(r-d))
               - Fraction(1, refinement_bound(r)))/d for d in range(1,r+1))
    return max(Fraction(0),raw)


@lru_cache(None)
def splice_gain(a, b):
    # The splice is isolated relative to every selected set of marks.
    return sum(comb(a+b,r-1)*6**r*witness_bonus(r) for r in range(1,a+b+2))


def joined_passages(coords, neighbors, target_lengths):
    """Count witnesses by joining two half trails in the complement
    of each short side. No enumeration of all complete long sides."""
    side = side_trails(coords, neighbors, 10)
    walks = {l: paths for (l,a),paths in side.items() if not a}
    assert {k:len(v) for k,v in walks.items()} == {6:2,8:4,10:40}
    start, end = neighbors[0][0][0], neighbors[0][1][0]
    left = target_table(coords, neighbors, start)
    right = target_table(coords, neighbors, end)
    perms = [p+q for p in permutations((0,1)) for q in permutations((2,3))]
    reps = []
    for mid, v in enumerate(coords):
        orbit = {tuple(v[i] for i in p) for p in perms}
        if not mid or v != min(orbit):
            continue
        r = max(sum(abs(a-b) for a,b in zip(v, coords[d])) for d in (start,end))
        reps.append((mid,len(orbit),r))

    result = Counter()
    for k in target_lengths:
        steps = k//2-1
        short = [(l,edge_set) for l,group in walks.items() if l+k<=LIMIT
                 for edge_set in group]
        forbidden = Counter()
        for i, (l,edges) in enumerate(short):
            for e in edges:
                forbidden[e] |= 1<<i
        for mid, mult, dist in reps:
            if steps < dist or (steps-dist)%2:
                continue
            rv, re, by_repeat = path_masks(half_paths(right,mid,steps))
            if not by_repeat:
                continue
            full = sum(by_repeat.values()) & ~(re.get(2,0)|re.get(3,0))
            fits = []
            for l,edges in short:
                valid = full
                for e in edges:
                    valid &= ~re.get(e,0)
                fits.append(valid)
            tally = Counter()
            for vertices,edges in half_paths(left,mid,steps):
                if 2 in edges or 3 in edges:
                    continue
                eligible = (1<<len(short))-1
                valid = full
                for e in edges:
                    eligible &= ~forbidden[e]
                    valid &= ~re.get(e,0)
                if not eligible or not valid:
                    continue
                # Internal repeats on each half plus common sites other
                # than the prescribed midpoint. The root is absent.
                distinct = set(vertices)
                extra = len(vertices)-len(distinct)
                bins = [by_repeat.get(j,0)&valid for j in range(max(by_repeat)+1)]
                for v in distinct:
                    if v != mid and v in rv:
                        add_hits(bins,rv[v])
                while eligible:
                    bit = eligible & -eligible
                    i = bit.bit_length()-1
                    eligible -= bit
                    l = short[i][0]
                    for b,group in enumerate(bins,extra):
                        if b and group:
                            tally[l,b] += (group & fits[i]).bit_count()
            for (l,b), count in tally.items():
                if count:
                    result[l,0,k,b] += 12*mult*count
        print('joined passage length',k,'witnesses',
              sum(n for (l,a,m,b),n in result.items() if m==k),flush=True)
    return result


def extra_pressure(masses, counts):
    """Increase the activities along a second interpolation."""
    extra = Counter()
    for (l,a,k,b), n in counts.items():
        extra[l+k,1+a+b] += n*splice_gain(a,b)/3**(l+k)
    edge = pair = Fraction()
    for table in (masses, extra):
        for (length,j), z in table.items():
            edge += z*length/2
            pair += z*(length+4*j)/6
    if not 0 <= pair <= edge:
        raise ValueError('invalid pair mass')
    answer = Fraction()
    scale = 10**24
    for (length,j), z in extra.items():
        factor = (1+edge)*(1+edge-pair)**(length-1-j)
        answer += Fraction(scale*z/factor//1,scale)
    return answer


def directed_conflict(src, target, masses, caps, discounts, gain=0):
    l, j = src
    k, g = target
    adjacent = Fraction(k+4*g, 6)
    single = Fraction(k, 2)
    step = single - adjacent
    # Assign by first shared edge, starting at a degree-two vertex.
    first_hit = single + (l-1-j)*step
    if k < l or (k == l and g != j):
        cover = 0
    elif k == l:
        cover = refinement_bound(g) * caps[target] / masses[target]
    elif k-l < 6 or g <= j:
        cover = 0
    else:
        cover = adjacent
    discount = discounts.get(target, {}).get(l, 0)
    return min(first_hit, l*step + cover - discount - gain)


def halfspace_paths(max_length):
    """Enumerate ordered halfspace trails up to both coordinate swaps."""
    coords, adj = diamond_ball(max_length)
    height = [a+b-c-d for a,b,c,d in coords]
    limit = max_length//2
    width = limit.bit_length()
    mask = (1 << width)-1
    # Packed counters for upward crossings of each height. A path capable
    # of reaching height zero within max_length uses at most 'limit' ups.
    def inc(h,k):
        return 1 << (width*h) if h < k else 0
    moves = []
    for v,row in enumerate(adj):
        options = []
        if not sum(coords[v]) and height[v] >= 0:
            for w,e in row:
                if height[w] < 0:
                    continue
                for u,f in adj[w]:
                    if e != f and height[u] >= 0:
                        delta = inc(height[v],height[w]) + inc(height[w],height[u])
                        options.append((u,w,e,f,delta))
        moves.append(options)
    layers = [[tuple(x for x in options if height[x[0]]<=max_length-l)
               for options in moves] for l in range(2,max_length+1,2)]
    pitch = max_length+2
    bins = [defaultdict(lambda: [0]*(pitch*pitch)) for _ in range(limit+1)]
    # For the last pair of steps, the increment to the packed counts is
    # independent of the edge choice: one level-0 up if at 0, else none.
    last = [tuple((u,w,e,f,bins[limit][u]) for u,w,e,f,_ in row)
            for row in layers[-1]]
    used = bytearray(4*len(coords))
    seen = bytearray(len(coords))
    seen[0] = 1
    @lru_cache(None)
    def code(depth, packed):
        while packed:
            count = packed & mask
            depth -= count
            if count == 1:
                return depth+1
            packed >>= width
        return 0

    def walk(v, depth, repeats, packed):
        if not height[v]:
            bins[depth][v][repeats*pitch+code(depth,packed)] += 1
        if depth == limit-1:
            base = repeats*pitch+code(limit,packed+(height[v]==0))
            for u,w,e,f,out in last[v]:
                if not (used[e] or used[f]):
                    out[base + (seen[w]+seen[u])*pitch] += 1
            return
        for u,w,e,f,delta in layers[depth][v]:
            if used[e] or used[f]:
                continue
            a,b = seen[w],seen[u]
            seen[w] = seen[u] = used[e] = used[f] = 1
            walk(u, depth+1, repeats+a+b, packed+delta)
            seen[w],seen[u] = a,b
            used[e] = used[f] = 0

    result = defaultdict(Counter)
    result[0][(coords[0],0,-1)] = 1
    # The first coordinate used from each pair (0,1), (2,3) may be fixed
    # to 0,2 respectively. Until the first 2, edge simplicity and H>=0
    # force the initial word 0,1,0,1,... . Paths not using 2 or 3 have
    # orbit size two; once both pairs occur, the orbit has size four.
    v = 0
    for depth in range(limit):
        w,e = next((w,e) for w,e in adj[v] if e%4==0)
        seen[w] = used[e] = 1
        if depth+1 < limit:
            z,g = next((z,g) for z,g in adj[w] if g%4==2)
            seen[z] = used[g] = 1
            walk(z, depth+1, 0, depth+1+(1<<width))
            seen[z] = used[g] = 0
        v,f = next((u,f) for u,f in adj[w] if f%4==1)
        seen[v] = used[f] = 1
        a,b,c,d = coords[v]
        far = 0 if depth == 0 else -1
        result[2*depth+2][(a,b,c,d),0,far] += 1
        result[2*depth+2][(b,a,c,d),0,far] += 1

    for depth, entries in enumerate(bins):
        for v, array in entries.items():
            a,b,c,d = coords[v]
            out = result[2*depth]
            for index,count in enumerate(array):
                if count:
                    repeats,key = divmod(index,pitch)
                    far = 2*(key-1) if key else -1
                    for u in ((a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c)):
                        out[u,repeats,far] += count
    return result


def slab_extensions(max_t, seps):
    """Two crossing legs in a primitive slab. Keys are (t, separation)."""
    transitions = defaultdict(Counter)
    # At depth h=-H the sublattice is known; x0, x2 determine x1, x3.
    for d in range(1, 2 + (max_t-2)//4):
        walks = defaultdict(list)
        vertices = [(1,0,0)]
        edges = set()
        crossing = [0]*(d-1)

        def visit(h, x, y):
            if h == d:
                walks[len(edges)].append((x, y, set(vertices), set(edges), tuple(crossing)))
            if len(edges) + d-h + d-1 > max_t-2:
                return
            sign = 1 if h%2 == 0 else -1
            for direction in range(4):
                k = h + (sign if direction >= 2 else -sign)
                if not 1 <= k <= d:
                    continue
                X = x + (sign if direction == 0 else 0)
                Y = y + (sign if direction == 2 else 0)
                # Name the bond at its shallower endpoint.
                edge = (h,x,y,direction) if h < k else (k,X,Y,direction)
                if edge in edges:
                    continue
                r = min(h,k)-1
                vertices.append((k,X,Y))
                edges.add(edge)
                crossing[r] += 1
                visit(k,X,Y)
                crossing[r] -= 1
                edges.remove(edge)
                vertices.pop()
        visit(1,0,0)

        # Disjoint translated walks have a separation-independent weight.
        # Correct only the finitely many offsets where vertices coincide.
        baseline = Counter()
        changes = defaultdict(Counter)
        for l, first in walks.items():
            for m, second in walks.items():
                t = l + m + 2
                if t > max_t or t < 2+4*(d-1):
                    continue
                for x, y, v, e, p in first:
                    for X, Y, w, f, q in second:
                        if any(a+b < 4 for a,b in zip(p,q)):
                            continue
                        s = t - len(v) - len(w)
                        key = (t,X-x,Y-y,s)
                        baseline[key] += 1
                        bad = {(a-u,b-z) for h,a,b,i in e for k,u,z,j in f
                               if h == k and i == j}
                        hits = Counter((a-u,b-z) for h,a,b in v for k,u,z in w if h == k)
                        for sep, extra in hits.items():
                            changes[sep][key] -= 1
                            if sep not in bad:
                                changes[sep][t,X-x,Y-y,s+extra] += 1
        for a,b in seps:
            tab = baseline.copy()
            tab.update(changes.get((a,b), {}))
            for (t, dx, dy, s), count in tab.items():
                if count:
                    A, B = a+dx, b+dy
                    if d%2:
                        A, B = -B, -A
                    transitions[t,(a,b)][A,B,s] += count
    return transitions


def slab_census(paths, max_t, transitions):
    """First cut whose upper length exceeds M, requiring lower length <= M."""
    M = max(paths)
    caps = defaultdict(Counter)
    for k, data in paths.items():
        if k + max_t <= M:
            continue
        for ((a,b,c,d), j, far), count in data.items():
            caps[a,c][k,j] += count

    # Separation of the entrances to the slab after taking one step down.
    entrances = defaultdict(Counter)
    for (a,c), data in caps.items():
        for delta, mult in ((-1,1),(0,2),(1,1)):
            if (a,c,delta) == (0,0,0):
                continue  # would reuse the same upper crossing bond
            for key, count in data.items():
                entrances[a,c+delta][key] += mult*count

    result = Counter()
    for (t,sep), entries in transitions.items():
        for (A,B,s), count in entries.items():
            # Match the bottom of the slab to the lower cap.
            ends = [(-A,1-B)]
            if A or B:
                ends.append((-A,-B))
            for v in ends:
                for (k,j), upper in entrances[sep].items():
                    if k + t <= M:
                        continue
                    for (l,h), lower in caps.get(v,{}).items():
                        if l + t > M:
                            result[k+t+l+2,j,s,h] += upper*count*lower
    return result


def renewal(paths, max_t, transitions, mass1, limit=144, span=5):
    """Use at least two primitive slabs. The first and last overshoots
    specify unique end cuts. Keep bounded intermediate separations."""
    M = max(paths)
    D = 2*11*31

    @lru_cache(None)
    def packed(t, j):
        z = D**(t//2)*contact_factor(j)
        assert z.denominator == 1
        return z.numerator

    # cap weights at fixed length and ordered displacement
    caps = defaultdict(Counter)
    for k, data in paths.items():
        for ((a,b,c,d),j,far), count in data.items():
            assert a == -b and c == -d
            if k + max_t > M:
                caps[a,c][k] += count*packed(k,j)
    incoming = defaultdict(Counter)
    for (a,c), row in caps.items():
        for delta, mult in ((-1,1),(0,2),(1,1)):
            if a == c == delta == 0:
                continue
            for k, v in row.items():
                incoming[a,c+delta][k] += mult*v

    # Collapse slab repeats after multiplication by their local F.
    steps = defaultdict(Counter)
    for (t,sep), entries in transitions.items():
        for (a,c,j), count in entries.items():
            assert count > 0
            steps[sep][t,a,c] += count*packed(t,j)

    @lru_cache(None)
    def close(t,a,c):
        # Final two bonds use the same anchor convention as slab_census.
        tab = Counter()
        ends = [(-a,1-c)]
        if a or c:
            ends.append((-a,-c))
        for v in ends:
            for n, z in caps.get(v,{}).items():
                if n+t > M:
                    tab[n+2] += D*z
        return tuple(tab.items())

    def small(a,c):
        return abs(a) <= span and abs(c) <= span

    # One slab checks the independently grouped end weights.
    check = Counter()
    states = [Counter() for _ in range(limit+1)]
    for sep, row in incoming.items():
        for (t,a,c), z in steps[sep].items():
            for k, v in row.items():
                if k+t <= M:
                    continue
                if small(a,c):
                    states[k+t][a,c] += z*v
                for suffix, w in close(t,a,c):
                    check[k+t+suffix] += z*v*w
    assert {l:Fraction(z,D**(l//2)*3**l) for l,z in check.items() if l > LIMIT} == mass1

    @lru_cache(None)
    def rules(a,c):
        advance, end = Counter(), Counter()
        for delta, mult in ((-1,1),(0,2),(1,1)):
            if a == c == delta == 0:
                continue
            for (t,x,y), w in steps[a,c+delta].items():
                if small(x,y):
                    advance[t,x,y] += mult*w
                for suffix, z in close(t,x,y):
                    end[t+suffix] += mult*w*z
        return list(advance.items()), list(end.items())

    result = Counter()
    for k, row in enumerate(states):
        if k+M+4 > limit:
            break
        for (a,c), v in row.items():
            advance, end = rules(a,c)
            for inc,z in end:
                if k+inc <= limit:
                    result[k+inc] += v*z
            for (t,x,y),z in advance:
                if k+t+M+4 <= limit:
                    states[k+t][x,y] += v*z
    return {l:Fraction(z,D**(l//2)*3**l) for l,z in result.items()}


def renewal_pressure(masses, splices, gains):
    """Final interpolation using the old tours plus all splice gains."""
    edge = pair = Fraction()
    def add(l,j,z):
        nonlocal edge, pair
        edge += l*z/2
        pair += (l+4*j)*z/6
    for (l,j),z in masses.items():
        add(l,j,z)
    for (l,a,k,b), n in splices.items():
        add(l+k,1+a+b,n*splice_gain(a,b)/3**(l+k))
    for l,z in gains.items():
        assert l > LIMIT and z > 0
        add(l,0,z)
    assert 0 < pair < edge
    scale = 10**24
    ans = 0
    for l,z in gains.items():
        ratio = 1/((1+edge)*(1+edge-pair)**(l-1))
        ans += (scale*z*ratio)//1
    return Fraction(ans,scale)


def balanced_cuts(paths):
    """Nearest cut to equal lengths, preferring the shorter lower cap on ties."""
    d=Counter()
    for n in paths:
        for k in paths:
            low=defaultdict(Counter)
            for (u,j,f),v in paths[n].items():
                if f<k:
                    low[u][j]+=v
            up=Counter()
            for (u,j,f),v in paths[k].items():
                if f<=n:
                    up[u,j]+=v
            for ((a,b,c,g),j),v in up.items():
                for u in [(-a,-b,1-c,-1-g)]+([(-a,-b,-c,-g)] if any([a,b,c,g]) else []):
                    for h,x in low.get(u,{}).items():
                        d[n+k+2,j,h]+=v*x
    return d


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


def open_wedges():
    """Additional competitors that survive BOTH orders of clique deletion."""
    # All edge-simple circuits through a specified edge, oriented from A.
    origin = (0,0,0,0)
    unit = (1,0,0,0)
    path = [(origin,0)]
    used = set(path)
    rooted = defaultdict(list)

    def extend(v, seen, j):
        if v == origin:
            rooted[len(path),j].append(tuple(path))
        sign = 1-2*sum(v)
        for d in range(4):
            w = v[:d]+(v[d]+sign,)+v[d+1:]
            edge = (v if sign == 1 else w,d)
            if edge in used or len(path)+1+sum(map(abs,w)) > 12:
                continue
            path.append(edge)
            used.add(edge)
            extend(w,seen|{v},j+int(v in seen))
            used.remove(edge)
            path.pop()
    extend(unit,{origin},0)
    # Unoriented tours per site = (two edges per site)*(through edge)/length.
    density = {i:Fraction(2*len(ps),i[0]) for i,ps in rooted.items()}
    edges = {e for ps in rooted.values() for p in ps for e in p}
    numbers = {e:1 << r for r,e in enumerate(sorted(edges))}
    result = {}
    for q in [(6,0),(8,0),(10,0)]:
        # Assign bits to complete q-polygons by their support. No double
        # visits are possible for these three classes by girth six.
        labels = {}
        hits = {}
        for v,d in sorted(edges):
            bits = 0
            for p in rooted[q]:
                image = []
                for w,k in p:
                    u = list(w)
                    u[0],u[d] = u[d],u[0]
                    image.append((tuple(x+y for x,y in zip(u,v)),
                                  d if k==0 else 0 if k==d else k))
                label = frozenset(image)
                bits |= 1 << labels.setdefault(label,len(labels))
            assert bits.bit_count()==len(rooted[q])
            hits[v,d] = bits

        pairs = {}
        for i,ps in rooted.items():
            pairs[i] = []
            for p in ps:
                mask = 0
                for e in p:
                    mask |= hits[e]
                pairs[i].append((sum(numbers[e] for e in p),mask))
        for i,left in pairs.items():
            for h,right in pairs.items():
                bins = Counter()
                for x,u in left:
                    for y,v in right:
                        bins[(x & y).bit_count()] += (v & ~u).bit_count()
                total = 2*sum(Fraction(n,k) for k,n in bins.items())
                result[i,h,q] = total/(density[i]*density[h]*density[q])
    assert result[(6,0),(6,0),(6,0)]==84
    print('normalized hexagon wedge',result[(6,0),(6,0),(6,0)],flush=True)
    return result


def multiscale_pressure(masses, caps, exact, discounts, improved, lower, pieces=128):
    """Mean conflict and external competition from length-eight windows."""
    scale = 10**20
    def floor(q):
        return Fraction((scale*q)//1,scale)

    wedges = open_wedges()
    classes = sorted(masses)
    U = {(i,q):directed_conflict(i,q,masses,caps,discounts)
         for i in classes for q in classes}
    M = {}
    for i in classes:
        for q in classes:
            best = min(U[i,q], U[q,i])
            if (i,q) in improved:
                candidate = directed_conflict(i,q,masses,caps,discounts,improved[i,q])
                best = min(best, candidate)
            if (q,i) in improved:
                candidate = directed_conflict(q,i,masses,caps,discounts,improved[q,i])
                best = min(best, candidate)
            if (i,q) in exact:
                assert exact[i,q] <= best
                best = exact[i,q]
            M[i,q] = best

    # Lower mass hitting any h while missing its assigned edge.
    single = {q:Fraction(q[0],2) for q in classes}
    step = {q:Fraction(q[0]-2*q[1],3) for q in classes}
    by_length = defaultdict(list)
    for i in classes:
        by_length[i[0]].append(i)
    away = {}
    for length in by_length:
        for q in classes:
            first = lower.get((min(length,8),q),0)
            away[length,q] = max(step[q], first-single[q], Fraction(length-q[0],2))
    corrections = defaultdict(list)
    for (h,q),avg in exact.items():
        more = U[h,q] - single[q] - away[h[0],q]
        loss = U[h,q] - avg
        assert more >= loss >= 0
        corrections[h].append((q,more,loss))

    earlier = []
    pressure = Fraction()
    for L, current in sorted(by_length.items()):
        live = earlier+current
        A = sum(masses[q]*single[q] for q in live)
        gap = sum(masses[q]*step[q] for q in live)
        assert 0 < gap < A
        f = {q:floor(1/((1+A)*(1+gap)**(q[0]-1-q[1]))) for q in live}
        mf = {q:masses[q]*f[q] for q in live}
        filtered = sum(mf[q]*step[q] for q in live)
        first0 = sum((mf[q]*single[q] for q in earlier), Fraction())
        first1 = sum(mf[q]*single[q] for q in current)
        lo0,lo1 = first0*scale//1,first1*scale//1
        base = {}
        for length in by_length:
            if length <= L:
                base[length] = (sum(mf[q]*away[length,q] for q in earlier),
                                sum(mf[q]*away[length,q] for q in current))
        for i in current:
            # Effective mean conflict is bounded by a polynomial in u.
            C = [Fraction(0)]*3
            for h in live:
                k = int(h[0] == L)
                mh = M[i,h]
                C[k] += masses[h]*mh
                saved = [mh*v for v in base[h[0]]]
                for q,more,loss in corrections[h]:
                    if q[0] > L:
                        continue
                    extra = mh*more - U[h,i]*loss
                    if extra > 0:
                        saved[int(q[0]==L)] += mf[q]*extra
                # An open wedge g--b--a leaves a present in both orders.
                # Use its exact frequency on a small class box. Otherwise
                # bound the intersection by the source neighborhood.
                for q in live:
                    ext = wedges.get((i,h,q))
                    if ext is None:
                        r = single[q]+away[h[0],q]-U[i,q]
                        ext = mh*max(0,r)
                    if ext:
                        saved[int(q[0]==L)] += mf[q]*ext
                cap = (h[0]-1-h[1])*filtered
                factor = masses[h]/(2*(1+cap))
                C[k] -= factor*saved[0]
                C[k+1] -= factor*saved[1]

            a,b,c = [-((-scale*v)//1) for v in C]
            den = 6*pieces**2*scale
            K = L-i[1]
            acc = 0
            for s in range(pieces):
                t = 3*pieces*(2*s+1)
                value = a*6*pieces**2 + b*t + 2*c*(3*s*s+3*s+1)
                edge = lo0*6*pieces**2 + lo1*t
                assert 0 <= edge <= value
                if K*edge > value:
                    # One distinguished clique per order with a known floor.
                    acc += scale*den*((K-1)*den)**(K-1)//(
                        (den+edge)*((K-1)*den+value-edge)**(K-1))
                else:
                    acc += scale*(K*den)**K//(K*den+value)**K
            pressure += masses[i]*Fraction(acc,scale*pieces)
        earlier.extend(current)
    return pressure


SLAB = 20


def finish(density, overlaps, discounts, splices, paths, transitions, improved, lower):
    slabs = slab_census(paths, SLAB, transitions)
    print("single slab classes",len(slabs),flush=True)
    masses, caps = tour_masses(density, balanced_cuts(paths))
    mass1 = Counter()
    for (L,j,s,h), number in slabs.items():
        if L <= LIMIT:
            continue
        if number <= 0 or L > 2*max(paths)+SLAB+2:
            raise ArithmeticError("bad slab count")
        key = (L,j+s+h)
        z = contact_factor(j)*contact_factor(s)*contact_factor(h)/3**L
        masses[key] = masses.get(key,0) + number*z
        mass1[L] += number*z
        caps[key] = max(caps.get(key,0),z)
    gains = renewal(paths, SLAB, transitions, mass1)
    print("multiple slabs: lengths",min(gains),max(gains),len(gains),flush=True)
    main_term = multiscale_pressure(masses, caps, overlaps, discounts, improved, lower)
    splice_term = extra_pressure(masses, splices)
    chain_term = renewal_pressure(masses, splices, gains)
    print("pressure terms floored in 1e-15 units",
          [10**15*t//1 for t in (main_term,splice_term,chain_term)],flush=True)
    pressure = main_term + splice_term + chain_term
    assert pressure > 0
    lower = Fraction(3,2)*sum(pressure**k/factorial(k) for k in range(9))
    scale = 10**12
    a = (scale*lower)//1
    assert a >= 1506972600000
    print(json.dumps({"interval":[f"{a//scale}.{a%scale:012d}","1.52769873835"]}))


def main():
    assert __debug__
    coords, adj = diamond_ball(LIMIT//2)
    density, shapes = trail_census(coords, adj)
    overlaps, discounts, splices, improved, lower = short_conflicts(coords, adj, density, shapes)
    print("overlap entries",len(overlaps),"window estimates",len(improved),flush=True)
    joined = joined_passages(coords,adj,[16,18,20,22,24,26])
    assert {key:n for key,n in joined.items() if key[2]<=20} == {
        key:n for key,n in splices.items() if key[0]<=10 and key[2]>=16 and n}
    splices.update({key:n for key,n in joined.items() if key[2]>20})
    paths = halfspace_paths(22)
    # All cap entrances and every retained intermediate entrance.
    seps = [(x,y) for x in range(-11,12) for y in range(-12,13)
            if abs(x)+abs(y)<=12]
    transitions = slab_extensions(SLAB,seps)
    finish(density, overlaps, discounts, splices, paths, transitions, improved, lower)


if __name__ == "__main__":
    main()

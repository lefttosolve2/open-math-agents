"""Exact lower bound for diamond-lattice ice, with refined clique exclusion.

The marked-tour census, kernel resolution count, and basic class-conflict
estimates adapt ipt01titus PR240691 at commit
8c90c49cc4cec4a2be1a48ce37f1a0ddcc5ea657 (Apache-2.0).
New: source-tour exclusion, two exact clique masses, rational pressure
correction, and selective extension of exact overlap counting through 20.
See README.md for the complete proof, attribution, and validation limits.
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


def short_conflicts(coords,neighbors,density):
    limit=20
    first,anchor=neighbors[0][0]
    dist=[sum(map(abs,v)) for v in coords]
    trails=defaultdict(list);used,seen={anchor},{0,first}
    def visit(v,length):
        if v==0:trails[length,length-len(seen)].append(tuple(used))
        for w,e in neighbors[v]:
            if e in used or length+1+dist[w]>limit:continue
            fresh=w not in seen;used.add(e);seen.add(w)
            visit(w,length+1)
            used.remove(e)
            if fresh:seen.remove(w)
    visit(first,1)
    ordered=sorted(trails,key=lambda group:len(trails[group]))
    averages={}
    for index,target in enumerate(ordered):
        partners=trails[target];n=len(partners)
        if Fraction(2*n,target[0])!=density[target]:raise ValueError('independent root-edge count')
        sources=[src for src in ordered[:index+1]
                 if ((max(src[0],target[0])<=18) or min(src[0],target[0])<=16)
                 and (src,target) not in averages]
        if not sources:continue
        rows=defaultdict(lambda:bytearray((n+7)//8))
        for i,bonds in enumerate(partners):
            for e in bonds:
                if e!=anchor:rows[e][i//8]|=1<<(i%8)
        masks={e:int.from_bytes(bits,'little') for e,bits in rows.items()}
        del rows
        for src in sources:
            histogram=Counter()
            for bonds in trails[src]:
                bins=[(1<<n)-1]
                for e in bonds:
                    mask=masks.get(e,0)
                    if mask:add_hits(bins,mask)
                for k,group in enumerate(bins):histogram[k+1]+=group.bit_count()
            pairs=2*sum(Fraction(number,h) for h,number in histogram.items())
            averages[src,target]=averages[target,src]=pairs/(density[src]*density[target])
        print('conflict target',target,'tours',n,'source classes',len(sources),flush=True)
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
    return max_refinements(k) if k else 1


def weight(length, j):
    return sum(Fraction(comb(j,k)*6**k, refinement_bound(k)) for k in range(j+1)) / 3**length


def directed_conflict(src, target, density):
    l, j = src
    k, g = target
    adjacent = Fraction(k+4*g, 6)
    if k < l or g < j or (k == l and g != j):
        cover = 0
    elif k == l:
        # Same-size containment forces identical edge sets.
        refinements = refinement_bound(g)
        cover = Fraction(refinements) / density[target]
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

def pressure_bound(density,exact):
    """Integrate the exact two-clique and self-exclusion pressure correction."""
    masses={key:n*weight(*key) for key,n in density.items()}
    edge_mass=sum(mass*Fraction(key[0],2) for key,mass in masses.items())
    pair_mass=sum(mass*Fraction(key[0]+4*key[1],6) for key,mass in masses.items())
    answer=Fraction(0);scale=10**24
    for src,activity in masses.items():
        bound=sum(mass*exact.get((src,target),
                    min(directed_conflict(src,target,density),
                        directed_conflict(target,src,density)))
                  for target,mass in masses.items())
        length=src[0];z=weight(*src)
        # First clique excludes the source itself; the second excludes
        # every tour already assigned to the first edge.
        a=edge_mass-z;b=edge_mass-pair_mass
        c=(bound-2*edge_mass+pair_mass)/(length-2)
        if not 0<z<=1 or min(a,b,c)<0:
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


def main():
    coords, adj = diamond_ball(LIMIT//2)
    density = trail_census(coords, adj)
    exact = short_conflicts(coords, adj, density)
    pressure = pressure_bound(density, exact)
    if pressure <= 0:
        raise ValueError("nonpositive pressure")
    lower = Fraction(3,2) * sum(pressure**k/factorial(k) for k in range(7))
    scaled = (10**12 * lower)//1
    # Chen and Ran, arXiv:2608.07613v2, Section 11.1 (published companion bound).
    upper = Fraction(30553974767, 20000000000)
    lower_decimal = f'{scaled//10**12}.{scaled%10**12:012d}'
    print(json.dumps({'interval': [lower_decimal, str(upper)]}))


if __name__ == '__main__':
    main()

"""Exact upper and lower bounds on fixed polyiamond growth."""
from array import array
from fractions import Fraction
from functools import cache
from itertools import permutations
import json
import sys
import time

import numpy as np


STRIDE = 129
PERMUTATIONS = tuple(permutations(range(3)))
MAX_I64 = (1 << 63) - 1


def coordinates(point):
    y, x = divmod(point+64, STRIDE)
    return x-64, y


@cache
def triples(point):
    x, y = coordinates(point)
    t = point & 1
    return (x+y+t)//2, (y-x+t)//2, -y


@cache
def images(point):
    c = triples(point)
    return tuple(c[i]-c[j]-STRIDE*c[k] for i, j, k in PERMUTATIONS)


@cache
def neighbors(point):
    return frozenset((point-1, point+1, point+(STRIDE if point & 1 else -STRIDE)))


@cache
def distance(p, q):
    a, b, c = triples(p)
    d, e, f = triples(q)
    return abs(a-d)+abs(b-e)+abs(c-f)


def partition(front, size, diameter):
    remaining = set(front)
    groups = []
    while remaining:
        first = min(remaining)
        group = [first]
        remaining.remove(first)
        while remaining and len(group) < size:
            span, p = min((max(distance(q, v) for v in group), q) for q in remaining)
            if span > diameter:
                break
            group.append(p)
            remaining.remove(p)
        groups.append(tuple(sorted(group)))
    return groups


def generate(radius, min_depth, budget, size, diameter):
    padding = radius+diameter+3
    width = 2*padding+1
    even = sum(1 << i for i in range(0, width*width, 2))

    point_bits = {x+STRIDE*y: 1 << (x+padding+width*(y+padding))
                  for x in range(-padding,padding+1)
                  for y in range(-padding,padding+1)}
    bit = point_bits.__getitem__
    bit_or_zero = point_bits.get

    @cache
    def obstacle_map(anchor, sign, symmetry):
        return {q: images(sign*(q-anchor))[symmetry] for q in point_bits}.__getitem__

    @cache
    def frame(relative_marks):
        variants = []
        for p in relative_marks:
            sign = -1 if p & 1 else 1
            oriented = tuple(images(sign*(q-p)) for q in relative_marks)
            for k in range(6):
                variants.append((tuple(sorted(q[k] for q in oriented)), p, sign, k))
        canonical = min(s for s, _, _, _ in variants)
        maps = tuple(obstacle_map(p, sign, k) for s,p,sign,k in variants if s == canonical)
        return canonical, maps, sum(map(bit,relative_marks))

    def visible_obstacles(marks, walls):
        canonical, maps, shell = frame(marks)
        seen = shell
        obstacles = tuple((p,b) for p in walls if (b := bit_or_zero(p)))
        barriers = sum(b for p,b in obstacles)
        visible = 0
        levels = []
        for _ in range(radius):
            step = ((shell << 1) | (shell >> 1) |
                    ((shell & even) >> width) | ((shell & ~even) << width)) & ~seen
            visible |= step & barriers
            seen |= step
            shell = step & ~barriers
            levels.append(visible)
            if not shell:
                levels.extend([visible]*(radius-len(levels)))
                break
        return canonical, maps, obstacles, levels

    # Cache only matches at full depth, so reuse preserves the depth rule.
    states, index, input_indices = [], {}, {}
    starts = array("i")
    powers = array("B")
    columns = [array("i") for _ in range(size+3)]
    arity = 0

    def intern(marks, walls):
        origin = 2*(marks[0]//2)
        marks = tuple(p-origin for p in marks)
        walls = tuple(sorted(p-origin for p in walls))
        raw = marks, walls
        reuse = input_indices.get(raw)
        if reuse is not None:
            return reuse
        canonical, maps, obstacles, levels = visible_obstacles(marks, walls)
        last_view = -1
        for depth in range(radius, min_depth-1, -1):
            visible = levels[depth-1]
            if visible != last_view:
                sites = tuple(p for p,b in obstacles if b & visible)
                normalized = min(tuple(sorted(map(action,sites))) for action in maps)
                key = canonical, normalized
                last_view = visible
            j = index.get(key)
            if j is not None:
                break
            if depth == min_depth or 100*len(states) < budget*(100+18*(radius-depth)):
                j = len(states)
                states.append(key)
                index[key] = j
                break
        if len(input_indices) >= 100_000:
            input_indices.clear()
        if depth == radius:
            input_indices[raw] = j
        return j

    for anchor in (0, 1):
        region = {anchor}
        for _ in range(radius):
            region.update(set().union(*(neighbors(p) for p in tuple(region))))
        intern((anchor,), {p for p in region if p < anchor})

    def expand(marks, forbidden):
        nonlocal arity
        seeds = sorted(marks)
        choices = {p: [q for q in (p+1,p-1,p+(STRIDE if p & 1 else -STRIDE))
                       if q not in marks and q not in forbidden] for p in seeds}
        pivot = min(seeds, key=lambda p: (len(choices[p]), p))
        unknown = set(choices[pivot])
        residual = marks-{pivot}
        fixed_dead = forbidden|{pivot}
        for mask in range(1 << len(unknown)):
            occupied = {p for j,p in enumerate(choices[pivot]) if mask & (1 << j)}
            front = residual|occupied
            dead = fixed_dead | (unknown-occupied)
            groups = partition(front, size, diameter)
            if len(groups) > 1:
                owned, used = [], set()
                for group in groups:
                    boundary = set().union(*(neighbors(p) for p in group))-front
                    owned.append(boundary-used)
                    used |= boundary
                children = tuple(intern(g, dead | (front-set(g)) | (used-owned[j]))
                                 for j,g in enumerate(groups))
            else:
                children = (intern(groups[0], dead),) if groups else ()
            powers.append(1)
            arity = max(arity, len(children))
            for j,c in enumerate(columns):
                c.append(children[j] if j < len(children) else -1)

    for i, (seeds, exclusions) in enumerate(states):
        if i and i % 200_000 == 0:
            print(f"generated {i}/{len(states)} rows", file=sys.stderr, flush=True)
        marks, forbidden = set(seeds), set(exclusions)
        starts.append(len(powers))
        expand(marks, forbidden)

    n = len(states)
    return (np.frombuffer(starts, dtype=np.int32),
            np.frombuffer(powers, dtype=np.uint8),
            tuple(np.frombuffer(c, dtype=np.int32) for c in columns[:arity]), n)


def upper_witness(endpoint, proposal, settings):
    start_time = time.monotonic()
    starts, powers, factors, n = generate(*settings)
    print(f"upper graph: {n:,} states, {len(powers):,} terms in "
          f"{time.monotonic()-start_time:.3f}s", file=sys.stderr, flush=True)
    scale = 10**7
    y = np.zeros(n+1, dtype=np.int64)
    y[-1] = scale
    row_bound = int(np.diff(starts, append=len(powers)).max())
    extra = []
    for factors_at_level in factors[1:]:
        ix = np.flatnonzero(factors_at_level >= 0).astype(np.int32)
        extra.append((ix, factors_at_level[ix]))

    def coefficients(endpoint):
        x = 1/Fraction(endpoint)
        a,b = x.numerator,x.denominator
        table = [(scale*a**j+b**j-1)//b**j for j in range(1+int(powers.max()))]
        return np.array(table, dtype=np.int64)[powers]

    advance, certify = coefficients(proposal), coefficients(endpoint)
    initial_bound = max(int(advance.max()), int(certify.max()))

    def rows(coeff, vector):
        # The integer divisions round upward, including every extra factor.
        largest = int(vector.max())
        max_term = initial_bound
        for _ in factors:
            raw_bound = max_term*largest+scale-1
            if raw_bound > MAX_I64:
                raise ArithmeticError("upper witness product exceeds signed int64")
            max_term = raw_bound//scale
        if row_bound*max_term > MAX_I64:
            raise ArithmeticError("upper witness sum exceeds signed int64")
        terms = (coeff*vector[factors[0]]+scale-1)//scale
        for ix, children in extra:
            terms[ix] = (terms[ix]*vector[children]+scale-1)//scale
        return np.add.reduceat(terms, starts)

    previous = y.copy()
    for iteration in range(1, 2001):
        try:
            y[:-1] = rows(advance, y)
        except ArithmeticError:
            print("upper proposal exceeded safe numerical range", file=sys.stderr, flush=True)
            return False
        if iteration % 24 == 0:
            try:
                checked = rows(certify, y)
            except ArithmeticError:
                return False
            failures = np.count_nonzero(checked > y[:-1])
            print(f"upper {endpoint}, iteration {iteration}, max {y.max()}, "
                  f"failures {failures}", file=sys.stderr, flush=True)
            if not failures:
                print(f"upper witness verified in {time.monotonic()-start_time:.3f}s",
                      file=sys.stderr, flush=True)
                return True
            gain = y-previous
            if np.all(gain >= 0) and int(y.max())+32*int(gain.max()) <= MAX_I64:
                for multiple in (2, 4, 8, 16, 32):
                    candidate = y + multiple*gain
                    try:
                        checked = rows(certify, candidate)
                    except ArithmeticError:
                        break
                    if np.all(checked <= candidate[:-1]):
                        print(f"upper witness verified in {time.monotonic()-start_time:.3f}s",
                              file=sys.stderr, flush=True)
                        return True
            previous[:] = y
    return False


def cylinder_transfer(width, component_cap, occupancy_cap, hash_bits, capacity):
    nslots = (width+1)//2
    if not (width % 2 and 2 <= nslots <= 15 and capacity < 2**31):
        raise ValueError("unrepresentable cylinder width or state capacity")
    newest_shift = 4*(nslots-1)
    lanes = ((1 << (4*nslots))-1)//15
    slot_labels = sum((j+1) << (4*j) for j in range(nslots))
    isolated = nslots << newest_shift

    def filled(word):
        pairs = word | (word >> 1)
        return (pairs | (pairs >> 2)) & lanes

    def successors(word):
        oldest = word & 15
        newest = word >> newest_shift
        tail = word >> 4
        occupied = filled(tail)
        shifted = tail-occupied
        can_fill = np.bitwise_count(occupied) < occupancy_cap
        can_split = np.bitwise_count(lanes ^ filled(word ^ slot_labels)) < component_cap
        old_members = np.where(oldest != 0, lanes ^ filled(tail ^ lanes), 0)
        first = old_members & -old_members
        first_slot = np.bitwise_count(first-1).astype(np.uint64)//4+1
        old_label = np.where(first != 0, first_slot, nslots)
        shifted += old_label*old_members
        retains_components = (oldest == 0) | (old_members != 0)
        empty_empty = np.where(retains_components, shifted, 0)
        empty_full = np.where(retains_components & can_fill & can_split, shifted | isolated, 0)
        newest_label = np.where(newest > 1, newest-1, nslots)
        joined = np.minimum(old_label, newest_label)
        newest_members = np.where((oldest != 0) & (newest > 1),
                                  lanes ^ filled(tail ^ (lanes*newest)), 0)
        shifted ^= (old_label ^ joined)*old_members
        shifted ^= (newest_label ^ joined)*newest_members
        full_empty = np.where(joined != nslots, shifted, 0)
        full_full = np.where(can_fill & ((oldest != 0) | (newest != 0) | can_split),
                             shifted | (joined << newest_shift), 0)
        return np.stack((empty_empty,empty_full,full_empty,full_full))

    # Keys and row arrays have fixed capacity. The hash table stores indices.
    source = np.empty(capacity, dtype=np.uint64)
    moves = [np.zeros(capacity, dtype=np.int32) for _ in range(4)]
    table = np.zeros(1 << hash_bits, dtype=np.int32)
    hash_mask = len(table)-1
    source[0] = 0
    size = 1

    def intern(keys):
        nonlocal size
        result = np.zeros(len(keys), dtype=np.int32)
        active = np.flatnonzero(keys).astype(np.int32)
        # SplitMix64 avalanche. Unsigned arithmetic intentionally wraps here.
        hashed = keys[active].copy()
        hashed ^= hashed >> 30
        hashed *= np.uint64(0xBF58476D1CE4E5B9)
        hashed ^= hashed >> 27
        hashed *= np.uint64(0x94D049BB133111EB)
        hashed ^= hashed >> 31
        slots = (hashed & hash_mask).astype(np.int32)
        while len(active):
            current = table[slots]
            matches = (current != 0) & (source[current] == keys[active])
            result[active[matches]] = current[matches]
            vacant = np.flatnonzero(current == 0)
            if len(vacant):
                # Multiple new keys can target the same empty slot. Insert one
                # per slot, and probe onward for the competing distinct keys.
                _, first_hits = np.unique(slots[vacant], return_index=True)
                winners = vacant[first_hits]
                end = size+len(winners)
                if end > capacity:
                    raise ValueError("lower graph exceeded state capacity")
                ids = np.arange(size,end,dtype=np.int32)
                source[size:end] = keys[active[winners]]
                table[slots[winners]] = ids
                result[active[winners]] = ids
                matches[winners] = True
                size = end
            active = active[~matches]
            slots = (slots[~matches]+1)&hash_mask
        return result

    root = int(intern(np.array([isolated],dtype=np.uint64))[0])
    offset = 1
    while offset < size:
        end = min(offset+196_608,size)
        next_keys = successors(source[offset:end])
        unique, inverse = np.unique(next_keys, return_inverse=True)
        dst = intern(unique)[inverse].reshape(next_keys.shape)
        for column, targets in zip(moves,dst):
            column[offset:end] = targets
        offset = end
    del table, next_keys, unique, inverse, dst
    print(f"lower transfer {size-1:,} states", file=sys.stderr, flush=True)

    source = source[:size]
    order = source.argsort().astype(np.int32)
    rank = np.empty(size, dtype=np.int32)
    rank[order] = np.arange(size,dtype=np.int32)
    for i in range(len(moves)):
        moves[i] = rank[moves[i][order]]
    root = int(rank[root])
    del rank

    guess = np.array([[(10**12*17**s*3**c)//(10**s*20**c)
                       for c in range(nslots+1)] for s in range(nslots+1)], dtype=np.int64)
    v = np.empty(size, dtype=np.int64)
    for offset in range(0,size,262_144):
        block = slice(offset,offset+262_144)
        words = source[order[block]]
        num_sites = np.bitwise_count(filled(words))
        num_parts = np.bitwise_count(lanes ^ filled(words ^ slot_labels))
        v[block] = guess[num_sites,num_parts]//8
    v[0] = 0
    sorted_words = source[order]
    cuts = np.searchsorted(sorted_words,
                           np.array([1 << (4*j) for j in range(nslots+1)], dtype=np.uint64))
    del sorted_words
    for start, end in zip(cuts[:-1],cuts[1:]):
        if int(moves[0][start:end].max(initial=0)) >= start or int(moves[2][start:end].max(initial=0)) >= start:
            raise ValueError("earlier lower-transfer edge expected")
    return moves, root, v, cuts


def lower_witness(endpoint, width, component_cap, occupancy_cap, hash_bits, capacity):
    start_time = time.monotonic()
    (zero, a, b, both), root, v, cuts = cylinder_transfer(width, component_cap, occupancy_cap,
                                                     hash_bits, capacity)
    print(f"lower transfer generated in {time.monotonic()-start_time:.3f}s",
          file=sys.stderr, flush=True)
    rational = Fraction(endpoint)
    p,q = rational.numerator,rational.denominator
    shift = 22
    scale = 1 << shift
    linear = scale*q//p
    quadratic = scale*q*q//(p*p)
    limit = 1 << 32
    # One row may contain a chain of earlier targets. Bound the exact
    # accumulation by the geometric series with ratio 1+x at each level.
    bound = limit
    for _ in range(len(cuts)-1):
        raw = linear*(bound+limit)+quadratic*limit
        if raw > MAX_I64 or bound+(raw >> shift) > MAX_I64:
            raise ArithmeticError("lower transfer might overflow")
        bound += raw >> shift
    w = np.empty_like(v)
    w[0] = 0
    for iteration in range(1, 1201):
        while int(v.max()) >= limit:
            v //= 2
        checking = iteration % 24 == 0
        failures = 0
        for start,end in zip(cuts[:-1],cuts[1:]):
            for offset in range(start,end,262_144):
                block = slice(offset,min(offset+262_144,end))
                value = v[a[block]]
                value += w[b[block]]
                value *= linear
                value += quadratic*v[both[block]]
                value >>= shift
                value += w[zero[block]]
                w[block] = value
                if checking:
                    failures += np.count_nonzero(value < v[block])
        if checking:
            print(f"lower iteration {iteration}, root {v[root]}, failures {failures}",
                  file=sys.stderr, flush=True)
            if v[root] > 0 and not failures:
                print(f"lower witness verified in {time.monotonic()-start_time:.3f}s",
                      file=sys.stderr, flush=True)
                return True
        v, w = w, v
    return False


def main():
    start = time.monotonic()
    lower, upper = "557/187", "3.144"
    if not upper_witness(upper, "3.1438", (10, 7, 315_000, 4, 5)):
        raise RuntimeError("no upper witness passed")
    if not lower_witness(lower, 29, 5, 12, 26, 36_000_000):
        raise RuntimeError("no lower witness passed")
    print(f"elapsed {time.monotonic()-start:.3f}s", file=sys.stderr)
    print(json.dumps({"interval": [lower, upper]}))


if __name__ == "__main__":
    main()

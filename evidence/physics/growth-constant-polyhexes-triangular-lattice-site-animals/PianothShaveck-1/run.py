"""Exact integer certificates for the growth constant of fixed polyhexes.

Modified from the Apache-2.0 Left to Solve contributions by meowalka in
PRs #222614 and #223615. This version collapses empty runs for the lower
certificate and uses fixed-point search and strengthened discounts for the
upper certificate. See README.md for the proof and links.
"""
from math import isqrt
import itertools
import json
import os
import sys
import time
from array import array
from collections import defaultdict
from fractions import Fraction
from functools import cache, lru_cache

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS",
            "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def lower_graph(width, component_cap, capacity, hash_bits):
    if not (4 <= width <= 21 and 1 <= component_cap <= 10 and capacity < 2**31):
        raise ValueError("unrepresentable cylinder or capacity")
    field = (1 << width)-1
    isolated = 1 | (3 << (width-2))
    nwords = (component_cap+2)//3
    keys = np.empty((nwords,capacity),dtype=np.uint64)
    empty_moves = np.zeros(capacity,dtype=np.int32)
    full_moves = np.zeros(capacity,dtype=np.int32)
    table = np.zeros(1 << hash_bits,dtype=np.int32)
    mask = len(table)-1
    keys[:,0] = 0
    size = 1
    salts = tuple(np.uint64(n) for n in (0x9E3779B97F4A7C15,0x243F6A8885A308D3,0x8CB92BA72F3D8DD7))

    def intern(words):
        nonlocal size
        pos = np.flatnonzero(words[0])
        result = np.zeros(len(words[0]),dtype=np.int32)
        h = words[0][pos].copy()
        for plane,salt in zip(words[1:],salts):
            h ^= plane[pos]*salt
        h ^= h >> 30
        h *= np.uint64(0xBF58476D1CE4E5B9)
        h ^= h >> 27
        h *= np.uint64(0x94D049BB133111EB)
        h ^= h >> 31
        slots = (h & mask).astype(np.int32)
        while len(pos):
            old = table[slots]
            free = np.flatnonzero(old == 0)
            if len(free):
                _, first = np.unique(slots[free],return_index=True)
                winners = free[first]
                end = size+len(winners)
                if end > capacity:
                    raise ArithmeticError("lower state capacity exceeded")
                ids = np.arange(size,end,dtype=np.int32)
                keys[:,size:end] = words[:,pos[winners]]
                table[slots[winners]] = ids
                # Reload all contenders, including duplicates of a newly
                # inserted key. Only unequal keys advance to the next slot.
                old = table[slots]
                size = end
            done = np.ones(len(pos),dtype=bool)
            for column,word in zip(keys,words):
                done &= column[old] == word[pos]
            result[pos[done]] = old[done]
            pos = pos[~done]
            slots = (slots[~done]+1)&mask
        return result

    root = np.zeros((nwords,1),dtype=np.uint64)
    root[0,0] = isolated
    if int(intern(root)[0]) != 1:
        raise ArithmeticError("invalid root index")
    offset = 1
    while offset < size:
        end = min(offset+196608,size)
        words = keys[:,offset:end]
        n = end-offset
        empty_keys = np.zeros((nwords,n),dtype=np.uint64)
        full_keys = np.zeros_like(empty_keys)
        full_keys[0] = isolated
        rejected = np.zeros(n,dtype=bool)
        position = np.ones(n,dtype=np.uint64)
        for i in range(component_cap):
            k,j = divmod(i,3)
            part = (words[k] >> (width*j)) & field
            if not np.any(part):
                break
            right = part >> 1
            hit = (part & 1) != 0
            keep = (part != 0) & ~hit
            rejected |= part == 1
            empty_keys[k] |= right << (width*j)
            full_keys[0] |= np.where(hit,right,0)
            shifted = right << ((position%3)*width)
            for col in range(min(nwords, (i+1)//3+1)):
                full_keys[col] |= np.where(keep & (position//3 == col),shifted,0)
            position += keep
        empty_keys[:,rejected] = 0
        full_keys[:,position > component_cap] = 0
        empty_moves[offset:end] = intern(empty_keys)
        full_moves[offset:end] = intern(full_keys)
        offset = end
    del table
    depth = np.empty(size,dtype=np.uint8)
    thresholds = np.array([1 << d for d in range(width)],dtype=np.uint64)
    for offset in range(0,size,262144):
        stop = min(offset+262144,size)
        depth[offset:stop] = np.searchsorted(thresholds,keys[0,offset:stop] & field,side="right")
    return empty_moves[:size], full_moves[:size], depth


def cross_check():
    """Compare short prefixes, closed by a solid block, with direct graph searches."""
    length = 12
    for w in range(4, 10):
        empty, occupied, _ = lower_graph(w, (w+1)//2, 1 << 14, 14)
        jumps = (1, w - 1, w, -1, 1 - w, -w)
        for word in range(1 << length):
            chosen = {0}
            state = 1
            for k in range(length):
                bit = (word >> k) & 1
                state = occupied[state] if bit else empty[state]
                if bit:
                    chosen.add(k + 1)
            chosen.update(range(length + 1, length + 1 + w))
            todo = [0]
            chosen.remove(0)
            while todo:
                v = todo.pop()
                for jump in jumps:
                    u = v + jump
                    if u in chosen:
                        chosen.remove(u)
                        todo.append(u)
            check((state != 0) == (not chosen), "direct connectivity mismatch")




def lower_bound():
    start = time.monotonic()
    width = 20
    p, q = Fraction(LOWER_BOUND).as_integer_ratio()
    x = 1/Fraction("5.05265")
    empty, occupied, depth = lower_graph(width, width//2, 22_000_000, 25)
    check(len(empty) == 21_242_396, "width-20 state count")
    order = depth.argsort(kind='stable').astype(np.int32)
    cuts = np.searchsorted(depth[order],np.arange(1,width+2))
    rank = np.empty(len(order),dtype=np.int32)
    rank[order] = np.arange(len(order),dtype=np.int32)
    root = int(rank[1])
    empty,occupied = rank[empty[order]],rank[occupied[order]]
    del depth, rank, order
    check(root > 0 and not empty[0] and not occupied[0], "invalid lower sink or root")
    for a,b in zip(cuts[:-1],cuts[1:]):
        check(int(empty[a:b].max(initial=0)) < a,"empty cut")
    print(f"lower {len(empty)-1:,} states generated and reordered in {time.monotonic()-start:.3f}s",
          file=sys.stderr,flush=True)
    shift = 23
    weight = (1 << shift)*x.numerator//x.denominator
    limit = (1 << 37)
    check(width*limit*max(p,q,weight) < (1 << 63), "overflow possible")
    v = np.full(len(empty),1 << 26,dtype=np.int64)
    v[0] = 0

    def apply(vector):
        result = vector[occupied]
        for first,last in zip(cuts[:-1],cuts[1:]):
            result[first:last] += result[empty[first:last]]
        return result

    for step in range(1,361):
        w = apply(v)
        if step % 12 == 0:
            failed=0
            for i in range(0,len(v),262144):
                block=slice(i,i+262144)
                failed += np.count_nonzero(q*w[block]<p*v[block])
            print(f"lower iteration {step}, root {v[root]}, failures {failed}",
                  file=sys.stderr,flush=True)
            if not failed and v[root] > 0:
                print(f"lower witness verified in {time.monotonic()-start:.3f}s",
                      file=sys.stderr,flush=True)
                return
            if step >= 144 and failed <= 4_000:
                candidate = v.copy()
                for repair in range(40):
                    imposed = apply(candidate)
                    imposed *= q
                    imposed //= p
                    failures = np.count_nonzero(imposed < candidate)
                    if repair % 10 == 0:
                        print("lower repair",repair,"failures",failures,
                              file=sys.stderr,flush=True)
                    if not failures and candidate[root] > 0:
                        print(f"lower witness verified in {time.monotonic()-start:.3f}s",
                              file=sys.stderr,flush=True)
                        return
                    np.minimum(candidate,imposed,out=candidate)
                    if candidate[root] == 0:
                        break
                del candidate,imposed
        w *= weight
        w >>= shift
        while int(w.max()) >= limit:
            w >>= 1
        v = w
    raise ArithmeticError('no lower witness passed')



DISCOUNT_ENDPOINT = '5.41684'
TOP = 49_000
RADIUS = 7
LIMIT = 1_315_000
DIR = (1, 64, 63, -1, -64, -63)


def xy(p):
    y, x = divmod(p + 32, 64)
    return x - 32, y


@cache
def hexnorm(p):
    x, y = xy(p)
    return max(abs(x), abs(y), abs(x+y))


@cache
def neighbours(p):
    return frozenset(p + d for d in DIR)


@cache
def images(p):
    x, y = xy(p)
    return tuple(x * DIR[k] + y * DIR[(k + sign) % 6]
                 for k in range(6) for sign in (1, -1))


@cache
def shape_maps(shape):
    """Options taking a set of marks to its preferred orientation."""
    choices = []
    for k in range(12):
        t = sorted(images(p)[k] for p in shape)
        choices.append((tuple(q - t[0] for q in t), k, t[0]))
    target = min(choices)[0]
    return target, [(k, origin) for s, k, origin in choices if s == target]


@cache
def pivot_options(marks):
    return [(p, neighbours(p).difference(marks),
             frozenset().union(*(neighbours(q) for q in marks if q != p)))
            for p in marks]


def pick_pivot(marks, blocked):
    best = (100, 0, 0, 0)
    for p, possible, shared in pivot_options(marks):
        unknown = possible - blocked
        pressure = sum(len(neighbours(q) & blocked) for q in unknown)
        priority = 3*len(unknown)-pressure, len(unknown), -len(unknown & shared), p
        if priority < best:
            best = priority
            choice = p, unknown
    return choice



GRID = 10**8
FLOW_GRID = 1 << 20
FLOW_START = 1 << 36
MAX_I64 = (1 << 63)-1


def cutoff(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Rows:
    def __init__(self, offsets, left, right, factors=None):
        self.factors = factors
        self.n = len(offsets)-1
        self.starts = offsets[:-1].astype(np.intp)
        self.lengths = np.diff(offsets)
        self.left = left
        self.right = right
        self.pairs = np.flatnonzero(right != self.n)
        self.second = right[self.pairs]
        self.max_branches = int(self.lengths.max())

    def terms(self,y,rounded=False):
        largest = int(y.max())
        cutoff(largest**2+GRID-1 <= MAX_I64, "term product overflow")
        terms = y[self.left]
        terms[self.pairs] = (terms[self.pairs]*y[self.second]+(GRID-1 if rounded else 0))//GRID
        if self.factors is not None:
            cutoff(int(terms.max())*UNIT+UNIT-1 <= MAX_I64, "factor product overflow")
            terms = (terms*self.factors+(UNIT-1 if rounded else 0))//UNIT
        return terms

    def sums(self,terms):
        cutoff(int(terms.max())*self.max_branches <= MAX_I64,"row sum overflow")
        return np.add.reduceat(terms,self.starts)

    def normalize(self,target,initial=None,tol=4,steps=59):
        target = int(Fraction(target)*GRID)
        y = np.full(self.n+1,GRID//4,dtype=np.int64) if initial is None else initial.copy()
        y[-1] = GRID
        y[0] = target
        for _ in range(steps):
            raw = self.sums(self.terms(y))
            cutoff(int(raw.max())*target <= MAX_I64 and raw[0] > 0,"normalization overflow")
            v = np.maximum(1,raw*target//raw[0])
            change = np.max(np.abs(v-y[:-1]))
            y[:-1] = v
            if change <= tol:
                break
        return y

    def traffic(self,y,steps):
        terms = self.terms(y)
        totals = self.sums(terms)
        cutoff(int(terms.max())*FLOW_GRID <= MAX_I64, "probability overflow")
        prob = (terms*FLOW_GRID)//np.maximum(1,np.repeat(totals,self.lengths))
        mass = np.zeros(self.n+1,dtype=np.int64)
        mass[0] = FLOW_START
        for _ in range(steps):
            flow = np.repeat(mass[:-1],self.lengths)*prob//FLOW_GRID
            mass.fill(0)
            np.add.at(mass,self.left,flow)
            np.add.at(mass,self.right,flow)
            mass[-1] = 0
            total = int(mass.sum())
            if total > FLOW_START:
                mass >>= 1
            elif 0 < total < FLOW_START//2:
                while total < FLOW_START//2:
                    total <<= 1
                    mass <<= 1
        return mass, np.repeat(mass[:-1],self.lengths)*prob//FLOW_GRID


def promote(rows, y, links, parent, label, masks):
    n = rows.n
    _, flow = rows.traffic(y,18)
    score = np.zeros(len(parent),dtype=np.int64)
    np.add.at(score,np.asarray(links[0]),flow)
    np.add.at(score,np.asarray(links[1]),flow)
    walk = np.flatnonzero((label < 0) & (parent > 0))
    sent = score[walk]
    for _ in range(RADIUS):
        ancestor = parent[walk]
        pending = label[ancestor] < 0
        if not np.any(pending):
            break
        walk = ancestor[pending]
        sent = sent[pending]
        np.add.at(score,walk,sent)
    depth = np.zeros(len(parent),dtype=np.int8)
    cand = np.flatnonzero((label < 0) & (parent > 0))
    for _ in range(RADIUS):
        depth[cand] = depth[parent[cand]]+1
    weights = np.array([(256*58**d)//100**d for d in range(RADIUS+1)])
    score *= weights[depth]
    score[label >= 0] = 0
    score[0] = 0
    work = np.flatnonzero(score > 0)
    score[work] *= np.fromiter(
        (isqrt(isqrt((masks[j] ^ masks[parent[j]]).bit_count()**3 * (1 << 16))) for j in work),
        dtype=np.int64,count=len(work))
    count = min(LIMIT-n,max(700,n*65//100),len(work))
    if not count:
        return []
    boundary = np.partition(score,len(score)-count)[len(score)-count]
    picks = np.flatnonzero(score > boundary)
    ties = np.flatnonzero(score == boundary)[:count-len(picks)]
    return np.sort(np.concatenate((picks,ties))).tolist()


def relink(tables, parent, label, projected, y, include=False):
    """Try a retained mask missing just one exclusion, or its safe fallback.

    A full layer can carry several exclusions. A single missing site should
    not force the loss of a whole layer. Every proposed relaxation is
    checked in a separate pass in ordinary coordinates.
    """
    weight = y.tolist()
    best = array('i', projected)
    for table in tables.values():
        get = table.get
        for mask, j in table.items():
            if label[j] >= 0 and not include:
                continue
            i = best[j]
            if parent[j] and weight[best[parent[j]]] < weight[i]:
                i = best[parent[j]]
            top = weight[i]
            bits = mask
            for _ in range(13):
                if not bits:
                    break
                one = 1 << (bits.bit_length()-1)
                bits ^= one
                k = get(mask ^ one)
                if k is not None and weight[best[k]] < top:
                    i = best[k]
                    top = weight[i]
            best[j] = i
    return np.asarray(best)


@cache
def split_front(T):
    """Keep nearby marks together. Any disjoint partition is sound."""
    if not T:
        return ()

    def allowed(group):
        return len(group) <= 4 and all(hexnorm(x-y) <= 3 for x in group for y in group)

    if allowed(T):
        return (T,)
    choices = []
    for k in range(1, len(T)):
        for sub in itertools.combinations(sorted(T), k):
            a = frozenset(sub)
            b = T-a
            if allowed(a) and allowed(b):
                cost = sum(3**(6-hexnorm(x-y)) for x in a for y in b)
                choices.append((cost, -k, sub, a, b))
    return min(choices)[3:]


def make_upper():
    """Construct nested local views, then materialise the selected rows.

    There are two distinct number spaces. Node IDs include dormant masks
    and start at 1. Row numbers run from 0 to n-1 and belong to live
    masks only. Node 0 maps to the unit factor, row n.
    """
    # Coordinates are x + 64*y. Flooding uses a separate padded square.
    half = RADIUS + 5
    stride = 2 * half + 1
    center = half * (1 + stride)
    square = {x + 64*y: 1 << (center + x + stride*y)
              for y in range(1-half, half) for x in range(1-half, half)}
    sites = [i % stride-half + 64*(i//stride-half) for i in range(stride**2)]
    ordered = sorted(square, key=lambda p: (hexnorm(p), p))
    bit = {p: 1 << i for i, p in enumerate(ordered)}

    @cache
    def allowed_shift(origin):
        x,y = xy(origin)
        delta = x+stride*y
        allowed = sum(b for p,b in square.items() if p-origin in square)
        return delta,allowed

    def shift_wall(wall,origin):
        delta,allowed = allowed_shift(origin)
        masked = wall & allowed
        return masked >> delta if delta >= 0 else masked << -delta

    def decode(mask):
        wall = []
        while mask:
            one = mask & -mask
            wall.append(ordered[one.bit_length()-1])
            mask -= one
        return tuple(wall)

    @cache
    def frame(group):
        origin = min(group)
        shape = tuple(sorted(q-origin for q in group))
        target, _ = shape_maps(shape)
        return origin, shape, target

    @cache
    def charts(shape):
        _, actions = shape_maps(shape)
        maps = tuple([bit.get(images(p)[k]-origin, 0) for p in sites]
                     for k, origin in actions)
        return sum(square[p] for p in shape), maps

    @lru_cache(maxsize=18000)
    def shells(shape, blocked):
        # Only wall sites on the frontier of a flood from the marks can
        # enter this view. Break any symmetry ties a layer at a time.
        active, maps = charts(shape)
        seen = 0
        layers = []
        for d in range(1, RADIUS+1):
            neighbours_now = ((active << 1) | (active >> 1) |
                              (active << stride) | (active >> stride) |
                              (active << (stride-1)) | (active >> (stride-1)))
            fresh = neighbours_now & blocked & ~seen
            if fresh:
                seen |= fresh
                cells = []
                while fresh:
                    one = fresh & -fresh
                    cells.append(one.bit_length()-1)
                    fresh -= one
                if len(maps) == 1:
                    transform = maps[0]
                    layer = sum(transform[k] for k in cells)
                else:
                    images_here = [sum(t[k] for k in cells) for t in maps]
                    layer = min(images_here)
                    maps = tuple(t for t, a in zip(maps, images_here) if a == layer)
                if d == 2 and layers:
                    layers[0] |= layer
                else:
                    layers.append(layer)
            if seen == blocked:
                break
            active |= neighbours_now & ~blocked
        return tuple(layers)

    @cache
    def plans(marks, p, unknown):
        result = []
        codes = []
        for size in range(len(unknown)+1):
            for chosen in itertools.combinations(sorted(unknown), size):
                new = frozenset(chosen)
                other = frozenset(marks) - {p}
                wall = (unknown - new) | {p}
                groups = split_front(other | new)
                codes.append(0 if len(groups) <= 1 else
                             sum(1 << j for j, q in enumerate(sorted(other | new))
                                 if q in groups[0]))
                if len(groups) == 0:
                    result.append(())
                elif len(groups) == 1:
                    result.append(((frame(groups[0]), wall),))
                else:
                    a, b = groups
                    check(a and b and len(b) <= 4, "split size")
                    near_a = frozenset().union(*(neighbours(q) for q in a))
                    near_b = frozenset().union(*(neighbours(q) for q in b))
                    result.append(((frame(a), wall | b | (near_b-near_a-a)),
                                   (frame(b), wall | a | (near_a-b))))
        # A state's old wall is shared by every branch. Pack only the
        # extra obstacles here, and combine with the translated wall by OR.
        packed = []
        for plan, cut in zip(result, codes):
            parts = tuple((origin, shape, target,
                           sum(square.get(x-origin, 0) for x in extra))
                          for (origin, shape, target), extra in plan)
            packed.append((parts, cut))
        return packed

    root = (0,)
    start = sum(bit[q] for q in (-64, -63, -1))
    tables = defaultdict(dict)
    tables[root][start] = 1
    shapes = [None, root]
    masks = [0, start]
    parent = array("i", [0, 0])
    label = array("i", [-1, 0])
    live = [1]
    links = array("i"), array("i")
    offsets = array("i", [0])
    base_pivots = array("h")
    base_codes = array("b")

    def intern(canonical, layers):
        # Each parent drops at least one forbidden position and keeps
        # exactly the same marks. Intern shorter masks before longer ones.
        table = tables[canonical]
        key = sum(layers)
        found = table.get(key)
        if found is not None:
            return found
        waiting = []
        for layer in reversed(layers):
            waiting.append(key)
            key -= layer
            prev = table.get(key, 0)
            if prev:
                break
        check(waiting and key >= 0, "missing local wall")
        for value in reversed(waiting):
            v = len(masks)
            table[value] = v
            masks.append(value)
            shapes.append(canonical)
            parent.append(prev)
            if prev:
                label.append(-1)
            else:
                label.append(len(live))
                live.append(v)
            prev = v
        return prev

    done = 0
    stage = 0
    while True:
        while done < len(live):
            node = live[done]
            done += 1
            S, F = shapes[node], frozenset(decode(masks[node]))
            p, unknown = pick_pivot(S, F)
            check(len(unknown) <= 3, "pivot branching")
            base_pivots.append(p)
            shifted_wall = {}
            packed = sum(square.get(x,0) for x in F)
            for plan, cut in plans(S, p, unknown):
                base_codes.append(cut)
                ids = [0, 0]
                for column, (origin, shape, target, extra) in enumerate(plan):
                    if origin not in shifted_wall:
                        shifted_wall[origin] = shift_wall(packed,origin)
                    fence = shifted_wall[origin] | extra
                    ids[column] = intern(target, shells(shape, fence))
                links[0].append(ids[0])
                links[1].append(ids[1])
            offsets.append(len(links[0]))

        # No NumPy view of a resizable array survives into the next stage.
        n = len(live)
        resolved = np.array(label)
        parents = np.array(parent)
        resolved[0] = n
        for _ in range(RADIUS):
            missing = np.flatnonzero(resolved < 0)
            if not len(missing):
                break
            resolved[missing] = resolved[parents[missing]]
        check(resolved.min() >= 0, "unresolved mask")
        edges = Rows(np.array(offsets), resolved[np.asarray(links[0])],
                     resolved[np.asarray(links[1])])
        a = "1.15" if stage < 2 else ("1.4" if stage < 5 else "1.62")
        y = edges.normalize(a)
        if n >= LIMIT:
            break
        added = promote(edges, y, links,
                        parents, np.array(label), masks)
        if not added:
            break
        for q in added:
            label[q] = len(live)
            live.append(q)
        stage += 1
        print(f"upper promotion stage {stage}, rows {len(live)}",file=sys.stderr,flush=True)
        del edges, y, parents, resolved, added

    y = edges.normalize("1.87", y)
    del edges, parents
    assigned = relink(tables, parent, label, resolved, y)
    left = assigned[np.asarray(links[0])]
    right = assigned[np.asarray(links[1])]
    y = Rows(np.array(offsets), left, right).normalize("2.03")
    assigned = relink(tables, parent, label, assigned, y, include=True)
    left = assigned[np.asarray(links[0])]
    right = assigned[np.asarray(links[1])]
    del links, resolved, parent, label, y
    print(f"upper search: {len(masks)-1} masks, {n} rows, {len(left)} terms",
          file=sys.stderr, flush=True)
    # Select a better pivot and a better partition in heavily used rows.
    # The audit checks each choice directly, without relying on optimality.
    def alternatives(T, wall):
        if not T:
            return [(0, ())]
        out = []
        if len(split_front(T)) == 1:
            out.append((0, ((frame(T), wall),)))
        if len(T) == 1:
            return out
        cells = sorted(T)
        for bits in range(1, (1 << len(T))-1):
            a = frozenset(x for j, x in enumerate(cells) if bits >> j & 1)
            b = T-a
            if len(a) > 4 or len(b) > 4:
                continue
            if any(hexnorm(x-z) > 3 for g in (a, b) for x in g for z in g):
                continue
            near_a = frozenset().union(*(neighbours(q) for q in a))
            near_b = frozenset().union(*(neighbours(q) for q in b))
            out.append((bits, ((frame(a), wall | b | (near_b-near_a-a)),
                               (frame(b), wall | a | (near_a-b)))))
        return out

    @lru_cache(maxsize=30000)
    def compile_plan(plan):
        result = []
        for (origin, shape, target), extra in plan:
            bits = sum(square.get(x-origin, 0) for x in extra)
            result.append((origin, shape, target, bits))
        return tuple(result)

    @lru_cache(maxsize=16000)
    def options(S, p, U):
        res = []
        for k in range(len(U)+1):
            for sub in itertools.combinations(sorted(U), k):
                new = frozenset(sub)
                T = (frozenset(S)-{p}) | new
                res.append([(code, compile_plan(plan))
                            for code, plan in alternatives(T, (U-new) | {p})])
        return res

    @lru_cache(maxsize=100000)
    def match(shape, target, fence):
        levels = shells(shape, fence)
        mask = sum(levels)
        lookup = tables[target].get
        for layer in reversed(levels):
            node = lookup(mask)
            if node is not None:
                return int(assigned[node])
            mask -= layer
        return -1

    def best_move(S, p, unknown, incumbent, shifted, packed):
        result = []
        total = 0
        for branch in options(S, p, unknown):
            best = MAX_I64**2
            for code, plan in branch:
                a = b = n
                for slot, (origin, shape, target, extra) in enumerate(plan):
                    if origin not in shifted:
                        shifted[origin] = shift_wall(packed,origin)
                    child = match(shape, target, shifted[origin] | extra)
                    if child < 0:
                        break
                    if slot:
                        b = child
                    else:
                        a = child
                else:
                    cost = weight[a]*weight[b]
                    if cost < best:
                        best = cost
                        pick = (a, b, code)
            total += best
            if total >= incumbent:
                return incumbent, None
            result.append(pick)
        return total, result

    def refine(o, left, right, chosen):
        rows = Rows(o, left, right)
        y = rows.normalize("2.07")
        terms = rows.terms(y)
        total = rows.sums(terms)
        del terms
        mass, flow = rows.traffic(y,13)
        ordered_rows = np.argsort(-mass[:-1],kind="stable")
        ranked = ordered_rows[:chosen]
        audited_rows = np.sort(ordered_rows[:240_000])
        del rows, mass, flow
        changes = {}
        pivots = np.asarray(base_pivots)
        weight[:] = y.tolist()
        for ix in ranked:
            i = int(ix)
            key = live[i]
            S = shapes[key]
            F = frozenset(decode(masks[key]))
            shifted = {}
            packed = sum(square.get(x,0) for x in F)
            old = int(total[i])*GRID
            for p, possible, shared in pivot_options(S):
                U = possible-F
                if len(U) > 3:
                    continue
                old, plan = best_move(S, p, U, old, shifted, packed)
                if plan is not None:
                    changes[i] = plan
                    pivots[i] = p
        print(f"improved rows: {len(changes)}", file=sys.stderr, flush=True)
        lengths = np.diff(o)
        for i, plan in changes.items():
            lengths[i] = len(plan)
        off = np.empty_like(o)
        off[0] = 0
        np.cumsum(lengths, out=off[1:])
        l = np.empty(int(off[-1]), dtype=np.int32)
        r = np.empty_like(l)
        code = np.empty(len(l), dtype=np.int8)
        previous = np.asarray(base_codes)
        start = 0
        for i in sorted(changes):
            a = int(off[i])
            l[off[start]:a] = left[o[start]:o[i]]
            r[off[start]:a] = right[o[start]:o[i]]
            code[off[start]:a] = previous[o[start]:o[i]]
            for j, row in enumerate(changes[i]):
                l[a+j], r[a+j], code[a+j] = row
            start = i+1
        l[off[start]:] = left[o[start]:]
        r[off[start]:] = right[o[start]:]
        code[off[start]:] = previous[o[start]:]
        return off, l, r, pivots, code, audited_rows

    weight = []
    o, left, right, pivots, code, audited_rows = refine(np.array(offsets), left, right, TOP)
    match.cache_clear()
    options.cache_clear()
    compile_plan.cache_clear()
    tables.clear()
    shells.cache_clear()
    charts.cache_clear()
    plans.cache_clear()
    frame.cache_clear()
    states = [(shapes[j], decode(masks[j])) for j in live]
    return states, o, left, right, pivots, code, audited_rows


# Part C. The mathematical checks. The preceding search can be replaced by
# any other algorithm providing states, rows and positive integer weights.
UNIT = 10**7
FLOOR = 86*UNIT//100


def integer_audit(offsets, left, right, q, scale, bound, factors):
    n = len(offsets)-1
    check(type(scale) is int and type(bound) is Fraction and bound > 0,
          "exact scale and bound required")
    check(scale > 0 and len(q) == n+1 and q[n] == scale and min(q) > 0, "weights")
    check(all(type(v) is int for v in q), "noninteger weight")
    check(all(v.ndim == 1 and v.dtype.kind in "iu"
              for v in (offsets, left, right)), "index representation")
    check(len(left) == len(right) == int(offsets[-1]) and offsets[0] == 0,
          "term counts")
    check(np.all(offsets[1:] > offsets[:-1]), "row offsets")
    check(min(int(left.min()), int(right.min())) >= 0 and
          max(int(left.max()), int(right.max())) <= n, "child index")
    check(len(factors) == len(left) and factors.dtype == np.int32 and
          int(factors.min()) >= FLOOR and int(factors.max()) <= UNIT, "branch factors")
    check(6*(UNIT-FLOOR) < FLOOR, "monotonic branch bound")
    u, v = bound.numerator, bound.denominator
    check(q[0]*u >= v*scale, "root below the one-cell term")
    slack = None
    for i in range(n):
        first = int(offsets[i])
        stop = int(offsets[i+1])
        rhs = sum(int(factors[j]) * q[int(left[j])] * q[int(right[j])]
                  for j in range(first, stop))
        gap = u * q[i] * scale * UNIT - v * rhs
        if gap <= 0:
            raise ArithmeticError(f"row {i} has nonpositive slack {gap}")
        slack = gap if slack is None else min(slack, gap)
    return slack


def geometry_audit(states, offsets, left, right, pivots, codes, audited_rows):
    # Every index is audited. The proof uses physical (x,y) pairs here,
    # independently of how the search performed coordinate transformations.
    n = len(states)
    check(len(offsets) == n+1 and n > 0, "state count")
    check(all(v.ndim == 1 and v.dtype.kind in "iu" for v in (offsets, left, right)),
          "integer row representation")
    check(len(left) == len(right) == int(offsets[-1]) and int(offsets[0]) == 0 and
          np.all(offsets[1:] > offsets[:-1]), "row coverage")
    check(len(pivots) == n and len(codes) == len(left), "plan dimensions")
    check(all(v.ndim == 1 and v.dtype.kind in "iu" for v in (pivots, codes)),
          "plan encoding")
    steps = {(1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)}

    @cache
    def point(code):
        check(type(code) is int, "noninteger coordinate")
        y = (code+32)//64
        x = code - 64*y
        check(max(abs(x), abs(y), abs(x+y)) <= 13, "outside audited box")
        return x, y

    @cache
    def decode_group(group):
        return frozenset(map(point, group))

    @cache
    def adjacent(p):
        return frozenset((p[0]+u, p[1]+v) for u, v in steps)

    check(decode_group(states[0][0]) == {(0, 0)} and
          set(map(point, states[0][1])) == {(-1, 0), (0, -1), (1, -1)}, "anchor")
    # Enumerate possible bases from the graph, not from the generator's DIR.
    axes = [(a, b, c, d) for a, b in steps for c, d in steps if (c-a, d-b) in steps]
    check(len(axes) == 12, "symmetry count")
    for a, b, c, d in axes:
        check(abs(a*d-b*c) == 1 and
              {(a*x+c*y, b*x+d*y) for x, y in steps} == steps, "bad isometry")

    @cache
    def alignments(src, target):
        result = []
        for basis in axes:
            a, b, c, d = basis
            image = [(a*x+c*y, b*x+d*y) for x, y in decode_group(src)]
            u, v = min(image)
            x, y = min(target)
            dx, dy = x-u, y-v
            if {(i+dx, j+dy) for i, j in image} == target:
                result.append((basis, dx, dy))
        return result

    # An exact penalty for some configurations made possible by dropping
    # forbidden sites. Coordinates of all marks and barriers are checked
    # before packing. The six shifts operate inside a wide zero border.
    side = 45
    mid = side//2

    @cache
    def bit(x, y):
        check(abs(x) < mid and abs(y) < mid, "audit grid overflow")
        return 1 << (mid+x + side*(mid+y))

    def pack(group):
        return sum(bit(x, y) for x, y in group)

    def spread(m):
        return ((m >> 1) | (m << 1) | (m >> side) | (m << side) |
                (m >> (side-1)) | (m << (side-1)))

    @cache
    def region(group):
        check(max(max(abs(x), abs(y)) for x, y in group) <= 6, "marks out of range")
        start = ball = pack(group)
        for _ in range(6):
            ball |= spread(ball)
        return start, ball

    # At the discount evaluation point, the occupied cluster from the
    # marks dominates the independent open cluster with p = t/(1+t). For a site at distance d >= 2,
    # k final predecessors give success at least p^(d-1) (1-(1-p)^k).
    # Round success DOWN. At d=1 one adjacent mark suffices.
    prob = [[0]*7 for _ in range(7)]
    for d in range(1, 7):
        for k in range(1, 7):
            p = 1/(1+Fraction(DISCOUNT_ENDPOINT))
            lower = p if d == 1 else p**(d-1)*(1-(1-p)**k)
            prob[d][k] = int(UNIT*lower)

    def correction(target, available, used, factor):
        front, ball = region(target)
        missing = (available ^ used) & ball
        if not missing:
            return factor
        seen = front | available
        for d in range(1, 7):
            reached = spread(front)
            hits = reached & missing
            missing ^= hits
            while hits:
                b = hits & -hits
                hits -= b
                k = (spread(b) & front).bit_count()
                factor -= factor * prob[d][k] // UNIT
                if factor <= FLOOR:
                    return FLOOR
            if not missing:
                break
            front = reached & ~seen
            if not front:
                break
            seen |= front
        return factor

    p = 1/(1+Fraction(DISCOUNT_ENDPOINT))
    collision_prob = [int(UNIT*p**d) for d in range(7)]

    motif_limit = 7
    denominator = p.denominator**(3*motif_limit)
    power = [p.numerator**d * p.denominator**(3*motif_limit-d)
             for d in range(3*motif_limit+1)]

    @lru_cache(maxsize=25000)
    def union_probability(events):
        # Recursive inclusion-exclusion over a compact labelling.
        def visit(i, selected):
            if i == len(events):
                return 0
            together = selected | events[i]
            return power[together.bit_count()] - visit(i+1,together) + visit(i+1,selected)
        return UNIT*visit(0,0)//denominator

    @lru_cache(maxsize=65000)
    def cross_probability(left, right, targets):
        used_left = used_right = 0
        labels = {}
        events = []

        def label(side, site):
            return 1 << labels.setdefault((side,site),len(labels))

        while targets and len(events) < motif_limit:
            v = targets & -targets
            targets ^= v
            u, w = spread(v)&left, spread(v)&right
            u, w = (u & ~used_left) or u, (w & ~used_right) or w
            u, w = u & -u, w & -w
            used_left |= u
            used_right |= w
            events.append(label(0,u) | label(1,w) | label(1,v))
        return union_probability(tuple(events))

    def collision(G, D, H, E, factor):
        if factor == FLOOR:
            return factor
        a, b = pack(G), pack(H)
        a1, b1 = a | (spread(a) & ~D), b | (spread(b) & ~E)
        left, right = a1 & ~a, b1 & ~b
        targets = spread(left) & spread(right) & ~E & ~b1
        if targets:
            amount = cross_probability(left,right,targets)
            return max(FLOOR,factor-factor*amount//UNIT)
        a2, b2 = a1 | (spread(a1) & ~D), b1 | (spread(b1) & ~E)
        a3, b3 = a2 | (spread(a2) & ~D), b2 | (spread(b2) & ~E)
        d = 5 if ((a2 & b3) or (a3 & b2)) else 6
        if a3 & b3:
            return max(FLOOR,factor-factor*collision_prob[d]//UNIT)
        return factor

    @cache
    def move(basis, dx, dy):
        a, b, c, d = basis
        return {x+64*y: bit(a*x+c*y+dx, b*x+d*y+dy)
                for y in range(-13, 14) for x in range(-13, 14)
                if abs(x+y) <= 13}

    def audit_child(index, target, available, factor):
        src, wall = states[index]
        for basis, dx, dy in alignments(src, target):
            image = move(basis, dx, dy)
            used = sum(image[code] for code in wall)
            if (used & available) == used:
                return correction(target, available, used, factor)
        raise ArithmeticError("no valid child alignment")

    def order(p):
        return p[1], p[0]

    @cache
    def all_branches(S, p, U):
        # The degree of the lattice is six. This length check and the
        # uniqueness test below make every local occupancy compulsory.
        remaining = S-{p}
        out = []
        covered = set()
        for k in range(len(U)+1):
            for subset in itertools.combinations(sorted(U, key=order), k):
                M = frozenset(subset)
                check(M <= U and M not in covered, "bad occupancy")
                covered.add(M)
                out.append((remaining | M, (U-M) | {p}))
        check(len(covered) == 2**len(U), "missing occupancy")
        return out

    @cache
    def derive(T, required, code):
        if code == 0:
            groups = (T,) if T else ()
        else:
            check(0 < code < (1 << len(T))-1, "partition code")
            first = frozenset(x for k, x in enumerate(sorted(T, key=order))
                              if (code >> k) & 1)
            groups = first, T-first
        check(len(groups) <= 2 and all(groups) and
              sum(map(len, groups)) == len(T) and
              frozenset().union(*groups) == T, "bad partition")
        owners = {}
        for g in groups:
            for x in g:
                for site in adjacent(x)-T:
                    owners.setdefault(site, g)
        return tuple((g, pack(required | (T-g) |
                      {x for x, owner in owners.items() if owner != g}))
                     for g in groups)

    totals = [0, 0, 0]
    factors = np.full(len(left), UNIT, dtype=np.int32)
    for row in audited_rows:
        i = int(row)
        marks, wall = states[i]
        S = decode_group(marks)
        F = frozenset(map(point, wall))
        check(S and len(S) == len(marks) and len(F) == len(wall) and
              not S & F, "invalid state")

        p = point(int(pivots[i]))
        check(p in S, "unmarked pivot")
        U = adjacent(p) - S - F
        actions = all_branches(S, p, U)
        blocked = pack(F)
        j = int(offsets[i])
        check(int(offsets[i+1])-j == len(actions), "wrong row length")
        for T, required in actions:
            plan = derive(T, required, int(codes[j]))
            l, r = int(left[j]), int(right[j])
            totals[len(plan)] += 1
            if not plan:
                check(l == r == n, "empty case")
            elif len(plan) == 1:
                (G, D), = plan
                check(0 <= l < n and r == n, "unary case")
                factors[j] = audit_child(l, G, D | blocked, UNIT)
            else:
                (G, D), (H, E) = plan
                check(0 <= l < n and 0 <= r < n, "binary case")
                first = audit_child(l, G, D | blocked, UNIT)
                both = audit_child(r, H, E | blocked, first)
                factors[j] = collision(G, D | blocked, H, E | blocked, both)
            j += 1

    return totals, factors



UPPER_BOUND = '5.4166'
LOWER_BOUND = '5.05264'


def upper_bound():
    start = time.monotonic()
    bound = Fraction(UPPER_BOUND)
    check(bound <= Fraction(DISCOUNT_ENDPOINT), "discount point above the target fugacity")
    states, offsets, left, right, pivots, codes, audited_rows = make_upper()
    totals, factors = geometry_audit(states, offsets, left, right, pivots, codes, audited_rows)
    print(f"constructed {len(states):,} rows and {len(left):,} branches, computed discounts for {sum(totals):,} branches",
          file=sys.stderr, flush=True)
    del states, pivots, codes
    rows = Rows(offsets, left, right, factors)
    y = None
    p, q = bound.as_integer_ratio()
    for target in ('2.08',):
        y = rows.normalize(target, y, steps=220)
        rhs = rows.sums(rows.terms(y, rounded=True))
        check(max(q*int(rhs.max()), p*int(y.max())) <= MAX_I64, "row screen overflow")
        if np.all(q*rhs < p*y[:-1]):
            slack = integer_audit(offsets, left, right, y.tolist(), GRID, bound, factors)
            print(f"upper certified in {time.monotonic()-start:.3f}s, minimum slack {slack}",
                  file=sys.stderr, flush=True)
            return
    raise ArithmeticError("no upper witness passed")

def main():
    start = time.monotonic()
    cross_check()
    lower_bound()
    upper_bound()
    print(f"certificate elapsed {time.monotonic()-start:.3f}s", file=sys.stderr)
    print(json.dumps({"interval": [LOWER_BOUND, UPPER_BOUND]}))


if __name__ == "__main__":
    main()

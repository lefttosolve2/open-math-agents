"""Two upper certificates for fixed polyhex growth.

Built from meowalka's PR #223615. This revision expands the retained
table, uses a one-sided flood, enumerates incompatible cuts of paths,
and checks a stronger two-layer exclusion bound. The three-site case
is inspired by PianothShaveck's PR #224394. See README.md for proofs.
"""
import itertools
import json
import os
import sys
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


# Part A. Search for an upper certificate. All choices here are proposals.
# Rows are in compressed sparse row form. A branch has two child slots.
# The index n in either slot means the scalar factor 1.
UPPER = '5.4143'
TOP = 118_000
RADIUS = 7
LIMIT = 2_000_000
ANCHOR_WEIGHT = 2.12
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


class Rows:
    """Fast floating point proposals. No computed eigenvalue is trusted."""
    def __init__(self, offsets, left, right, factors=None):
        self.factors = factors
        self.n = len(offsets) - 1
        self.starts = offsets[:-1].astype(np.intp)
        self.left = left
        self.right = right
        self.pairs = np.flatnonzero(right != self.n)
        self.second = right[self.pairs]

    def apply(self, y):
        terms = y[self.left]
        terms[self.pairs] *= y[self.second]
        if self.factors is not None:
            terms *= self.factors
        return np.add.reduceat(terms, self.starts)

    def normalize(self, target, initial=None, tol=1e-8, steps=140):
        # Normalise to a prescribed root value, avoiding the very slow
        # iteration at a fixed evaluation point near a singularity.
        if initial is None:
            y = np.full(self.n + 1, 0.25)
            y[-1] = 1.0
        else:
            y = initial.copy()
        y[0] = target
        for _ in range(steps):
            v = self.apply(y)
            v /= v[0] / target
            delta = np.max(np.abs(v - y[:-1]))
            y[:-1] = v
            if delta < tol:
                break
        check(np.isfinite(y).all() and y.min() > 0, "search failed")
        return y


def promote(rows, y, lengths, links, parent, label, masks):
    """Rank additional obstacle layers by estimated incoming branch mass.

    Form the approximate branch probabilities in each row. Repeatedly
    transport unit mass from the root through the children, renormalizing
    after each step. Accumulate demand for a full mask and its prefixes.
    This only allocates the finite state budget.
    """
    n = rows.n
    terms = y[rows.left] * y[rows.right]
    prob = terms / np.repeat(np.add.reduceat(terms, rows.starts), lengths)
    mass = np.zeros(n)
    mass[0] = 1
    for _ in range(23):
        flow = np.repeat(mass, lengths) * prob
        mass = (np.bincount(rows.left, flow, minlength=n+1)
                + np.bincount(rows.right, flow, minlength=n+1))[:-1]
        mass /= mass.sum()
    flow = np.repeat(mass, lengths) * prob
    score = np.bincount(links[0], flow, minlength=len(parent))
    score += np.bincount(links[1], flow, minlength=len(parent))
    walk = np.flatnonzero((label < 0) & (parent > 0))
    sent = score[walk]
    for _ in range(RADIUS):
        ancestor = parent[walk]
        pending = label[ancestor] < 0
        if not np.any(pending):
            break
        walk = ancestor[pending]
        sent = sent[pending]
        score += np.bincount(walk, sent, minlength=len(parent))

    # Charge for depth, favouring a layer that rules out several cells.
    depth = np.zeros(len(parent), dtype=np.int8)
    cand = np.flatnonzero((label < 0) & (parent > 0))
    for _ in range(RADIUS):
        depth[cand] = depth[parent[cand]] + 1
    score *= np.power(0.58, depth)
    score[label >= 0] = 0
    score[0] = 0
    work = np.flatnonzero(score > 0)
    score[work] *= np.fromiter(
        ((masks[j] ^ masks[parent[j]]).bit_count() ** 0.75 for j in work),
        dtype=np.float64, count=len(work))
    count = min(LIMIT-n, max(700, n*65//100), len(work))
    if count == 0:
        return []
    # Keep insertion order independent of how argpartition orders ties.
    cutoff = np.partition(score, len(score)-count)[len(score)-count]
    picks = np.flatnonzero(score > cutoff)
    ties = np.flatnonzero(score == cutoff)[:count-len(picks)]
    return np.sort(np.concatenate((picks, ties))).tolist()


def relink(tables, parent, label, projected, y, include=False):
    """Try a retained mask missing just one exclusion, or its safe fallback.

    A full layer can carry several exclusions. A single missing site should
    not force the loss of a whole layer. Every proposed relaxation is
    checked in a separate pass in ordinary coordinates.
    """
    weight = np.rint(y * 10**10).astype(np.int64).tolist()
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
            while bits:
                one = bits & -bits
                bits -= one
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
            for plan, cut in plans(S, p, unknown):
                base_codes.append(cut)
                ids = [0, 0]
                for column, (origin, shape, target, extra) in enumerate(plan):
                    if origin not in shifted_wall:
                        shifted_wall[origin] = sum(square.get(x-origin, 0) for x in F)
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
        a = 1.15 if stage < 2 else (1.4 if stage < 5 else 1.62)
        y = edges.normalize(a)
        if n >= LIMIT:
            break
        added = promote(edges, y, np.diff(np.array(offsets)), links,
                        parents, np.array(label), masks)
        if not added:
            break
        for q in added:
            label[q] = len(live)
            live.append(q)
        stage += 1
        print("stage", stage, len(live), file=sys.stderr, flush=True)
        del edges, y, parents, resolved, added

    y = edges.normalize(1.87, y, tol=1.e-9)
    del edges, parents
    assigned = relink(tables, parent, label, resolved, y)
    left = assigned[np.asarray(links[0])]
    right = assigned[np.asarray(links[1])]
    y = Rows(np.array(offsets), left, right).normalize(2.03)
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

    def best_move(S, F, p, unknown, incumbent, shifted):
        result = []
        total = 0.
        for branch in options(S, p, unknown):
            best = float('inf')
            for code, plan in branch:
                a = b = n
                for slot, (origin, shape, target, extra) in enumerate(plan):
                    if origin not in shifted:
                        shifted[origin] = sum(square.get(x-origin, 0) for x in F)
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
        y = rows.normalize(2.07)
        lengths = np.diff(o)
        terms = y[left]*y[right]
        total = np.add.reduceat(terms, rows.starts)
        prob = terms / np.repeat(total, lengths)
        mass = np.zeros(n)
        mass[0] = 1
        for _ in range(20):
            flow = np.repeat(mass, lengths) * prob
            mass = (np.bincount(left, flow, minlength=n+1)
                    + np.bincount(right, flow, minlength=n+1))[:-1]
            mass /= mass.sum()
        ranked = np.argsort(-mass, kind="stable")[:chosen]
        del rows, lengths, terms, prob, mass, flow
        changes = {}
        pivots = np.asarray(base_pivots)
        weight[:] = y.tolist()
        for ix in ranked:
            i = int(ix)
            key = live[i]
            S = shapes[key]
            F = frozenset(decode(masks[key]))
            shifted = {}
            old = float(total[i])*(1-1e-9)
            for p, possible, shared in pivot_options(S):
                U = possible-F
                if len(U) > 3:
                    continue
                old, plan = best_move(S, F, p, U, old, shifted)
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
        return off, l, r, pivots, code

    weight = []
    o, left, right, pivots, code = refine(np.array(offsets), left, right, TOP)
    match.cache_clear()
    options.cache_clear()
    compile_plan.cache_clear()
    tables.clear()
    shells.cache_clear()
    charts.cache_clear()
    plans.cache_clear()
    frame.cache_clear()
    states = [(shapes[j], decode(masks[j])) for j in live]
    return states, o, left, right, pivots, code


# Part B. The mathematical checks. The preceding search can be replaced by
# any other algorithm providing states, rows and positive integer weights.
UNIT = 10**7
FLOOR = 86*UNIT//100
# The auxiliary site probability 12/77 is valid up through b=65/12.
PROB = Fraction(12, 77)
EVENTS = 16


@lru_cache(maxsize=16384)
def union_grid(clauses):
    """Probability of the union of positive bit conjunctions, rounded down."""
    a, b = PROB.numerator, PROB.denominator

    @cache
    def solve(terms, remaining):
        if not terms:
            return 0
        if terms[0] == 0:
            return b**remaining
        bit = terms[0] & -terms[0]
        shut = tuple(t for t in terms if not (t & bit))
        opened = tuple(sorted(set(t & ~bit for t in terms)))
        return ((b-a)*solve(shut, remaining-1)
                + a*solve(opened, remaining-1))

    union = 0
    for term in clauses:
        union |= term
    size = union.bit_count()
    result = UNIT*solve(clauses, size)//(b**size)
    solve.cache_clear()
    return result


def make_bridge(spread):
    """Cut short paths between precoloured neighbours after flooding left."""
    @lru_cache(maxsize=48000)
    def bridge(first, last, free):
        labels = {}
        events = set()

        def name(side, site):
            return 1 << labels.setdefault((side, site), len(labels))

        def extend(u, k, path, seen):
            nxt = spread(u) & levels[k] & ~seen
            while nxt and len(events) < EVENTS:
                v = nxt & -nxt
                nxt -= v
                if k:
                    extend(v, k-1, path+(v,), seen | v)
                else:
                    # Each path has 1..4 unassigned internal sites.
                    # At least the last one belongs to the right piece.
                    for cut in range(1, len(path)):
                        mask = name(1, v)
                        for i, site in enumerate(path):
                            mask |= name(int(i >= cut), site)
                        events.add(mask)
                        if len(events) == EVENTS:
                            break

        levels = [last]
        for k in range(1, 5):
            layer = spread(levels[-1]) & free
            if not layer:
                break
            levels.append(layer)
            starts = spread(layer) & first
            while starts and len(events) < EVENTS:
                u = starts & -starts
                starts -= u
                extend(u, k, (u,), u)
            if len(events) == EVENTS:
                break
        return union_grid(tuple(sorted(events))) if events else 0

    return bridge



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
    check(PROB*(1+bound) <= 1 and 7*(UNIT-FLOOR) <= UNIT, "thinning constants")
    u, v = bound.numerator, bound.denominator
    check(q[0]*u >= v*scale, "root below the one-cell term")
    slack = None
    needed = 0
    for i in range(n):
        first = int(offsets[i])
        stop = int(offsets[i+1])
        rhs = sum(int(factors[j]) * q[int(left[j])] * q[int(right[j])]
                  for j in range(first, stop))
        # Smallest strict endpoint on a 1/100000 grid for this term sum.
        den = q[i] * scale * UNIT
        needed = max(needed, (100_000 * rhs) // den + 1)
        gap = u * den - v * rhs
        if gap <= 0:
            raise ArithmeticError(f"row {i} has nonpositive slack {gap}")
        slack = gap if slack is None else min(slack, gap)
    check(needed > 0, "empty system")
    return slack, needed


def geometry_audit(states, offsets, left, right, pivots, codes):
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

    # Expose an open predecessor and then a predecessor of that site.
    # Among the k choices, try the one with the most continuations first.
    p = PROB
    prob = [[[0]*7 for _ in range(7)] for _ in range(7)]
    for d in range(1, 7):
        for k in range(1, 7):
            for h in range(1, 7):
                if d == 1:
                    lower = p
                elif d == 2:
                    lower = p*(1-(1-p)**k)
                else:
                    lower = p**(d-1)*((1-(1-p)**h) + (1-p)*(1-(1-p)**(k-1)))
                prob[d][k][h] = int(UNIT*lower)

    def correction(target, available, used, factor):
        front, ball = region(target)
        missing = (available ^ used) & ball
        if not missing:
            return factor
        seen = front | available
        previous = 0
        for d in range(1, 7):
            reached = spread(front)
            hits = reached & missing
            missing ^= hits
            while hits:
                b = hits & -hits
                hits -= b
                choices = spread(b) & front
                k = choices.bit_count()
                h = 1
                if d >= 3:
                    while choices:
                        v = choices & -choices
                        choices -= v
                        h = max(h, (spread(v) & previous).bit_count())
                factor -= factor * prob[d][k][h] // UNIT
                if factor <= FLOOR:
                    return FLOOR
            if not missing:
                break
            previous, front = front, reached & ~seen
            if not front:
                break
            seen |= front
        return factor

    bridge = make_bridge(spread)

    def separate(g, d, h, e, factor):
        a = region(g)[0]
        b = region(h)[0]
        left = spread(a) & ~(a | d)
        right = spread(b) & ~(b | e)
        if not left or not right or factor == FLOOR:
            return factor
        check(not (left & right), "overlapping initial colours")
        # Each of at most four interior sites is within two of an endpoint.
        near = spread(left | right)
        free = (near | spread(near)) & ~(a | b | d | e | left | right)
        penalty = bridge(left, right, free)
        return max(FLOOR, factor - factor*penalty//UNIT)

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
    for i, (marks, wall) in enumerate(states):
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
                factors[j] = separate(G, D | blocked, H, E | blocked, both)
            j += 1
    bridge.cache_clear()
    union_grid.cache_clear()
    check(sum(totals) == len(left), "unaudited branch")
    return totals, factors


def finite_test(offsets, left, right):
    # Extra diagnostic. The all-sizes proof uses the two full audits.
    n = len(offsets)-1

    @cache
    def coefficient(i, k):
        if i == n:
            return int(k == 0)
        if k == 0:
            return 0
        total = 0
        for j in range(int(offsets[i]), int(offsets[i+1])):
            a, b = int(left[j]), int(right[j])
            if b == n:
                total += coefficient(a, k-1)
            else:
                total += sum(coefficient(a, h)*coefficient(b, k-1-h)
                             for h in range(1, k-1))
        return total

    observed = [coefficient(0, k) for k in range(1, 11)]
    known = (1, 3, 11, 44, 186, 814, 3652, 16689, 77359, 362671)
    check(all(a >= b for a, b in zip(observed, known)), "finite count obstruction")
    coefficient.cache_clear()
    return observed


def verify_vector(offsets, left, right, factors, endpoint, target):
    rows = Rows(offsets, left, right, factors.astype(np.float64)/UNIT)
    y = rows.normalize(target, tol=1e-12, steps=220)
    scale = 10**12
    q = [round(float(v)*scale) for v in y]
    return integer_audit(offsets, left, right, q, scale, Fraction(endpoint), factors)


def upper_bound():
    states, offsets, left, right, pivots, codes = make_upper()
    n = len(states)
    totals, factors = geometry_audit(states, offsets, left, right, pivots, codes)
    del states, pivots, codes
    observed = finite_test(offsets, left, right)
    print(f"geometry verified: rows={n} terms={sum(totals)} "
          f"by_arity={totals} discounted={np.count_nonzero(factors < UNIT)} "
          f"counts={observed}", file=sys.stderr, flush=True)
    # This first check proves a stand-alone bound by coefficient induction.
    plain = np.full(len(left), UNIT, dtype=np.int32)
    gap, need = verify_vector(offsets, left, right, plain, '5.4155', 2.12)
    print("plain upper 5.4155, minimum slack", gap, "strict grid numerator", need, file=sys.stderr, flush=True)
    del plain
    gap, need = verify_vector(offsets, left, right, factors, UPPER, ANCHOR_WEIGHT)
    print("refined upper cap", UPPER, "minimum slack", gap,
          "strict grid numerator", need, file=sys.stderr, flush=True)
    # Reserve one further grid unit. All constraints, including those
    # for thinning, must also hold at the endpoint actually printed.
    num = need + 1
    bound = Fraction(num, 100_000)
    check(bound <= Fraction(UPPER) and bound > 1, "grid bound not strong enough")
    check(PROB*(1+bound) <= 1, "thinning probability")
    return f"{num//100000}.{num%100000:05d}"


if __name__ == "__main__":
    # The problem explicitly allows the lower endpoint from Voege and Guttmann.
    print(json.dumps({"interval": ["4.80", upper_bound()]}))

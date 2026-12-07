"""Construct and audit a finite automaton, then check its polyiamond certificate."""
import os
for variable in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
                 "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

from fractions import Fraction
import json
import resource
import sys
import time
import numpy as np

WIDTH = 16
BUDGET = 24000000
STEPS = 576
CLAIM_LO = "2.9845"
CHUNK = 16384


# The following section only proposes a labelled graph and a vector.
def enumerate_keys(w, cap):
    """Proposal only. Enumerate noncrossing base-five words with at most cap contacts."""
    keys = np.array([0], np.int64)
    height = count = np.array([0], np.int8)
    for j in range(w):
        extensions, heights, counts = [], [], []
        for digit, move in enumerate((0, 0, 1, 0, -1)):
            h = height + move
            n = count + (digit != 0)
            keep = (h <= w-j-1) & (n+h <= cap)
            if digit in (3, 4):
                keep &= height > 0
            extensions.append(5*keys[keep]+digit)
            heights.append(h[keep])
            counts.append(n[keep])
        keys, height, count = map(np.concatenate, (extensions, heights, counts))
    return keys


def digits_of(keys, w):
    """Proposal only. Unpack one base-five symbol per contact."""
    digits = np.empty((w, len(keys)), np.int8)
    for j in reversed(range(w)):
        digits[j] = keys % 5
        keys = keys // 5
    return digits


def word_table(keys, w):
    """Proposal only. Materialize label words once; the resulting bytes define the states."""
    pairs = (w-1)//2
    table = np.empty((len(keys), w-pairs), np.uint8)
    for i in range(0, len(keys), CHUNK):
        digits = digits_of(keys[i:i+CHUNK], w)
        col = np.arange(digits.shape[1])
        height = np.zeros(len(col), np.int8)
        stack = np.zeros((w+1, len(col)), np.uint8)
        labels = np.empty_like(digits, dtype=np.uint8)
        for j, d in enumerate(digits):
            labels[j] = np.where(d == 0, 0, np.where((d == 1) | (d == 2), j+1,
                                                      stack[height, col]))
            height += d == 2
            stack[height, col] = np.where(d == 2, j+1, stack[height, col])
            height -= d == 4
        batch = table[i:i+len(col)]
        batch[:, :pairs] = (labels[:2*pairs:2] | (labels[1:2*pairs:2] << 4)).T
        batch[:, pairs:] = labels[2*pairs:].T
    return table


def symbols(labels):
    """Proposal only. Encode vacant, singleton, first, intermediate and last occurrences."""
    bits = np.left_shift(np.int32(1), labels.astype(np.int32))
    seen = np.zeros(labels.shape[1], np.int32)
    digits = np.empty_like(labels)
    for j in reversed(range(len(labels))):
        digits[j] = (seen & bits[j]) != 0
        seen |= bits[j]
    seen.fill(0)
    for j, row in enumerate(labels):
        prior = (seen & bits[j]) != 0
        digits[j] = np.where(row == 0, 0, np.where(prior, np.where(digits[j], 3, 4),
                                                         np.where(digits[j], 2, 1)))
        seen |= bits[j]
    return digits


def pack(digits):
    """Proposal only. Make integer lookup keys from columns of symbols."""
    code = np.zeros(digits.shape[1], np.int64)
    for d in digits:
        code *= 5
        code += d
    return code


def catalogue(keys, mass, train_width, w, budget, cap):
    """Proposal only. Choose common left/right half-word combinations and add fallbacks."""
    a, b = w//2, w-w//2
    left_mass = np.bincount(keys // 5**(train_width-a), mass, minlength=5**a)
    right_mass = np.bincount(keys % 5**b, mass, minlength=5**b)
    left, right = np.flatnonzero(left_mass), np.flatnonzero(right_mass)
    dl, dr = digits_of(left, a), digits_of(right, b)
    hl = (dl == 2).sum(axis=0) - (dl == 4).sum(axis=0)
    hr = (dr == 4).sum(axis=0) - (dr == 2).sum(axis=0)
    groups = []
    for h in range(1 + min(hl.max(), hr.max())):
        l, r = left[hl == h], right[hr == h]
        if len(l) and len(r):
            r = r[np.argsort(-right_mass[r], kind="stable")]
            groups.append((l, r, np.log(left_mass[l]), -np.log(right_mass[r]/right_mass[r].sum())))

    def lengths(cut):
        """Proposal only. Count the right words above the score cutoff in each row."""
        return [np.searchsorted(q, cut+p, side="right") for _, _, p, q in groups]

    lo, hi = 0., 300.
    for _ in range(36):
        mid = (lo+hi)/2
        if sum(c.sum() for c in lengths(mid)) <= budget:
            lo = mid
        else:
            hi = mid
    core = enumerate_keys(w, cap)
    sizes = lengths(lo)
    total = len(core) + sum(int(row.sum()) for row in sizes) + 2*(1 << w)
    pool = np.empty(total, np.int64)
    offset = len(core)
    pool[:offset] = core
    del core
    for (left, right, _, _), counts in zip(groups, sizes):
        ends = np.cumsum(counts)
        for i in range(0, int(ends[-1]), CHUNK):
            ids = np.arange(i, min(i+CHUNK, int(ends[-1])))
            row = np.searchsorted(ends, ids, side="right")
            pos = ids - (ends[row]-counts[row])
            pool[offset:offset+len(ids)] = left[row]*5**b + right[pos]
            offset += len(ids)
    for i in range(0, 1 << w, CHUNK):
        masks = np.arange(i, min(i+CHUNK, 1 << w))
        on = ((masks >> np.arange(w)[:, None]) & 1).astype(np.uint8)
        for digits in (on, symbols(on)):
            pool[offset:offset+len(masks)] = pack(digits)
            offset += len(masks)
    pool.sort()
    distinct = np.empty(len(pool), bool)
    distinct[0] = True
    distinct[1:] = pool[1:] != pool[:-1]
    return pool[distinct]


def lookup(keys, digits):
    """Proposal only. Missing words and the empty word map to the sink."""
    code = pack(digits)
    i = np.minimum(np.searchsorted(keys, code), len(keys)-1)
    return np.where(keys[i] == code, i, 0).astype(np.int32)


def choose(keys, labels, ok, cap):
    """Proposal only. Try exact lookup, local contact deletion, then sparse thinning."""
    d = symbols(labels)
    dest = np.where(ok, lookup(keys, d), 0)
    missing = np.flatnonzero(ok & (dest == 0))
    if not len(missing):
        return dest
    lab = labels[:, missing]
    # Keep each block's first contact. Prefer keeping its ends over its middle.
    for remove in (1, 2, len(labels)):
        dd = symbols(lab)
        first = (dd == 1) | (dd == 2)
        last, middle = dd == 4, dd == 3
        limit = np.maximum(cap, (dd != 0).sum(axis=0)-remove)
        room = limit-first.sum(axis=0)
        keep = first | (last & (np.cumsum(last, axis=0) <= room))
        keep |= middle & (np.cumsum(middle, axis=0) <= room-last.sum(axis=0))
        result = lookup(keys, symbols(np.where(keep, lab, 0)))
        dest[missing] = result
        missing = missing[result == 0]
        if not len(missing):
            break
        lab = lab[:, result == 0]
    return dest


def build(keys, w, cap):
    """Proposal only. Generate the four transitions for each materialized source word."""
    table = word_table(keys, w)
    s = np.zeros((4, len(keys)), np.int32)
    for i in range(1, len(keys), CHUNK):
        group = slice(i, min(i+CHUNK, len(keys)))
        lab = decode(table, group, w)
        f, b, tail = lab[0], lab[-1], lab[1:]
        repeated = (f != 0) & (tail == f).any(axis=0)
        no_left = (f == 0) | repeated
        out = np.empty_like(lab)
        out[:-1] = tail
        out[-1] = 0
        s[0, group] = choose(keys, out, no_left, cap)
        out[-1] = w+1
        s[1, group] = choose(keys, out, no_left, cap)
        joint = np.where(f != 0, f, np.where(b != 0, b, w+1))
        out[:-1] = np.where((b != 0) & (tail == b), joint, tail)
        out[-1] = 0
        s[2, group] = choose(keys, out, repeated | (b != 0), cap)
        out[-1] = joint
        s[3, group] = choose(keys, out, np.ones(len(f), bool), cap)
    return table, s, int(np.searchsorted(keys, 1))


def training_mass(s, seed):
    """Proposal only. Approximate training frequencies using positive left and right iterates."""
    x = np.ones(s.shape[1])
    f = x.copy()
    z = 1/2.98
    for _ in range(64):
        x[0] = f[0] = 0
        x = x[s[0]] + z*(x[s[1]] + x[s[2]] + z*x[s[3]])
        x /= x[seed]
        v = np.bincount(s[0], f, minlength=len(f))
        for row, weight in zip(s[1:], (z, z, z*z)):
            v += weight*np.bincount(row, f, minlength=len(f))
        v[0] = 0
        f = v/v.max()
    mass = f*x
    return mass/mass.sum()


def generate(w, budget, cap=6):
    """Proposal only. Train on two shorter catalogues, then construct the candidate graph."""
    keys = np.sort(enumerate_keys(10, 10))
    previous = 10
    for width, size in ((14, min(900000, budget)), (w, budget)):
        table, s, seed = build(keys, previous, cap)
        del table
        mass = training_mass(s, seed)
        del s
        keys = catalogue(keys, mass, previous, width, size, cap)
        previous = width
    return build(keys, w, cap)


def reachable(table, s, seed):
    """Proposal only. Delete unreachable states and renumber; the audit follows this step."""
    seen = np.zeros(len(table), bool)
    seen[[0, seed]] = True
    frontier = np.array([seed])
    new = np.empty_like(seen)
    while len(frontier):
        new.fill(False)
        for row in s:
            new[row[frontier]] = True
        new[seen] = False
        seen |= new
        frontier = np.flatnonzero(new)
    del new, frontier
    rank = np.cumsum(seen, dtype=np.int32)
    rank -= 1
    rank[~seen] = 0
    write = 0
    for i in range(0, len(table), CHUNK):
        ids = i + np.flatnonzero(seen[i:i+CHUNK])
        dest = slice(write, write+len(ids))
        table[dest] = table[ids]
        s[:, dest] = rank[s[:, ids]]
        write += len(ids)
    return table[:write], s[:, :write], int(rank[seed])


def proposal(s, seed, w):
    """Proposal only. Power-iterate at a trial fugacity, with three initial turn averages."""
    x = np.ones(s.shape[1], np.float32)
    x[0] = 0
    y = np.empty_like(x)
    acc = np.zeros_like(x)
    z = 1/2.985
    for k in range(1, STEPS+1):
        for i in range(0, len(x), 65536):
            sl = slice(i, i+65536)
            y[sl] = x[s[0, sl]] + z*(x[s[1, sl]] + x[s[2, sl]] + z*x[s[3, sl]])
        x, y = y, x
        if k <= 3*w:
            acc += x
        if k % w == 0:
            if k <= 3*w:
                x, acc = acc, x
                acc.fill(0)
            scale = float(x[seed])
            x /= scale
            if k in (12*w, 18*w, 24*w):
                z /= scale**(1/(0.6*w))
    return x


# Soundness-critical section. Only the final table, adjacency, seed and vector cross this boundary.
def decode(table, ids, w):
    """Soundness-critical. Read literal contact labels, two per byte before the final slot(s)."""
    raw = table[ids].T
    pairs = (w-1)//2
    labels = np.empty((w,) + raw.shape[1:], np.uint8)
    labels[:2*pairs:2] = raw[:pairs] & 15
    labels[1:2*pairs:2] = raw[:pairs] >> 4
    labels[2*pairs:] = raw[pairs:]
    return labels


def exact_successor(word, choice):
    """Soundness-critical. Insert the pair, then check that every forgotten block survives."""
    w = len(word)
    left, right = divmod(choice, 2)
    fresh = w+1
    old = word
    if left:
        touches = (word != 0) & ((word == word[0]) | (word == word[-1]))
        old = np.where(touches, fresh, word)
    out = np.empty_like(word)
    out[:-1] = old[1:]
    out[-1] = fresh if right else 0
    # The only discarded vertices are the oldest contact and the new L (if present).
    legal = (old[0] == 0) | (out == old[0]).any(axis=0)
    if left:
        legal &= (out == fresh).any(axis=0)
    return out, legal


def check_ids(s, n, seed):
    """Soundness-critical. Validate the four deterministic choices and absorbing sink."""
    if (not 2 <= n < 2**31 or s.shape != (4, n) or s.dtype.kind not in "iu" or not 0 < seed < n
            or s.min() < 0 or s.max() >= n or np.any(s[:, 0] != 0)):
        raise ValueError("invalid successor ids, seed, shape or sink")


def audit(table, s, seed, w):
    """Soundness-critical. Check legality and all three weakening conditions on every live row."""
    check_ids(s, len(table), seed)
    if not 2 <= w <= 16:
        raise ValueError("width outside label range")
    if table.shape != (s.shape[1], w-(w-1)//2) or table.dtype != np.uint8:
        raise ValueError("invalid label table")
    seed_word = decode(table, seed, w)
    if np.any(seed_word[:-1]) or seed_word[-1] != w or np.any(decode(table, 0, w)):
        raise ValueError("invalid seed or sink word")
    checked = 0
    for i in range(1, len(table), 16384):
        group = slice(i, min(i+16384, len(table)))
        word = decode(table, group, w)
        if word.max() > w or not word.any(axis=0).all():
            raise ValueError("invalid or empty live word")
        for choice in range(4):
            exact, legal = exact_successor(word, choice)
            ids = s[choice, group]
            checked += len(ids)
            live = ids != 0
            if np.any(live & ~legal):
                raise ValueError("edge survives illegal update")
            e, t = exact[:, live], decode(table, ids[live], w)
            used = t != 0
            if np.any(used & (e == 0)):
                raise ValueError("invented occupied contact")
            col = np.arange(t.shape[1])
            parent = np.zeros((w+1, len(col)), np.uint8)
            # For each target block, record an exact label, then check every member.
            for target, truth in zip(t, e):
                parent[target, col] = truth
            if np.any(used & (parent[t, col] != e)):
                raise ValueError("invented connection")
            # Mark all exact blocks, then clear those with a retained contact.
            missing = np.zeros((w+2, len(col)), bool)
            missing[e, col] = True
            missing[np.where(used, e, 0), col] = False
            if missing[1:].any():
                raise ValueError("forgotten component")
    if checked != 4*(len(table)-1):
        raise ValueError("incomplete edge audit")
    return checked


def verify(x, s, w, seed, rate):
    """Soundness-critical. Every row must pass a downward-rounded binary64 test at rate."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if (x.shape != (n,) or x.dtype not in (np.dtype("float32"), np.dtype("float64"))
            or x[0] != 0 or not x[seed] > 0 or not np.isfinite(x).all() or x.min() < 0):
        raise ValueError("invalid proposal vector")
    num, den = rate.numerator, rate.denominator
    if not (0 < num < 2**53 and 0 < den < 2**53):
        raise ValueError("inexact integer conversion")
    def down(value):
        """Soundness-critical. Step one binary64 value toward zero."""
        return np.nextafter(value, 0.)
    z = down(float(den)/float(num))
    for start in range(1, n, 65536):
        ids = np.arange(start, min(start+65536, n), dtype=np.int32)
        wanted = x[ids].astype(np.float64)
        lower = np.zeros_like(wanted)
        for _ in range(w):
            single = down(np.add(x[s[1, ids]], x[s[2, ids]], dtype=np.float64))
            double = down(np.multiply(z, x[s[3, ids]], dtype=np.float64))
            lower = down(lower + down(z * down(single + double)))
            ids = s[0, ids]
            if not ids.any():
                break
        if not np.all(lower >= wanted):
            raise ArithmeticError("row certificate failed")


def main():
    """Soundness-critical orchestration. Audit the iteration graph and verify before emitting JSON."""
    start = time.perf_counter()
    table, s, seed = reachable(*generate(WIDTH, BUDGET))
    print("states", len(table)-1, "setup seconds", time.perf_counter()-start, file=sys.stderr)
    table.setflags(write=False)
    s.setflags(write=False)
    checked = audit(table, s, seed, WIDTH)
    del table
    print("checked state/choice pairs", checked, "at seconds", time.perf_counter()-start, file=sys.stderr)
    x = proposal(s, seed, WIDTH)
    verify(x, s, WIDTH, seed, Fraction(CLAIM_LO))
    raw_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_bytes = raw_rss if sys.platform == "darwin" else raw_rss*1024
    print("verified at seconds", time.perf_counter()-start, "peak RSS bytes", rss_bytes, file=sys.stderr)
    # Allowed citation: Barequet, Rote and Shalah (EuroComb 2019), 3.6108 < 3.62.
    # Bui (arXiv:2510.06806) also proves a stronger upper bound by hand.
    print(json.dumps({"interval": [CLAIM_LO, "3.62"]}))


if __name__ == "__main__":
    main()

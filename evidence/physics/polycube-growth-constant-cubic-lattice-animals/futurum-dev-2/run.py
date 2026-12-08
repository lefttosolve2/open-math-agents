"""Certified lower bound for the growth constant of fixed polycubes.

A finite automaton that reads the sites of a twisted cylinder (a quotient of
Z^3 in which sites are the integers and the neighbours of t are t+-1, t+-A,
t+-B) is built, audited edge by edge, and a row inequality Q(z)x >= x is
checked with downward rounding.  See README.md for the proof.
"""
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


A = 18                # second step of the cylinder
B = 23                # third step of the cylinder = length of the boundary word
MAX_BLOCKS = 15       # proposal: words with more blocks are rejected
MAX_RUNS = 6          # key layout: label nibbles are reserved for runs 2..MAX_RUNS
SCORE_MAX = 20        # proposal: words with contacts + 2*runs > SCORE_MAX are rejected
STEPS = 100           # power iterations of the proposal
CLAIM_LO = "7.2259"   # certified lower end
PUBLISHED_HI = "9.3835"   # Barequet and Shalah, Algorithmica 84 (2022)
U64 = np.uint64


def label_bits(b):
    """Soundness-critical. Bits reserved for the labels of runs 2, 3, ..., min((b+1)//2, MAX_RUNS)."""
    return 4 * (min((b + 1) // 2, MAX_RUNS) - 1)


# ---------------------------------------------------------------------------
# Soundness-critical definitions: what a key means and what one step does.
def decode(keys, b):
    """Soundness-critical. The literal word of a 64-bit key.

    With SHIFT = label_bits(b), bit j of (key >> SHIFT) says whether position j (0 = oldest) is a contact.
    All contacts of a maximal run of consecutive set bits carry one label: the
    oldest run has label 1, and the k-th further run has the k-th 4-bit nibble
    of the low SHIFT bits.  A zero nibble makes that run vacant in the word; so
    does a run beyond the reserved nibbles, because the shifted-out labels are 0.
    """
    shift = label_bits(b)
    m = keys >> U64(shift)
    labels = keys & U64((1 << shift) - 1)
    current = np.ones(len(keys), np.uint64)
    word = np.empty((b, len(keys)), np.uint8)
    for j in range(b):
        bit = (m >> U64(j)) & U64(1)
        word[j] = np.where(bit != 0, current, 0)
        end = (bit != 0) & (((m >> U64(j + 1)) & U64(1)) == 0)
        current = np.where(end, labels & U64(15), current)
        labels = np.where(end, labels >> U64(4), labels)
    return word


def exact_successor(word, choice, a):
    """Soundness-critical. Join the three earlier neighbours to the new site, forget the oldest.

    word has shape (b, columns); row j is boundary position j, i.e. site t-b+j
    when site t is being decided.  The earlier neighbours of t are t-b (row 0),
    t-a (row b-a) and t-1 (row b-1).
    """
    b = len(word)
    joined = word
    if choice == 1:
        touches = (word != 0) & ((word == word[0]) | (word == word[b - a]) | (word == word[b - 1]))
        joined = np.where(touches, b + 1, word).astype(np.uint8)
    out = np.empty_like(word)
    out[:-1] = joined[1:]
    out[-1] = b + 1 if choice else 0
    legal = (joined[0] == 0) | (out == joined[0]).any(axis=0)
    return out, legal


# ---------------------------------------------------------------------------
# Proposal. Nothing below this line and above `check_ids` is trusted: it only
# produces the arrays (keys, successor IDs, vector) that are checked later.
def encode(out, b, max_blocks):
    """Proposal. Relabel blocks in order of first appearance and pack into a key.

    Words with more than max_blocks blocks, or with contacts + 2*runs > SCORE_MAX,
    get key 0 (they are sent to the sink).
    """
    n = out.shape[1]
    shift = label_bits(b)
    if shift + b > 64 or not 1 <= max_blocks <= 15:
        raise ValueError("packing parameters")
    if n == 0:
        return np.zeros(0, np.uint64)
    four = U64(4)
    v4 = out.astype(np.uint64)
    v4[out == b + 1] = 12                # stand-in for the fresh label; old labels are at most 11
    if int(v4.max()) > 12:
        raise ValueError("label too large for the proposal encoder")
    v4 *= four
    rename = np.zeros(n, np.uint64)      # nibble v holds the new label of old label v; nibble 0 stays 0
    count = np.zeros(n, np.uint64)
    label = np.empty((b, n), np.uint64)
    for j in range(b):
        shift_j = v4[j]
        new = (shift_j != 0) & (((rename >> shift_j) & U64(15)) == 0)
        count += new
        rename |= (count * new) << shift_j
        label[j] = (rename >> shift_j) & U64(15)
    occupied = label != 0
    if (occupied[1:] & occupied[:-1] & (label[1:] != label[:-1])).any():
        raise ValueError("a run of consecutive contacts carries two labels")
    weights = (U64(1) << np.arange(b, dtype=np.uint64))[:, None]
    mask = (occupied * weights).sum(axis=0, dtype=np.uint64)
    start = occupied.copy()
    start[1:] &= ~occupied[:-1]
    run = np.cumsum(start, axis=0, dtype=np.uint8).astype(np.uint64)
    runs = run[-1].astype(np.int64)
    reject = (count > max_blocks) | (occupied.sum(axis=0, dtype=np.int64) + 2 * runs > SCORE_MAX)
    if (int(runs[~reject].max(initial=1)) - 1) * 4 > shift:
        raise ValueError("too many runs")
    store = start & (run >= 2) & ~reject
    code = np.where(store, label << (four * (run - U64(2)) * store), U64(0)).sum(axis=0, dtype=np.uint64)
    key = (mask << U64(shift)) | code
    key[reject] = 0
    return key


def images(keys, a, b, max_blocks):
    """Proposal. Keys of the two exact successors of each key; 0 where the update is rejected."""
    word = decode(keys, b)
    result = []
    for q in (0, 1):
        out, legal = exact_successor(word, q, a)
        key = np.zeros(len(keys), np.uint64)
        key[legal] = encode(out[:, legal], b, max_blocks)
        result.append(key)
    return result


def absent(keys, table):
    """Proposal. The entries of keys that do not occur in the sorted array table."""
    if not len(table):
        return keys
    at = np.minimum(np.searchsorted(table, keys), len(table) - 1)
    return keys[table[at] != keys]


def merge(known, extra):
    """Proposal. Sorted union of two disjoint sorted arrays."""
    place = np.searchsorted(known, extra) + np.arange(len(extra))
    merged = np.empty(len(known) + len(extra), np.uint64)
    old = np.ones(len(merged), bool)
    old[place] = False
    merged[place] = extra
    merged[old] = known
    return merged


def propose_graph(a, b, max_blocks, chunk=1 << 13):
    """Proposal. Breadth-first closure of the seed under the exact update, then the edge table."""
    shift = label_bits(b)
    seed_key = np.array([1 << (b - 1 + shift)], np.uint64)
    known = seed_key.copy()             # large sorted array, rebuilt rarely
    recent = np.empty(0, np.uint64)     # small sorted array of states found since the last rebuild
    frontier = seed_key
    while len(frontier):
        fresh = np.empty(0, np.uint64)
        for i in range(0, len(frontier), 16 * chunk):
            part = np.concatenate([key for j in range(i, min(i + 16 * chunk, len(frontier)), chunk)
                                   for key in images(frontier[j:j + chunk], a, b, max_blocks)])
            part = absent(absent(np.unique(part), known), recent)
            fresh = np.union1d(fresh, part[part != 0])
        frontier = fresh
        recent = merge(recent, frontier)
        if 4 * len(recent) > len(known):
            known = merge(known, recent)
            recent = np.empty(0, np.uint64)
    known = merge(known, recent)
    del recent
    n = len(known) + 1
    if n >= 2**31:
        raise ValueError("ID overflow")
    table = np.concatenate((np.zeros(1, np.uint64), known))     # ID 0 = sink = key 0
    del known, frontier
    s = np.zeros((2, n), np.int32)
    for i in range(1, n, chunk):
        for q, key in enumerate(images(table[i:i + chunk], a, b, max_blocks)):
            s[q, i:i + chunk] = np.searchsorted(table, key)     # key 0 is found at ID 0
    seed = int(np.searchsorted(table, seed_key[0]))
    firsts = np.array([1 << (j + shift) for j in range(b)], np.uint64)
    cuts = np.append(np.searchsorted(table, firsts), n).astype(np.int64)
    return table, s, seed, cuts


def iterate(s, seed, cuts, iters):
    """Proposal. Power iteration for sum_j E^j B, in band order."""
    x = np.ones(s.shape[1], np.float32)
    x[0] = 0
    y = x.copy()
    spans = [slice(i, min(i + 131072, hi)) for lo, hi in zip(cuts[:-1], cuts[1:])
             for i in range(lo, hi, 131072)]
    for _ in range(iters):
        for sl in spans:
            y[sl] = x[s[1, sl]] + y[s[0, sl]]
        y /= y[seed]
        x, y = y, x
    return x


# ---------------------------------------------------------------------------
# Soundness-critical checks of the final arrays.
def check_ids(s, n, seed):
    """Soundness-critical. Validate the two deterministic choices and the absorbing sink."""
    if (not 2 <= n < 2**31 or s.shape != (2, n) or s.dtype.kind not in "iu"
            or not 0 < seed < n or s.min() < 0 or s.max() >= n or np.any(s[:, 0])):
        raise ValueError("invalid successor IDs, seed or sink")


def audit(table, s, seed, a, b):
    """Soundness-critical. Check legality and the three weakening conditions on every live edge."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if (not 1 < a < b or not 3 <= b <= 40 or label_bits(b) + b > 64 or table.dtype != np.uint64
            or table.shape != (n,)):
        raise ValueError("encoding range")
    initial = decode(table[np.array([0, seed])], b)
    if initial[:, 0].any() or initial[:-1, 1].any() or not initial[-1, 1]:
        raise ValueError("seed or sink word")
    checked = 0
    for i in range(1, n, 8192):
        ids = np.arange(i, min(i + 8192, n), dtype=np.int64)
        word = decode(table[ids], b)
        # Labels are at most min(15, b), so they never equal the fresh label b+1.
        if word.max() > min(15, b) or not word.any(axis=0).all():
            raise ValueError("invalid source word")
        for q in (0, 1):
            out, legal = exact_successor(word, q, a)
            targets = s[q, ids]
            live = targets != 0
            if (live & ~legal).any():
                raise ValueError("edge survives illegal update")
            e = out[:, live]
            dest = decode(table[targets[live]], b)
            keep = dest != 0
            if (keep & (e == 0)).any():
                raise ValueError("invented occupied contact")
            col = np.arange(dest.shape[1])
            parent = np.zeros((16, len(col)), np.uint8)
            for v, w in zip(dest, e):
                parent[v, col] = w
            if (keep & (parent[dest, col] != e)).any():
                raise ValueError("invented connection")
            missing = np.zeros((b + 2, len(col)), bool)
            missing[e, col] = True
            missing[np.where(keep, e, 0), col] = False
            if missing[1:].any():
                raise ValueError("lost exact block")
            checked += len(ids)
    if checked != 2 * (n - 1):
        raise ValueError("incomplete audit")
    return checked


def verify(x, s, b, seed, rate, cuts):
    """Soundness-critical. Every live row must pass a downward-rounded binary64 test at rate."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if (x.shape != (n,) or x.dtype not in (np.dtype("float32"), np.dtype("float64"))
            or not np.isfinite(x).all() or x.min() < 0 or x[0] != 0 or not x[seed] > 0):
        raise ValueError("invalid proposed vector")
    num, den = rate.numerator, rate.denominator
    if not (0 < num < 2**53 and 0 < den < 2**53):
        raise ValueError("inexact integer conversion")
    if (cuts.shape != (b + 1,) or cuts.dtype.kind not in "iu" or cuts[0] != 1
            or cuts[-1] != n or np.any(cuts[1:] < cuts[:-1])):
        raise ValueError("invalid empty-step bands")

    def down(value):
        """Soundness-critical. Step one binary64 value toward zero."""
        return np.nextafter(value, 0.)

    z = down(float(den) / float(num))
    long_rows = 0
    for lo, hi in zip(cuts[:-1], cuts[1:]):
        for i in range(lo, hi, 65536):
            sl = slice(i, min(i + 65536, hi))
            empty = s[0, sl]
            if np.any(empty >= lo):
                raise ValueError("empty edge fails to descend one band")
            wanted = x[sl].astype(np.float64)
            # Short test: z*x[B i] + x[E i] >= x[i]; rows in earlier bands already have Qx >= x.
            lower = down(down(z * x[s[1, sl]].astype(np.float64)) + x[empty].astype(np.float64))
            short = lower >= wanted
            if short.all():
                continue
            # Long test for the remaining rows: sum z*x[B E^j i] along the empty chain.
            ids = i + np.flatnonzero(~short)
            wanted = wanted[~short]
            lower = np.zeros(len(ids), np.float64)
            long_rows += len(ids)
            for _ in range(b):
                lower = down(lower + down(z * x[s[1, ids]].astype(np.float64)))
                ids = s[0, ids]
                if not ids.any():
                    break
            if not (lower >= wanted).all():
                raise ArithmeticError("row certificate failed")
    return long_rows


def main():
    """Soundness-critical orchestration. Audit the graph and verify the row test before printing."""
    start = time.perf_counter()
    table, s, seed, cuts = propose_graph(A, B, MAX_BLOCKS)
    for array in (table, s, cuts):
        array.setflags(write=False)
    print("live states", s.shape[1] - 1, "setup seconds", time.perf_counter() - start,
          file=sys.stderr)
    checked = audit(table, s, seed, A, B)
    del table
    print("audited state/choice pairs", checked, "at seconds", time.perf_counter() - start,
          file=sys.stderr)
    x = iterate(s, seed, cuts, STEPS)
    long_rows = verify(x, s, B, seed, Fraction(CLAIM_LO), cuts)
    if not Fraction(CLAIM_LO) < Fraction(PUBLISHED_HI):
        raise ValueError("empty interval")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    print("verified", CLAIM_LO, "expanded rows", long_rows, "seconds",
          time.perf_counter() - start, "peak RSS bytes", peak, file=sys.stderr)
    print(json.dumps({"interval": [CLAIM_LO, PUBLISHED_HI]}))


if __name__ == "__main__":
    main()

# SPDX-License-Identifier: Apache-2.0
"""Certified lower bound for the growth constant of fixed polycubes.

A finite automaton that reads the sites of a twisted cylinder (a quotient of
Z^3 in which sites are the integers and the neighbours of t are t+-1, t+-A,
t+-B) is built, audited edge by edge, and a row inequality Q(z)x >= x is
checked on an exact integer grid.  See README.md for the proof.
"""
# Adapted by MoistGavin with Codex from futurum-dev #227665.
# New cylinder, run-word transitions, selective contact deletion and
# integer row test inspired by meowalka's polyhex #260568.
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


A = 25                # second step of the cylinder
B = 31                # third step of the cylinder = length of the boundary word
MAX_RUNS = 5          # key layout: label nibbles are reserved for runs 2..MAX_RUNS
SCORE_MAX = 17        # proposal: trim words to contacts + 2*runs <= SCORE_MAX
STEPS = 100           # power iterations of the proposal
CLAIM_LO = "7.3728"   # certified lower end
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
# The proposal table is indexed by a restricted-growth word on occupied runs.
# This compresses the search only. Before the independent audit, expand the
# proposed states to the ordinary mask and nibbles read by decode().
W = [()]
for nrun in range(MAX_RUNS + 1):
    W += [row + (k,) for row in W if len(row) == nrun
          for k in range(1, max(row, default=0) + 2)]
NUMBER = {w:i for i,w in enumerate(W)}
PACKED = np.array([sum(t << (4*j) for j,t in enumerate(w[1:])) for w in W],
                  dtype=np.uint64)
RID_BITS = 10
if len(W) > (1 << RID_BITS):
    raise ValueError("increase run index width")


def canonical(row):
    seen = {}
    return NUMBER[tuple(seen.setdefault(c, len(seen)+1) for c in row)]


def rules():
    # t[oldest occupied, oldest run lost, newest occupied,
    #   run number of middle contact or 0, run word].
    t = np.zeros((2, 2, 2, MAX_RUNS+1, len(W)), np.uint16)
    empty = np.zeros((2,len(W)), np.uint16)
    lengths = np.array([len(w) for w in W], np.uint8)
    erase = np.zeros((MAX_RUNS+1,len(W)), np.uint16)
    for i,row in enumerate(W[1:], 1):
        for j,c in enumerate(row):
            if row.count(c)>1:
                erase[j,i] = canonical(row[:j]+row[j+1:])
        if len(row)>MAX_RUNS:
            continue
        empty[0,i] = i
        empty[1,i] = erase[0,i]
        for first in (0,1):
            for drop in range(first+1):
                for last in (0,1):
                    for mid in range(len(row)+1):
                        joined = set()
                        if first: joined.add(row[0])
                        if last: joined.add(row[-1])
                        if mid: joined.add(row[mid-1])
                        new = tuple(0 if c in joined else c for c in row[drop:])
                        if not last:
                            new += (0,)
                        t[first,drop,last,mid,i] = canonical(new)
    return t, empty, lengths, erase


OCC, VAC, LENGTH, ERASE = rules()


def starts(m):
    return m & ~(m << 1)


def keep_selected(m, ids):
    # A single insertion raises contacts+twice-runs by at most 3.
    # Trim the oldest available run from its head. Delete its final
    # contact only if that block occurs in another run.
    for _ in range(3):
        runs = LENGTH[ids]
        over = np.flatnonzero(np.bitwise_count(m) + 2*runs > SCORE_MAX)
        if not len(over):
            break
        x = m[over]
        r = ids[over]
        candidates = starts(x)
        unfilled = np.ones(len(over), bool)
        for j in range(MAX_RUNS+1):
            first = candidates & -candidates
            longer = (first & (x >> 1)) != 0
            single = ERASE[j,r]
            take = unfilled & (longer | (single != 0))
            x[take] ^= first[take]
            r = np.where(take & ~longer, single, r)
            unfilled &= ~take
            if not unfilled.any():
                break
            candidates ^= first
        m[over] = np.where(unfilled, 0, x)
        ids[over] = np.where(unfilled, 0, r)
    return m, ids


def images(keys, a, b):
    mask = keys >> RID_BITS
    ids = (keys & ((1<<RID_BITS)-1)).astype(np.uint16)
    first = (mask & 1).astype(np.uint8)
    drop = ((mask & 3) == 1).astype(np.uint8)
    last = (mask >> (b-1)).astype(np.uint8)
    mid = np.bitwise_count(starts(mask) & ((2 << (b-a))-1))
    mid *= ((mask >> (b-a)) & 1).astype(np.uint8)
    free = VAC[drop,ids]
    vacant = np.where(free!=0, ((mask>>1)<<RID_BITS) | free, U64(0))
    occupied = OCC[first,drop,last,mid,ids]
    newmask = (mask>>1) | (1 << (b-1))
    newmask, occupied = keep_selected(newmask, occupied)
    return vacant, (newmask << RID_BITS) | occupied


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


def propose_graph(a, b, chunk=1 << 16):
    """Proposal. Breadth-first closure of the seed under the trimmed update, then the edge table."""
    shift = RID_BITS
    seed_key = np.array([(1 << (b - 1 + shift)) | 1], np.uint64)
    known = seed_key.copy()             # large sorted array, rebuilt rarely
    recent = np.empty(0, np.uint64)     # small sorted array of states found since the last rebuild
    frontier = seed_key
    while len(frontier):
        parts = []
        for i in range(0, len(frontier), 16 * chunk):
            part = np.concatenate([key for j in range(i, min(i + 16 * chunk, len(frontier)), chunk)
                                   for key in images(frontier[j:j + chunk], a, b)])
            part = absent(absent(np.unique(part), known), recent)
            parts.append(part[part != 0])
        fresh = np.unique(np.concatenate(parts))
        del parts, part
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
        for q, key in enumerate(images(table[i:i + chunk], a, b)):
            s[q, i:i + chunk] = np.searchsorted(table, key)     # key 0 is found at ID 0
    seed = int(np.searchsorted(table, seed_key[0]))
    firsts = np.array([1 << (j + shift) for j in range(b)], np.uint64)
    cuts = np.append(np.searchsorted(table, firsts), n).astype(np.int64)
    for i in range(0,n,chunk):
        sl = slice(i,min(i+chunk,n))
        keys = table[sl]
        table[sl] = ((keys >> shift) << label_bits(b)) | PACKED[keys & ((1<<shift)-1)]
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
    """Verify a rational subeigenvector using only integers."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if (cuts.shape != (b+1,) or cuts[0] != 1 or cuts[-1] != n
            or np.any(cuts[:-1] > cuts[1:])):
        raise ValueError("bands must cover every live state")
    if x.shape != (n,) or x.dtype != np.float32:
        raise ValueError("witness shape")
    # The 32-bit patterns define exact weights m * 2**(e-150).
    raw = x.view(np.uint32)
    if raw[0] or not raw[seed] or int(raw.max()) >= 255 << 23:
        raise ValueError("invalid witness bits")
    p,q = rate.numerator,rate.denominator
    shift = 16
    if not (0 < q < p and (p << (24+shift)) < (1<<63)):
        raise ValueError("coefficient size")

    def parts(ids):
        bits = raw[ids]
        e = (bits >> 23).astype(np.int16)
        m = ((bits & 0x7fffff) + ((e!=0).astype(np.uint32)<<23)).astype(np.uint64)
        return m, np.maximum(e, 1)

    def deduct(remaining, exponent, factor, ids):
        # Each contribution is rounded down in row units and capped
        # at what remains. The cap is applied before the left shift.
        m, e = parts(ids)
        diff = e - exponent + shift
        right = np.minimum(63, np.maximum(0,-diff)).astype(np.uint64)
        left = np.minimum(63, np.maximum(0,diff)).astype(np.uint64)
        v = (m * factor) >> right
        enough = v > (remaining >> left)
        v[enough] = 0
        return np.where(enough, U64(0), remaining - (v << left))

    full = 0
    for lo,hi in zip(cuts[:-1],cuts[1:]):
        for i in range(lo,hi,65536):
            sl = slice(i,min(i+65536,hi))
            empty = s[0,sl]
            if np.any(empty>=lo):
                raise ValueError("vacancy did not decrease band")
            m,e = parts(sl)
            target = (p*m) << shift
            first = deduct(target,e,q,s[1,sl])
            need = deduct(first,e,p,empty) != 0
            if not need.any():
                continue
            remain, ex, ids = first[need], e[need], empty[need]
            full += len(ids)
            for _ in range(b-1):
                remain = deduct(remain,ex,q,s[1,ids])
                if not remain.any():
                    break
                ids = s[0,ids]
            if remain.any():
                raise ArithmeticError("row certificate failed")
    return full


def main():
    """Soundness-critical orchestration. Audit the graph and verify the row test before printing."""
    start = time.perf_counter()
    table, s, seed, cuts = propose_graph(A, B)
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

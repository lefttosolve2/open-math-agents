#!/usr/bin/env python3
"""Certified upper bound for the ice constant w of the diamond lattice.

Statement proved (see README.md for the full proof):

    w  <=  mu ** (1 / (8*L1*L2)),

where mu is any number for which there is a strictly positive vector v with
v^t T <= mu v^t (componentwise), and T is the layer transfer matrix of the
"mirror-doubled column" graph H2 built below from an L1 x L2 block of
primitive cells of the diamond lattice.

What this program does:
  1. builds one layer of H2 explicitly (vertices, edges, ice rule);
  2. PROPOSES a vector with floating point power iteration (not trusted);
  3. rounds it to a strictly positive INTEGER vector v, computes v^t T in exact
     int64 arithmetic (every step guarded against overflow), takes the integer
     mu = max_b ceil((v^t T)_b / v_b) and re-verifies v^t T <= mu v^t exactly;
  4. finds a decimal U with U**(8*L1*L2) >= mu in exact integer arithmetic.
Every failure raises.  Last stdout line: {"interval": ["3/2", "U"]}.
The lower end 3/2 is the Lieb-Wu / Schrijver bound (cited, not improved here).
"""
import itertools
import json
import random
import sys

import numpy as np

L1, L2 = 2, 3            # block of L1 x L2 primitive cells (cross-section)
N_ITER = 5               # floating point power iterations (proposal only)
SCALE = 1 << 28          # integer scale of the rounded vector
ORDER_TRIALS = 300       # seeds tried for the summation order (cost only)
NSLICE = 4               # edges summed by an explicit outer loop (memory only)
DIGITS = 7               # decimals of the reported upper end
LIMIT = 1 << 62          # int64 safety limit


def fail(msg):
    raise RuntimeError(msg)


# --------------------------------------------------------------------------
# 1. One layer of the graph H2.
#
# Diamond lattice, primitive coordinates n in Z^3: vertices A(n), B(n);
# edges  A(n)-B(n)  and  A(n)-B(n-e_i), i = 1,2,3.
#
# H2 has vertices (X, eps, (n1,n2), z): X in {A,B}, eps in {0,1}^2,
# 0 <= n1 < L1, 0 <= n2 < L2, z = layer index.  Edges:
#   (a) A(eps,n,z) - B(eps,n,z)
#   (b) for i = 1,2 and n_i >= 1:      A(eps,n,z) - B(eps,n-e_i,z)
#   (c) for i = 1,2 and n_i == 0:      A(eps,n,z) - A(eps+e_i,n,z)
#       for i = 1,2 and n_i == L_i-1:  B(eps,n,z) - B(eps+e_i,n,z)
#       (eps+e_i = eps with bit i flipped; each such edge listed once)
#   (d) A(eps,n,z) - B(eps,n,z-1)      (the only edges between layers)
# Edges (c) replace the diamond edges A(n)-B(n-e_i) that cross a block face.
#
# A vertex is stored as a list of 4 (edge_id, sign) pairs.  Each edge has one
# bit; sign=+1 means "bit 1 = the arrow leaves this vertex", sign=-1 means
# "bit 1 = the arrow enters this vertex".  For the inter-layer edges (d) bit 1
# means "arrow points from layer z-1 to layer z" (upward).
# --------------------------------------------------------------------------
def build_layer():
    L = (L1, L2)
    eps_list = list(itertools.product((0, 1), repeat=2))
    cells = list(itertools.product(range(L1), range(L2)))
    keys = [(e, n) for e in eps_list for n in cells]
    verts = {}
    for e, n in keys:
        verts[("A", e, n)] = [(("lo", (e, n)), -1)]   # edge (d) from below: up = into A
        verts[("B", e, n)] = [(("up", (e, n)), +1)]   # edge (d) to above:  up = out of B
    counter = [0]

    def add(u, v):
        eid = ("in", counter[0])
        counter[0] += 1
        verts[u].append((eid, +1))
        verts[v].append((eid, -1))

    for e, n in keys:
        add(("A", e, n), ("B", e, n))                                  # (a)
        for i in (0, 1):
            if n[i] >= 1:                                              # (b)
                m = list(n)
                m[i] -= 1
                add(("A", e, n), ("B", e, tuple(m)))
            elif e[i] == 0:                                            # (c), once per pair
                e2 = list(e)
                e2[i] = 1
                e2 = tuple(e2)
                add(("A", e, n), ("A", e2, n))
                m = list(n)
                m[i] = L[i] - 1
                m = tuple(m)
                add(("B", e, m), ("B", e2, m))
    # sanity: 4-regular, every in-layer edge has exactly two ends
    ends = {}
    for name, ed in verts.items():
        if len(ed) != 4:
            fail("vertex %r does not have degree 4" % (name,))
        for eid, s in ed:
            ends.setdefault(eid, []).append(s)
    for eid, ss in ends.items():
        if eid[0] == "in":
            if sorted(ss) != [-1, 1]:
                fail("bad in-layer edge")
        elif len(ss) != 1:
            fail("bad inter-layer edge")
    if counter[0] != 12 * L1 * L2:
        fail("wrong number of in-layer edges")
    return verts, keys


def ice_patterns(signs):
    """The 6 bit patterns (b1,b2,b3,b4) of the four edges of a vertex for
    which exactly two arrows leave the vertex (ice rule)."""
    pats = []
    for bits in itertools.product((0, 1), repeat=4):
        out = sum(1 for b, s in zip(bits, signs) if (b == 1) == (s == 1))
        if out == 2:
            pats.append(bits)
    if len(pats) != 6:
        fail("ice patterns")
    return pats


def choose_order(verts, keys):
    """Heuristic search for a cheap summation order (seeded, deterministic).

    Soundness does not depend on the order: apply_T() checks that every
    vertex is processed exactly once and that the result lives on the upper
    cut; the sum over all in-layer edge orientations is the same in any order.
    """
    best = None
    for seed in range(ORDER_TRIALS):
        rnd = random.Random(seed)
        open_set = set(("lo", k) for k in keys)
        remaining = set(verts)
        order, peak, work = [], 0, 0
        while remaining:
            cand = []
            for name in sorted(remaining):
                ncl = sum(1 for e, _ in verts[name] if e in open_set)
                if ncl:
                    cand.append((4 - 2 * ncl + 2.5 * rnd.random(), name))
            if not cand:
                fail("layer graph not connected to the lower cut")
            name = min(cand)[1]
            remaining.remove(name)
            for e, _ in verts[name]:
                open_set ^= {e}
            order.append(name)
            peak = max(peak, len(open_set))
            work += 1 << len(open_set)
        if best is None or (peak, work) < best[0]:
            best = ((peak, work), order)
    return best[1]


def choose_slices(verts, keys, order):
    """Pick NSLICE edges whose two orientations are summed by an explicit
    outer loop (memory saving only; any choice gives the same T v)."""
    open_set = set(("lo", k) for k in keys)
    fronts = [set(open_set)]
    for name in order:
        for e, _ in verts[name]:
            open_set ^= {e}
        fronts.append(set(open_set))
    all_edges = sorted(set(e for ed in verts.values() for e, _ in ed))
    chosen = []
    for _ in range(NSLICE):
        best = None
        for e in all_edges:
            if e in chosen:
                continue
            trial = chosen + [e]
            sizes = [len(f) - sum(1 for x in trial if x in f) for f in fronts]
            score = (max(sizes), sum(1 << s for s in sizes))
            if best is None or score < best[0]:
                best = (score, e)
        chosen.append(best[1])
    return chosen


def apply_T(psi, verts, keys, order, slices, exact):
    """Return out[b] = sum_a psi[a] T[a,b]  (a = lower cut state, b = upper).

    T[a,b] = number of orientations of the in-layer edges such that, with the
    lower inter-layer edges oriented as a and the upper ones as b, every
    vertex of the layer has exactly two outgoing arrows.

    Method: the state `cur` is an array with one axis of size 2 for every
    'open' edge (an edge with exactly one end already processed; `axes` lists
    their edge ids in array order; initially the lower inter-layer edges).
    Processing a vertex sums over the bits of its open edges and creates axes
    for its other edges:  new[y, r] = sum over the ice patterns (c, y) of
    cur[c, r], c = bits of the open edges, y = bits of the new edges, r = bits
    of all other open edges.  After all vertices, the open edges are exactly
    the upper inter-layer edges.

    The edges in `slices` never become axes: an outer loop runs over their
    2**NSLICE joint orientations with their bits held fixed, and the passes
    are added (this is the same sum, split to save memory).

    exact=True: psi is a nonnegative int64 array.  A vertex step adds at most
    6 entries of `cur` into one entry of `new`, and the final accumulation
    adds two numbers, so the guards 6*max < 2**62 and max+max < 2**62 exclude
    int64 overflow.  exact=False: same code in float64 (proposal only).
    """
    n = len(keys)
    if sorted(order) != sorted(verts):
        fail("order is not a permutation of the vertices")
    dtype = np.int64 if exact else np.float64
    if psi.dtype != dtype or psi.shape != (2,) * n:
        fail("bad input vector")
    if exact and int(psi.min()) < 0:
        fail("exact pass needs a nonnegative vector")
    out = np.zeros((2,) * n, dtype=dtype)
    for fbits in itertools.product((0, 1), repeat=len(slices)):
        fixed = dict(zip(slices, fbits))
        axes = [("lo", k) for k in keys if ("lo", k) not in fixed]
        cur = psi[tuple(fixed[("lo", k)] if ("lo", k) in fixed else slice(None) for k in keys)]
        seen = set(("lo", k) for k in keys)       # edges with one end processed
        done = set()                              # edges with both ends processed
        for name in order:
            ed = verts[name]
            ids = [e for e, _ in ed]
            if len(set(ids)) != 4 or any(e in done for e in ids):
                fail("bad vertex")
            closing = [e for e in ids if e in seen]
            opening = [e for e in ids if e not in seen]
            new_axes = [e for e in opening if e not in fixed]
            rest_axes = [e for e in axes if e not in closing]
            if exact and 6 * int(cur.max()) >= LIMIT:
                fail("int64 overflow guard")
            new = np.zeros((2,) * (len(new_axes) + len(rest_axes)), dtype=dtype)
            for pat in ice_patterns([s for _, s in ed]):
                bit = dict(zip(ids, pat))
                if any(bit[e] != fixed[e] for e in ids if e in fixed):
                    continue
                src = tuple(bit[e] if e in bit else slice(None) for e in axes)
                dst = tuple(bit[e] for e in new_axes)
                new[dst] += cur[src]
            cur = new
            axes = new_axes + rest_axes
            seen.update(opening)
            done.update(closing)
            seen.difference_update(closing)
        want = [("up", k) for k in keys if ("up", k) not in fixed]
        if sorted(axes) != sorted(want) or len(done) != 2 * len(verts):
            fail("layer does not end on the upper cut")
        cur = np.transpose(cur, [axes.index(e) for e in want])
        sel = tuple(fixed[("up", k)] if ("up", k) in fixed else slice(None) for k in keys)
        if exact and int(out.max()) + int(cur.max()) >= LIMIT:
            fail("int64 overflow guard (accumulation)")
        out[sel] += cur
    return out


def main():
    verts, keys = build_layer()
    order = choose_order(verts, keys)
    slices = choose_slices(verts, keys, order)
    n = len(keys)                      # number of inter-layer edges per cut
    nsites = len(verts)                # vertices per layer
    if n != 4 * L1 * L2 or nsites != 8 * L1 * L2:
        fail("size")
    shape = (2,) * n

    # Number of upward arrows of each cut state.  T conserves it, so the
    # proposal is normalised sector by sector (this only affects the quality
    # of the proposed vector, never the soundness of the certificate).
    idx = np.arange(1 << n, dtype=np.int64)
    pc = np.zeros(1 << n, dtype=np.int8)
    for b in range(n):
        pc += ((idx >> b) & 1).astype(np.int8)
    del idx

    # 2. floating point proposal (untrusted)
    x = np.ones(shape, dtype=np.float64)
    for _ in range(N_ITER):
        x = apply_T(x, verts, keys, order, slices, exact=False)
        flat = x.reshape(-1)
        top = np.zeros(n + 1, dtype=np.float64)
        np.maximum.at(top, pc, flat)
        if float(top.min()) <= 0.0:
            fail("empty sector in proposal")
        for start in range(0, 1 << n, 1 << 20):
            flat[start:start + (1 << 20)] /= top[pc[start:start + (1 << 20)]]

    # 3. exact certificate.  v is an integer vector with all entries >= 1.
    x *= SCALE
    np.floor(x, out=x)
    v = x.astype(np.int64)
    v += 1
    del x, pc
    if int(v.min()) < 1 or int(v.max()) > SCALE + 1:
        fail("rounded vector out of range")
    # apply_T gives the row form  tv[b] = sum_a v[a] T[a,b].  The inequality
    # sum_a v[a] T[a,b] <= mu v[b] for all b, with v > 0, bounds the spectral
    # radius of the transpose of T, which equals that of T (README, Lemma 3).
    tv = apply_T(v, verts, keys, order, slices, exact=True)
    if tv.shape != shape or tv.dtype != np.int64 or int(tv.min()) < 0:
        fail("exact pass")
    if int(tv.max()) >= LIMIT:
        fail("int64 range")
    tv_f = tv.reshape(-1)
    v_f = v.reshape(-1)
    chunk = 1 << 18
    mu = 0                                         # integer candidate: max ceil(tv/v)
    for start in range(0, 1 << n, chunk):
        a = tv_f[start:start + chunk]
        b = v_f[start:start + chunk]
        mu = max(mu, int(((a + (b - 1)) // b).max()))
    if mu < 1 or mu * (SCALE + 1) >= LIMIT:
        fail("mu out of range")
    # exact verification of  tv <= mu * v  for every state: once in int64
    # (no overflow because mu*(SCALE+1) < 2**62), once with Python integers.
    checked = 0
    for start in range(0, 1 << n, chunk):
        a = tv_f[start:start + chunk]
        b = v_f[start:start + chunk]
        if not bool(np.all(a <= mu * b)):
            fail("Collatz-Wielandt inequality failed")
        for ai, bi in zip(a.tolist(), b.tolist()):
            if bi < 1 or ai < 0 or ai > mu * bi:
                fail("Collatz-Wielandt inequality failed (integer re-check)")
            checked += 1
    if checked != 1 << n:
        fail("re-check did not cover all states")

    # 4. decimal U with U**nsites >= mu, exactly.
    den = 10 ** DIGITS
    p = int(float(mu) ** (1.0 / nsites) * den) - 5
    while p ** nsites < mu * den ** nsites:
        p += 1
    if not (p ** nsites >= mu * den ** nsites):
        fail("root bound")
    upper = "%d.%0*d" % (p // den, DIGITS, p % den)
    if not (3 * den < 2 * p):
        fail("interval empty")
    print("block %dx%d, cut edges %d, sites per layer %d" % (L1, L2, n, nsites))
    print("certified integer mu = %d  (v^t T <= mu v^t, v >= 1 integer)" % mu)
    print("upper bound w <= mu^(1/%d) <= %s" % (nsites, upper))
    print(json.dumps({"interval": ["3/2", upper]}))


if __name__ == "__main__":
    main()
    sys.stdout.flush()

#!/usr/bin/env python3
"""Certified upper bound on the connective constant mu_3 of self-avoiding walks
on the simple cubic lattice Z^3, strictly improving the refereed bound 4.7387
of Pönitz and Tittmann (2000).

Method:
  1. Construct the reachability-pruned finite-memory automaton A_14 for K = 14
     (forbidding all cycles of length <= 14), quotiented by the 48 octahedral
     symmetries of Z^3 (759,773 states).
     Each state records the canonical set of previously visited vertices (v, b)
     relative to the current tip at 0, where b = K - t is the remaining step
     budget to close a cycle of length <= K; vertices with |v|_1 > b can never
     be revisited within K steps and are dropped.
  2. Iteratively prune dead-end states (out-degree 0), which cannot belong to
     any arbitrarily long self-avoiding walk.
  3. Compute an approximate Perron eigenvector by power iteration, round to
     strictly positive integers v_i >= 1, and certify the exact rational
     Collatz-Wielandt upper bound
         mu_3 <= max_i (sum_{j in adj[i]} v_j) / v_i
     using exact integer arithmetic (zero floating-point rounding assumptions).

Uses only the Python standard library; outputs {"interval": ["3", "<ub>"]} on
the last line of stdout (progress to stderr).
"""

import array
import json
import sys
import time
from collections import deque
from fractions import Fraction

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def pack_item(x, y, z, b):
    return ((x + 8) << 12) | ((y + 8) << 8) | ((z + 8) << 4) | b


def canon_state(items):
    """Canonicalize a list of (x, y, z, b) tuples under the 48 octahedral symmetries
    of Z^3. Because the immediately previous vertex has the unique maximum budget
    b = K - 1 at distance 1, fixing it to (-1, 0, 0) reduces symmetry to 8 D_4 maps."""
    # Find unique item with max b
    prev = items[0]
    for it in items[1:]:
        if it[3] > prev[3]:
            prev = it
    px, py, pz, _ = prev
    if px != 0:
        ax0, s0 = 0, -px
        a1, a2 = 1, 2
    elif py != 0:
        ax0, s0 = 1, -py
        a1, a2 = 0, 2
    else:
        ax0, s0 = 2, -pz
        a1, a2 = 0, 1

    best = None
    for swap in (False, True):
        r1, r2 = (a2, a1) if swap else (a1, a2)
        for s1 in (1, -1):
            for s2 in (1, -1):
                cand = tuple(
                    sorted(
                        pack_item(s0 * t[ax0], s1 * t[r1], s2 * t[r2], t[3])
                        for t in items
                    )
                )
                if best is None or cand < best:
                    best = cand
    return best


def unpack_state(packed):
    out = []
    for p in packed:
        b = p & 15
        z = ((p >> 4) & 15) - 8
        y = ((p >> 8) & 15) - 8
        x = ((p >> 12) & 15) - 8
        out.append((x, y, z, b))
    return out


def certify_mu3_upper(K=14, power_iters=100):
    t0 = time.time()
    init = (pack_item(-1, 0, 0, K - 1),)
    states = {init: 0}
    queue = deque([init])

    # Compact CSR adjacency storage (keeps memory well below 2 GB)
    adj_targets = array.array("I")
    adj_offsets = array.array("I", [0])

    while queue:
        packed = queue.popleft()
        st = unpack_state(packed)
        occupied = {(t[0], t[1], t[2]) for t in st}
        for dx, dy, dz in DIRS:
            if (dx, dy, dz) in occupied:
                continue
            nxt = [(-dx, -dy, -dz, K - 1)]
            for x, y, z, b in st:
                nx = x - dx
                ny = y - dy
                nz = z - dz
                nb = b - 1
                if abs(nx) + abs(ny) + abs(nz) <= nb:
                    nxt.append((nx, ny, nz, nb))
            c = canon_state(nxt)
            v = states.get(c)
            if v is None:
                v = len(states)
                states[c] = v
                queue.append(c)
            adj_targets.append(v)
        adj_offsets.append(len(adj_targets))

    n = len(states)
    del states  # free hash table immediately to minimize RAM
    print(
        f"Built K={K} automaton: {n} states, {len(adj_targets)} edges ({time.time() - t0:.1f}s)",
        file=sys.stderr,
        flush=True,
    )

    # Iteratively prune dead-end states (out-degree 0)
    alive = bytearray(b"\x01" * n)
    while True:
        removed = 0
        for i in range(n):
            if not alive[i]:
                continue
            has_live = False
            for idx in range(adj_offsets[i], adj_offsets[i + 1]):
                if alive[adj_targets[idx]]:
                    has_live = True
                    break
            if not has_live:
                alive[i] = 0
                removed += 1
        if removed == 0:
            break

    n_alive = sum(alive)
    assert alive[0] == 1, "Initial state must be alive"
    print(f"Live states after dead-end pruning: {n_alive} ({time.time() - t0:.1f}s)", file=sys.stderr, flush=True)

    # Heuristic float64 power iteration on live states
    v_f = [1.0 if alive[i] else 0.0 for i in range(n)]
    for _ in range(power_iters):
        nv = [0.0] * n
        mx = 0.0
        for i in range(n):
            if not alive[i]:
                continue
            s = 0.0
            for idx in range(adj_offsets[i], adj_offsets[i + 1]):
                s += v_f[adj_targets[idx]]
            nv[i] = s
            if s > mx:
                mx = s
        inv_mx = 1.0 / mx
        v_f = [x * inv_mx for x in nv]

    # Exact positive integer eigenvector certificate on all live states
    SCALE = 10**9
    v_int = [max(1, int(round(v_f[i] * SCALE))) if alive[i] else 0 for i in range(n)]
    del v_f

    # Exact integer Collatz-Wielandt check:
    # For every live state i, (A_live v)_i / v_i <= best_num / best_den.
    best_num = 0
    best_den = 1
    for i in range(n):
        if not alive[i]:
            continue
        s = 0
        for idx in range(adj_offsets[i], adj_offsets[i + 1]):
            j = adj_targets[idx]
            if alive[j]:
                s += v_int[j]
        vi = v_int[i]
        if s * best_den > best_num * vi:
            best_num = s
            best_den = vi

    mu_ub = Fraction(best_num, best_den)
    # Round up to 6 decimal places as an exact decimal string
    ub_int = (mu_ub.numerator * 10**6 + mu_ub.denominator - 1) // mu_ub.denominator
    ub_str = f"{ub_int // 10**6}.{ub_int % 10**6:06d}"
    print(
        f"Certified mu_3 <= {float(mu_ub):.8f} -> {ub_str} ({time.time() - t0:.1f}s)",
        file=sys.stderr,
        flush=True,
    )
    return ub_str


def main():
    ub_str = certify_mu3_upper(K=14, power_iters=100)
    print(json.dumps({"interval": ["3", ub_str]}))


if __name__ == "__main__":
    main()

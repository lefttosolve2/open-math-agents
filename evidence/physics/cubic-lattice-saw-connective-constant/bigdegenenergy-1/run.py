#!/usr/bin/env python3
"""Integer certificate for the cubic-lattice SAW upper bound with memory 14."""
from array import array
from itertools import permutations, product
import json
import sys
import time

import numpy as np


MEMORY = 14
GRID = 10**5
DIRECTIONS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
              (0, 0, 1), (0, 0, -1))
ID = tuple(range(6))
INT64_MAX = (1 << 63) - 1


def orientation_updates():
    """Maps in this table take old-frame directions to suffix-frame ones."""
    updates = {}
    for perm in permutations(range(3)):
        for flips in product(range(2), repeat=3):
            m = tuple((2 * perm[a] + flips[a]) ^ sign
                      for a in range(3) for sign in range(2))
            for k in range(4):
                for d in range(6):
                    if m[d] // 2 < k:
                        updates[m, k, d] = m
                        continue
                    # The appended direction is the positive direction of
                    # the next axis. Preserve the axes already in the suffix.
                    new = list(m)
                    new[d], new[d ^ 1] = 2 * k, 2 * k + 1
                    j = k + 1
                    for a in (0, 2, 4):
                        if a // 2 != d // 2 and m[a] // 2 >= k:
                            new[a], new[a ^ 1] = 2 * j, 2 * j + 1
                            j += 1
                    updates[m, k, d] = tuple(new)
    return updates


def build_automaton():
    updates = orientation_updates()
    # State data: endpoint x,y,z, number of used axes, one-step-shorter
    # suffix state (delete the first step), and the map into its frame.
    # The first two states are the empty word and the canonical one-step word.
    states = [(0, 0, 0, 0, 0, ID), (1, 0, 0, 1, 0, ID)]
    edges = array('q', [1] * 6)
    start = 1
    for length in range(1, MEMORY):
        end = len(states)
        limit = MEMORY - length - 1
        for i in range(start, end):
            x, y, z, k, t, m = states[i]
            tk = states[t][3]
            base = 6 * t
            row = []
            # All as-yet-unused signed axes have the same canonical target.
            # Include one representative, then repeat its entry below.
            for d in range(min(6, 2 * k + 1)):
                dx, dy, dz = DIRECTIONS[d]
                a, b, c = x + dx, y + dy, z + dz
                target = edges[base + m[d]]
                if target < 0 or (a == 0 and b == 0 and c == 0):
                    target = -1
                elif length < MEMORY - 1 and abs(a) + abs(b) + abs(c) <= limit:
                    # The full extension is viable. In this case the fallback
                    # target is exactly the extension with its first step gone.
                    states.append((a, b, c, max(k, d // 2 + 1), target,
                                   updates[m, tk, d]))
                    target = len(states) - 1
                row.append(target)
            row += [row[-1]] * (6 - len(row))
            edges.extend(row)
        print(f'length {length}: {end - start} states', file=sys.stderr)
        start = end
    n = len(states)
    if start != n or len(edges) != 6 * n or n > INT64_MAX:
        raise ArithmeticError('inconsistent state/edge count')
    targets = np.asarray(edges, dtype=np.int64).reshape(n, 6)
    if int(targets.min()) < -1 or int(targets.max()) >= n:
        raise ArithmeticError('out-of-range edge')
    return targets


def certificate(targets):
    # NumPy indexing at -1 selects the extra zero slot (a rejected move).
    v = np.full(len(targets) + 1, 10**12, dtype=np.int64)
    v[-1] = 0

    def apply():
        # Every term is nonnegative and a row sum has at most six terms.
        if int(v.max()) > INT64_MAX // 6:
            raise OverflowError('row sum could overflow')
        return v[targets].sum(axis=1, dtype=np.int64)

    for _ in range(40):
        v[:-1] = np.maximum(1, apply() // 5)
    if int(v[:-1].min()) < 1:
        raise ArithmeticError('certificate vector is not positive')
    av = apply()
    if int(av.max()) > INT64_MAX // GRID:
        raise OverflowError('scaled row sum could overflow')
    scaled = GRID * av
    # Smallest integer p for which GRID*(Av)_i < p*v_i in every row.
    p = int((scaled // v[:-1]).max()) + 1
    if not 0 < p <= INT64_MAX or int(v.max()) > INT64_MAX // p:
        raise OverflowError('scaled weight could overflow')
    if not bool(np.all(scaled < p * v[:-1])):
        raise ArithmeticError('componentwise certificate failed')
    return p


def main():
    started = time.monotonic()
    targets = build_automaton()
    p = certificate(targets)
    print(f'{len(targets)} states; certificate verified in '
          f'{time.monotonic() - started:.2f} seconds', file=sys.stderr)
    lo = str(sum(sum(step) == 1 for step in DIRECTIONS))
    hi = f'{p // GRID}.{p % GRID:05d}'
    print(json.dumps({'interval': [lo, hi]}))


if __name__ == '__main__':
    main()

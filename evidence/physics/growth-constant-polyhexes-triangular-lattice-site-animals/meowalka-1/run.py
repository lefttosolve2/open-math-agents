"""A lower bound for fixed polyhex growth, using future neighbours on a twisted cylinder."""
from array import array
import json
import sys

import numpy as np


W = 20
P, Q = 96, 19
N = 21_242_395


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def transfer(w, bits):
    """Build both successors of each reachable state. Zero is the rejected move."""
    unit = 1 | (3 << (w - 2))     # contacts of the newly inserted vertex
    field = (1 << w) - 1
    first = sum(1 << (w * i) for i in range(w))
    keep = ~(first << (w - 1))   # clear leakage between fields on a right shift

    # One stored Python integer per state, plus 32-bit indices. Compare whole keys.
    slots = array("I", [0]) * (1 << bits)
    require(slots.itemsize == 4, "need 32-bit unsigned array indices")
    wrap = len(slots) - 1
    keys = [0]
    edges = array("I", [0, 0])

    def index(s):
        pos = ((hash(s) * 0x9E3779B97F4A7C15) & ((1 << 64) - 1)) >> (64 - bits)
        while (j := slots[pos]) != 0:
            if keys[j] == s:
                return j
            pos = (pos + 1) & wrap
        j = len(keys)
        if j >= len(slots) or s <= 0 or s.bit_length() > w * w:
            raise ArithmeticError("state table or key out of range")
        slots[pos] = j
        keys.append(s)
        return j

    index(unit)                   # state 1, just after occupying vertex 0
    i = 1
    while i < len(keys):
        s = keys[i]
        shifted = (s >> 1) & keep
        # Components are ordered by DECREASING last contact, low field first.
        # Only the final field can be 1, in which case the empty move loses it.
        empty = 0 if s.bit_length() % w == 1 else index(shifted)
        # Merge all components that touch the current vertex, removing their
        # old fields from low to high. Lower fields keep their positions.
        hit = s & first
        merged = unit
        while hit:
            k = (hit & -hit).bit_length() - 1
            merged |= (shifted >> k) & field
            shifted = ((shifted >> (k + w)) << k) | (shifted & ((1 << k) - 1))
            hit = (hit & (hit - 1)) >> w
        occupied = index((shifted << w) | merged)
        edges.append(empty)
        edges.append(occupied)
        i += 1
    return edges


def cross_check():
    """Compare short prefixes, closed by a solid block, with direct graph searches."""
    length = 12
    for w in range(4, 10):
        edges = transfer(w, 14)
        jumps = (1, w - 1, w, -1, 1 - w, -w)
        for word in range(1 << length):
            chosen = {0}
            state = 1
            for k in range(length):
                bit = (word >> k) & 1
                state = edges[2 * state + bit]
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
            require((state != 0) == (not chosen), "direct connectivity mismatch")


def propose(empty, occupied):
    """Untrusted numerical search. Only the integer checks below establish the bound."""
    v = np.ones(len(empty), dtype=np.float32)
    v[0] = 0
    for i in range(1500):
        if i == 1400:
            v = v.astype(np.float64)
        nxt = v[occupied]
        nxt *= v.dtype.type(Q / P)
        nxt += v[empty]
        v = nxt
    require(np.all(np.isfinite(v)) and v.max() > 0, "non-finite iterate")
    v *= (1 << 57) / float(v.max())
    return np.rint(v).astype(np.uint64)


def certify(empty, occupied, v):
    require(v.dtype == np.uint64 and v.shape == empty.shape == occupied.shape,
            "bad witness dimensions or type")
    require(int(v[0]) == 0 and int(v[1:].min()) > 0, "bad witness at a state")
    # Do this test in arbitrary precision, before any fixed-width products.
    require((P + Q) * int(v.max()) < (1 << 64), "unsigned overflow possible")
    p, q = np.uint64(P), np.uint64(Q)
    margin = 1 << 64
    for i in range(1, len(v), 250_000):
        block = slice(i, i + 250_000)
        lhs = p * v[empty[block]] + q * v[occupied[block]]
        rhs = p * v[block]
        require(lhs.dtype == rhs.dtype == np.uint64, "wrong arithmetic type")
        require(np.all(lhs > rhs), "nonpositive slack in transfer inequality")
        margin = min(margin, int((lhs - rhs).min()))
    return margin


def main():
    cross_check()
    edges = transfer(W, 25)
    require(len(edges) == 2 * (N + 1), "unexpected graph size")
    empty, occupied = np.frombuffer(edges, dtype=np.uint32).reshape(-1, 2).T.copy()
    del edges
    require(empty[0] == occupied[0] == 0, "bad sink")
    require(int(occupied[1:].min()) > 0 and max(empty.max(), occupied.max()) <= N,
            "invalid successor")
    v = propose(empty, occupied)
    margin = certify(empty, occupied, v)
    print(f"width={W} states={N} live_edges={N + int(np.count_nonzero(empty))} "
          f"min_weight={int(v[1:].min())} max_weight={int(v.max())} "
          f"min_slack={margin}", file=sys.stderr)
    # The published upper bound is the other endpoint, as allowed by the brief.
    print(json.dumps({"interval": [f"{P}/{Q}", "5.9047"]}))


if __name__ == "__main__":
    main()

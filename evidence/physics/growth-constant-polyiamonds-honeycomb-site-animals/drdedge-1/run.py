"""Exact lower bound for fixed polyiamonds from a twisted-cylinder transfer."""

import json
import os
import sys
from fractions import Fraction

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np


BATCH = 1 << 16
PRODUCT_BATCH = 1 << 18


def make_canonical(packed, slots):
    """Rename its positive labels in the order of their first appearance."""
    canonical = np.zeros_like(packed)
    names = np.zeros_like(packed)
    count = np.zeros_like(packed)
    for position in range(slots):
        label = (packed >> (4 * position)) & 15
        shift = 4 * label
        name = (names >> shift) & 15
        unseen = (label != 0) & (name == 0)
        count += unseen
        name |= count * unseen
        names |= (count * unseen) << shift
        canonical |= name << (4 * position)
    return canonical, names, count


def successors(packed, slots):
    """Return the four states for occupancy choices (00, 01, 10, 11)."""
    highest_shift = 4 * (slots - 1)
    first = packed & 15
    last = (packed >> highest_shift) & 15
    retained = packed >> 4
    alone = first != 0
    for position in range(slots - 1):
        alone &= ((retained >> (4 * position)) & 15) != first

    plain, _, count = make_canonical(retained, slots - 1)
    # 00 or 01: the removed label must have a representative left.
    zero_zero = np.where(alone, 0, plain)
    zero_one = np.where(alone, 0, plain | ((count + 1) << highest_shift))

    # 10 or 11: the new even site connects to both occupied backwards neighbors.
    # Replace all representatives of the last label by the first if both exist.
    connect = (first != 0) & (last != 0) & (first != last)
    joined = retained.copy()
    for position in range(slots - 1):
        shift = 4 * position
        change = connect & (((retained >> shift) & 15) == last)
        joined ^= ((first ^ last) * change) << shift
    merged, names, count = make_canonical(joined, slots - 1)
    representative = np.where(first != 0, first, last)
    name = (names >> (4 * representative)) & 15
    # 10: there must be a remaining frontier vertex connected to the even site.
    one_zero = np.where(name != 0, merged, 0)
    # 11: the new odd site continues the component of the new even site.
    name = np.where(name != 0, name, count + 1)
    one_one = merged | (name << highest_shift)

    return np.column_stack((zero_zero, zero_one, one_zero, one_one))


class StateIndex:
    """Packed labels with a vectorized linear-probing index."""

    def __init__(self, limit, hash_bits):
        self.keys = np.zeros(limit + 1, dtype=np.uint64)
        self.table = np.zeros(1 << hash_bits, dtype=np.int32)
        self.size = 0

    def register(self, values):
        keys, inverse = np.unique(values, return_inverse=True)
        ids = np.zeros(len(keys), dtype=np.int32)
        pending = np.flatnonzero(keys)
        hashes = keys.copy()
        hashes ^= hashes >> 30
        hashes *= np.uint64(0xBF58476D1CE4E5B9)
        hashes ^= hashes >> 27
        hashes *= np.uint64(0x94D049BB133111EB)
        hashes ^= hashes >> 31
        mask = len(self.table) - 1
        positions = (hashes & mask).astype(np.intp)

        while len(pending):
            occupied = self.table[positions[pending]]
            matched = self.keys[occupied] == keys[pending]
            ids[pending[matched]] = occupied[matched]
            empty = pending[occupied == 0]
            if len(empty):
                empty_positions, first = np.unique(positions[empty], return_index=True)
                chosen = empty[first]
                end = self.size + len(chosen)
                if end >= len(self.keys):
                    raise RuntimeError("state budget exhausted")
                inserted = np.arange(self.size + 1, end + 1, dtype=np.int32)
                self.keys[inserted] = keys[chosen]
                self.table[empty_positions] = inserted
                ids[chosen] = inserted
                self.size = end
            pending = pending[ids[pending] == 0]
            collisions = pending[self.table[positions[pending]] != 0]
            # The unique keys still waiting at an occupied slot must probe on.
            positions[collisions] = (positions[collisions] + 1) & mask

        return ids[inverse].reshape(values.shape)


def build_transitions(slots, limit, hash_bits):
    index = StateIndex(limit, hash_bits)
    seed = np.array([1 << (4 * (slots - 1))], dtype=np.uint64)
    if index.register(seed)[0] != 1:
        raise RuntimeError("unexpected seed index")
    transitions = np.zeros((limit + 1, 4), dtype=np.int32)
    start = 1
    while start <= index.size:
        end = min(index.size + 1, start + BATCH)
        transitions[start:end] = index.register(successors(index.keys[start:end], slots))
        if (end - 1) // 1_000_000 != (start - 1) // 1_000_000:
            print(f"states processed {end - 1:,}, discovered {index.size:,}", file=sys.stderr)
        start = end
    print(f"transfer states {index.size:,}", file=sys.stderr)
    # Nearby packed labels tend to have nearby successors. Retain the special
    # indices 0 and 1 and order all other states by label for cache locality.
    size = index.size + 1
    order = np.empty(size, dtype=np.int32)
    order[:2] = (0, 1)
    order[2:] = np.argsort(index.keys[2:size]).astype(np.int32) + 2
    del index
    inverse = np.empty_like(order)
    inverse[order] = np.arange(size, dtype=np.int32)
    sorted_transitions = np.empty((size, 4), dtype=np.int32)
    for start in range(0, size, PRODUCT_BATCH):
        end = min(start + PRODUCT_BATCH, size)
        sorted_transitions[start:end] = inverse[transitions[order[start:end]]]
    return sorted_transitions


def reference_successor(packed, slots, even, odd):
    """Literal component partitions, independent of the packed update rules."""
    parts = {}
    for i in range(slots):
        label = (packed >> (4 * i)) & 15
        if label:
            parts.setdefault(label, set()).add(i)
    groups = list(parts.values())
    if even:
        attached = [g for g in groups if 0 in g or slots - 1 in g]
        groups = [g for g in groups if g not in attached]
        groups.append({slots}.union(*attached))
    if odd:
        if even:
            groups[-1].add(slots + 1)
        else:
            groups.append({slots + 1})
    active = set(range(1, slots)) | {slots + 1}
    groups = [group & active for group in groups]
    if not all(groups):
        return 0
    groups.sort(key=min)
    return sum(
        label << (4 * (slots - 1 if i == slots + 1 else i - 1))
        for label, group in enumerate(groups, 1)
        for i in group
    )


def check_small_graphs():
    choices = ((0, 0), (0, 1), (1, 0), (1, 1))
    for slots in range(3, 8):
        frontier = [1 << (4 * (slots - 1))]
        found = set(frontier)
        while frontier:
            states = np.array(frontier, dtype=np.uint64)
            next_states = successors(states, slots)
            new = set()
            for state, actual in zip(frontier, next_states, strict=True):
                expected = tuple(reference_successor(state, slots, *xy) for xy in choices)
                if tuple(actual) != expected:
                    raise ArithmeticError("packed and literal updates differ")
                new.update(expected)
            new.discard(0)
            frontier = sorted(new - found)
            found.update(frontier)


def apply_transfer(transitions, vector, out, weights):
    for start in range(0, len(transitions), PRODUCT_BATCH):
        end = min(start + PRODUCT_BATCH, len(transitions))
        edges = transitions[start:end]
        values = vector[edges[:, 0]] * weights[0]
        for j in range(1, 4):
            values += vector[edges[:, j]] * weights[j]
        out[start:end] = values


def verify_integer(transitions, candidate, critical, max_weight):
    """Check p² v <= p²T00v + pq(T01+T10)v + q²T11v exactly."""
    p, q = critical.numerator, critical.denominator
    weights = (p * p, p * q, p * q, q * q)
    if not 1 <= max_weight <= ((1 << 63) - 1) // sum(weights):
        raise ArithmeticError("signed integer overflow in the transfer verifier")
    if candidate[0] != 0 or candidate[1] <= 0:
        return False
    if candidate.min() < 0 or candidate.max() > max_weight:
        return False

    for start in range(0, len(transitions), PRODUCT_BATCH):
        end = min(start + PRODUCT_BATCH, len(transitions))
        edges = transitions[start:end]
        values = candidate[edges[:, 0]] * weights[0]
        for j in range(1, 4):
            values += candidate[edges[:, j]] * weights[j]
        if (values < weights[0] * candidate[start:end]).any():
            return False
    return True


def find_certificate(transitions, threshold, iterations):
    # Floating point proposes a vector only. The independent integer inequality
    # below is the sole condition for printing a bound.
    x = 1.0 / float(threshold)
    weights = (1.0, x, x, x * x)
    scale_limit = ((1 << 63) - 1) // (threshold.numerator + threshold.denominator) ** 2
    scale = min(scale_limit, 1 << 51)
    current = np.ones(len(transitions), dtype=np.float32)
    current[0] = 0.0
    following = np.empty_like(current)
    for step in range(1, iterations + 1):
        apply_transfer(transitions, current, following, weights)
        maximum = following.max()
        if not np.isfinite(maximum) or maximum <= 0:
            raise ArithmeticError("failed to find a positive transfer vector")
        if step % 25 == 0:
            factor = min(
                (following[start:start+PRODUCT_BATCH] / current[start:start+PRODUCT_BATCH]).min()
                for start in range(1, len(current), PRODUCT_BATCH)
            )
            print(f"iteration {step}, normalization {maximum:.10f}, "
                  f"minimum growth {factor:.10f}", file=sys.stderr)
            if factor > 1.0:
                candidate = np.rint(current.astype(np.float64) * scale).astype(np.int64)
                if verify_integer(transitions, candidate, threshold, scale):
                    return
        following /= maximum
        current, following = following, current
    raise ArithmeticError("no exact transfer certificate found")


def main():
    slots = int(sys.argv[1]) if len(sys.argv) >= 2 else 14
    threshold = Fraction(sys.argv[2]) if len(sys.argv) >= 3 else Fraction(119, 40)
    iterations = int(sys.argv[3]) if len(sys.argv) >= 4 else 325
    limits = {7: (30_000, 16), 10: (500_000, 21), 12: (3_000_000, 23),
              13: (6_500_000, 24), 14: (22_000_000, 26), 15: (70_000_000, 27)}
    limit, hash_bits = limits[slots]
    check_small_graphs()
    transitions = build_transitions(slots, limit, hash_bits)
    find_certificate(transitions, threshold, iterations)
    print(json.dumps({"interval": [str(threshold), "3.62"]}))


if __name__ == "__main__":
    main()

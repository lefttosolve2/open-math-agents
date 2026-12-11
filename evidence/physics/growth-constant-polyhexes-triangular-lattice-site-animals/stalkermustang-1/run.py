"""Transfer inequality for a twisted cylinder of the triangular lattice."""

from array import array
from fractions import Fraction
import json
import sys

import numpy as np


WIDTH = 19
MAX_OCCUPIED = 16
MAX_COMPONENTS = 6
LOWER = Fraction("5.032")
UPPER = "5.9047"
WORD_BITS = 5
LOW_SLOTS = 12
LOW_BITS = LOW_SLOTS * WORD_BITS
LOW_MASK = (1 << LOW_BITS) - 1
LAST_SHIFT = (WIDTH - 1) * WORD_BITS
LANES = ((1 << (WIDTH * WORD_BITS)) - 1) // 31
ANCHOR_LABELS = sum((i + 1) << (i * WORD_BITS) for i in range(WIDTH))


def occupied_lanes(word, lanes=LANES):
    pairs = word | (word >> 1)
    return (pairs | (pairs >> 2) | (word >> 4)) & lanes


def matching_lanes(word, label):
    return LANES ^ occupied_lanes(word ^ (LANES * label))


def successors(word):
    """Track the component merges after deciding one site."""
    oldest = word & 31
    second = (word >> WORD_BITS) & 31
    latest = word >> LAST_SHIFT
    tail = word >> WORD_BITS
    tail_sites = occupied_lanes(tail)
    shifted = tail - tail_sites
    old_members = 0
    old_label = WIDTH
    if oldest:
        old_members = matching_lanes(tail, 1)
        if old_members:
            old_label = (old_members & -old_members).bit_length() // WORD_BITS + 1
            shifted += old_label * old_members

    empty = shifted if not oldest or old_members else 0
    if tail_sites.bit_count() == MAX_OCCUPIED:
        return empty, 0

    # A new component is created only if all three earlier neighbors are empty.
    if not (oldest or second or latest):
        groups = (LANES ^ occupied_lanes(word ^ ANCHOR_LABELS)).bit_count()
        if groups == MAX_COMPONENTS:
            return empty, 0

    # Merging chooses the earliest surviving frontier member. WIDTH is the
    # label of the newly appended member and serves as the default.
    label = old_label
    if second > 1:
        label = min(label, second - 1)
    if latest > 1:
        label = min(label, latest - 1)
    if old_members and old_label != label:
        shifted ^= (old_label ^ label) * old_members
    if second > 1 and second - 1 != label:
        shifted ^= ((second - 1) ^ label) * matching_lanes(tail, second)
    if latest > 1 and latest != second and latest - 1 != label:
        shifted ^= ((latest - 1) ^ label) * matching_lanes(tail, latest)
    return empty, shifted | (label << LAST_SHIFT)


def enumerate_transfer():
    root = WIDTH << LAST_SHIFT
    low_words, high_words = array("Q", [0]), array("Q", [0])
    transitions = [array("i", [0]), array("i", [0])]
    slot_bits = 26
    slot_count = 1 << slot_bits
    table = array("I", [0]) * slot_count
    word_mask = (1 << 64) - 1
    assert low_words.itemsize == high_words.itemsize == 8
    assert table.itemsize == transitions[0].itemsize == 4

    def vertex(word):
        if word == 0:
            return 0
        low, high = word & LOW_MASK, word >> LOW_BITS
        mixed = low ^ (high * 0xD1B54A32D192ED03)
        slot = ((mixed * 0x9E3779B97F4A7C15) & word_mask) >> (64 - slot_bits)
        while index := table[slot]:
            if low_words[index] == low and high_words[index] == high:
                return index
            slot = (slot + 1) & (slot_count - 1)
        index = len(low_words)
        if index >= 3 * slot_count // 4:
            raise ValueError("state table exceeded its capacity")
        table[slot] = index
        low_words.append(low)
        high_words.append(high)
        return index

    root_index = vertex(root)
    row = 1
    while row < len(low_words):
        word = low_words[row] | (high_words[row] << LOW_BITS)
        absent, present = successors(word)
        transitions[0].append(vertex(absent))
        transitions[1].append(vertex(present))
        row += 1
        if row % 3_000_000 == 0:
            print(f"Expanded {row:,} states.", file=sys.stderr, flush=True)
    del table
    print(f"Enumerated {len(low_words) - 1:,} nonempty reachable states.",
          file=sys.stderr, flush=True)
    low_keys, high_keys = np.asarray(low_words), np.asarray(high_words)
    order = np.lexsort((low_keys, high_keys)).astype(np.int32)
    rank = np.empty(len(order), dtype=np.int32)
    rank[order] = np.arange(len(order), dtype=np.int32)
    initial = start_vector(low_keys, high_keys, order)
    for i, column in enumerate(transitions):
        transitions[i] = rank[np.asarray(column)[order]]
    return transitions, int(rank[root_index]), initial


def start_vector(low_keys, high_keys, order):
    """Select a positive floating-point seed for subsequent power iteration."""
    weights = np.fromfunction(lambda sites, groups: 1.55**sites * 0.14**groups,
                              (WIDTH + 1,) * 2, dtype=float)
    guess = np.empty(len(order), dtype=np.float32)
    low_lanes, high_lanes = LANES & LOW_MASK, LANES >> LOW_BITS
    low_labels, high_labels = ANCHOR_LABELS & LOW_MASK, ANCHOR_LABELS >> LOW_BITS
    for offset in range(0, len(order), 262_144):
        block = slice(offset, offset + 262_144)
        lo, hi = low_keys[order[block]], high_keys[order[block]]
        sites = np.bitwise_count(occupied_lanes(lo, low_lanes))
        sites += np.bitwise_count(occupied_lanes(hi, high_lanes))
        groups = np.bitwise_count(low_lanes ^ occupied_lanes(lo ^ low_labels, low_lanes))
        groups += np.bitwise_count(high_lanes ^ occupied_lanes(hi ^ high_labels, high_lanes))
        guess[block] = weights[sites, groups]
    guess[0] = 0
    return guess


def verifies(weights, transitions, root, lower):
    p, q = lower.numerator, lower.denominator
    maximum = float(np.max(weights))
    if not np.isfinite(maximum) or np.min(weights) < 0 or maximum <= 0:
        return False
    quantization = 2.0**52 / maximum
    v = np.empty(len(weights), dtype=np.int64)
    for offset in range(0, len(v), 262_144):
        block = slice(offset, offset + 262_144)
        v[block] = np.rint(weights[block].astype(np.float64) * quantization)
    if v[0] != 0 or v[root] <= 0 or np.min(v) < 0 or np.max(v) > 2**53:
        return False

    limb_bits = 27
    limb = 1 << limb_bits
    assert (p + q) * limb < 2**62
    for offset in range(0, len(v), 262_144):
        block = slice(offset, offset + 262_144)
        source = v[block]
        low = -p * (source & (limb - 1))
        high = -p * (source >> limb_bits)
        for weight, column in zip((p, q), transitions):
            target = v[column[block]]
            low += weight * (target & (limb - 1))
            high += weight * (target >> limb_bits)
        if np.any(high + (low >> limb_bits) < 0):
            return False
    return True


def certify(transitions, root, weights, lower):
    x = np.float32(1 / lower)
    output, temp = np.empty_like(weights), np.empty_like(weights)
    for iteration in range(1, 601):
        np.take(weights, transitions[1], out=output, mode="clip")
        output *= x
        np.take(weights, transitions[0], out=temp, mode="clip")
        output += temp
        scale = output[root] / weights[root]
        output += weights
        output /= output[root]
        weights, output = output, weights
        if iteration % 40 == 0:
            print(f"Testing exact inequality after {iteration} iterations "
                  f"(approximate seed growth {scale:.8f}).", file=sys.stderr, flush=True)
            if verifies(weights, transitions, root, lower):
                return
    raise ValueError("no subeigenvector passed the exact check")


def main():
    transitions, root, weights = enumerate_transfer()
    certify(transitions, root, weights, LOWER)
    print(json.dumps({"interval": [str(LOWER), UPPER]}))


if __name__ == "__main__":
    main()

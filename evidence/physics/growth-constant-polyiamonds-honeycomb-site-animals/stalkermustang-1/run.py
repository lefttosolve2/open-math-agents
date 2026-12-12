"""Exact transfer-inequality check for connected sets on a honeycomb cylinder."""

from array import array
from fractions import Fraction
import json
import sys

import numpy as np


WIDTH = 29
FRONTIER_SIZE = (WIDTH + 1) // 2
NEWEST_SHIFT = 4 * (FRONTIER_SIZE - 1)
LANE_LOW_BITS = ((1 << (4 * FRONTIER_SIZE)) - 1) // 15
FIRST_SLOT_LABELS = sum((i + 1) << (4 * i) for i in range(FRONTIER_SIZE))

MAX_OCCUPIED_SLOTS = 12
MAX_COMPONENTS = 5
LOWER = Fraction("2.9785")
UPPER = "3.62"


def occupied_lanes(word):
    """Set the low bit of every nonempty four-bit slot."""
    pairs = word | (word >> 1)
    return (pairs | (pairs >> 2)) & LANE_LOW_BITS


def matching_lanes(word, label):
    return LANE_LOW_BITS ^ occupied_lanes(word ^ (LANE_LOW_BITS * label))


def successors(word):
    """Advance two sites, in order 00, 01, 10, 11. Zero marks a refused step."""
    # A component's label is one plus its oldest slot's index.
    oldest = word & 15
    newest = word >> NEWEST_SHIFT
    tail = word >> 4
    occupied_tail = occupied_lanes(tail)
    shifted = tail - occupied_tail
    can_fill = occupied_tail.bit_count() < MAX_OCCUPIED_SLOTS
    components = (LANE_LOW_BITS ^ occupied_lanes(word ^ FIRST_SLOT_LABELS)).bit_count()

    # Only the class of the deleted slot can need a new first-slot label.
    old_members = 0
    old_label = FRONTIER_SIZE
    if oldest:
        old_members = matching_lanes(tail, 1)
        if old_members:
            first_bit = old_members & -old_members
            old_label = first_bit.bit_length() // 4 + 1
            shifted += old_label * old_members

    empty_empty = empty_full = 0
    if not oldest or old_members:
        empty_empty = shifted
        if can_fill and components < MAX_COMPONENTS:
            empty_full = shifted | (FRONTIER_SIZE << NEWEST_SHIFT)

    # An occupied even site attaches to the oldest and newest ports. If
    # they belonged to different classes, relabel both with the earlier one.
    joined_label = old_label
    if newest > 1:
        newest_label = newest - 1
        joined_label = min(old_label, newest_label)
        if oldest:
            newest_members = matching_lanes(tail, newest)
            shifted ^= (old_label ^ joined_label) * old_members
            shifted ^= (newest_label ^ joined_label) * newest_members

    full_empty = shifted if joined_label != FRONTIER_SIZE else 0
    full_full = 0
    if can_fill and (oldest or newest or components < MAX_COMPONENTS):
        full_full = shifted | (joined_label << NEWEST_SHIFT)
    return empty_empty, empty_full, full_empty, full_full


def enumerate_transfer():
    root = FRONTIER_SIZE << NEWEST_SHIFT
    states = array("Q", [0])
    transitions = [array("i", [0]) for _ in range(4)]
    slot_bits = 26
    slot_count = 1 << slot_bits
    table = array("I", [0]) * slot_count
    word_mask = (1 << 64) - 1
    assert states.itemsize == 8 and table.itemsize == transitions[0].itemsize == 4

    def vertex(word):
        if word == 0:
            return 0
        slot = ((word * 0x9E3779B97F4A7C15) & word_mask) >> (64 - slot_bits)
        while index := table[slot]:
            if states[index] == word:
                return index
            slot = (slot + 1) & (slot_count - 1)
        index = len(states)
        if index >= 3 * slot_count // 4:
            raise ValueError("state table exceeded its capacity")
        table[slot] = index
        states.append(word)
        return index

    root_index = vertex(root)
    row = 1
    while row < len(states):
        for column, word in zip(transitions, successors(states[row])):
            column.append(vertex(word))
        row += 1
    del table
    print(f"Enumerated {len(states) - 1:,} nonempty reachable states.",
          file=sys.stderr, flush=True)

    # A common permutation of rows and the stored destinations improves locality.
    keys = np.asarray(states)
    order = keys.argsort().astype(np.int32)
    rank = np.empty(len(order), dtype=np.int32)
    rank[order] = np.arange(len(order), dtype=np.int32)
    initial = start_vector(keys, order)
    for i, column in enumerate(transitions):
        transitions[i] = rank[np.asarray(column)[order]]
    return transitions, int(rank[root_index]), initial


def start_vector(keys, order):
    """A heuristic starting vector. Only the subsequent integer check is used."""
    weights = np.fromfunction(lambda sites, groups: 1.7**sites * 0.15**groups,
                              (FRONTIER_SIZE + 1,) * 2, dtype=float)
    guess = np.empty(len(keys), dtype=np.float32)
    for offset in range(0, len(keys), 262_144):
        block = slice(offset, offset + 262_144)
        words = keys[order[block]]
        sites = np.bitwise_count(occupied_lanes(words))
        groups = np.bitwise_count(LANE_LOW_BITS ^ occupied_lanes(words ^ FIRST_SLOT_LABELS))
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

    # Both limbs are signed after subtracting p*p*v. The low limb's carry
    # gives the sign of the entire integer. Each batch stays within int64.
    limb_bits = 27
    limb = 1 << limb_bits
    assert (p + q)**2 * limb < 2**62
    for offset in range(0, len(v), 262_144):
        block = slice(offset, offset + 262_144)
        source = v[block]
        low = -(p*p) * (source & (limb - 1))
        high = -(p*p) * (source >> limb_bits)
        for weight, column in zip((p*p, p*q, p*q, q*q), transitions):
            target = v[column[block]]
            low += weight * (target & (limb - 1))
            high += weight * (target >> limb_bits)
        if np.any(high + (low >> limb_bits) < 0):
            return False
    return True


def certify(transitions, root, weights, lower):
    x = np.float32(1 / lower)
    output, linear, temp = (np.empty_like(weights) for _ in range(3))
    for iteration in range(1, 601):
        np.take(weights, transitions[3], out=output, mode="clip")
        output *= x*x
        np.take(weights, transitions[2], out=linear, mode="clip")
        np.take(weights, transitions[1], out=temp, mode="clip")
        linear += temp
        linear *= x
        output += linear
        np.take(weights, transitions[0], out=temp, mode="clip")
        output += temp
        # Averaging with the old vector damps oscillating modes.
        output += weights
        output /= output[root]
        weights, output = output, weights
        if iteration % 40 == 0:
            print(f"Testing integer inequality after {iteration} iterations.",
                  file=sys.stderr, flush=True)
            if verifies(weights, transitions, root, lower):
                return
    raise ValueError("no subeigenvector passed the exact check")


def main():
    transitions, root, weights = enumerate_transfer()
    certify(transitions, root, weights, LOWER)
    print(json.dumps({"interval": [str(LOWER), UPPER]}))


if __name__ == "__main__":
    main()

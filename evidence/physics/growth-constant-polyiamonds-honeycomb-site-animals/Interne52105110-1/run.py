"""Verify a rational generating-function bound for honeycomb site animals."""

import json
from itertools import permutations


def neighbors(site):
    x, y = site
    dy = 1 if (x+y) % 2 == 0 else -1
    return {(x-1, y), (x+1, y), (x, y+dy)}


def make_rules():
    origin = (0, 0)
    ball = {origin}
    for _ in range(4):
        ball = ball | {q for p in ball for q in neighbors(p)}
    states = [((-1, 0),)]
    index = {states[0]: 0}

    def child_index(center, forbidden):
        # The child has odd parity. Inversion about the new coordinates
        # restores the upward vertical neighbor at the origin.
        local = {(center[0]-x, center[1]-y) for x,y in forbidden} & ball
        reflected = {(-x,y) for x,y in local}
        key = min(tuple(sorted(local)), tuple(sorted(reflected)))
        if key not in index:
            index[key] = len(states)
            states.append(key)
        return index[key]

    rules = []
    for state in states:
        past = set(state) | {origin}
        options = sorted(neighbors(origin) - past)
        assert len(options) <= 2
        orderings = []
        for order in permutations(options):
            linear = [child_index(c, past | set(order[:i])) for i,c in enumerate(order)]
            paired = None
            if len(order) == 2:
                a,b = order
                paired = (child_index(a, past | {b} | neighbors(b)),
                          child_index(b, past | {a} | neighbors(a)))
            orderings.append((linear, paired))
        rules.append(orderings)
    return rules


def certificate():
    # Test x=50/171. Every coordinate represents an integer divided by scale.
    rules = make_rules()
    scale = 10**9
    values = [0] * len(rules)
    for _ in range(2500):
        following = []
        for orderings in rules:
            numerators = []
            for linear, paired in orderings:
                total = scale * (scale + sum(values[i] for i in linear))
                if paired is not None:
                    a,b = paired
                    total += values[a]*values[b]
                numerators.append(total)
            # Scale x times the smallest eligible polynomial and round up.
            denom = 171 * scale
            following.append((50 * min(numerators) + denom - 1) // denom)
        if following == values:
            return
        values = following
    raise ArithmeticError("No exact supersolution was found")


if __name__ == "__main__":
    certificate()
    print(json.dumps({"interval":["2.85","171/50"]}))

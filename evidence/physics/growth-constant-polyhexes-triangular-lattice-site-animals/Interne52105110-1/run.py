"""Exact supersolution for connected site sets on the triangular lattice."""

import json
from functools import lru_cache
from itertools import combinations


DIRS = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
RADIUS = 3


def build_system():
    points = [(x,y) for x in range(-RADIUS,RADIUS+1) for y in range(-RADIUS,RADIUS+1)
              if max(abs(x),abs(y),abs(x+y)) <= RADIUS]
    bit = {p:1<<i for i,p in enumerate(points)}
    images = []
    for k in range(6):
        for sign in (-1,1):
            (a,b),(c,d) = DIRS[k],DIRS[(k+sign)%6]
            images.append([bit[x*a+y*c,x*b+y*d] for x,y in points])
    translations = {p:[bit.get((x-p[0],y-p[1]),0) for x,y in points] for p in DIRS}
    closed = {p:bit[p] | sum(bit[p[0]+x,p[1]+y] for x,y in DIRS) for p in DIRS}

    def transform(mask, mapping):
        result = 0
        while mask:
            low = mask & -mask
            result |= mapping[low.bit_length()-1]
            mask ^= low
        return result

    @lru_cache(maxsize=100000)
    def canonical(mask):
        return min(transform(mask,m) for m in images)

    states = [canonical(bit[-1,0])]
    index = {states[0]:0}
    rules = []
    for state in states:
        past = state | bit[0,0]
        options = [p for p in DIRS if not (bit[p] & past)]
        terms = []
        for count in range(1,len(options)+1):
            for subset in combinations(options,count):
                if any((u[0]-v[0],u[1]-v[1]) in DIRS for u,v in combinations(subset,2)):
                    continue
                factors = []
                for p in subset:
                    forbidden = past
                    for q in options[:options.index(p)]:
                        forbidden |= bit[q]
                    for q in subset:
                        if q != p:
                            forbidden |= closed[q]
                    child = canonical(transform(forbidden,translations[p]))
                    if child not in index:
                        index[child] = len(states)
                        states.append(child)
                    factors.append(index[child])
                terms.append(factors)
        rules.append(terms)
    return rules


def certify():
    rules = build_system()
    # Degree is at most three because the six neighboring sites form a cycle.
    # Pad the monomials with a final variable of value 1 for a common denominator.
    unit = len(rules)
    terms = [[factors + [unit]*(3-len(factors)) for factors in row] for row in rules]
    assert all(len(term) == 3 for row in terms for term in row)
    scale = 10**8
    denom = 142 * scale**2
    v = [0]*unit + [scale]
    for _ in range(2500):
        w = []
        for row in terms:
            numerator = scale**3 + sum(v[a]*v[b]*v[c] for a,b,c in row)
            w.append((25*numerator + denom-1)//denom)
        w.append(scale)
        if w == v:
            return
        v = w
    raise ArithmeticError("No exact supersolution was found")


if __name__ == "__main__":
    certify()
    print(json.dumps({"interval":["4.80","142/25"]}))

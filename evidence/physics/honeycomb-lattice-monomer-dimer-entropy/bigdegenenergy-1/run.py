#!/usr/bin/env python3
"""Exact certificate for honeycomb monomer-dimer entropy."""
import json
import sys
import time
from fractions import Fraction as F

D = 30                 # number of unrolled levels
Q = 20                 # Gaussian quadrature order
P = 1 << 64            # probability and activity fixed-point scale


def say(message):
    print(message, file=sys.stderr, flush=True)


def compile_tree(depth):
    # x is the horizontal brick coordinate, y is the vertical coordinate.
    # At depth d the current vertex has parity d modulo 2. Relative to
    # that vertex, record deleted vertices in a translated integer bit mask.
    radius = depth // 2
    stride = 2 * (radius + 1) + 1
    center = stride * ((radius + 1) // 2 + 1) + stride // 2
    root = 1 << center
    near = [[], []]
    for parity in (0, 1):
        ball = {(0, 0)}
        for _ in range(radius + 1):
            near[parity].append(sum(1 << (center + x + stride*y) for x, y in ball))
            ball |= {u for x, y in ball for u in (
                (x+1, y), (x-1, y), (x, y+1-2*((parity+x+y) & 1)))}
    options = [None]
    for r in range(1, depth+1):
        d = depth-r
        keep = near[(d+1) & 1][min(r-1, d+1)] & ~root
        options.append([(s, 1 << (center+s), keep)
                        for s in (1, -1, stride*(1-2*(d & 1)))])

    cache = [{} for _ in range(depth+1)]
    indexes = [{} for _ in range(depth+1)]
    forms = [[()]] + [[] for _ in range(depth)]

    def visit(r, mask):
        if r == 0:
            return 0
        states = cache[r]
        uid = states.get(mask)
        if uid is not None:
            return uid
        occupied = mask | root
        children = []
        for shift, bit, keep in options[r]:
            if not mask & bit:
                translated = (occupied >> shift) if shift > 0 else (occupied << -shift)
                children.append(visit(r-1, translated & keep))
        children.sort()
        key = tuple(children)
        names = indexes[r]
        uid = names.get(key)
        if uid is None:
            uid = len(forms[r])
            forms[r].append(key)
            names[key] = uid
        states[mask] = uid
        return uid

    uid = visit(depth, 0)
    say(f'Tree: {sum(map(len, cache)):,} mask states, {sum(map(len, forms)):,} subtree types')
    cache.clear()
    indexes.clear()
    return forms, uid


def mul(a, b):
    values = [x*y for x in a for y in b]
    return min(values), max(values)


def polynomial(coeffs, x):
    y = F(0)
    for a in reversed(coeffs):
        y = y*x + a
    return y


def interval_polynomial(coeffs, x):
    y = (F(0), F(0))
    for a in reversed(coeffs):
        lo, hi = mul(y, x)
        y = lo+a, hi+a
    return y


def gauss(order):
    # Legendre recurrence, coefficients stored in ascending order.
    prev, cur = [F(1)], [F(0), F(1)]
    for k in range(1, order):
        nxt = [F(0)] + [v*F(2*k+1, k+1) for v in cur]
        for j, v in enumerate(prev):
            nxt[j] -= v*F(k, k+1)
        prev, cur = cur, nxt
    derivative = [k*cur[k] for k in range(1, order+1)]
    grid = 256
    brackets = []
    a = F(-1)
    fa = polynomial(cur, a)
    for i in range(-grid+1, grid+1):
        b = F(i, grid)
        fb = polynomial(cur, b)
        assert fa and fb
        if fa*fb < 0:
            brackets.append((a, b, fa))
        a, fa = b, fb
    assert len(brackets) == order  # degree order: one root per bracket
    result = []
    for a, b, fa in brackets:
        for _ in range(80):
            mid = (a+b)/2
            fm = polynomial(cur, mid)
            if fm == 0:
                a = b = mid
                break
            if fa*fm < 0:
                b = mid
            else:
                a, fa = mid, fm
        x = (a, b)
        x2 = mul(x, x)
        dx = interval_polynomial(derivative, x)
        den = mul((1-x2[1], 1-x2[0]), mul(dx, dx))
        assert den[0] > 0
        # Mapped from [-1,1] to [0,1]: the factor 2 in the weight cancels.
        weight = (1/den[1], 1/den[0])
        tlo = P*(1+a)/2
        thi = P*(1+b)/2
        tl = tlo.numerator // tlo.denominator
        tu = -((-thi.numerator) // thi.denominator)
        assert 0 < tl <= tu < P
        result.append((tl, tu, weight))
    assert sum(w[0] for _, _, w in result) <= 1 <= sum(w[1] for _, _, w in result)
    return result


def occupation(forms, uid, tl, tu):
    lo, hi = [0], [P]
    sq, cube = P*P, P*P*P
    for layer in forms[1:]:
        newlo, newhi = [], []
        for c in layer:
            if not c:
                newlo.append(P)
                newhi.append(P)
                continue
            a, b = lo[c[0]], hi[c[0]]
            if len(c) > 1:
                a += lo[c[1]]
                b += hi[c[1]]
                if len(c) > 2:
                    assert len(c) == 3
                    a += lo[c[2]]
                    b += hi[c[2]]
            newlo.append(cube // (sq+tu*b))
            newhi.append(-(-cube // (sq+tl*a)))
        lo, hi = newlo, newhi
    assert 0 <= lo[uid] <= hi[uid] <= P
    return F(P-hi[uid], 2*tu), F(P-lo[uid], 2*tl)


def main():
    start = time.monotonic()
    say(f'Isolating {Q} Legendre roots with rational arithmetic')
    nodes = gauss(Q)
    say(f'Constructing depth-{D} truncated self-avoiding-path tree')
    forms, uid = compile_tree(D)
    lo = hi = F(0)
    for i, (tl, tu, (wl, wu)) in enumerate(nodes, 1):
        a, b = occupation(forms, uid, tl, tu)
        lo += wl*a
        hi += wu*b
        say(f'Certified node {i}/{Q}; elapsed {time.monotonic()-start:.1f}s')
    error = F(32, 3*(1 << (2*Q)))
    lo -= error
    hi += error
    scale = 10**16
    lo, hi = lo*scale, hi*scale
    lower = lo.numerator // lo.denominator
    upper = -(-hi.numerator // hi.denominator)
    assert lower < upper
    assert F(lower, scale) > F('0.58170036482')
    assert F(upper, scale) < F('0.58170036794')
    print(json.dumps({'interval': [f'{lower}/{scale}', f'{upper}/{scale}']}))


if __name__ == '__main__':
    main()

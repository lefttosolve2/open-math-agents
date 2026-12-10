"""Exact cell comparison with no truncation of the lifted path lengths.

The triangle cell and orbit transport are based on laurilehtinen's
open-math-agents PR #234755 (Apache-2.0). The infinite tail is summed here
by residue classes and binomial expansion.
"""

from collections import deque
from fractions import Fraction
from itertools import product
import json
from math import comb, lcm, prod


COUNTS = (3, 4, 4)
HISTOGRAMS = tuple(product(*(range(n + 1) for n in COUNTS)))
CONNECTIONS = (((0,), (1,), (2,)), ((0,), (1, 2)), ((0, 1), (2,)),
               ((0, 2), (1,)), ((0, 1, 2),))
PHYSICAL = Fraction(117863318571, 200000000000)
TRIANGULAR = Fraction(589318551663, 1000000000000)


def reflected(orbit):
    return tuple(sorted((a, b, d, c) for a, b, c, d in orbit))


def orbit(components, entry_open, histogram):
    groups = []
    for component in components:
        block = (int(entry_open and 0 in component),
                 *(histogram[i] if i in component else 0 for i in range(3)))
        if sum(block) > 1:
            groups.append(block)
    blocks = tuple(sorted(groups))
    return min(blocks, reflected(blocks))


def can_coarsen(source, target):
    if not source:
        return True
    first, *rest = source
    for i, capacity in enumerate(target):
        if all(a <= b for a, b in zip(first, capacity)):
            leftover = tuple(b - a for a, b in zip(first, capacity))
            if can_coarsen(rest, target[:i] + (leftover,) + target[i + 1:]):
                return True
    return False


def order_table():
    states = sorted({orbit(c, entry, hist) for c, entry, hist in
                     product(CONNECTIONS, (0, 1), HISTOGRAMS)})
    if len(states) != 302:
        raise ArithmeticError('Unexpected number of boundary partition orbits')
    indices = {s: i for i, s in enumerate(states)}
    arcs = [(i, j) for i, source in enumerate(states) for j, target in enumerate(states)
            if i != j and (can_coarsen(source, target) or can_coarsen(reflected(source), target))]
    return indices, arcs


def histogram_mass(u, histogram):
    return prod(comb(n, k) * u**k * (1 - u)**(n - k)
                for n, k in zip(COUNTS, histogram))


def ordinary(u, indices):
    p = u * u
    q = 1 - p
    masses = (q**3, p * q**2, p * q**2, p * q**2, 3 * p**2 - 2 * p**3)
    result = [Fraction()] * len(indices)
    for hist in HISTOGRAMS:
        probability = histogram_mass(u, hist)
        for conn, mass in zip(CONNECTIONS, masses):
            for entry, entry_mass in enumerate((1 - u, u)):
                result[indices[orbit(conn, entry, hist)]] += mass * probability * entry_mass
    return result


def path_histograms(u):
    p = u * u
    q = 1 - u
    # If L+ = 3a+r and L- = 3b+s, each copy count is a+b plus
    # the base counts below. For a fixed exponent vector the residual
    # dependence on a,b is geometric, with ratio p**3 * q**sum(powers).
    residues = [(r + s, (1, (r + 2) // 3 + (s + 1) // 3,
                          (r + 1) // 3 + (s + 2) // 3))
                for r, s in product(range(3), repeat=2)]
    weights = {}
    for powers in product(*(range(n + 1) for n in COUNTS)):
        z = p**3 * q**sum(powers)
        geom = 1 / (1 - z)**2
        weights[powers] = (1 - p)**2 * sum(
            p**residue_sum * q**sum(a * b for a, b in zip(powers, base))
            * (geom - (residue_sum < 2)) for residue_sum, base in residues)

    for hist in HISTOGRAMS:
        expansion = Fraction()
        for opened_terms in product(*(range(k + 1) for k in hist)):
            powers = tuple(n - k + j for n, k, j in zip(COUNTS, hist, opened_terms))
            coefficient = (-1)**sum(opened_terms) * prod(comb(k, j) for k, j in zip(hist, opened_terms))
            expansion += coefficient * weights[powers]
        yield hist, expansion * prod(comb(n, k) for n, k in zip(COUNTS, hist))


def enhanced(u, indices):
    out = ordinary(u, indices)
    p = u * u
    connected = 3 * p**2 - 2 * p**3
    histograms = list(path_histograms(u))
    if sum(mass for _, mass in histograms) != connected or any(mass < 0 for _, mass in histograms):
        raise ArithmeticError('The exact path law is not normalized')
    for hist, mass in histograms:
        out[indices[orbit(CONNECTIONS[-1], 1, hist)]] += u * (mass - connected * histogram_mass(u, hist))
    if sum(out) != 1 or any(x < 0 for x in out):
        raise ArithmeticError('Invalid enhanced probability law')
    return out


def transport(differences, arcs):
    denominator = lcm(*(x.denominator for x in differences))
    supply = [x.numerator * (denominator // x.denominator) for x in differences]
    if sum(supply):
        raise ArithmeticError('Transport masses disagree')
    total = sum(max(x, 0) for x in supply)
    count = len(supply)
    source, sink = count, count + 1
    graph = [[] for _ in range(count + 2)]

    def add(a, b, cap):
        ge = [b, cap, len(graph[b])]
        graph[b].append([a, 0, len(graph[a])])
        graph[a].append(ge)
        return ge

    used = [(i, j, add(i, j, total)) for i, j in arcs]
    for i, difference in enumerate(supply):
        if difference > 0:
            add(source, i, difference)
        if difference < 0:
            add(i, sink, -difference)
    sent = 0
    while sent < total:
        level = [-1] * len(graph)
        level[source] = 0
        pending = deque([source])
        while pending:
            a = pending.popleft()
            for b, cap, _ in graph[a]:
                if cap and level[b] < 0:
                    level[b] = level[a] + 1
                    pending.append(b)
        if level[sink] < 0:
            return None
        cursor = [0] * len(graph)

        def push(i, amount):
            if i == sink:
                return amount
            while cursor[i] < len(graph[i]):
                e = graph[i][cursor[i]]
                j, cap, reverse = e
                if cap and level[j] == level[i] + 1:
                    step = push(j, min(amount, cap))
                    if step:
                        e[1] -= step
                        graph[j][reverse][1] += step
                        return step
                cursor[i] += 1
            return 0

        while sent < total and (amount := push(source, total - sent)):
            sent += amount
    active = 0
    for i, j, edge in used:
        flow = total - edge[1]
        if not 0 <= flow <= total:
            raise ArithmeticError('Flow outside its capacity')
        supply[i] -= flow
        supply[j] += flow
        active += bool(flow)
    if any(supply):
        raise ArithmeticError('Flow did not balance at every orbit')
    return active


def polynomial(p):
    return p**3 - 3 * p + 1


def compare(u, v, indices, arcs):
    if not 0 < u < v or not polynomial(u*u) > 0 > polynomial(v*v):
        raise ValueError('The rational arguments must bracket the triangular threshold')
    nu = ordinary(v, indices)
    mu = enhanced(u, indices)
    return transport([a - b for a, b in zip(nu, mu)], arcs)


def main():
    indices, arcs = order_table()
    active = compare(PHYSICAL, TRIANGULAR, indices, arcs)
    if active is None:
        raise ArithmeticError('Exact upward transport did not saturate')
    lower = Fraction(211, 1000)
    if lower * Fraction(47387, 10000) >= 1:
        raise ArithmeticError('The literature lower endpoint is out of range')
    print(f'Exact transport verified over {len(indices)} partition orbits with {active} used arcs.')
    print(json.dumps({'interval': ['0.211', str(PHYSICAL**2)]}))


if __name__ == '__main__':
    main()

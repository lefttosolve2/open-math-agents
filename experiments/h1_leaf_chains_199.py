"""Argmax chains for dominant leaves at z=199 and their compatibility.

Recomputes leaf_bound_deep's F(x, d, forbidden) with chain reconstruction:
F returns (bound, chain) where chain is the maximising upward sequence.
Then checks cross-supply between the two leaf chains: a node w on one chain
must not divide into +1 any node c on the other chain unless c is w's own
path child (or chains have merged into a shared suffix).
"""
import sys
from fractions import Fraction
from functools import lru_cache

sys.path.insert(0, "experiments")
from h1_forest_ceiling import feasible_parents, fixed_closure

Z = 199
FIXED = set(fixed_closure(Z))
BRANCH = 200
PMAX = 4_000_000


def feasible(qq, forbidden):
    out = []
    for p in feasible_parents(qq, FIXED, Z, PMAX, forbidden):
        out.append(p)
        if len(out) >= BRANCH:
            break
    return out


@lru_cache(maxsize=None)
def F(node, d, forbidden):
    if d == 0:
        return Fraction(node + 1, node - 1), (node,)
    parents = feasible(node, forbidden)
    if not parents:
        return Fraction(node + 1, node - 1), (node,)
    best_tail = Fraction(parents[-1] + 1, parents[-1] - 1)
    best = (Fraction(node + 1, node) * best_tail, (node,))
    for p in parents:
        sub_bound, sub_chain = F(p, d - 1, forbidden | {node})
        cand = Fraction(node + 1, node) * sub_bound
        if cand > best[0]:
            best = (cand, (node,) + sub_chain)
    return best


def chain_bound(leaf, depth=6):
    return F(leaf, depth, frozenset())


def conflicts(chain_a, chain_b):
    """Pairs (w, c) with w on one chain, c on the other, c | w+1, where c is
    not w's path-child on its own chain (shared suffix nodes excluded)."""
    out = []
    def child_of(chain, w):
        i = chain.index(w)
        return chain[i - 1] if i > 0 else None
    # shared suffix: longest common suffix
    s = 0
    while s < min(len(chain_a), len(chain_b)) and chain_a[-1 - s] == chain_b[-1 - s]:
        s += 1
    shared = set(chain_a[len(chain_a) - s:]) if s else set()
    for chain, other in ((chain_a, chain_b), (chain_b, chain_a)):
        for w in chain:
            if w in shared:
                kids = {child_of(chain, w)}
                # shared node may also supply the other chain's child at merge
                kids.add(child_of(other, w))
            else:
                kids = {child_of(chain, w)}
            for c in other:
                if c in kids or c == w:
                    continue
                if (w + 1) % c == 0:
                    out.append((w, c))
    return out, shared


if __name__ == "__main__":
    for leaf in (7, 127):
        bound, chain = chain_bound(leaf)
        print(f"leaf {leaf}: bound={float(bound):.6f} chain={chain}")
    _, ca = chain_bound(7)
    _, cb = chain_bound(127)
    conf, shared = conflicts(ca, cb)
    print("shared suffix:", sorted(shared))
    print("cross-supply conflicts:", conf)
    # joint product if compatible (shared nodes counted once, tails as in F)
    prod = Fraction(1)
    seen = set()
    for n in ca + cb:
        if n not in seen:
            prod *= Fraction(n + 1, n)
            seen.add(n)
    print(f"joint finite-chain product (tails excluded): {float(prod):.6f}")

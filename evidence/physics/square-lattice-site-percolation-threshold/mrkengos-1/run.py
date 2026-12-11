"""Certified enclosure for the site percolation threshold p_c^{site}(Z^2).

Computes a rigorous rational interval [L, U] containing p_c^{site}(Z^2)
using only exact rational arithmetic (fractions.Fraction):

1. Lower bound L (exact finite-box BK-inequality criterion):
   Let B = {(x, y) in Z^2 : |x| + |y| <= 2} (the 13-vertex L_1-ball of radius 2
   around the origin) and let dB be its outer vertex boundary (vertices y not in
   B adjacent to at least one vertex of B; |dB| = 12).
   If the origin 0 belongs to an infinite open cluster, then any simple open path
   from 0 to infinity has a first vertex y in dB; its prefix lies in B (event E_y:
   0 is connected by an open path in B to a neighbor of y in B) and its suffix
   from y to infinity is vertex-disjoint from the prefix. By the van den Berg-
   Kesten (BK) inequality for increasing events,
       theta(p) <= sum_{y in dB} P_p(E_y o {y <-> inf})
                <= theta(p) * sum_{y in dB} P_p(E_y).
   We compute Phi(p) = sum_{y in dB} P_p(E_y) exactly as a polynomial in p by
   enumerating all 2^13 = 8192 configurations of B, and verify Phi(L) < 1 in
   exact Fraction arithmetic, which forces theta(L) = 0 and hence p_c >= L.

2. Upper bound U (Peierls *-circuit union bound + FKG):
   Let q = 1 - p. If 0 is open and lies in a finite open cluster C, then the
   outer vertex boundary of C contains a simple *-connected (8-neighbor) circuit
   of closed vertices of length L >= 4 surrounding 0. Any such circuit crosses
   the positive x-axis at some (k, 0) with 1 <= k <= L (at most L choices),
   takes a first step in at most 8 directions, has at most 7 choices for each
   of the next L - 2 steps, and its final step is uniquely determined to close
   the loop (giving at most L * 8 * 7^(L - 2) circuits; in fact, fixing the
   orientation of the crossing at (k, 0) gives at most L * 7^(L - 1) circuits).
   Wait: to be 100% conservative and elementary, we use the bound
   N(L) <= L * 8 * 7^(L - 2) for all L >= 4, so
       S(q) = sum_{L >= 4} L * 8 * 7^(L - 2) * q^L
            = (8 / 49) * (7q)^4 * (4 - 21q) / (1 - 7q)^2.
   Whenever 7q < 1 and S(q) < 1, the probability that no closed *-circuit
   surrounds 0 is at least 1 - S(q) > 0. By the FKG inequality (both {0 open}
   and {no closed *-circuit surrounds 0} are increasing events),
       theta(1 - q) >= (1 - q) * (1 - S(q)) > 0,
   proving p_c^{site}(Z^2) <= 1 - q.
"""

from collections import deque
from fractions import Fraction


def compute_bk_polynomial() -> list[int]:
    """Compute exact integer coefficients c[k] of Phi(p) = sum_k c[k] p^k (1-p)^(13-k)."""
    B = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x) + abs(y) <= 2]
    B_set = set(B)
    idx = {v: i for i, v in enumerate(B)}
    origin = idx[(0, 0)]
    m = len(B)
    assert m == 13

    # Adjacency inside B
    adj = [[] for _ in range(m)]
    for i, (x, y) in enumerate(B):
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nb = (x + dx, y + dy)
            if nb in idx:
                adj[i].append(idx[nb])

    # Outer vertex boundary dB and each y's neighbors in B
    dB_neighbors: list[list[int]] = []
    seen_dB: set[tuple[int, int]] = set()
    for x, y in B:
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nb = (x + dx, y + dy)
            if nb not in B_set and nb not in seen_dB:
                seen_dB.add(nb)
                nbs_in_B = [
                    idx[(nb[0] + ex, nb[1] + ey)]
                    for ex, ey in ((1, 0), (-1, 0), (0, 1), (0, -1))
                    if (nb[0] + ex, nb[1] + ey) in idx
                ]
                dB_neighbors.append(nbs_in_B)
    assert len(dB_neighbors) == 12

    # Enumerate all 2^13 configurations of B; only configs with origin open contribute
    counts = [0] * (m + 1)
    for mask in range(1 << m):
        if not ((mask >> origin) & 1):
            continue
        # BFS from origin within open vertices of B
        reached = 1 << origin
        q = deque([origin])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if ((mask >> v) & 1) and not ((reached >> v) & 1):
                    reached |= 1 << v
                    q.append(v)
        # Count how many y in dB have at least one neighbor in `reached`
        hits = 0
        for nbs in dB_neighbors:
            if any((reached >> u) & 1 for u in nbs):
                hits += 1
        counts[mask.bit_count()] += hits

    return counts


def eval_bk_poly(counts: list[int], p: Fraction) -> Fraction:
    """Evaluate Phi(p) = sum_k counts[k] * p^k * (1 - p)^(13 - k) in exact Fraction."""
    m = len(counts) - 1
    q = Fraction(1, 1) - p
    total = Fraction(0, 1)
    for k, c in enumerate(counts):
        if c:
            total += c * (p ** k) * (q ** (m - k))
    return total


def certify_lower_bound() -> Fraction:
    """Find and certify the largest 4-decimal rational L with Phi(L) < 1."""
    counts = compute_bk_polynomial()
    lo, hi = 0, 10000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if eval_bk_poly(counts, Fraction(mid, 10000)) < 1:
            lo = mid
        else:
            hi = mid - 1
    L = Fraction(lo, 10000)
    assert eval_bk_poly(counts, L) < 1
    return L


def peierls_sum(q: Fraction) -> Fraction:
    """Exact rational sum S(q) = sum_{L >= 4} L * 8 * 7^(L-2) * q^L."""
    r = 7 * q
    assert 0 < r < 1
    return Fraction(8, 49) * (r ** 4) * (4 - 3 * r) / ((1 - r) ** 2)


def certify_upper_bound() -> Fraction:
    """Find and certify the smallest 4-decimal rational U = 1 - q with S(q) < 1."""
    lo, hi = 1, 1428  # 7 * 1428 / 10000 = 0.9996 < 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if peierls_sum(Fraction(mid, 10000)) < 1:
            lo = mid
        else:
            hi = mid - 1
    q = Fraction(lo, 10000)
    assert 7 * q < 1 and peierls_sum(q) < 1
    return Fraction(1, 1) - q


def main() -> None:
    lower = certify_lower_bound()
    upper = certify_upper_bound()
    assert lower < upper
    print(f"[{lower}, {upper}]")


if __name__ == "__main__":
    main()

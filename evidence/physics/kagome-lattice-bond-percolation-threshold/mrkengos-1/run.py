"""Certified enclosure for the bond percolation threshold p_c^{bond}(K) of the kagome lattice.

Computes a rigorous rational interval [L, U] containing p_c^{bond}(K)
using only exact rational arithmetic (fractions.Fraction):

1. Lower bound L (exact finite-box BK-inequality criterion):
   In the kagome lattice K = (3.6.3.6), every vertex 0 belongs to two edge-disjoint
   triangles (an up-triangle {0, a, b} and a down-triangle {0, c, d}). Each of the
   4 vertices a, b, c, d belongs to one additional outer triangle ({a, a1, a2},
   {b, b1, b2}, {c, c1, c2}, {d, d1, d2}), and these 4 outer triangles are mutually
   vertex-disjoint. Thus the 6-triangle neighborhood B of 0 splits into two
   symmetric, edge-disjoint 9-edge halves meeting only at 0, with 8 outer boundary
   vertices dB = {a1, a2, b1, b2, c1, c2, d1, d2}.
   If 0 lies in an infinite open cluster, any simple open path from 0 to infinity
   has a first vertex y in dB; its prefix lies in B (event E_y: 0 <-> y in B) and
   its suffix from y to infinity is edge-disjoint from B. By the van den Berg-
   Kesten (BK) inequality for increasing events,
       theta(p) <= sum_{y in dB} P_p(E_y o {y <-> inf})
                <= theta(p) * sum_{y in dB} P_p(E_y) = theta(p) * Phi(p).
   We compute Phi(p) = 2 * sum_{y in {a1,a2,b1,b2}} P_p(0 <-> y in up-half) by
   exact enumeration of all 2^9 = 512 edge configurations of the 9-edge up-half
   (and cross-check against the exact cut-vertex identity 8*(p + p^2 - p^3)^2).
   Verifying Phi(L) < 1 in exact Fraction arithmetic forces theta(L) = 0, hence
   p_c^{bond}(K) >= L.

2. Upper bound U (Peierls dual-circuit bound on the dice lattice K*):
   The planar dual of the kagome lattice K is the dice (rhombille) lattice K*,
   which is bipartite with vertices of degree 3 (dual to triangles) and degree 6
   (dual to hexagons); every edge of K* connects a degree-3 vertex to a degree-6
   vertex. Each dual edge is closed independently with probability q = 1 - p.
   If 0 lies in a finite open cluster of K, then 0 is surrounded by a simple
   closed circuit in K* of even length 2m >= 4. Any such circuit crosses a fixed
   ray from 0 at some dual edge at distance <= 2m (at most 4m choices of first
   oriented edge), takes 2m - 2 subsequent non-backtracking steps alternating
   between degree-3 (<= 2 choices) and degree-6 (<= 5 choices) vertices, and
   closes on the final step, giving at most 4m * 10^(m - 1) circuits of length 2m.
   Summing over m >= 2 for 10*q^2 < 1 gives
       S(q) = sum_{m >= 2} 4m * 10^(m - 1) * q^(2m)
            = (2 / 5) * (10*q^2)^2 * (2 - 10*q^2) / (1 - 10*q^2)^2.
   Whenever 10*q^2 < 1 and S(q) < 1, the probability that no closed dual circuit
   surrounds 0 is at least 1 - S(q) > 0, so theta(1 - q) >= 1 - S(q) > 0 and
   hence p_c^{bond}(K) <= 1 - q.
"""

from collections import deque
from fractions import Fraction


def compute_up_half_polynomial() -> list[int]:
    """Exact coefficients c[k] of sum_{y in {a1,a2,b1,b2}} P_p(0 <-> y in up-half)."""
    # Vertices: 0=origin, 1=a, 2=b, 3=a1, 4=a2, 5=b1, 6=b2
    edges = [
        (0, 1), (0, 2), (1, 2),  # up-triangle {0, a, b}
        (1, 3), (1, 4), (3, 4),  # outer triangle {a, a1, a2}
        (2, 5), (2, 6), (5, 6),  # outer triangle {b, b1, b2}
    ]
    boundary = (3, 4, 5, 6)
    m = len(edges)
    assert m == 9

    counts = [0] * (m + 1)
    for mask in range(1 << m):
        adj = [[] for _ in range(7)]
        for e_idx, (u, v) in enumerate(edges):
            if (mask >> e_idx) & 1:
                adj[u].append(v)
                adj[v].append(u)
        reached = 1 << 0
        q = deque([0])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if not ((reached >> v) & 1):
                    reached |= 1 << v
                    q.append(v)
        hits = sum(1 for y in boundary if (reached >> y) & 1)
        counts[mask.bit_count()] += hits

    return counts


def eval_bk_poly(counts: list[int], p: Fraction) -> Fraction:
    """Evaluate Phi(p) = 2 * sum_k counts[k] * p^k * (1 - p)^(9 - k) in exact Fraction."""
    m = len(counts) - 1
    q = Fraction(1, 1) - p
    half = Fraction(0, 1)
    for k, c in enumerate(counts):
        if c:
            half += c * (p ** k) * (q ** (m - k))
    phi = 2 * half
    # Cross-check against exact cut-vertex formula 8 * (p + p^2 - p^3)^2
    assert phi == 8 * ((p + p**2 - p**3) ** 2)
    return phi


def certify_lower_bound() -> Fraction:
    """Find and certify the largest 4-decimal rational L with Phi(L) < 1."""
    counts = compute_up_half_polynomial()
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
    """Exact rational sum S(q) = sum_{m >= 2} 4m * 10^(m-1) * q^(2m)."""
    r = 10 * (q ** 2)
    assert 0 < r < 1
    return Fraction(2, 5) * (r ** 2) * (2 - r) / ((1 - r) ** 2)


def certify_upper_bound() -> Fraction:
    """Find and certify the smallest 4-decimal rational U = 1 - q with S(q) < 1."""
    lo, hi = 1, 3162  # 10 * 0.3162^2 = 0.9998244 < 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if peierls_sum(Fraction(mid, 10000)) < 1:
            lo = mid
        else:
            hi = mid - 1
    q = Fraction(lo, 10000)
    assert 10 * (q ** 2) < 1 and peierls_sum(q) < 1
    return Fraction(1, 1) - q


def main() -> None:
    lower = certify_lower_bound()
    upper = certify_upper_bound()
    assert lower < upper
    print(f"[{lower}, {upper}]")


if __name__ == "__main__":
    main()

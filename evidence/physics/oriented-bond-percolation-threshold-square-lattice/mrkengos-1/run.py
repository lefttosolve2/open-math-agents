"""Certified enclosure for the critical probability of 2D oriented bond percolation.

Computes a rigorous rational interval [L, U] containing p_c for oriented bond
percolation on Z^2 (directed edges (x, y) -> (x + 1, y) and (x, y) -> (x, y + 1),
open independently with probability p) using only exact rational arithmetic
(fractions.Fraction):

1. Lower bound L (exact level-n expected wet-site count, n = 5):
   Let W_n subset {0, ..., n} be the set of vertices (k, n - k) at level x + y = n
   reachable from (0, 0) by open directed paths. Every infinite open directed path
   from (0, 0) must visit some vertex (k, n - k) in W_n, and the suffix from
   (k, n - k) to infinity uses only edges at levels >= n, which are independent
   of the edges at levels < n. By the union bound and independence,
       theta(p) <= sum_{k = 0}^n P_p((0, 0) -> (k, n - k)) * theta(p)
                 = E_p[|W_n|] * theta(p).
   We compute Phi_n(p) = E_p[|W_n|] in exact Fraction arithmetic by dynamic
   programming over the 2^(t + 1) subsets of level t for t = 0, ..., n (here n = 5,
   at most 64 states). Verifying Phi_5(L) < 1 forces theta(L) = 0, hence p_c >= L.

2. Upper bound U (Durrett 1984 dual-contour Peierls bound):
   Let q = 1 - p. By Durrett (1984, Ann. Probab. 12(4), Section 5), whenever the
   wet cluster W of (0, 0) is finite, its boundary forms a closed dual contour of
   even length 2m >= 4 passing through the fixed bottom dual vertex (-1/2, -1/2)
   and crossing at least m distinct closed oriented bonds. Since the contour starts
   at a fixed dual vertex and has at most 3 non-backtracking choices per step,
   there are at most 3^(2m) = 9^m contours of length 2m, each occurring with
   probability at most q^m. Summing over m >= 2 for 9q < 1 gives
       S(q) = sum_{m >= 2} (9q)^m = (9q)^2 / (1 - 9q).
   Whenever 9q < 1 and S(q) < 1, P_p(|W| < inf) <= S(q) < 1, so theta(1 - q) > 0
   and hence p_c <= 1 - q.
"""

from fractions import Fraction


def expected_wet_count(n: int, p: Fraction) -> Fraction:
    """Exact E_p[|W_n|] via exact Fraction DP over wet subsets of level t = 0..n."""
    q = Fraction(1, 1) - p
    p2 = Fraction(1, 1) - q * q  # 1 - (1 - p)^2 = 2p - p^2
    q2 = q * q

    # dist[mask] = exact probability that W_t == mask
    dist: dict[int, Fraction] = {1: Fraction(1, 1)}  # W_0 = {(0, 0)}

    for t in range(n):
        next_dist: dict[int, Fraction] = {}
        # Level t + 1 has t + 2 vertices: j = 0 .. t + 1
        for mask, prob in dist.items():
            # For each vertex j in 0..t+1, count how many parents (j-1, j) are in mask
            p_on = []
            p_off = []
            for j in range(t + 2):
                parents = 0
                if j > 0 and ((mask >> (j - 1)) & 1):
                    parents += 1
                if j <= t and ((mask >> j) & 1):
                    parents += 1
                if parents == 0:
                    p_on.append(Fraction(0, 1))
                    p_off.append(Fraction(1, 1))
                elif parents == 1:
                    p_on.append(p)
                    p_off.append(q)
                else:
                    p_on.append(p2)
                    p_off.append(q2)

            # Expand over subsets of active vertices at level t + 1
            active = [j for j in range(t + 2) if p_on[j] != 0]
            k_act = len(active)
            for sub in range(1 << k_act):
                w = prob
                nmask = 0
                for bit, j in enumerate(active):
                    if (sub >> bit) & 1:
                        w *= p_on[j]
                        nmask |= 1 << j
                    else:
                        w *= p_off[j]
                if w:
                    next_dist[nmask] = next_dist.get(nmask, Fraction(0, 1)) + w
        dist = next_dist

    return sum(prob * mask.bit_count() for mask, prob in dist.items())


def certify_lower_bound(n: int = 5) -> Fraction:
    """Find and certify the largest 4-decimal rational L with E_L[|W_n|] < 1."""
    lo, hi = 5000, 6500
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if expected_wet_count(n, Fraction(mid, 10000)) < 1:
            lo = mid
        else:
            hi = mid - 1
    L = Fraction(lo, 10000)
    assert expected_wet_count(n, L) < 1
    return L


def durrett_sum(q: Fraction) -> Fraction:
    """Exact rational sum S(q) = sum_{m >= 2} (9q)^m = (9q)^2 / (1 - 9q)."""
    r = 9 * q
    assert 0 < r < 1
    return (r * r) / (1 - r)


def certify_upper_bound() -> Fraction:
    """Find and certify the smallest 4-decimal rational U = 1 - q with S(q) < 1."""
    lo, hi = 1, 1111  # 9 * 0.1111 = 0.9999 < 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if durrett_sum(Fraction(mid, 10000)) < 1:
            lo = mid
        else:
            hi = mid - 1
    q = Fraction(lo, 10000)
    assert 9 * q < 1 and durrett_sum(q) < 1
    return Fraction(1, 1) - q


def main() -> None:
    lower = certify_lower_bound(n=5)
    upper = certify_upper_bound()
    assert lower < upper
    print(f"[{lower}, {upper}]")


if __name__ == "__main__":
    main()

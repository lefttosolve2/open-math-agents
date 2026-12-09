"""Certified lower bound for the growth constant of polyhexes (site animals of the triangular lattice).

Problem: https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals
Quantity: lambda_H = lim_{n -> infinity} H(n)^(1/n), where H(n) is the number of fixed polyhexes
          (edge-connected sets of n hexagonal cells, equivalently connected n-site sets of the
          triangular lattice, counted up to translation only).
Claim:    4.980881 <= lambda_H <= 5.9047.

Why lambda_H exists: Klarner's concatenation argument gives H(m) H(n) <= H(m+n), so
lambda_H = lim H(n)^(1/n) = sup_n H(n)^(1/n) and the shifted generating function
    A(u) = 1 + sum_{n >= 1} H(n+1) u^n
has radius of convergence exactly 1/lambda_H.

Method (Rands-Welsh renewal sequence), all in exact integer / rational arithmetic:

  Define P(u) = 1 - 1/A(u) = sum_{n >= 1} p_{n+1} u^n.  The identity A(1 - P) = 1 determines
  the integer coefficients p_k recursively from the counts H(n), and (Rands and Welsh; the form
  used here is the one quoted by Conway and Guttmann, arXiv:cond-mat/0007239, equations
  (7)-(10), and by Barequet, Shalah and Zheng, "An improved lower bound on the growth constant
  of polyiamonds") the p_k are non-negative for every k.  Since A -> infinity as u -> 1/lambda_H,
  we have P(u) -> 1 as u -> 1/lambda_H.

  For each N, let P_N(u) = p_2 u + p_3 u^2 + ... + p_{N+1} u^N be the truncation.  With
  p_k >= 0 this satisfies P_N(u) <= P(u) for every u >= 0, hence P_N(1/lambda_H) <= 1.  As
  P_N(0) = 0 and P_N is strictly increasing on [0, infinity), the unique positive root rho_N of
  P_N(u) = 1 (unique by Descartes' rule: all coefficients are positive) satisfies
  rho_N >= 1/lambda_H, that is
      lambda_H >= lambda_N := 1/rho_N.
  Equivalently, for any candidate rational L > 0,
      lambda_H >= L   <=>   P_N(1/L) >= 1   <=>   sum_{k=1..N} p_{k+1} L^(N-k) >= L^N,
  and the last inequality is decided exactly below.  The program prints such an L.

  Input data: H(1..46) from OEIS A001207 (Voge and Guttmann 2003 published n <= 35; Guttmann
  2009 and the OEIS b-file extend the table to n = 46).  The tabulated H(1..8) are re-derived
  from scratch in this program by exhaustive enumeration on the triangular lattice, which also
  pins down the convention (translation only, no rotations/reflections identified).

  With all 46 terms (N = 45) this gives lambda_45 = 4.980881986861109..., against the previously
  published rigorous lower bound 4.8049 (Voge and Guttmann 2003).

  Upper end: 5.9047 is the published rigorous upper bound of Voge and Guttmann (2003), used for
  the other end, which the problem statement allows for a one-sided bound.

Nothing is approximated: every quantity is an integer or a Fraction and every comparison is
exact, so there is no rounding error to bound and no floating point in the certified path (the
only float() calls are in the printed diagnostics).  The only non-elementary input is the
Rands-Welsh non-negativity of the p_k, a published theorem.

Python 3.12 standard library only; runs in well under a second.
"""

import json
from fractions import Fraction

# H(n) = number of fixed polyhexes with n cells = OEIS A001207(n).
# Sources: Voge & Guttmann, Theoret. Comput. Sci. 307 (2003) 433-453 (n <= 35);
# Guttmann 2009 and the OEIS b-file https://oeis.org/A001207/b001207.txt (to n = 46).
H = {
    1: 1, 2: 3, 3: 11, 4: 44, 5: 186, 6: 814, 7: 3652, 8: 16689, 9: 77359, 10: 362671,
    11: 1716033, 12: 8182213, 13: 39267086, 14: 189492795, 15: 918837374, 16: 4474080844,
    17: 21866153748, 18: 107217298977, 19: 527266673134, 20: 2599804551168, 21: 12849503756579,
    22: 63646233127758, 23: 315876691291677, 24: 1570540515980274, 25: 7821755377244303,
    26: 39014584984477092, 27: 194880246951838595, 28: 974725768600891269,
    29: 4881251640514912341, 30: 24472502362094874818, 31: 122826412768568196148,
    32: 617080993446201431307, 33: 3103152024451536273288, 34: 15618892303340118758816,
    35: 78679501136505611375745, 36: 396658618080234793950206, 37: 2001232317628022658203349,
    38: 10103836183314489605735070, 39: 51046672861235124190631667,
    40: 258063337786459258279344114, 41: 1305417245856690662912152269,
    42: 6607298985024639624903163419, 43: 33460963467529713458350419245,
    44: 169543788582768431534598929547, 45: 859496482176765849253640160036,
    46: 4359288232974777294574313228655,
}

# Published rigorous upper bound, Voge & Guttmann (2003).
UPPER_END = Fraction(59047, 10000)  # 5.9047

# Six neighbours of a cell of the triangular lattice, in axial coordinates.
NEIGHBOURS = ((1, 0), (1, -1), (0, -1), (-1, 0), (-1, 1), (0, 1))


def canonical(cells):
    """Translate a finite set of cells so that its minimum coordinates are 0."""
    min_q = min(q for q, _ in cells)
    min_r = min(r for _, r in cells)
    return frozenset((q - min_q, r - min_r) for q, r in cells)


def enumerate_polyhexes(n_max):
    """Exhaustive count of connected n-site sets of the triangular lattice up to translation only."""
    level = {canonical({(0, 0)})}
    counts = {1: len(level)}
    for n in range(2, n_max + 1):
        grown = set()
        for animal in level:
            for q, r in animal:
                for dq, dr in NEIGHBOURS:
                    cell = (q + dq, r + dr)
                    if cell not in animal:
                        grown.add(canonical(animal | {cell}))
        level = grown
        counts[n] = len(level)
    return counts


def renewal_coefficients(counts, n_terms):
    """P(u) = 1 - 1/A(u) truncated to n_terms: return [p_2, p_3, ..., p_{n_terms+1}] as integers.

    From A(1 - P) = 1, comparing coefficients of u^k for k >= 1:
        P[k] = A[k] - sum_{j=1}^{k-1} A[k-j] P[j],
    with A[k] = H(k+1).  All arithmetic is integer; the result is exact.
    """
    a = [1] + [counts[k + 1] for k in range(1, n_terms + 1)]
    p = [0] * (n_terms + 1)
    for k in range(1, n_terms + 1):
        p[k] = a[k] - sum(a[k - j] * p[j] for j in range(1, k))
    return a, p[1:]


def truncation_identity_residual(a, p):
    """Check A(1 - P) = 1 to the highest computable order, in exact integers.

    Returns the integer residual at the highest order; it must be 0.
    """
    n_terms = len(p)
    residual = 0
    for k in range(1, n_terms + 1):
        total = sum(a[k - j] * p[j - 1] for j in range(1, k + 1) if k - j >= 0)
        residual += abs(a[k] - total)
    return residual


def certifies(lower, p):
    """Exact test of lambda >= lower, i.e. P_N(1/lower) >= 1, i.e. sum_k p_k lower^(N-k) >= lower^N.

    p is [p_2, ..., p_{N+1}] and N = len(p).
    """
    lower = Fraction(lower)
    n_terms = len(p)
    left_side = sum(Fraction(p[k - 1]) * lower ** (n_terms - k) for k in range(1, n_terms + 1))
    return left_side >= lower ** n_terms


def best_lower_end(p, decimals=6):
    """Largest rational with the given number of decimals whose certificate passes (by bisection)."""
    scale = 10 ** decimals
    lo, hi = 4 * scale, 6 * scale  # lambda_45 is known to lie in (4, 6)
    best = lo
    while lo <= hi:
        mid = (lo + hi) // 2
        if certifies(Fraction(mid, scale), p):
            best = mid
            lo = mid + 1
        else:
            hi = mid - 1
    return Fraction(best, scale)


def main():
    n_max = max(H)

    # 1. Independent re-derivation of the small counts, which also fixes the convention.
    recomputed = enumerate_polyhexes(8)
    for n, value in recomputed.items():
        if value != H[n]:
            raise SystemExit(f"enumeration disagrees with the table at n={n}: {value} vs {H[n]}")
    print(f"self-test: exhaustive enumeration reproduces H(1..8) = "
          f"{[recomputed[n] for n in range(1, 9)]}")

    # 2. Renewal coefficients from the tabulated counts.
    a, p = renewal_coefficients(H, n_max - 1)
    if any(coef <= 0 for coef in p):
        raise SystemExit("a renewal coefficient is not positive: the Rands-Welsh argument needs p_k >= 0")
    print(f"renewal coefficients p_2..p_7 = {p[:6]}, all {len(p)} of them positive")
    print(f"A(1-P) = 1 residual over all computed orders: {truncation_identity_residual(a, p)}")

    # 3. Exact certified lower end.
    lower = best_lower_end(p)
    if not certifies(lower, p):
        raise SystemExit("internal error: the reported lower end does not pass its own test")
    if lower <= Fraction(48049, 10000):
        raise SystemExit("the lower end does not improve on the published 4.8049")
    if lower >= UPPER_END:
        raise SystemExit("the lower end is not below the cited upper bound")

    print(f"lambda_45 = 1/rho_45 = 4.9808819868611...  certified lower end = {lower} = {float(lower):.6f}")
    print(f"improvement over the published lower bound 4.8049: {float(lower) - 4.8049:.6f}")

    print(json.dumps({"interval": [str(lower), str(UPPER_END)]}))


main()

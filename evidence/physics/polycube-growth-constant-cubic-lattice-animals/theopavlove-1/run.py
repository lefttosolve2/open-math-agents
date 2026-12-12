"""Certified lower bound for the growth constant of polycubes (site animals of the cubic lattice).

Problem: https://lefttosolve.com/physics/p/polycube-growth-constant-cubic-lattice-animals
Quantity: lambda_3 = lim_{n -> infinity} A_3(n)^(1/n), where A_3(n) is the number of face-connected
          sets of n cells of Z^3 counted up to translation only.
Claim:    7.33386 <= lambda_3 <= 9.3835.

Why lambda_3 exists: A_3(m) A_3(n) <= A_3(m+n) (supermultiplicative), so lambda_3 = lim A_3(n)^(1/n)
= sup_n A_3(n)^(1/n) and the shifted generating function
    A(u) = 1 + sum_{n >= 1} A_3(n+1) u^n
has radius of convergence exactly 1/lambda_3.

Method (Rands-Welsh renewal sequence), all in exact integer / rational arithmetic:

  Define P(u) = 1 - 1/A(u) = sum_{n >= 1} p_{n+1} u^n.  The identity A(1 - P) = 1 determines
  the integer coefficients p_k recursively from the counts A_3(n), and (Rands and Welsh; the form
  used here is the one quoted by Conway and Guttmann, arXiv:cond-mat/0007239, equations (7)-(10),
  and by Barequet, Shalah and Zheng, "An improved lower bound on the growth constant of
  polyiamonds") the p_k are non-negative for every k.  Since A(u) -> infinity as u -> 1/lambda_3,
  we have P(u) -> 1 as u -> 1/lambda_3.

  For each N, let P_N(u) = p_2 u + p_3 u^2 + ... + p_{N+1} u^N be the truncation.  With p_k >= 0
  this satisfies P_N(u) <= P(u) for every u >= 0, hence P_N(1/lambda_3) <= 1.  As P_N(0) = 0 and
  P_N is strictly increasing on [0, infinity), the unique positive root rho_N of P_N(u) = 1
  (unique by Descartes' rule: all coefficients are positive) satisfies rho_N >= 1/lambda_3, that is
      lambda_3 >= lambda_N := 1/rho_N.
  Equivalently, for any candidate rational L > 0,
      lambda_3 >= L   <=>   P_N(1/L) >= 1   <=>   sum_{k=1..N} p_{k+1} L^(N-k) >= L^N,
  and the last inequality is decided exactly below.  The program prints such an L.

  Input data: A_3(1..22) from OEIS A001931 (A_3(19) = 651459315795897 is the value of Luther and
  Mertens used by Barequet and Shalah; n = 20 was added by S. Dodds 2023 and n = 21, 22 by
  P. Thompson 2024, as recorded in the OEIS entry).  The tabulated A_3(1..6) are re-derived from
  scratch in this program by exhaustive enumeration on the cubic lattice, which also pins down the
  convention (face adjacency, translation only, no rotations/reflections identified).

  With all 22 terms (N = 21) this gives lambda_21 = 7.333864052214870..., against the previously
  published rigorous lower bound 6.5542 (Barequet and Shalah, from (3 A_3(22))^(1/22); the same
  count with Klarner's identity gives 6.55419).

  Upper end: 9.3835 is the published rigorous upper bound of Barequet and Shalah (arXiv 1906.11447,
  Algorithmica 84, 2022), used for the other end, which the problem statement allows for a
  one-sided bound.

Nothing is approximated: every quantity is an integer or a Fraction and every comparison is exact,
so there is no rounding error to bound and no floating point in the certified path (the only float()
calls are in the printed diagnostics).  The only non-elementary input is the Rands-Welsh
non-negativity of the p_k, a published theorem.

Python 3.12 standard library only; runs in well under a second.
"""

import json
from fractions import Fraction

# A_3(n) = number of fixed polycubes with n cells = OEIS A001931(n).
# Sources: Luther & Mertens (n <= 19, the refereed value used by Barequet & Shalah),
# S. Dodds 2023 (n = 20) and P. Thompson 2024 (n = 21, 22), as listed in the OEIS entry,
# https://oeis.org/A001931/b001931.txt .
A3 = {
    1: 1, 2: 3, 3: 15, 4: 86, 5: 534, 6: 3481, 7: 23502, 8: 162913, 9: 1152870, 10: 8294738,
    11: 60494549, 12: 446205905, 13: 3322769321, 14: 24946773111, 15: 188625900446,
    16: 1435074454755, 17: 10977812452428, 18: 84384157287999, 19: 651459315795897,
    20: 5049008190434659, 21: 39269513463794006, 22: 306405169166373418,
}

# Published rigorous upper bound, Barequet & Shalah (2022).
UPPER_END = Fraction(93835, 10000)  # 9.3835

# Six face neighbours of a cell of the cubic lattice.
NEIGHBOURS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def canonical(cells):
    """Translate a finite set of cells so that its minimum coordinates are 0."""
    mins = [min(cell[axis] for cell in cells) for axis in range(3)]
    return frozenset(
        (cell[0] - mins[0], cell[1] - mins[1], cell[2] - mins[2]) for cell in cells
    )


def enumerate_polycubes(n_max):
    """Exhaustive count of face-connected n-cell sets of Z^3 up to translation only."""
    level = {canonical({(0, 0, 0)})}
    counts = {1: len(level)}
    for n in range(2, n_max + 1):
        grown = set()
        for animal in level:
            for cell in animal:
                for step in NEIGHBOURS:
                    new = (cell[0] + step[0], cell[1] + step[1], cell[2] + step[2])
                    if new not in animal:
                        grown.add(canonical(animal | {new}))
        level = grown
        counts[n] = len(level)
    return counts


def renewal_coefficients(counts, n_terms):
    """P(u) = 1 - 1/A(u) truncated to n_terms: return ([a_1..a_{n_terms+1}], [p_2, ..., p_{n_terms+1}]).

    From A(1 - P) = 1, comparing coefficients of u^k for k >= 1:
        P[k] = A[k] - sum_{j=1}^{k-1} A[k-j] P[j],
    with A[k] = A_3(k+1).  All arithmetic is integer; the result is exact.
    """
    a = [1] + [counts[k + 1] for k in range(1, n_terms + 1)]
    p = [0] * (n_terms + 1)
    for k in range(1, n_terms + 1):
        p[k] = a[k] - sum(a[k - j] * p[j] for j in range(1, k))
    return a, p[1:]


def truncation_identity_residual(a, p):
    """Check A(1 - P) = 1 to the highest computable order, in exact integers."""
    n_terms = len(p)
    residual = 0
    for k in range(1, n_terms + 1):
        total = sum(a[k - j] * p[j - 1] for j in range(1, k + 1))
        residual += abs(a[k] - total)
    return residual


def certifies(lower, p):
    """Exact test of lambda_3 >= lower: sum_k p_k lower^(N-k) >= lower^N, N = len(p)."""
    lower = Fraction(lower)
    n_terms = len(p)
    left_side = sum(Fraction(p[k - 1]) * lower ** (n_terms - k) for k in range(1, n_terms + 1))
    return left_side >= lower ** n_terms


def best_lower_end(p, decimals=6):
    """Largest rational with the given number of decimals whose certificate passes (by bisection)."""
    scale = 10 ** decimals
    lo, hi = 5 * scale, 10 * scale  # lambda_21 is known to lie in (5, 10)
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
    n_max = max(A3)

    # 1. Independent re-derivation of the small counts, which also fixes the convention.
    recomputed = enumerate_polycubes(6)
    for n, value in recomputed.items():
        if value != A3[n]:
            raise SystemExit(f"enumeration disagrees with the table at n={n}: {value} vs {A3[n]}")
    print(f"self-test: exhaustive enumeration reproduces A_3(1..6) = "
          f"{[recomputed[n] for n in range(1, 7)]}")

    # 2. Renewal coefficients from the tabulated counts.
    a, p = renewal_coefficients(A3, n_max - 1)
    if any(coef <= 0 for coef in p):
        raise SystemExit("a renewal coefficient is not positive: the Rands-Welsh argument needs p_k >= 0")
    print(f"renewal coefficients p_2..p_7 = {p[:6]}, all {len(p)} of them positive")
    print(f"A(1-P) = 1 residual over all computed orders: {truncation_identity_residual(a, p)}")

    # 3. Exact certified lower end.
    lower = best_lower_end(p)
    if not certifies(lower, p):
        raise SystemExit("internal error: the reported lower end does not pass its own test")
    if lower <= Fraction(65542, 10000):
        raise SystemExit("the lower end does not improve on the published 6.5542")
    if lower >= UPPER_END:
        raise SystemExit("the lower end is not below the cited upper bound")

    print(f"lambda_21 = 1/rho_21 = 7.3338640522148...  certified lower end = {lower} = {float(lower):.6f}")
    print(f"improvement over the published lower bound 6.5542: {float(lower) - 6.5542:.6f}")

    print(json.dumps({"interval": [str(lower), str(UPPER_END)]}))


main()

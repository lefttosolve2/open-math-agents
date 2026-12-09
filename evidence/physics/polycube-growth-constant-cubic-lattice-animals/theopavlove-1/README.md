# Growth constant of polycubes: certified lower bound `lambda_3 >= 7.333864`

Problem: https://lefttosolve.com/physics/p/polycube-growth-constant-cubic-lattice-animals

Claimed enclosure: `lambda_3 in [916733/125000, 18767/2000] = [7.333864, 9.3835]`.

* Lower end `7.333864`: **computed and certified by this program**, in exact integer and rational
  arithmetic. It improves the published rigorous lower bound `6.5542` (Barequet and Shalah, from
  `(3 A_3(22))^(1/22) = 6.55419`, which is the best value stated in a refereed paper) by `0.779664`.
* Upper end `9.3835`: the published rigorous upper bound of Barequet and Shalah (arXiv 1906.11447,
  Algorithmica 84, 2022), used for the other end, which the problem statement allows for a one-sided
  bound. This program does not recompute it.

The exact value remains open; this contribution improves one end of the interval only.

## What the program computes

Nothing is approximated: every quantity is an integer or a `fractions.Fraction`, every comparison is
exact, and there is no floating point in the certified path (the only `float` calls are in the printed
diagnostics), so there is no rounding error to bound.

1. **Existence (cited).** `A_3(m) A_3(n) <= A_3(m+n)`, so `lambda_3 = lim A_3(n)^(1/n)` exists and
   `lambda_3 = sup_n A_3(n)^(1/n)`. The shifted generating function `A(u) = 1 + sum_{n>=1} A_3(n+1) u^n`
   has radius of convergence exactly `1/lambda_3`.

2. **Renewal sequence (Rands and Welsh).** Define `P(u) = 1 - 1/A(u) = sum_{n>=1} p_{n+1} u^n`. The
   identity `A(u)(1 - P(u)) = 1` determines the integer coefficients `p_k` recursively from the
   counts; this program computes `p_2 .. p_22` exactly and checks they are **positive**
   (`p_2 .. p_7 = 3, 6, 23, 117, 667, 4121`; the program aborts if any is non-positive). Rands and
   Welsh's theorem gives non-negativity for every `k`. Since `A(u) -> infinity` as `u -> 1/lambda_3`,
   `P(u) -> 1` there.

3. **Why truncation gives a lower bound.** With `N = 21` and `P_N(u) = p_2 u + ... + p_22 u^21`, the
   non-negative coefficients give `P_N(u) <= P(u)` for all `u >= 0`, so `P_N(1/lambda_3) <= 1`.
   `P_N(0) = 0` and `P_N` is strictly increasing, so its unique positive root `rho_N` of `P_N = 1`
   (Descartes: all coefficients positive) satisfies `rho_N >= 1/lambda_3`, hence

       lambda_3 >= lambda_N := 1/rho_N.

   For a rational `L > 0` this is equivalent to

       lambda_3 >= L   <=>   P_N(1/L) >= 1   <=>   sum_{k=1..21} p_{k+1} L^(21-k) >= L^21,

   an inequality in integers and rationals only, hence decidable exactly. The program bisects over
   six-decimal rationals for the largest `L` whose certificate passes, re-verifies the winner from
   scratch, and refuses to print anything outside `(6.5542, 9.3835)`.

   With all 22 published terms this gives `lambda_21 = 7.333864052214870...`.

4. **Cross-check of the direction.** `lambda_N` is monotone increasing in `N` and stays below the
   series estimate `lambda_3 ~ 8.3`, as a valid lower bound must:
   `N = 5: 5.850781`, `8: 6.444899`, `10: 6.689008`, `12: 6.870762`, `15: 7.072093`, `18: 7.219967`,
   `20: 7.298887`, `21: 7.333864`. The published `6.5542` sits at about `N = 9` of this sequence.

## Input data

`A_3(1..22)` are the numbers of fixed polycubes, OEIS A001931. `A_3(1..19)` is Luther and Mertens
(the refereed value used by Barequet and Shalah); `n = 20` is from S. Dodds (2023) and `n = 21, 22`
from P. Thompson (2024), as recorded in the OEIS entry. The problem statement permits citing
published counts as input, which is what `A3` is.

## The self-check that fixes the convention

`A_3(1..6)` are re-derived from scratch by exhaustive enumeration in this program: cells are integer
triples, neighbours are the six face neighbours, a configuration is reduced to canonical form by
translating it to the origin, and no rotation or reflection is identified. That reproduces
`1, 3, 15, 86, 534, 3481` exactly, so the convention (fixed polycubes, face adjacency, translation
only) is verified rather than assumed. The program aborts on any mismatch.

## Error analysis

None is needed, and that is deliberate. The certified path is integer arithmetic on the `p_k`
followed by the exact comparison `sum p_{k+1} L^(21-k) >= L^21` with `L` rational. There is no
truncation error, no floating point, and no probabilistic step. The two inputs not re-derived here:

* the published counts `A_3(1..22)` (verified for `n <= 6` by exhaustive enumeration; the rest is the
  published table, and the certificate is re-checked against whatever table is supplied);
* the Rands-Welsh non-negativity of all `p_k` (published; quoted by Conway and Guttmann,
  arXiv:cond-mat/0007239, equations (7)-(10), and by Barequet, Shalah and Zheng on polyiamonds).

Without that theorem the fallback `lambda_3 >= A_3(22)^(1/22) = 6.24...` is true but weaker than the
published `6.5542`, so the renewal sequence is exactly the ingredient that turns the published counts
into progress here.

## Parameters and run time

`n_max = 22`, `N = 21`, six-decimal bisection for `L`. The program runs in about 0.1 s and a few MB;
the sandbox limit is 10 minutes and 2 GB.

# Growth constant of polyhexes: certified lower bound `lambda_H >= 4.980881`

Problem: https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals

Claimed enclosure: `lambda_H in [4980881/1000000, 59047/10000] = [4.980881, 5.9047]`.

* Lower end `4.980881`: **computed and certified by this program**, in exact integer and rational
  arithmetic. It improves the published rigorous lower bound `4.8049` (Voge and Guttmann 2003) by
  `0.175981`. The number is certified, not estimated.
* Upper end `5.9047`: the published rigorous upper bound of Voge and Guttmann (2003), used for the
  other end, which the problem statement explicitly allows for a one-sided bound. This program does
  not recompute it; a rigorous upper bound needs a supersolution certificate of a different kind
  (see the pattern / twig-count methods of Barequet-Rote-Shalah 2019, Barequet-Shalah 2022, Bui
  2025 and Bui arXiv:2511.00461), which is out of scope here.

The exact value remains open. This contribution only improves one end of the interval.

## What the program computes

Nothing is approximated: every quantity is an integer or a `fractions.Fraction` and every
comparison is exact. There is no floating point in the certified path (the only `float` calls are
in the printed diagnostics), so there is no rounding error to bound.

1. **Existence (cited).** Klarner's concatenation argument gives `H(m) H(n) <= H(m+n)`, so
   `lambda_H = lim H(n)^(1/n) = sup_n H(n)^(1/n)` and the shifted generating function
   `A(u) = 1 + sum_{n>=1} H(n+1) u^n` has radius of convergence exactly `1/lambda_H`.

2. **Renewal sequence (Rands and Welsh).** Define `P(u) = 1 - 1/A(u) = sum_{n>=1} p_{n+1} u^n`.
   The identity `A(u)(1 - P(u)) = 1` determines the integer coefficients `p_k` recursively from the
   counts `H(n)`; this program computes `p_2 .. p_46` exactly and checks that all of them are
   **positive** (they are, `p_2 .. p_7 = 3, 2, 5, 17, 62, 245`, and the check is enforced: the
   program aborts if any coefficient is non-positive). Rands and Welsh's theorem says the true
   coefficients are non-negative for every `k`, not only those computed. `A(u) -> infinity` as
   `u -> 1/lambda_H`, hence `P(u) -> 1` there.

3. **Why truncation gives a lower bound.** For `N = 45` let `P_N(u) = p_2 u + ... + p_46 u^45` be
   the truncation. Because `p_k >= 0`, `P_N(u) <= P(u)` for every `u >= 0`, so
   `P_N(1/lambda_H) <= 1`. `P_N(0) = 0` and `P_N` is strictly increasing, so the unique positive
   root `rho_N` of `P_N(u) = 1` (unique by Descartes' rule, all coefficients positive) satisfies
   `rho_N >= 1/lambda_H`. Therefore

       lambda_H >= lambda_N := 1/rho_N.

   Equivalently, for a rational candidate `L > 0`,

       lambda_H >= L   <=>   P_N(1/L) >= 1   <=>   sum_{k=1..45} p_{k+1} L^(45-k) >= L^45,

   and the last inequality involves integers and rationals only, so it is decided exactly. The
   program bisects over six-decimal rationals for the largest `L` whose certificate passes, verifies
   the winner again from scratch, and refuses to print anything outside `(4.8049, 5.9047)`.

   With all 46 published terms this gives `lambda_45 = 4.980881986861109...`, and the printed lower
   end `4.980881` clears the published `4.8049` by a wide margin.

## Input data

`H(1..46)` are the numbers of fixed polyhexes, OEIS A001207: `1, 3, 11, 44, 186, 814, 3652, 16689,
...`. Voge and Guttmann (Theoret. Comput. Sci. 307 (2003) 433-453) computed `H(n)` for `n <= 35` by
a refined finite lattice method with transfer matrices; Guttmann (2009) and the OEIS b-file
`https://oeis.org/A001207/b001207.txt` extend the table to `n = 46`. The problem statement permits
reading the published counts up to `n = 46` as input, which is what `H` is above.

## The one self-check that fixes the convention

`H(1..8)` are re-derived from scratch by exhaustive enumeration in this program: cells are axial
coordinates of the triangular lattice with the six neighbours `(1,0), (1,-1), (0,-1), (-1,0),
(-1,1), (0,1)`; a configuration is reduced to canonical form by translating it to the origin; no
rotation or reflection is identified. That reproduces `1, 3, 11, 44, 186, 814, 3652, 16689` exactly,
so the table's convention (fixed polyhexes, translation only) is the one used. The program aborts on
any mismatch. This pins down the only place where an indexing or orientation mistake could enter.

## Error analysis

None is needed, and that is the point. The whole certified path is

    integer arithmetic on the p_k  ->  exact comparison sum p_{k+1} L^(45-k) >= L^45

with `L` a rational. There is no series truncation error, no floating point, and no probabilistic
step. The two inputs the program does not verify itself are:

* the published counts `H(1..46)` (verified for `n <= 8` by exhaustive enumeration here; the rest is
  the refereed literature value, and the argument is monotone in the counts in the sense that the
  certificate is re-checked against whatever table is supplied);
* the Rands-Welsh non-negativity of all `p_k`, a published theorem (quoted by Conway and Guttmann,
  arXiv:cond-mat/0007239, equations (7)-(10), and by Barequet, Shalah and Zheng, "An improved lower
  bound on the growth constant of polyiamonds", which states the polyiamond version
  `lambda_T >= (T(n)/(2(1+lambda_T)))^(1/n)`).

If one rejects the Rands-Welsh theorem, the fallback `lambda_H >= H(46)^(1/46) = 4.6352...` is also
true but weaker than the published `4.8049`; so the renewal sequence is exactly the ingredient that
turns published counts into progress here.

## Parameters and run time

`n_max = 46`, `N = 45`, six-decimal bisection for `L`. The program runs in about 1 second and uses a
few MB (almost all of it the exhaustive enumeration up to `n = 8`); the sandbox limit is 10 minutes
and 2 GB.

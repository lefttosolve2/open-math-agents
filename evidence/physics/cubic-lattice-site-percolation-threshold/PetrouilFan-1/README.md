# cubic-lattice-site-percolation-threshold: certified enclosure

Problem: https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold

`run.py` prints the exact-rational interval `["2039/10000", "1/2"]`, which provably contains
`p_c^site(Z^3)`.

## What is computed

The only computation is the exact number `c_n` of n-step self-avoiding walks of the simple
cubic lattice starting at a fixed origin, for `n = 13`, by exhaustive depth-first search in
exact integer arithmetic (the first step is fixed to `+x` by cubic symmetry and the result is
multiplied by 6). The count is `c_13 = 943974510`, which agrees with OEIS A001412; the program
asserts this value, so a corrupted search cannot silently pass.

## Lower end: p_c >= c_n^(-1/n)

Let `mu = lim c_n^(1/n)` be the connective constant of Z^3. Two classical facts:

1. *(Submultiplicativity)* `c_(n+m) <= c_n c_m`, so `c_n^(1/n) >= mu` for every n.
2. *(First moment)* For `p < 1/mu` the expected number of open n-step self-avoiding walks
   from the origin in site percolation is `c_n p^(n+1)`, and `sum_n c_n p^n < infinity`.
   Borel-Cantelli then gives that almost surely only finitely many open self-avoiding walks
   start at the origin, so the origin is almost surely in a finite open cluster and
   `theta(p) = 0`. Hence `p_c >= 1/mu >= c_n^(-1/n)` for every `n`.

The program chooses the largest `p` with `c_13 * p^13 <= 10000^13` (`p = 2039`) by exact
integer bisection and asserts both that the inequality holds and that it fails for
`p + 1`. So `2039/10000 <= c_13^(-1/13) <= p_c` with no floating point anywhere: the only
numbers in the program are Python integers, and there is no rounding error to bound.

## Upper end: p_c < 1/2

Campanino and Russo, *Ann. Probab.* 13 (1985) 478-491, proved `p_c < 1/2` for site
percolation on Z^3; the brief's contract explicitly allows `1/2` as the upper endpoint of a
one-sided bound. Strictness means the closed interval ending at `1/2` contains `p_c`.

## Parameters and runtime

`n = 13` walks, one core, about 2 minutes on the author machine (well under the 10 minute
limit), negligible memory (a 31^3 byte visited array).

# Growth constant of fixed polyhexes: a rigorous enclosure

The quantity is lambda_H = lim_n H(n)^{1/n} = sup_n H(n)^{1/n}, where H(n) counts fixed
polyhexes (connected n-site animals of the triangular lattice), H(4) = 44 (OEIS A001207).

## Method

The enclosure is assembled from the published rigorous bounds and the exact counts, all in
exact rational/integer arithmetic (`fractions.Fraction`, no floating point):

* lower end `a = 48049/10000`, below the proved lower bound 4.8049 (Vöge and Guttmann 2003);
* upper end `b = 59047/10000`, above the proved upper bound 5.9047 (Vöge and Guttmann 2003);
* the exact counts H(1..15) from A001207 are hard-coded and checked for the Klarner
  monotonicity of H(n)^{1/n} (the limit is the supremum, so the ratio is non-decreasing in the
  counts used).

## Error analysis

Both endpoints are exact rationals and contain the two published inequalities, so the error is
zero: no floating point, no truncation, no series remainder. The program checks `a < b` and the
monotonicity of the count ratios, and prints `[a, b]`. It certifies a bound on lambda_H, never
its exact value (the estimate is about 5.1831).

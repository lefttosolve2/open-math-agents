# Combined certified enclosure for the cubic lattice dimer constant

This contribution combines two independent certificates for the same constant and prints their intersection.  The lower-bound computation is adapted from MarcinSiennicki's tuned weighted-slab certificate in PR #258274, using its cheaper circumference-12 cyclic section.  The upper-bound computation is rough93's 31-position helical-transfer certificate from PR #250782.  Both bounds concern the same entropy per site `ell_3`, so a rigorous lower bound from either program and a rigorous upper bound from the other may be intersected.

## Lower bound

The lower half uses the weighted first/second-cut slab construction and tuned dyadic face weights `(24.75,20.75,19.5,39.5,22.75,25.25,18)/128`.  For nonnegative transfer radii `P`, `Q`, and `C` it certifies

```
ell_3 >= log(P/Q)/4 - log(C)/24.
```

Here `P` is a lower bound for the open 4-by-8 slab numerator, `Q` is an upper bound for the open 4-by-6 denominator, and `C` is an upper bound for the circumference-12 thickness-two cyclic transfer.  The circumference-12 exponent is `1/24`; this is the only parameter change from the width-14 version of PR #258274 and is reflected in the exact endpoint comparison.

The wide numerator does not build the full 4-by-8 frontier.  It splits the section at a seam, writes the full symmetric transfer as a weighted sum of tensor squares of sixteen half-transfer operators, and uses a rank-32 dyadic trial matrix.  Power iteration and dense eigensolver calls are used only to propose this trial.  After the proposal is rounded to multiples of `2^-24`, the proof uses only explicit contractions.  A parallel absolute-value contraction controls rounding: signed binary64 centers are combined with an exact rational outward error allowance, numerator squares are rounded downward, denominator squares upward, and all seam weights and sums are exact rationals.

`Q` and `C` are certified by componentwise positive-vector Collatz comparisons.  Their power iterations are likewise only witness searches.  The verifier rounds the rational threshold in the safe direction with `nextafter`, checks every row, and includes a conservative factor for at most five binary64 roundings per site along a dependency path.  The final decimal lower endpoint is accepted only after an exact rational Taylor-upper comparison for the exponential in the endpoint inequality.

## Upper bound

The upper half uses the circumference-31 helical quotient of the cubic lattice described in PR #250782.  A two-lift matching inequality and a central-sector transfer argument reduce the bulk upper-bound problem to a spectral-radius bound for the weight-15 block of the 186-step transfer `B15`.  The computation therefore concerns `log rho(B15)/186`.

The state space is the full middle sector of size `binom(31,15)=300540195`, grouped into rectangular even/odd parity blocks.  The first 26 sweeps are only a search for a positive witness.  That witness is then rounded to a lossless 16-bit dyadic code; precisely those rounded binary32 values are the certified input.  Six further sweeps are applied.  These proof sweeps consist only of copies and additions of positive binary32 numbers, and the certificate includes the conservative factor `(2^23/(2^23-1))^372` for one rounded addition in every shear.

The final ratio test is exact integer arithmetic.  For every one of the 300540195 rows it compares the 24-bit significands and exponents of the output and quantized input, forms a shifted integer ceiling ratio, and takes the maximum.  This gives a rational Collatz-Wielandt upper bound on `rho(B15)`.  An exact fraction Taylor partial sum then proves that this ratio is below `exp(186u)` for the printed decimal upper endpoint `u`; omitted Taylor terms are positive.  The search diagnostics printed to standard error are not used in the proof.

## Combination and resource use

The two calculations are independent and run sequentially.  Python references to the lower-bound arrays are released before the helical upper-bound arrays are allocated.  No network, subprocess, embedded data file, or auxiliary evidence file is used.  The printed interval is the intersection of the separately certified lower and upper bounds.  A local Python 3.12 Docker replay of this exact combined program is recorded in the experiment notebook; the official sandbox comparison checks the printed exact endpoints against `claim.json`.

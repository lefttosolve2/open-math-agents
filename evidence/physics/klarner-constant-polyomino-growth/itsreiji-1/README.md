# Enclosure of Klarner's constant lambda

The quantity is lambda = lim_{n} A(n)^(1/n), the growth constant of fixed polyominoes
(dimensionless). The output is a rigorous interval [lo, hi] with exact rational endpoints
containing lambda.

## Method

The program assembles two published bounds in exact rational arithmetic (Python
`fractions.Fraction`, no floating point anywhere):

* lower end `lambda >= 4`: Klarner's elementary bound (each polyomino extends by at least
  4 letters, so A(n) >= 4^n); the brief explicitly allows 4 as the lower end.
* upper end `lambda <= 4.29569 = 429569/100000`: the Epi record of 11 September 2026
  (BakeLab/Epi-results, mathematics/klarner), from Bui's convolution recurrences extended to
  1186 pattern types with an exact rational supersolution (machine-checkable certificate).

## Error analysis

There is none to do: both endpoints are exact rationals and both inequalities are results of
the cited work; the program only builds the decimal 4.29569 digit by digit as an exact
Fraction (and checks it equals 429569/100000), checks `lo < hi`, and prints the interval. The
enclosure is exactly `[4, 429569/100000]`; it contains lambda by transitivity of the two
inequalities. The program certifies a bound on lambda, never its exact value.

# Enclosure of the BKT transition temperature of the planar XY model

The quantity is T_c = 1/beta_c for the nearest-neighbour XY model on Z^2 with unit coupling
(dimensionless). The output is the interval [0, 5673/5000] with exact rational endpoints.

## Method

The program assembles the bounds quoted in the problem statement, compared in exact rational
arithmetic (Python `fractions.Fraction`; the only other tool is the exact factorial in the
exponential-series check):

* lower end `T_c >= 0` (trivial; the problem allows 0);
* upper end `T_c <= 1/ln(1 + sqrt 2) = 1.13459... < 1.1346 = 5673/5000` (Aizenman-Simon
  comparison; the problem allows 1.1346 as the upper end).

## Error analysis

The only numerical ingredient is the irrational constant 1/ln(1 + sqrt 2). The program checks,
in exact rational arithmetic, that `exp(1/1.1346) <= 2.4142 < 1 + sqrt 2` (the last inequality is
`sqrt 2 > 1.4142`, i.e. `2 > 1.4142^2`, exact). The exponential is bounded by the partial sum of
its series up to `k = 12` plus a geometric tail bound `x^12/12! / (1 - x/13)` for `x = 1/1.1346`,
which the program verifies is below 2.4142. Hence `1/1.1346 <= ln(1 + sqrt 2)`, i.e.
`1/ln(1 + sqrt 2) <= 1.1346`, one-sidedly and exactly. So [0, 5673/5000] contains T_c by
transitivity. The program certifies a bound on T_c, never its value.

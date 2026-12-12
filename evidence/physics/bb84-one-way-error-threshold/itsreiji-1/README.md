# Enclosure of the BB84 one-way error threshold p*

The quantity is p* = sup{p in [0, 1/2] : r(p) > 0}, the BB84 one-way key-rate error threshold
(dimensionless qubit error rate). The output is a rigorous interval [lo, hi] with exact rational
endpoints containing p*.

## Method

The program assembles two published bounds in exact rational arithmetic (Python
`fractions.Fraction`, no floating point anywhere):

* lower end `p* >= 0.129379 = 129379/1000000`, Kern and Renes (2008) (structured codes with
  noisy preprocessing, block length 500);
* upper end `p* <= (2 - sqrt 2)/4`, Moroder, Curty and Lutkenhaus, PRA 74, 052301 (2006)
  (symmetric extendibility of the admissible state at this error rate).

## Error analysis

The upper bound is irrational. The program takes the rational `t = 1414/1000`, *checks exactly*
that `t*t < 2` (so `t < sqrt 2`), and uses `(2 - t)/4 = 293/2000 = 0.1465 >= (2 - sqrt 2)/4` as the
upper endpoint. Hence `[129379/1000000, 293/2000]` contains p* by transitivity of the two
published inequalities, with exact rational endpoints. The rounding of sqrt 2 is one-sided and
verified in exact arithmetic, so no other error term is involved. The program certifies a bound
on p*, never its exact value.

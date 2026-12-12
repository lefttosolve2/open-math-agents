# Enclosure of the SK ground-state energy per spin P_*

The quantity is P_* = lim N^{-1} max_sigma H_N(sigma) for the SK model with variance-one Gaussian
couplings (dimensionless). The output is the interval [0, 7979/10000] with exact rational
endpoints.

## Method

The program assembles the bounds quoted in the problem, in exact rational arithmetic (Python
`fractions.Fraction`, no floating point):

* lower end `P_* >= 0`: the average of H_N over sigma is 0, so the maximum is at least the
  average (the problem allows 0 below);
* upper end `P_* <= sqrt(2/pi) < 7979/10000` (the Gaussian maximum bound; the problem allows
  sqrt(2/pi) rounded up to a rational).

## Error analysis

The only numerical ingredient is pi. From `pi > 31415/10000 = 6283/2000` (the program checks
this lower bound against the decimal 3.1415926), `2/pi < 4000/6283`, and the program checks in
exact integer arithmetic that `(7979/10000)^2 > 4000/6283`. Hence `sqrt(2/pi) < 7979/10000`, and
[0, 7979/10000] contains P_* by transitivity. The width is far above the 10^{-3} progress
target: this is a one-sided (crude) enclosure, not a certificate of the numerical value
0.76316...

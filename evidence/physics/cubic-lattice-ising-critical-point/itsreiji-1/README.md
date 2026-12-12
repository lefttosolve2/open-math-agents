# Enclosure of the 3D Ising critical point K_c

The quantity is K_c = J/(k_B T_c) for the Ising model on Z^3 with spins ±1 and each bond
counted once (dimensionless). The output is the interval [26/125, 316/1250] with exact rational
endpoints.

## Method

The program assembles the two refereed bounds quoted in the problem, in exact rational
arithmetic (Python `fractions.Fraction`, no floating point):

* lower end `K_c >= 0.208 = 26/125` (Fisher 1967);
* upper end `K_c <= 0.2528 = 316/1250` (Fröhlich, Simon and Spencer 1976).

## Error analysis

There is none to do: both endpoints are exact rationals and both inequalities are refereed
results; the program checks the decimal-to-fraction identities and `lo < hi`, then prints the
interval. The enclosure is exactly [26/125, 316/1250]; it contains K_c by transitivity. It
certifies a bound on K_c, never its value, and does not improve on the listed bounds
(K_c ≈ 0.221654).

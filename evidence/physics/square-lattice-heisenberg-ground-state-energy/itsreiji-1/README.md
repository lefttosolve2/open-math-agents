# A crude rigorous enclosure of the square-lattice Heisenberg ground-state energy

The quantity is epsilon_0, the thermodynamic-limit ground-state energy per site of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on Z^2 (J = 1, dimensionless). The
output is the interval [-3/4, -1/2] with exact rational endpoints.

## Method

The program assembles the two elementary bounds quoted in the problem statement, in exact
rational arithmetic (Python `fractions.Fraction`, no floating point):

* lower end `epsilon_0 >= -3/4`: Anderson's star bound;
* upper end `epsilon_0 <= -1/2`: the energy of the Neel state.

## Error analysis

There is none to do: both endpoints are exact rationals and both inequalities are proved
elementary bounds (the brief explicitly allows -3/4 below and -1/2 above for one-sided
claims); the program checks `lo < hi` and prints the interval. The enclosure is exactly
[-3/4, -1/2]; it contains epsilon_0 by transitivity. This certifies a bound on epsilon_0,
never its value; the width 1/4 is far from the 10^{-3} goal and does not reach either
progress threshold (-0.68 below, -0.668047 above).

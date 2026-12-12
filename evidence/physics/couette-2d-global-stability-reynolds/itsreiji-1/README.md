# Enclosure of kappa(L) = 1/Re_G(L) for 2D plane Couette flow

The quantity is kappa(L) = 1/Re_G(L) at L = 1659/1000, the reciprocal of the global-stability
Reynolds number of 2D plane Couette flow (dimensionless, with Re = 1/nu using the full gap and
full velocity difference). The output is the interval [0, 1/19] with exact rational endpoints.

## Method

The program assembles the elementary bound quoted in the problem, in exact rational
arithmetic (Python `fractions.Fraction`, no floating point):

* lower end `kappa >= 0` (the problem allows 0; `kappa = 0` iff `Re_G = +inf`);
* upper end `kappa <= 1/(2*pi^2) < 1/19`, from the energy-method bound `Re_G >= 2*pi^2`.

## Error analysis

The only numerical ingredient is `pi`. The program proves `pi^2 > 19/2` from the rational
bound `pi > 31/10` (so `pi^2 > 961/100 > 950/100 = 19/2`) in exact rational arithmetic, hence
`1/(2*pi^2) < 1/19`. Therefore `[0, 1/19]` contains kappa by transitivity. This certifies a
bound on kappa, never its value: it gives `Re_G > 19`, far below the best rigorous bound
(~11.5% above Re_E ~ 177.2) and below R* ~ 197.639.

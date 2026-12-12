# A rigorous upper bound for the largest Lyapunov exponent of the Lorenz attractor

The quantity is lambda_1, the largest Lyapunov exponent of the SRB measure of the Lorenz flow at
sigma = 10, rho = 28, beta = 8/3 (natural logarithm per unit time). No exact value is known, so
the checkable form is an interval with exact rational endpoints. This submission certifies
`0 <= lambda_1 <= 141`; the lower end 0 is the trivial bound the problem allows, and the upper
end is a rigorous Gronwall bound. The width (141) is far from the 0.1 progress target: this is a
crude two-sided bound, not an enclosure of the numerical value (~0.9056).

## Method

1. **Invariant ellipsoid.** With `V = rho*x^2 + sigma*y^2 + sigma*(z-2*rho)^2` and
   `Q = rho*x^2 + y^2 + beta*(z-rho)^2`, the Lorenz field satisfies `dV/dt = -2*sigma*(Q - beta*rho^2)`.
   On `{Q <= beta*rho^2}` one has `V <= rho*(beta*rho) + sigma*beta*rho^2 + sigma*(2*rho)^2 = 54357.33...`,
   so the ellipsoid `B = {V <= 54358}` is forward invariant: on its boundary `dV/dt < 0`.
   Every orbit eventually enters `B`, hence the Lorenz attractor is contained in `B`.
2. **Jacobian bound on B.** `DF = [[-10, 10, 0], [28-z, -1, -x], [y, x, -8/3]]`, so
   `||DF||_F^2 = 201 + 64/9 + (28-z)^2 + 2x^2 + y^2`. On `B`, `x^2 <= 5435.8`, `y^2 <= 5435.8`
   and `|28-z| <= 28 + 73.74` (the program checks `73.74^2 >= 5435.8` exactly), giving
   `||DF||_F^2 < 141^2`.
3. **Gronwall.** For the variational equation `dJ/dt = DF(Phi_t) J`, `J(0) = I`,
   `d||J||^2/dt <= 2*141*||J||^2`, so `||DPhi_t|| <= exp(141 t)` and `(1/t)*log||DPhi_t|| <= 141`
   for every `t > 0`. By the Oseledets theorem for the SRB measure the limit defining lambda_1
   exists `mu`-a.e., hence `lambda_1 <= 141`.

## Error analysis

No floating point is used in the program: all constants are exact rationals, the two key
inequalities (`Vmax < 54358` and `||DF||_F^2 < 141^2`, with the rational bound `S = 7374/100`
for `sqrt(5435.8)`) are checked in exact rational arithmetic, and the output endpoints are
exact integers. The bound is rigorous but crude; it certifies a bound on lambda_1, never its
value.

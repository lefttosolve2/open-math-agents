# bb84-one-way-error-threshold: certified enclosure

Problem: https://lefttosolve.com

## Method and Protocol

`run.py` computes a rigorous rational enclosure `[1308/10000, 293/2000]` for the symmetric BB84 one-way secret-key error threshold `p* = sup{p : inf_q sup_{V,U} r(q; V, U) > 0}`:

1. **Lower bound (`ell = 1308/10000 = 0.1308 > 0.13011`):**
   By the Renner-Gisin-Kraus reduction (PRA 72, 012332, 2005), general attacks reduce to the one-parameter family of Bell-diagonal states `q(y) = (1 - 2p + y, p - y, y, p - y)` for `y in [0, p]`. We partition `[0, p]` into 32 subintervals and witness a positive Devetak-Winter key rate `(H(V | U, E^B) - H(V | U, Y^B)) / B > 0` on every subinterval using explicit noisy-preprocessing repetition codes `(B, eps)` from `{(1, 160/1000), (12, 220/1000), (80, 300/1000), (400, 380/1000), (2200, 456/1000)}`.

2. **Upper bound (`u = 293/2000 = 0.1465`):**
   We verify in interval arithmetic that `293/2000 > (2 - sqrt(2))/4`, the symmetric-extension upper bound of Moroder, Curty, and Lutkenhaus (PRA 74, 052301, 2006).

## Error Analysis and Runtime

All computations use `mpmath.iv` interval arithmetic at 80 decimal digits of precision (`iv.dps = 80`) with exact integer binomial coefficients. In `H(V | U, Y^B)`, tail terms with `bw < 1e-70` are bounded above by `[0, bw.b]` since binary entropy `h2 <= 1`; in `H(V | U, E^B)`, non-negative tail terms with `bk < 1e-70` are omitted to preserve a strict lower bound. Catastrophic cancellation in `1 - sqrt(1 - F^2)` is avoided via `F^2 / (2 * (1 + sqrt(1 - F^2)))`. Expected runtime on one CPU core is ~4 seconds.

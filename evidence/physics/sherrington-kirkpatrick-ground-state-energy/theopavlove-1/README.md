# sherrington-kirkpatrick-ground-state-energy: certified upper bound

Problem: https://lefttosolve.com/physics/p/sherrington-kirkpatrick-ground-state-energy

Run `python3 run.py` (about 1 second, standard library only, no network). Its last line is

```
{"interval": ["0.0", "0.768828373078803"]}
```

which is contained in the claimed interval `["0", "0.76883"]`.

## What is certified, and what is not

Certified: `P_* <= 0.768828373078803`, where `P_* = lim N^{-1} max_sigma H_N(sigma)` is the
SK ground-state energy density in the maximisation convention of the statement
(`H_N = N^{-1/2} sum_{i<j} g_ij sigma_i sigma_j`, each pair once, no field).
Trivial end: `P_* >= 0`.

So this is a **two-sided certified enclosure of width 0.769**, not an enclosure of width
1e-3 or 1e-6. It improves the certificate the brief sanctions for one-sided claims: the
replica-symmetric value `sqrt(2/pi) = 0.7978845608...` (its `g -> 0` end), which this
computation lowers by about 0.029 while staying fully rigorous. It is **not** progress
toward the 1e-6 target and does not touch the open lower-bound side.

## The mathematics

Auffinger-Chen (Parisi formula for the ground state energy) prove

    P_* = inf over gamma in U of P(gamma),
    P(gamma) = Phi_gamma(0, h) - (1/2) * int_0^1 t * xi''(t) * gamma(t) dt,

with `U` the nonnegative nondecreasing right-continuous functions on `[0,1)` of finite
integral, `Phi_gamma` the zero-temperature Parisi PDE solution, and `h` the field.
For SK, `xi(t) = t^2/2`, so `xi'' = 1`; here `h = 0`.

Take the constant `gamma(t) = g`, which is admissible. The Cole-Hopf substitution
`Psi = exp(g Phi)` linearises the PDE to the backward heat equation `Psi_t = -Psi_xx/2`
with terminal datum `Psi(1,x) = exp(g|x|)`, hence

    Phi_gamma(0,0) = (1/g) log E[exp(g |Z|)],   Z ~ N(0,1),
    E[exp(g|Z|)] = 2 exp(g^2/2) Phi(g),
    P(g) = ( log 2 + g^2/2 + log Phi(g) ) / g - g/4.

Convention check: as `g -> 0`, `P(g) -> E|Z| = sqrt(2/pi) = 0.7978845608...`, exactly the
replica-symmetric bound quoted in the brief, so the maximisation convention and the
normalisation of `H_N` are the ones in the statement. Since every admissible `gamma` gives
`P(gamma) >= P_*`, we get `P_* <= P(g)`.

For the lower end: for every `N`, the cube average `2^{-N} sum_sigma H_N(sigma)` is `0`
because each `H_N(sigma)` is a centred Gaussian, so `max_sigma H_N >= 0` and `P_* >= 0`.

`run.py` scans a rational grid `g = 1/100, 2/100, ...` and refines at the best point; the
optimum found is `g = 41/50 = 0.82`, where `P(g) = 0.7688283730788024` (grid min
`0.7688280281` at `g = 0.8175`; the function is flat there, so any nearby rational is
equally good and the certificate is insensitive to the grid).

## Error analysis

Everything is exact rational arithmetic (`fractions.Fraction`); no float enters the answer.
Each non-rational ingredient is enclosed with a proved remainder bound:

* `pi`: Machin's formula `pi = 16 arctan(1/5) - 4 arctan(1/239)`, with `arctan(1/m)` as a
  decreasing alternating rational series, so consecutive partial sums bracket the value.
* `sqrt`: rational bisection, stopping when the bracket is below `10^-38`.
* `log`: `log x = 2 atanh((x-1)/(x+1))`, a rational series whose discarded tail is bounded
  by `|u|^(2k+3)/((2k+3)(1-u^2))`, `u = (x-1)/(x+1)`.
* normal CDF: `Phi(g) = 1/2 + (1/sqrt(2 pi)) int_0^g exp(-z^2/2) dz`, with the integral as
  the alternating series `sum_k (-1)^k g^(2k+1)/(2^k k! (2k+1))`; the tail is bounded by
  `|t_k| * r / (1-r)` with `r` the term ratio, and `1/sqrt(2 pi)` is enclosed from the
  rational `pi`/`sqrt` bounds.
* the final upper end is rounded **up** to 15 decimal places, so the printed endpoint is a
  rigorous upper bound; the printed 15-digit value agrees with an independent double
  precision evaluation to all 16 digits, which is a check on the code, not a proof step.

Working precision is `10^-30`, so the enclosures are far tighter than the 15 digits printed.

## Honest scope

A certified bound is a bound. This is a rigorous upper bound at the classical
replica-symmetric level (Guerra's interpolation), evaluated at its optimal `gamma` rather
than at `g = 0`; it does not settle `P_*`, and the lower-bound side (below about `0.003` of
the 1e-3 target) is untouched. A genuine 1e-3 enclosure needs the one-step RSB or full-RSB
functional, whose evaluation requires nested Gaussian integrals with rigorous quadrature --
a substantially larger program.

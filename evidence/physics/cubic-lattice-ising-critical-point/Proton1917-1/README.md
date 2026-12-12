# Critical coupling of the simple-cubic Ising model

For the zero-field nearest-neighbour ferromagnet on the simple cubic lattice,
with each bond counted once, the interval is
`[0.216420806221, 0.2293910295]` for the dimensionless critical coupling
`K_c = J/(k_B T_c)`. The lower endpoint sharpens the stated lower bound of
Zhongpu Qiu, [arXiv:2611.31872v1](https://arxiv.org/html/2611.31872v1), by
0.000000500421. The upper endpoint is Qiu's Theorem 1.1.

## Tightening the chord factor

Use Qiu's path notation: `P` is an n-step path from the root, `c(P)` its
number of chords, and `Omega(P)` the product of its shape weights.
All sums below are on an even periodic box of side at least eight. The
shape certificate (Certificate 4.6(b) and Lemma 4.5) gives
`sum_P Omega(P) <= A U^n` for `U = 4.730332` and a finite constant A
independent of box size and n. The chord moment (Lemma 4.2), together
with `0 < Omega(P) <= 1`, gives
`sum_P Omega(P) (5/4)^c(P) <= B 5^n`, with B likewise uniform.

Take `theta = 0.001457355254` from Table 2, set
`t = theta/log(5/4)`, and apply Hölder to these two sums with weights
`1-t` and `t`. The path sum weighted by `Omega(P) exp(theta c(P))`
is at most `A^(1-t) B^t (U (5/U)^t)^n`. The paper bounds the cost
`log(5/U)/log(5/4)` by 1/4. The exact comparison in run.py replaces
that by `p = 0.248462`, so we can use
`rho = U exp(p theta)` in Proposition 5.2 with the same allocation.
Certificate 3.12(b) fixes the admissible allocation at
`u_2 = 677/3177` with vertex gain `gamma = 0.008382656215`.

Put `d = gamma - p theta` and `u = T_5(d)/U`, where T_5 is the
exponential series through degree five. The program checks
`u_2 <= u < 1` and `d > 0`. The geometric ratio in Proposition 5.2
is then `u rho exp(-gamma) = T_5(d) exp(-d) < 1`. This strict
inequality holds also in a right neighbourhood of u; the susceptibility
is bounded uniformly there. Proposition 2.3 and Corollary 2.5(i) give
`K_c > atanh(u)` as in Theorem 5.4.

## Arithmetic and dependencies

For `0 <= x < 1`, the first n terms of the series for atanh(x) are a
lower bound. The tail is at most
`x^(2n+1)/((2n+1)(1-x^2))`, by a geometric sum. Apply this also
to `log(q) = 2 atanh((q-1)/(q+1))` to certify the Hölder exponent.
All comparisons use Python rational arithmetic; the printed lower
endpoint is rounded downward on a grid of 10^-12, with no floating-point
operations or external data. The script replays the new arithmetic, and
the underlying infinite-volume argument and finite path certificates
are cited from Qiu's preprint. The upper endpoint is carried over from
that same preprint.

# A rigorous lower bound for the critical rate of the one-dimensional contact process

Problem: <https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate>

The contact process on `Z`: an infected site recovers at rate 1 and infects each
neighbour at rate `lambda`, clocks independent.  `lambda_c` is the infimum of the
rates at which the process started from a single infected site survives for ever.
`run.py` prints

    {"interval": ["1.566", "1.942"]}

so `lambda_c` lies in that closed interval.  **The lower endpoint is what this
program certifies.**  The upper endpoint 1.942 is Liggett's bound (*Improved upper
bounds for the contact process critical value*, Ann. Probab. 23, 1995), used as
the brief allows; nothing here improves it.  The lower endpoint is above the
published 1.5517 of Sudbury (J. Appl. Probab. 38, 2001); the numerical value is
`lambda_c ~ 1.6489`.

## The comparison process

Fix `W = 20` and run the graphical construction of the contact process with two
changes, both of which only *add* occupied sites:

(i) every recovery mark at a site further than `W` steps behind the rightmost
infected site is suppressed;
(ii) when the edge advances, the site that has just left the window of the `W`
sites behind the edge is declared occupied.

Call the resulting process `A`, coupled to the contact process through the same
marks.  `A` starts from `(-inf, 0]`, which contains `{0}`, and both changes are
monotone, so `A_t` contains the contact process started from `{0}` at every time
`t` (same marks, fewer recoveries, more occupied sites).  Hence it is enough to
prove that `A` dies out.

`A` is a Markov chain on pairs `(R, s)`: `R` is the rightmost infected site and
`s` in `{0,1}^W` records the occupancy of the `W` sites behind `R` (`x_i` = the
site `R - i`, bit `i-1` of `s`); every site further left is occupied, and nothing
to the right of `R` is occupied.  By (ii) this is a closed state space: the word
always determines the whole relevant neighbourhood, because the tail behind it is
occupied.  Writing `M = 2^W - 1` and `f(s) = ((s << 1) | 1) & M`, the transitions
are

| move | rate | new word |
|---|---|---|
| the edge advances (`R+1` infected) | `lambda` | `f(s)` |
| `R` recovers; `g` = distance from `R` to the next occupied site behind it (`W+1` if `s = 0`) | `1` | `d(s) = (s >> g) \| (M ^ (M >> g))` |
| site `R-i` recovers (`x_i = 1`) | `1` | `s ^ (1 << (i-1))` |
| site `R-i` is infected (`x_i = 0`) | `lambda (x_{i-1} + x_{i+1})` | `s ^ (1 << (i-1))` |

with the boundary conventions `x_0 = 1` (site `R`) and `x_{W+1} = 1` (the
occupied tail).  This is the finite-window comparison of Ziezold and Grillenberger
(J. Appl. Probab. 25, 1988) stated for the basic process, with the pinned tail
pushed one site out so that the word alone is a sufficient statistic.

The transition table was re-derived independently for this submission: a
from-scratch generator that keeps the whole configuration around `R`, applies the
single-site move, reads the new rightmost site and applies the closure, reproduces
every target and every rate above in exact rational arithmetic for all words at
`W = 5` (32 words, `lambda = 3/2`).

## The drift criterion

Let `Q` be the generator of the word chain and `g(s)` the jump of `R` when `R`
recovers, so that `Q R = lambda - g`.  Suppose some bounded
`H : {0,1}^W -> R` satisfies

    (Q (R + H))(s) = lambda - g(s) + lambda (H(f(s)) - H(s)) + (H(d(s)) - H(s))
                    + sum_{i=1}^{W} rate_i(s) (H(s ^ bit_i) - H(s))  <=  -eps

for every word `s`, with `eps > 0`.  Then `R_t + H(s_t)` is a supermartingale
whose compensator decreases at rate `eps` and whose jumps are bounded (by
`W + 1 + 2 max|H|`), so `E[R_t] <= R_0 + 2 max|H| - eps t` and `R_t` tends to
`-infinity` in probability.  The reflected process `-A` is a process of the same
kind (same law family, reflection-symmetric rules), so the same estimate holds for
its rightmost site, which is minus the leftmost site of `A`: the leftmost site
tends to `+infinity` in probability.  A non-empty configuration has a site at or
above 0 or at or below 0, so `P(A_t != empty)` tends to 0, hence so does
`P(contact process at time t != empty)`; that probability is non-increasing in
`t`, so its limit is the survival probability.  The contact process dies out and
`lambda_c >= lambda`.

## What the program computes, and why no error analysis is needed

`run.py` performs four steps.

1. It estimates the stationary law `pi` of the word chain by power iteration in
   the jump-chain form (divide by each word's own total rate) and forms
   `gbar = E_pi[g]`; this is only used to place the proposal.
2. It solves the Poisson equation `Q h = g - gbar` of the chain by Jacobi
   iteration on mean-zero vectors (numpy only: no scipy).  `h` is a *proposal*:
   the exact statement needed is the inequality above, and any `h` that satisfies
   it proves the bound.
3. It rounds `H = rint(2^22 h)` to integers and checks the inequality for **all
   `2^20` words in exact integer arithmetic, with no floating point at all**.  With
   `lambda = a/b`, the potential is `H / 2^22` and

       b * 2^22 * (Q(R+H))(s) = a A(s) + b B(s),

       A(s) = 2^22 + (H(f)-H)(s) + sum_{x_i = 0} (x_{i-1}+x_{i+1}) (H(s^bit_i)-H)(s)
       B(s) = (H(d)-H)(s) - 2^22 g(s) + sum_{x_i = 1} (H(s^bit_i)-H)(s)

   are integers of about 40 bits.  The identity and the transition table were both
   re-checked independently in exact rational arithmetic for this submission (all
   words, `W = 4, 5, 6`, random integer potentials, `lambda = 11/7`).
4. It prints the interval only if the maximum of `a A + b B` is strictly negative;
   otherwise it exits with status 1 and prints nothing.

At the printed endpoint the maximum is `-1169687` (numpy 2.5.5), i.e. the drift is
at most `-1169687 / (500 * 2^22) = -5.58e-4` on every one of the 1048576 words.
There is no error term to analyse: either that integer inequality holds, and the
bound follows from the comparison theorem and the drift criterion, or no interval
is printed.

The only approximation in the *result* is the truncation at width `W`: `A` is more
infectious than the contact process (recoveries far behind the edge are forgotten
and the site leaving the window is filled in), so the certified rate is below
`lambda_c`, and the gap shrinks as `W` grows.  For `W = 20` the largest rate the
window admits is the fixed point of `lambda = E_pi[g]`, at `lambda = 1.5663`: with
the exact Poisson potential the drift is the constant `lambda - E_pi[g]`, so it is
negative exactly while `E_pi[g] > lambda`, and `E_pi[g]` falls as `lambda` rises.
At the printed endpoint the proposal gives `E_pi[g] = 1.56656`, a margin of
`5.6e-4`; the endpoint is chosen inside that margin so that the statement being
certified does not depend on the floating-point path that proposed `H`.  A flip of
one entry of `H` changes the drift at that word by at most its total rate over
`2^22`, about `1.6e-5`, and by far less at the others, so the margin absorbs a few
dozen such flips.

Widths measured with the same program: 1.4434 (`W = 6`), 1.5021 (10), 1.5354
(14), 1.5499 (16), 1.5587 (18), 1.5660 (20).  The gain per two sites is decaying
slowly (about `0.94` per site), which is why the printed endpoint is 1.566 and not
closer to 1.6489.

## Cost

`W = 20`: 1048576 words, `2^20` integer comparisons, about 92 s and under 500 MB on
one core (numpy only; no network, no files read): 1100 power-iteration steps for
the stationary law, 700 Jacobi steps for the potential, then the integer check.
The potential is recomputed from scratch on every run, so the run is
self-contained; the `env` hooks (`OMA_W`, `OMA_LO`, `OMA_HI`, `OMA_SCALE`,
`OMA_LAM0`, `OMA_STEPS_PI`, `OMA_STEPS_H`) exist only so that the same program can
be tried at another width or endpoint.

## What is not claimed

No improvement of the upper end (1.942 is Liggett's), no statement about the
actual value, and no claim of optimality of the width: a larger `W` certifies
more, at a larger cost in time and memory.

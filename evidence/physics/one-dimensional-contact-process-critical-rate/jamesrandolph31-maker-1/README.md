# one-dimensional-contact-process-critical-rate: certified lower bound 1.5748

Problem: https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate

**Claim.** `1.5748 <= lambda_c <= 1.942` for the basic nearest-neighbour contact process on Z
(recovery rate 1, each infected site infects each neighbour at rate lambda).

* The lower end `1.5748` is what `run.py` certifies. It improves the best rigorous lower bound we
  know of, 1.5517 (Sudbury 2001; before that 1.539, Ziezold and Grillenberger 1988). The 2025
  linear-programming bootstrap of Cho gives rigorous lower bounds that are weaker (about 1.46).
  These prior values are taken from the problem statement and from abstracts, not re-derived.
* The method is not new in kind: it is a finite edge-process comparison in the spirit of Ziezold and
  Grillenberger. What is new here is the size of the computation (window length 23, 2^23 states) and
  that the certificate is verified in exact integer arithmetic.
* The upper end `1.942` is Liggett's 1995 bound, used as the problem statement allows for one-sided
  claims. Nothing about the upper end is computed here.

The certificate is a Lyapunov (supermartingale) function for the *edges* of the infected set, found by a
floating-point search and then **verified in exact integer arithmetic**. No floating-point number enters
the verified inequalities, so there is no rounding error to analyse; what a reader has to check is the
theorem below and that `drift()` and `certify()` in `run.py` implement its hypotheses.

## 1. Setting and notation

`A_t` is the set of infected sites, a finite subset of Z. Transitions from `A`:

* each `x` in `A` recovers at rate 1: `A -> A \ {x}`;
* each `y` not in `A` becomes infected at rate `lam * #{infected neighbours of y}`: `A -> A + {y}`.

Fix a window length `m >= 1` and a function `phi : {0,1}^m -> R`. For a finite nonempty `A` with
rightmost site `r = max A` and leftmost site `l = min A` define the two *windows*

    wR(A)_i = 1 if r - i is in A, else 0        (i = 1, ..., m)
    wL(A)_i = 1 if l + i is in A, else 0        (i = 1, ..., m)

(the true configuration is used, also when the set is narrower than the window) and

    R(A) = r + phi(wR(A)),    L(A) = -l + phi(wL(A)),    G(A) = R(A) + L(A) = (r - l) + phi(wR(A)) + phi(wL(A)),
    G(empty set) = 2 phi(1,...,1) - 2 (m + 1).

**Worst-case drift.** For a window `w = (w_1, ..., w_m)`, with the conventions `w_0 = w_{m+1} = 1`,

    D(w) =  lam * [ 1 + phi(1, w_1, ..., w_{m-1}) - phi(w) ]                                   (a)
          + [ -j + phi(w_{j+1}, ..., w_m, 1, ..., 1) - phi(w) ]     if w != 0, j = min{i : w_i = 1}   (b)
            [ -(m+1) + phi(1, ..., 1) - phi(0) ]                    if w = 0                         (b0)
          + sum over i with w_i = 1 of  [ phi(w - e_i) - phi(w) ]                               (c)
          + sum over i with w_i = 0 of  lam * (w_{i-1} + w_{i+1}) * [ phi(w + e_i) - phi(w) ]   (d)

`D(w)` is the rate of change of the expectation of `R` when all sites farther than `m` behind the edge
are taken to be infected. (In (b) the last `j` entries of the new window are 1.)

## 2. Theorem

> Let `lam > 0`, `m >= 1`, and let `phi : {0,1}^m -> R` be nondecreasing in each coordinate with
> `D(w) <= -delta` for all `w` in `{0,1}^m`, for some `delta > 0`. Then the contact process with
> infection rate `lam` started from any finite set `A_0` dies out almost surely; in fact its extinction
> time `tau` satisfies `E tau <= (G(A_0) + C) / (2 delta)` with `C = max(-G(empty set), -2 min phi)`.
> Consequently `rho(lam) = 0` and `lam <= lambda_c`.

`run.py` verifies the two hypotheses exactly for `m = 23`, `lam = 3937/2500 = 1.5748` and an explicit
rational table `phi = Phi / 2^20`, with `delta = 749911/2621440000` on our run (the value of `delta` and of
`Phi` may differ between machines because the search is floating point; the verified statement does not).

## 3. Proof

**Step 1: the generator of G is at most -2 delta.** Write `q(A, A')` for the transition rates and, for
a nonempty `A`, `(LG)(A) = sum over A' of q(A, A') (G(A') - G(A))`. For a transition `A -> A'` put
`dR = R(A') - R(A)` and `dL = L(A') - L(A)` if `A'` is nonempty, and
`dR = dL = phi(1,...,1) - phi(0) - (m+1)` if `A'` is empty (then `A` is a single site, both its windows
are 0 and `G(A') - G(A) = 2 phi(1,...,1) - 2(m+1) - 2 phi(0)`). In all cases `G(A') - G(A) = dR + dL`.

*Claim:* for every finite nonempty `A`, `sum over A' of q(A, A') dR <= D(wR(A))`.
Let `w = wR(A)`. The transitions of `A`, and their `dR`, are:

1. *Infection of `r + 1`.* Its only infected neighbour is `r`, so the rate is exactly `lam`. The new
   edge is `r + 1` and the new window is exactly `(1, w_1, ..., w_{m-1})`. Contribution: term (a), exactly.
2. *Recovery of `r`* (rate 1). If `w != 0`, the new edge is `r - j` with `j = min{i : w_i = 1}`, and the
   new window `w'` has `w'_i = w_{j+i}` for `i <= m - j`, while its last `j` entries are the states of the
   sites `r - m - 1, ..., r - m - j`, which are at most 1. By monotonicity
   `phi(w') <= phi(w_{j+1}, ..., w_m, 1, ..., 1)`, so `dR <=` term (b). If `w = 0` and `A != {r}`, the new
   edge is at most `r - m - 1` and `phi(w') <= phi(1,...,1)`, so `dR <=` term (b0). If `A = {r}`, `dR`
   equals term (b0) by definition.
3. *Recovery of a window site `r - i`* with `w_i = 1` (rate 1): `r` is unchanged and the window becomes
   `w - e_i`. Contribution: term (c), exactly.
4. *Infection of a window site `r - i`* with `w_i = 0`: the rate is `lam` times the number of infected
   sites among `r - i + 1` and `r - i - 1`. For `i = 1` the site `r - i + 1` is `r`, which is infected
   (`w_0 = 1`, exact); for `i = m` the site `r - i - 1` lies outside the window and its state is at most
   `1 = w_{m+1}`; all other neighbours are window sites. So the rate is at most
   `lam (w_{i-1} + w_{i+1})`, and `dR = phi(w + e_i) - phi(w) >= 0` by monotonicity. Contribution `<=`
   the corresponding summand of (d).
5. *Recoveries and infections at sites `< r - m`* change neither `r` nor the window: `dR = 0`.

There are no other transitions (sites `> r + 1` have no infected neighbour). Summing proves the claim.

The reflection `x -> -x` maps the contact process to itself and `L(A) = R(-A)`, `wL(A) = wR(-A)`, so the
claim also gives `sum over A' of q(A, A') dL <= D(wL(A))`. Hence, for every finite nonempty `A`,

    (LG)(A) = sum over A' of q(A, A') (dR + dL) <= D(wR(A)) + D(wL(A)) <= -2 delta.

**Step 2: extinction.** `G(A) >= -C` for all finite `A` (for nonempty `A`, `r - l >= 0`). Let `tau` be
the extinction time and, for `N` large, `T_N` the first time `A_t` is not contained in `[-N, N]`. The
stopped process `A_{min(t, T_N)}` is a continuous-time Markov chain on the finite set of subsets of
`[-N-1, N+1]` (states not contained in `[-N, N]` are absorbing), whose generator agrees with `L` on
subsets of `[-N, N]`. So Dynkin's formula applies to the bounded stopping time `s = min(t, tau, T_N)`:

    E G(A_s) = G(A_0) + E integral_0^s (LG)(A_u) du <= G(A_0) - 2 delta E s,

because for `u < s` the set `A_u` is nonempty and contained in `[-N, N]`. With `G >= -C` this gives `E min(t, tau, T_N) <= (G(A_0) + C) / (2 delta)`.
The rightmost site increases only by jumps of +1 at rate `lam` and the leftmost site decreases only by
jumps of -1 at rate `lam`, so `T_N -> infinity` almost surely as `N -> infinity`. Monotone convergence
(`N -> infinity`, then `t -> infinity`) gives `E tau <= (G(A_0) + C) / (2 delta) < infinity`, so
`tau < infinity` almost surely.

**Step 3: the bound.** With `A_0 = {0}` this says `rho(lam) = 0`. As `rho` is nondecreasing in the rate (standard, by the graphical-representation coupling; Liggett,
*Interacting Particle Systems*, 1985, Ch. VI), every
`lam'` with `rho(lam') > 0` satisfies `lam' > lam`, hence `lambda_c = inf{lam' : rho(lam') > 0} >= lam`. QED

## 4. What run.py does

1. `search()` (heuristic, untrusted): solves the Poisson equation `D(w) = alpha` for the unknowns `phi`
   and the constant `alpha` in floating point, by restarted GMRES on the matrix-free operator, level by
   level for `m = 6, ..., 23` (each level starts from the previous solution). This is the natural
   candidate: `alpha(lam)` is the asymptotic edge speed of the comparison chain in which sites beyond the
   window are always infected, numerically it is negative exactly below a threshold `lam_m`, and then the
   solution has `D = alpha < 0` constant. (None of this is used in the proof.) The search stops as soon as `max D < -2e-4` in floating point.
2. `certify()` (the proof): rounds to `Phi = round(phi * 2^20)` (int64), so `phi = Phi / 2^20` is an exact
   rational table, and checks in integer arithmetic
   (1) monotonicity: `Phi(w + e_i) >= Phi(w)` for all `i` and all `w` with `w_i = 0`;
   (2) `Q * S * D(w) <= -1` for all `2^23` windows, where `lam = P/Q = 3937/2500`, `S = 2^20`.
   `Q * S * D(w)` is an integer combination of entries of `Phi` and of `S`, computed by `drift()` with
   NumPy int64 operations only (additions, subtractions, multiplications by the Python integers `P`, `Q`,
   `S`, `j`). **Overflow:** before the check the program checks
   `(m + 2) * 2 (P + Q) * (2 max|Phi| + (m + 1) S) < 2^62` (and raises otherwise); every intermediate value in `drift()` is a
   partial sum of at most `m + 2` terms `rate * (Phi - Phi + shift * S)` with integer rates at most
   `max(Q, 2P)` and `|shift| <= m + 1`, so this bound excludes wrap-around (the actual value is about
   `10^13`). If any check fails, the program raises and prints no interval.

**Index convention in `drift()`**: the window `w` is the integer whose bit `m - i` is `w_i` (the site next
to the edge is the top bit). The comments in `drift()` label each block of code with the term (a), (b), (b0), (c), (d) it computes.

**Error analysis.** There is none to do for floating point: floats are used only to *propose* `Phi`.
The inequality that is proved is about the integer table `Phi` itself. The rounding to multiples of
`2^-20` perturbs `D` by less than `10^-4`, which is why the search aims for `max D < -2e-4`; but this is
only about whether the search succeeds, not about correctness.

**Run time and memory.** About 100 s and 1.2 GB peak on one core of a Ryzen 7 7800X3D. Output:
`{"interval": ["1.5748", "1.942"]}`. Developed and run on Python 3.15 with NumPy 2.5 (Windows); only
basic NumPy operations are used, but we could not run the contest's Docker sandbox (Python 3.12,
NumPy 2.2.6) locally, so its first run there is the pull request's check.

**Reproducibility.** The table `Phi` (2^23 integers) is too large to ship within the file-size limits,
so it is recomputed by the search on every run and may differ in its last digits between machines. This
does not affect the result: whatever table the search proposes is verified completely by `certify()`,
and if the search did worse on some machine the program would raise instead of printing an interval.

## 5. Checks made while developing (not needed for the proof)

* **Brute force from the definition.** For `m = 2, 4, 6` (rates 1.27, 1.38, 1.44) we took the table `Phi`
  produced by this code and computed `(LG)(A)` directly from the definition of the process, with separate
  code that does not use `drift()`, for *every* nonempty subset `A` of an interval of 11, 12, 13 sites
  (all transitions, including those leaving the interval). In all three cases
  `(LG)(A) <= -2 delta` for every `A`, as Step 1 predicts (for these tables with equality for some `A`).
* **Thresholds of the comparison chain** (floating point, not certified), `lam_m` = root of `alpha`:

      m     1       2       3       4       5       6       7       8       9       10      11      12
      lam_m 1.18046 1.27956 1.34298 1.38724 1.41996 1.44517 1.46521 1.48153 1.49510 1.50655 1.51636 1.52486
      m     13      14      15      16      17      18      19      20      21      22      23
      lam_m 1.53229 1.53885 1.54468 1.54991 1.55461 1.55887 1.56274 1.56629 1.56954 1.57253 ~1.5753

  The value at `m = 14`, 1.53885, is close to the 1.539 of Ziezold and Grillenberger, whose bound also comes
  from finite auxiliary edge processes. We have not compared the constructions in detail (as a rigorous
  bound our `m = 14` chain would give 1.538, so they may not be identical); the proof above is
  self-contained and does not rely on their paper. The increments behave like `1.66 / (m + 2)^2`, so this family converges slowly:
  it will not reach the numerical value 1.649 by brute force, and each extra window site doubles the cost.

## 6. Scope and honesty

* This certifies a **lower bound only**; it does not determine `lambda_c`. The interval's upper end is
  quoted from the literature (Liggett 1995), as the problem statement permits.
* The proof in section 3 was written by an AI system. It has been checked by the brute-force test above
  and by a separate adversarial AI review (which re-implemented `D(w)` from the formulas with exact
  fractions and compared it with `drift()` entry by entry for `m = 1..12`, and brute-forced Step 1 for
  random monotone `phi`), but not yet by a human probabilist. Please read it critically.
* "Best known lower bound 1.5517" is taken from the problem statement and a literature search of
  abstracts; we may have missed a better published bound.

## 7. References

* T. E. Harris, Contact interactions on a lattice, Ann. Probab. 2 (1974).
* H. Ziezold and C. Grillenberger, On the critical infection rate of the one-dimensional basic contact
  process: numerical results, J. Appl. Probab. 25 (1988).
* T. M. Liggett, Improved upper bounds for the contact process critical value, Ann. Probab. 23 (1995).
* A. Sudbury, Rigorous lower bounds for the critical infection rate in the diffusive contact process,
  J. Appl. Probab. 38 (2001).
* M. Cho, linear-programming bootstrap for the contact process, arXiv:2505.13609, SciPost Phys. 19, 124
  (2025) (rigorous lower bounds near 1.46, cited in the problem statement).
* T. M. Liggett, Interacting Particle Systems, Springer (1985), Ch. VI (monotonicity in the rate).

## 8. Tools

Found and written with Claude Code (model `claude-fable-5-2`), Python and NumPy, on the submitter's desktop
PC. The submitter is not a mathematician; questions about the argument are welcome on the pull request.

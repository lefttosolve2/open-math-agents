# Certified enclosure of the limiting steepness of the extreme Stokes wave

**STATUS (2026-12-13): every proof-level input is closed.**

`run.py` (self-contained, ~1 min on one core; ~2.7 min in the site's Docker sandbox) prints

    d          = 2.94e-10        (residual at the 319 interior nodes)
    max_cell   = 3.66775292474875867e-06   (13 813 rigorous T-evaluations)
    {"interval": ["0.141045728261057", "0.141081537894218"]}      width 3.581e-5

and the literature value `0.14106348398` lies inside, 1.78e-5 from the lower and 1.79e-5
from the upper endpoint.  `claim.json` is this interval **padded outward by 1e-11 on each
side**: `[0.141045728251057, 0.141081537904218]` (width 3.581e-5).  The site's sandbox runs
the same program under Docker with NumPy 2.2.6, where the endpoints are reproduced only to
~1e-14 (a different BLAS moves the last digits of `T`); the 1e-11 pad (3e-7 of the width) is
what makes the re-run's interval fall inside the claim.  Both external constants are at N = 320:

* `Lip = 0.7893` — the **finite-perturbation** (single-sided Lipschitz) constant from
  `lipsteep.py 320 2.30e-05`: interval `[0.789261745, 0.789262081]`, valid for every
  perturbation of sup norm `<= 2.30e-5 >= ||e|| = 2.2543e-5`, not only to first order (the
  first-order value is `0.789181674`; the earlier `0.7024` missed a factor 2,
  `REVIEW_LIP_2026-12-12.md`);
* `qbar <= 0.8373` — the maximum over the three regions below, now with **no unproved
  input**: the corner transition constant is a theorem (`NOTE_TRANSITION.md`), the mid
  region is a 517-point grid with the same cell-0 estimate (`midgrid.py`, `data/mid320.json`),
  and the inter-node cover uses a provable monotone allowance (`NOTE_COVER.md`) instead of
  assuming the monotonicity of the old `(star)` (`NOTE.md` 9.2, now superseded).

**How `qbar` is assembled** (all of it at N = 320, the certificate's own candidate;
`assemble_final.py` reproduces the three numbers):

    qbar = max( corner , mid , bridge )
         = max( 0.648502302 , 0.822764 , 0.837229 ) = 0.837229  ->  0.8373

* **corner**, `0 < s <= sigma_1 = 1/320^2`: `sup_s F(s) <= q_corner + 0.0006 = 0.648502302`
  (`NOTE_TRANSITION.md` + `corner_transition.py`).  `q_corner = 0.6479023016` is the closed
  form of `NOTE.md` 2b; the `0.0006` (= the 4-decimal round-up of the computed `5.293e-4`)
  is the `O(s log(1/s))` transition constant, proved uniformly in `s` (no `s`-cover needed).
  Float truth there: `F(s) <= 0.6480092`.
* **mid**, `sigma_1 <= s <= 1e-3`: `F(s) = int_0^{sigma_1}|W_s| + int_{sigma_1}^1|W_s|`,
  the first piece `<= int_0^{sigma_1/s}|G| + eps1_mid(s)` (closed form + the same transition
  estimate, `corner_transition.eps1_mid`), the second a rigorous `QBar(tcut = sigma_1)`
  bound (`midgrid.py`, `data/mid320.json`, 517 points, `s = 9.7656e-6` to `1e-3`); the gaps
  are covered by `A` of `NOTE_COVER.md`.  `max_j [F_j + A_j] = 0.822764` at `s = 3.8528e-5`.
* **bridge**, `s >= 1e-3`: the 771 rigorous point bounds `F(s_j)` of `data/bridge320.json`
  (`qbar_fast.py` / `bridge320.py`; `max_j F = 0.7645933` at `s = 0.1976`) plus the
  **provable allowance** `A` of `NOTE_COVER.md` / `cover_bound.py`:
  `max_j [F(s_j) + A(s_j,s_{j+1})] = 0.764592 + 0.072637 = 0.837229` at `k = 589`
  (`s = 0.1958380`).  `A` bounds `|F(b)-F(a)|` by the plain triangle inequality
  `int|dK|A1 + int|dJ|`, reduced to `K_w * int|dK(t)|/t dt` with `K_w = sup_t t(A1+tA2)
  = 4.795008913` (rigorous), and the three region sums `I1, I2, I3` are explicit; `A` is
  monotone in the interval length, so the cover needs no monotonicity of `(star)`.

**Steepness functional.** `s_ext(theta) = I1/(2 I2)` with
`I1 = int_0^1 sin(theta) B^{-1/3} dt`, `I2 = int_0^1 cos(theta) B^{-1/3} dt` (Coke/Nekrasov form).

**How the enclosure is built** (interval arithmetic and outward rounding throughout; the only
floating-point step carries an explicit `1e-11 sum|terms| + 1e-13` allowance, ~1e3 x the
measured roundoff):

1. *The candidate.* `theta_c` is the N = 320 solution (`sigma_i = (i/320)^2`, piecewise linear);
   its 321 exact node values (binary rationals) are tabulated in `run.py`.
2. *The residual at the nodes.* A rigorous evaluator of `T` in the **tan coordinate**
   (`x = tan(pi t/2)`, `u = log x`, `v = log tan(pi s/2)`) makes the kernel
   `(1/3pi) Lambda(x/y)` with `Lambda(z) = log coth(w/2)`; after `w = e^s` the integrand is
   analytic and O(1) (no `1/t`, no cot poles).  `d = max_i |theta_c - T(theta_c)| = 2.93e-10`
   at the 319 interior nodes.  The enclosure is a Gauss-Legendre rule plus the
   Trefethen geometric-tail bound; the panel clearance `m` respects the distance to the
   nearest branch point and the order is raised until the tail is below `1e-11`
   (`REVIEW_T_2026-12-12.md`).
3. *The residual inside every cell.* Inside a cell `theta_c` is linear, hence `R'' = -T''` and
   for K+1 equally spaced samples

       sup_cell |R| <= max_j |R(s_j)| + (h/K)^2 / 8 * sup_cell |T''|        (second order)

   -- **no monotonicity of `R'` is assumed**.  `K` is chosen per cell so that the
   interpolation term stays below `1e-7`, and `R(0) = pi/6 - T(0+) = 0` exactly is an
   *analytic* input (an interval evaluation of `T(0)` would give `pm pi/6`, since the kernel
   is singular at `s = 0 == t`).
4. *`sup|T''|`.* From the exact identity
   `T'' = (pi/3) cosh v * int { ... [W(v+w) + W(v-w) - 2W(v)] ... + ... } csch^2 w dw`
   one gets `sup_cell|T''| <= pi^2 cosh(vmax)^2 [4.935 sup|W''|/(3 pi) + sup|T_v|]`.  The sup of
   `|W''|`, `|W'|` must be **global** (the identity integrates `W(v +- w)` with `w` over all of
   R), and the two constants `sup|W''| <= 0.49`, `sup|W'| <= 0.46` are rigorous global bounds
   from `wpp_global.py` (second-order interval AD in `u`, 11 668 panels; the true values are
   0.336 and 0.440).
5. *Contraction and Lipschitz constants.* `qbar <= 0.8373`, so
   `||e|| <= ||R||/(1-qbar)` with `||R|| = max(d, max_cell) = 3.6678e-6`, i.e.
   `||e|| = 2.2543e-5`; the steepness is Lipschitz with `Lip = 0.7893` **on the ball of
   radius `||e||`** (the constant is computed for perturbations of sup norm `<= 2.30e-5`,
   which contains the ball), so `|Delta s_ext| <= Lip ||R||/(1-qbar) = 1.7793e-5`.
6. *The value.* `s_ext(theta_c)` on the same candidate, by `stageA.ThetaC.steepness(sub=4)` at
   N = 320: `[0.14106352148406657, 0.14106374467120916]` (width 2.2e-7).
   The endpoints are printed **rounded outward** (`_fmt15`, exact integer arithmetic).

**Parameters / runtime.** N = 320; 13 813 rigorous evaluations of `T` at ~5-8 ms each, **~1 min at
one core** (~2.7 min in the site's Docker sandbox, which caps a submission at 10 min), ~0.2 GB.  The
per-cell sampling is budgeted by the interpolation bound itself: cell 0 -- whose bound *is* the
global maximum `3.66775292474875867e-06` -- keeps the generic `1e-7` schedule, while every other
cell takes the smallest `K` with `(h/K)^2/8 sup|T''| <= worst/2` (the rest of the room covers its
sampled residual) and doubles `K` only if its measured bound would reach `worst`.  The last cell,
`s = 0.9999`, where the `cosh^2(vmax)` factor of the `T''` pair identity gives
`sup|T''| <= ~5e7`, first measures its own (tiny, `~4e-9`) residual and stops at `K = 8192`.  The
bound formula holds for any `K`, so this is rigorous, and the global maximum -- hence the printed
interval -- is bit-for-bit unchanged.  The auxiliary computations (the candidate solve, `s_ext(theta_c)`, the
771 point bounds, the transition constant `corner_transition.py`, the allowance
`cover_bound.py`, the 517 mid point bounds `midgrid.py`, `Lip`, the global `sup|W''|`) are in
the project's scratch tree (`.oma/scratch/stokes/`) and are cited in the code comments;
`assemble_final.py` there re-derives `qbar` from the two JSON files.

**Proof of the two new inputs (sketch).**

*Corner, uniform in `s`.*  With `y = t/s` one has `s W_s(sy) = G_s(y)`, and the exact identity
`G_s - G = D1 - D2 - D3` splits the error into the kernel term, the `y`-part of the model's
`Psi` and its tail beyond `u = 1`.  Then `|K(s,t) - (1/3pi) log|(1+y)/(1-y)|| <= (pi/12) s t`
(the quadratic terms of `log(sin x / x)` cancel), the cell-0 facts (`B(t)/t` decreasing,
`|psi(t)-1| <= eps0 + C_psi t`, `|t A1(t)/a0 - 1| <= C_1 t` on `[0,T]`), with the constants
`C_1, C_psi, C_phi, C_psi^big, psi_max` proved by panel-wise interval arithmetic on the exact
profile (`sharp_constants.py`; the crude triangle-inequality values of the first version were
2-43x larger), and three elementary integrals bound each piece; the sum is increasing in `s`
(`IL(x) - x L(x) = log(x^2-1)` for `x > 1`), so `sup_s F(s) <= q_corner + E(T)` with
`E = 5.293e-4` at the best `T = 18000 sigma_1`, rounded up to `EPS = 0.0006`.  The same estimate
restricted to `y <= Y = sigma_1/s` is `eps1_mid(s)` (`1.3e-5 .. 5.2e-5`), the cell-0 part of
the mid region.

*Cover, no monotonicity assumed.*  `|F(b)-F(a)| <= int|W_b - W_a| <= NB = int|dK| A1 +
int|dJ|`; exchanging the order in the second term gives `NB <= int|dK|(A1 + t A2) dt
<= K_w K1` with `K1 = int |dK(t)|/t dt` and `K_w = sup_t t(A1 + t A2) = 4.795008913`
(interval arithmetic on the exact profile).  `K1` is bounded on the three regions of
`dK = (A-B)/(3pi)`: region I uses the exact identity `|dK| = K(a,t) - K(b,t)` (since
`K(.,t)` decreases) and the substitution `u = tan(pi s/2)`; region II the mean-value bound
with `sigma(x) <= sin(pi x/2) <= (pi/2) sigma(x)` and the `pi^2 h^2/24` correction of
`log sin`; region III the monotonicity of `e(x) = log x - log sin(pi x/2)` and a split that
keeps `1/t`.  The resulting `I1, I2, I3` are monotone in `h = b-a` (case analysis for the
small `A3` term), so `A = K_w (I1+I2+I3)` grows with the interval and
`sup_{s in [a,b]} F(s) <= F(a) + A(a,b)` needs no monotonicity of `(star)`.  For `b = 1`
(where the `rho` parametrisation degenerates) the constant `A = 0.234428` suffices:
`F(s) <= K_w sup_{s>=0.96} K_cal(s) <= 4.795 * 0.048889 = 0.234425 <= A` for `s >= 0.96` (the
K_cal sup is proved by panel-wise interval arithmetic in both `s` and `t`, the log pole
`t = s` by the primitive; the earlier cruder route gave 0.421538 and then 0.5).  The cost is a 0.4 %
wider interval (`qbar` 0.8366 -> 0.8373).

**Proof-level items — all closed (2026-12-13).**  The three caveats of the previous
version of this file are now theorems; for the record, with what closed each:

* ~~the corner-region `O(s log(1/s))` transition constant (`q_corner + 4e-4`) was not
  written out~~ — **proved** in `NOTE_TRANSITION.md`: `sup_{0<s<=sigma_1} F(s) <=
  q_corner + 0.0006`, via the exact decomposition `G_s - G = D1 - D2 - D3`, the kernel
  bound `|K - (1/3pi)L(t/s)| <= (pi/12) s t`, the profile facts on cell 0, and the three
  explicit integrals.  It also supplies `eps1_mid(s)`, the restricted cell-0 estimate
  used by the mid region.
* ~~the mid region `sigma_1 <= s <= 1e-3` was quoted as `<= 0.71` on the strength of five
  s-values (at N = 160)~~ — **closed**: 517 rigorous point bounds on a geometric grid
  (`midgrid.py`, `data/mid320.json`; the smooth part by `QBar(tcut = sigma_1)`, the cell-0
  part by `int_0^Y|G| + eps1_mid`), covered by the allowance `A` of `NOTE_COVER.md`;
  `max [F + A] = 0.822764` at `s = 3.8528e-5`.  (Truth in the region: 0.6436-0.6473.)
* ~~the gap cover `sup_{s in [s_j,s_{j+1}]} F(s) <= F(s_j) + (star)(s_j,s_{j+1})` needed
  the monotonicity of `(star)` in `s_{j+1}`, which was only checked on a grid~~ — **no
  longer needed**: `NOTE_COVER.md` proves a different allowance `A(a,b)` (plain triangle
  inequality, `A >= NB >= |F(b)-F(a)|`) which is monotone in the interval length by an
  explicit case analysis, so the cover is immediate.  Its cost is 0.5 % of `qbar`
  (0.8373 against the unproven 0.8366).  The old `(star)` (`star320.py`,
  `data/star320.json`) is kept for the numerics but is no longer an input of the proof.

The closure of these three items is checked end-to-end in `VERIFY_2026-12-13.md`
(independent re-derivation of each lemma, the numerics of every constant, and the
reproduction of the certificate).

**References.** Kobayashi, *IMA J. Appl. Math.* 75 (2010) 647-675 (global uniqueness of the
extreme wave, the structural input any certificate needs); Deconinck, Dyachenko, Lushnikov,
Semenova (2022) for `s_ext = 0.14106348398...`; Locke & Pelinovsky, *Appl. Math. Lett.* 161
(2025) 109359 (the corner is a `zeta^{2/3}` branch point in conformal coordinates; hence the
Nekrasov formulation here).

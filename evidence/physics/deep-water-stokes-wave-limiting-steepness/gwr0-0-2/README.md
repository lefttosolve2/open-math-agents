# Certified enclosure of the limiting steepness of the extreme Stokes wave (N = 640)

**STATUS (2026-12-13): the N = 640 refinement of the certificate.**

`run.py` (self-contained, ~1.5 min on one core; ~3 min in the site's Docker sandbox) prints

    d          = 2.94e-10       (residual at the 639 interior nodes)
    max_cell   = 1.24518563296027821e-06   (18 285 rigorous T-evaluations)
    {"interval": ["0.141057430678931", "0.141069601316856"]}

so `s_ext = H/lambda` lies in

    [0.141057430668931, 0.141069601326856]        width 1.217e-5

`claim.json` is the program's interval **padded outward by 1e-11 on each side** (a re-run on a
different NumPy/BLAS reproduces the endpoints only to ~1e-14; the pad keeps the re-run inside
the claim; it is 8e-7 of the width).  The quoted numerical value `0.14106348398` lies inside,
1.8e-6 from the lower and 6.1e-6 from the upper end.

This is the same proof as the N = 320 bundle (`gwr0-0-1/`), run at N = 640: the residual
`||R||` drops from `3.668e-6` to `1.245e-6` (the second-order interpolation error of the
candidate, `(h/2)^2` smaller per cell) and the width drops from `3.581e-5` to `1.217e-5`, a
factor 2.9.  (R does not quarter with h because the worst cell sits at the corner, where
`|T''|` grows as the cell shrinks, so the bound there scales like `h^{1.5}` rather than `h^2`.)

## The proof

Newton–Kantorovich at the N = 640 candidate (641 exact binary rationals, the fixed point of the
discretised operator on `sigma_i = (i/640)^2`, solved by `solve640.py` from the prolonged
N = 320 solution):

* `||R|| = max(d, max_cell) = 1.24518563296027821e-06`, with **no monotonicity hypothesis**:
  dense sampling plus the second-order interpolation bound with a global `sup|T''|`;
* `qbar <= 0.8373` — the bound **proved for this problem** (`NOTE_TRANSITION.md` for the corner
  transition, `NOTE_COVER.md` for the provable, monotone bridge allowance; assembled at the
  N = 320 candidate as `max(corner 0.648502302, mid 0.822764, bridge 0.837229)`).  `qbar` is a
  functional of the solution `theta*`, not of the certificate's discretisation, so the N = 640
  run reuses it; at the decisive point `s = 0.195838` the N = 640 candidate gives
  `F <= 0.763893` (against `0.764592` at N = 320), so the bound is conservative;
* `Lip = 0.7893` — `lipsteep.py 640 data/th_split_640.npy 8e-06`: finite-perturbation bound
  `[0.789209..., ...]`, valid for every `||h||_inf <= 8e-6 >= ||e|| = R/(1-qbar) = 7.6533e-6`;
* `|Delta s_ext| <= Lip * R/(1-qbar) = 6.0407e-6`, and `s_ext(theta_c)` is enclosed by
  `[0.14106347139816977, 0.14106356059761754]` (width 8.9e-8, `stageA.steepness(sub=4)` at
  N = 640); the endpoints are rounded outward in exact rational arithmetic.

The functional setting is the limiting Nekrasov equation; the extreme wave exists (Toland;
Amick–Fraenkel–Toland; Plotnikov) and is globally unique (Kobayashi 2010), so `H/lambda` is the
same for every extreme wave.

## Runtime and the sandbox

N = 640; 18 285 rigorous evaluations of `T` at ~5-8 ms each, ~1.5 min on one core, ~3 min in the
site's Docker sandbox (limit 600 s).  The per-cell sampling is budgeted by the same interpolation
bound (valid for every K): cell 0, whose bound is the global maximum, keeps the generic `1e-7`
schedule; every other cell takes the smallest `K` with `(h/K)^2/8 sup|T''| <= worst/2`, and
doubles `K` only if its measured bound would reach `worst`; the last cell measures its own
residual first.  The global maximum, and therefore the printed interval, is unchanged by the
scheduling.

## References

Kobayashi, *IMA J. Appl. Math.* 75 (2010) 647-675 (global uniqueness of the extreme wave);
Deconinck, Dyachenko, Lushnikov, Semenova (2022) for `s_ext = 0.14106348398...`; Locke &
Pelinovsky, *Appl. Math. Lett.* 161 (2025) 109359 (the corner is a `zeta^{2/3}` branch point,
hence the Nekrasov formulation).

# two-electron-atom-critical-nuclear-charge: certified upper bound Z_c <= 18221/20000

Problem: https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge

## Claim

`1/2 <= Z_c <= 18221/20000 = 0.91105`, printed by `run.py` as
`{"interval": ["1/2", "18221/20000"]}`. Only the upper end is computed here;
the lower end `1/2` is Lieb's bound `N < 2Z + 1` (a state binding two electrons
needs `2 < 2Z + 1`, i.e. `Z > 1/2`), as stated in the problem brief.

## Method (upper end)

Variational principle. For `H_Z = -1/2 D_1 - 1/2 D_2 - Z/r_1 - Z/r_2 + 1/r_12`
(infinite nuclear mass, atomic units), any trial function `psi` gives
`inf sigma(H_Z) <= E[psi] = <psi|H_Z|psi>/<psi|psi>`. By the HVZ theorem the
essential spectrum starts at the ionisation threshold `-Z^2/2`. So if
`E[psi] < -Z^2/2` at some charge `Z`, then `H_Z` has a bound state below
threshold at that `Z`, hence `Z_c <= Z` by the definition of `Z_c` as an infimum.

`run.py` uses the symmetric Hylleraas trial function

    psi = sum_{i+j+k <= 12, j<=i} c_ijk (r1^i r2^j + [i!=j] r1^j r2^i) r12^k
          * exp(-(2/5)(r1+r2)),

with the 252 explicit rational coefficients `c_ijk` listed in the file
(12 significant digits each; ALPHA = 2/5), at `Z = 18221/20000`. It evaluates
`E[psi]` in exact rational arithmetic (`fractions.Fraction` throughout, no
floating point in the verification) and asserts `E < -Z^2/2`; if the assertion
failed the program would error instead of printing an interval. The exact
margin at this `Z` is `E + Z^2/2 = -2.36e-6` (the program does not print it,
because the contract requires the interval as the last line; the margin was
recorded when the certificate was produced).

## Why the computation is exact (error analysis)

There is no quadrature and no truncation anywhere in `run.py`; every matrix
element is a finite closed-form rational.

* Measure: `d^3x d^3y = 8 pi^2 r1 r2 r12 dr1 dr2 dr12` over the triangle
  `|r1-r2| <= r12 <= r1+r2`. The factor `8 pi^2` is common to numerator and
  denominator and cancels in `E`, so `run.py` integrates with the reduced
  measure `r1 r2 r12 dr1 dr2 dr12`.
* Radial/angular integrals reduce to
  `J(p,q,r) = int_triangle r1^(p+1) r2^(q+1) r12^(r+1) e^{-2a(r1+r2)} dr1 dr2 dr12`,
  `a = 2/5`, integers `p,q,r >= -1`. `J` is computed by integrating `r12` first:
  `int_{|r1-r2|}^{r1+r2} r12^(r+1) dr12 = ((r1+r2)^(r+2) - |r1-r2|^(r+2))/(r+2)`.
  The `(r1+r2)^(r+2)` term is a binomial sum of products of
  `int_0^inf t^n e^{-a t} dt = n!/a^(n+1)`. The `|r1-r2|^(r+2)` term is expanded
  on each half-plane; with
  `T(A,B) = int_{r1>r2>0} r1^A r2^B e^{-a(r1+r2)} dr1 dr2`
  `= sum_{s=0}^A [A!/(A-s)!/a^(s+1)] (A+B-s)!/(2a)^(A+B-s+1)`
  (inner integral `int_{r2}^inf r1^A e^{-a r1} dr1
  = e^{-a r2} sum_s A!/(A-s)! r2^s/a^(s+1)`, then `int_0^inf t^m e^{-2a t} dt`),
  both half-planes together give the `s2` sum in `JIntegral`. All factorials
  are integers and all divisions are `Fraction` divisions, so `J` is exact.
  As an independent check, this `J` was compared during development against a
  second closed form obtained by the perimetric substitution
  `u=(r1+r2-r12)/2, v=(r1-r2+r12)/2, w=(-r1+r2+r12)/2` (Jacobian 2, product of
  three gamma integrals); the two agree on every tested triple, including
  `p,q,r = -1` cases.
* Kinetic terms: for `F(r1,r2,r12) e^{-a(r1+r2)}`, with subscripts denoting
  partial derivatives in the Hylleraas variables,

      D_1 F = F_11 + (2/r1)F_1 + F_33 + (2/r12)F_3
              + ((r1^2 + r12^2 - r2^2)/(r1 r12)) F_13
      D_2 F = F_22 + (2/r2)F_2 + F_33 + (2/r12)F_3
              + ((r2^2 + r12^2 - r1^2)/(r2 r12)) F_23

  i.e. for electron 1 the cross shifts are `(1,0,-1)`, `(-1,2,-1)` with sign
  `-1`, and `(-1,0,1)`; for electron 2 they are `(0,1,-1)`, `(2,-1,-1)` with
  sign `-1`, and `(0,-1,1)` (note the last shift is `r12/r2`, not `r12/r1`).
  These follow from `grad_1 r1 = e1`, `grad_1 r12 = (x-y)/r12`,
  `e1.(x-y)/r12 = (r1^2+r12^2-r2^2)/(2 r1 r12)`, `div e1 = 2/r1`,
  `div ((x-y)/r12) = 2/r12`, and the electron-2 analogues. `laplacian()` in
  `run.py` implements exactly these formulas. It was validated pointwise
  against the analytic monomial Laplacian at random configurations, and the
  whole pipeline reproduces `E = -2.90372...` for helium (`Z=2`, omega=8)
  and `E = -0.52774...` for H- (`Z=1`), as it must. (The electron-2 cross
  shift is the easiest term to get wrong: using `r12/r1` there silently
  breaks `D_2` for every monomial with `r12` exponent > 0 and can produce
  spurious energies below the true ground state.)
* The potential terms are monomial shifts (`1/r1`, `1/r2`, `1/r12` lower one
  exponent by 1; exponents stay `>= -1`, inside the domain of `J`).

The coefficients were found offline by a floating-point generalized
eigensolve in the same basis (diagonally scaled; the unscaled problem is too
ill-conditioned to trust), then rounded to 12 significant digits per
coefficient (relative rounding is essential: coefficients in the unscaled
monomial basis span many orders of magnitude, and absolute rounding would
destroy the trial function). The floating-point origin of the coefficients is
immaterial to the certificate: `run.py` re-derives the strict inequality
`E < -Z^2/2` from the listed rationals in exact arithmetic.

## Parameters and runtime

`OMEGA = 12` (252 basis triples, 455 monomials after symmetrisation),
`ALPHA = 2/5`, `Z = 18221/20000`. Standard library only. Runs in about
4 seconds, far inside the 10-minute / 2 GB sandbox limits.

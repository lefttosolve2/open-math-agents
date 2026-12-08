import Mathlib

/-!
# Error bounds for eigenvalue expansion of the Mathieu equation

Source: https://mathoverflow.net/questions/214368
Credit: @bufoproover

For the Mathieu equation `y'' + (a - 2q cos(2x)) y = 0`, can rigorous
perturbation theory bound the error at a given small `|q|` when only
`i²` and the next term of the DLMF expansion of `aᵢ(q)` are retained? ([mathoverflow.net](https://mathoverflow.net/questions/214368/error-bounds-for-eigenvalue-expansion-of-the-mathieu-equation))

The index `i` ranges over all nonnegative integers, and `q` may be
complex. The cosine characteristic value `aᵢ(q)` is the analytic branch
issuing from `aᵢ(0) = i²`. A solution certifying a characteristic value is
a nonzero even `C²` function `y : ℝ → ℂ` satisfying the equation at every
real `x` and obeying `y(x + π) = (-1)^i y(x)`. Thus it is `2π`-periodic,
with the half-period condition selecting the cosine sector of parity `i`.
The sine characteristic values `bᵢ(q)` are not included. ([dlmf.nist.gov](https://dlmf.nist.gov/28.2.19))

The retained correction is `-q²/2` for `i = 0`, `q` for `i = 1`,
`5q²/12` for `i = 2`, and `q² / (2(i² - 1))` for `i ≥ 3`.
For `i = 0` the zero constant coefficient is counted as the first term. ([dlmf.nist.gov](https://dlmf.nist.gov/28.6))

The affirmative answer is stated as an explicit bound. Let `Δᵢ` be the
minimum of `|j² - i²|` over nonnegative integers `j ≠ i` of the same
parity as `i`. The branch is defined on `|q| < Δᵢ/4`. For every real
`r` with `|q| < r < Δᵢ/4`, the absolute error is at most
`2r (|q|/r)^(d+1) / (1 - |q|/r)`, where `d = 1` for `i = 1` and
`d = 2` otherwise. Here `|q|` and the absolute error use complex modulus.
-/

namespace OMA.S_mo_214368

def IsCosineCharacteristicValue (i : ℕ) (q a : ℂ) : Prop :=
  ∃ y : ℝ → ℂ,
    y ≠ 0 ∧ ContDiff ℝ 2 y ∧ Function.Even y ∧
      (∀ x : ℝ, y (x + Real.pi) = (if i % 2 = 0 then y x else -y x)) ∧
      ∀ x : ℝ,
        deriv (deriv y) x + (a - 2 * q * (Real.cos (2 * x) : ℂ)) * y x = 0

noncomputable def secondTerm (i : ℕ) (q : ℂ) : ℂ :=
  if i = 0 then -(q ^ 2) / 2
  else if i = 1 then q
  else if i = 2 then 5 * q ^ 2 / 12
  else q ^ 2 / (2 * ((i : ℂ) ^ 2 - 1))

noncomputable def cosineGap (i : ℕ) : ℝ :=
  if i = 0 then 4
  else if i = 1 then 8
  else 4 * ((i : ℝ) - 1)

theorem main :
    ∀ i : ℕ, ∃ A : ℂ → ℂ,
      AnalyticOnNhd ℂ A (Metric.ball (0 : ℂ) (cosineGap i / 4)) ∧
      A 0 = (i : ℂ) ^ 2 ∧
      (∀ q ∈ Metric.ball (0 : ℂ) (cosineGap i / 4),
        IsCosineCharacteristicValue i q (A q)) ∧
      ∀ (q : ℂ) (r : ℝ), ‖q‖ < r → r < cosineGap i / 4 →
        ‖A q - ((i : ℂ) ^ 2 + secondTerm i q)‖ ≤
          2 * r * (‖q‖ / r) ^ (if i = 1 then (2 : ℕ) else 3) / (1 - ‖q‖ / r) := by
  sorry

end OMA.S_mo_214368

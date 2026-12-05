import OMAStatements.S_mo_382398
import Mathlib

/-!
# Positivity in a Volterra equation with nonnegative forcing

Proves `OMA.S_mo_382398.main`:
On `[0, t]` (`0 ≤ t`), nonnegativity of `K t s` and `F (x s)` gives
`0 ≤ K t s * F (x s)` for all `s ∈ Set.Icc 0 t`, hence
`0 ≤ ∫ s in (0 : ℝ)..t, K t s * F (x s)` by `intervalIntegral.integral_nonneg`,
and therefore `x₀ ≤ x t`.
-/

open OMA.S_mo_382398

open OMA.S_mo_382398 in
theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hx
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, K t s * F (x s) :=
    intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hK s hs) (hF s hs)
  linarith

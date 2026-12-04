import Mathlib

/-!
# A continuous function with f(x) ≥ 2 off 0 has f(0) ≥ 2

The question takes a continuous `f : ℝ → ℝ` with `f(x) ≥ 2` for every `x ≠ 0` and asks to show `f(0) ≥ 2`.

Source: https://math.stackexchange.com/questions/2009352
-/

namespace OMA.S_mse_2009352

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x : ℝ, x ≠ 0 → 2 ≤ f x) → 2 ≤ f 0 := by
  sorry

end OMA.S_mse_2009352

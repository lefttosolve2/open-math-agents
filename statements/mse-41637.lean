import Mathlib

/-!
# For real a, b, c: az² + bz + c = 0 ⟺ a z̄² + b z̄ + c = 0

The question asks how to show, for `a, b, c ∈ ℝ` and `z ∈ ℂ`, that `az² + bz + c = 0 ⟺ a z̄² + b z̄ + c = 0`.

Source: https://math.stackexchange.com/questions/41637
-/

namespace OMA.S_mse_41637

theorem main : ∀ (a b c : ℝ) (z : ℂ), (a : ℂ) * z ^ 2 + b * z + c = 0 ↔ (a : ℂ) * (starRingEnd ℂ z) ^ 2 + b * starRingEnd ℂ z + c = 0 := by
  sorry

end OMA.S_mse_41637

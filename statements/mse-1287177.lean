import Mathlib

/-!
# ∃z ∀x>0, (∃y, y − x = y/x) ↔ x ≠ z

The question asks to prove `∃ z ∀ x ∈ ℝ⁺ [∃ y (y − x = y/x) ↔ x ≠ z]`, with all variables real.

Source: https://math.stackexchange.com/questions/1287177
-/

namespace OMA.S_mse_1287177

theorem main : ∃ z : ℝ, ∀ x : ℝ, 0 < x → ((∃ y : ℝ, y - x = y / x) ↔ x ≠ z) := by
  sorry

end OMA.S_mse_1287177

import Mathlib

/-!
# 1/x ≥ 3 - 2√x for positive x, with equality exactly at x = 1

The question asks to show `1/x ≥ 3 - 2√x` for all positive real `x` and to describe when equality holds.
Formalized here: the inequality, and equality iff `x = 1`.

Source: https://math.stackexchange.com/questions/1929829
-/

namespace OMA.S_mse_1929829

theorem main : ∀ x : ℝ, 0 < x → (1 / x ≥ 3 - 2 * Real.sqrt x ∧ (1 / x = 3 - 2 * Real.sqrt x ↔ x = 1)) := by
  sorry

end OMA.S_mse_1929829

import Mathlib

/-!
# Solve |(x-4)/(x+5)| <= 4

The question asks to solve `|(x-4)/(x+5)| ≤ 4`.
Formalized here for real `x ≠ -5`: the inequality holds iff `x ≤ -8` or `x ≥ -16/5`.

Source: https://math.stackexchange.com/questions/4299840
-/

namespace OMA.S_mse_4299840

theorem main : ∀ x : ℝ, x ≠ -5 → (|(x - 4) / (x + 5)| ≤ 4 ↔ x ≤ -8 ∨ -16 / 5 ≤ x) := by
  sorry

end OMA.S_mse_4299840

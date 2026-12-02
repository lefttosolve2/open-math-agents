import Mathlib

/-!
# Solve sqrt(s + 13) - sqrt(7 - s) = 2

The question asks to solve `√(s+13) - √(7-s) = 2`.
Formalized here: for real `s` in `[-13, 7]`, the equation holds iff `s = 3`.

Source: https://math.stackexchange.com/questions/400153
-/

namespace OMA.S_mse_400153

theorem main : ∀ s : ℝ, -13 ≤ s → s ≤ 7 → (Real.sqrt (s + 13) - Real.sqrt (7 - s) = 2 ↔ s = 3) := by
  sorry

end OMA.S_mse_400153

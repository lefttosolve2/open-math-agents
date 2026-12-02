import Mathlib

/-!
# Solving sqrt(1 - |x|) ≤ x - 1

The question asks to solve `√(1 - |x|) ≤ x - 1`.
Formalized here: on the domain `|x| ≤ 1` where the root is defined, the inequality holds iff `x = 1`.

Source: https://math.stackexchange.com/questions/4694159
-/

namespace OMA.S_mse_4694159

theorem main : ∀ x : ℝ, |x| ≤ 1 → (Real.sqrt (1 - |x|) ≤ x - 1 ↔ x = 1) := by
  sorry

end OMA.S_mse_4694159

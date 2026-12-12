import Mathlib

/-!
# The solutions of x^2 + |x - 1| ≤ 1

The question asks for the set of all real `x` with `x^2 + |x - 1| ≤ 1`.
Formalized here: the inequality holds iff `0 ≤ x ≤ 1`.

Source: https://math.stackexchange.com/questions/2979750
-/

namespace OMA.S_mse_2979750

theorem main : ∀ x : ℝ, x ^ 2 + |x - 1| ≤ 1 ↔ (0 ≤ x ∧ x ≤ 1) := by
  sorry

end OMA.S_mse_2979750

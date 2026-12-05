import Mathlib

/-!
# If x² ≤ x then 0 ≤ x ≤ 1

The question asks for an algebraic proof that `x² ≤ x` implies `0 ≤ x ≤ 1`.
Formalized here: for every real `x`, `x ^ 2 ≤ x → 0 ≤ x ∧ x ≤ 1`.

Source: https://math.stackexchange.com/questions/1770047
-/

namespace OMA.S_mse_1770047

theorem main : ∀ x : ℝ, x ^ 2 ≤ x → 0 ≤ x ∧ x ≤ 1 := by
  sorry

end OMA.S_mse_1770047

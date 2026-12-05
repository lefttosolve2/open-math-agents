import Mathlib

/-!
# Exactly one integer n with x ≤ n < x + 1

The question asks how to show that for every real `x` there is a unique integer `n` with `x ≤ n < x + 1`.
Formalized here: `∀ x, ∃! n : ℤ, x ≤ n ∧ n < x + 1`.

Source: https://math.stackexchange.com/questions/4456522
-/

namespace OMA.S_mse_4456522

theorem main : ∀ x : ℝ, ∃! n : ℤ, x ≤ (n : ℝ) ∧ (n : ℝ) < x + 1 := by
  sorry

end OMA.S_mse_4456522

import Mathlib

/-!
# For x > 0 there is N with x > 1/N > 0

The question asks for a proof that for any positive real `x` there is a positive integer `N` with `x > 1/N > 0`.
Formalized here: `∃ N : ℕ, 0 < N ∧ 1/N < x`.

Source: https://math.stackexchange.com/questions/991530
-/

namespace OMA.S_mse_991530

theorem main : ∀ x : ℝ, 0 < x → ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < x := by
  sorry

end OMA.S_mse_991530

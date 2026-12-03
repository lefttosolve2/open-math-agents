import Mathlib

/-!
# Existence and uniqueness of a positive n-th root

The question asks for a proof that for positive real `a` and natural `n` there is exactly one positive real `x` with `x^n = a`.
Formalized here: for `a > 0` and `n > 0`, there is a unique `x > 0` with `x ^ n = a`.

Source: https://math.stackexchange.com/questions/456465
-/

namespace OMA.S_mse_456465

theorem main : ∀ (a : ℝ) (n : ℕ), 0 < a → 0 < n → ∃! x : ℝ, 0 < x ∧ x ^ n = a := by
  sorry

end OMA.S_mse_456465

import Mathlib

/-!
# If Ax² + Bx + C is an integer at every integer, then 2A, A+B, C are integers

The question asks to prove that if `f(x) = Ax² + Bx + C` takes integer values at all integers, then `2A`, `A+B` and `C` are integers.
Formalized here for real `A B C`.

Source: https://math.stackexchange.com/questions/740369
-/

namespace OMA.S_mse_740369

theorem main : ∀ A B C : ℝ, (∀ n : ℤ, ∃ m : ℤ, A * (n : ℝ) ^ 2 + B * n + C = m) → (∃ k : ℤ, 2 * A = k) ∧ (∃ k : ℤ, A + B = k) ∧ (∃ k : ℤ, C = k) := by
  sorry

end OMA.S_mse_740369

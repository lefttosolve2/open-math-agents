import Mathlib

/-!
# Solutions of a^n + b^n = a + b for all n

The question asks whether the only real solutions of `a^n + b^n = a + b` for all `n ≥ 1` are `(1,0)`, `(0,1)` and `(0,0)`.
Formalized here: the claim is false, because `a = b = 1` also satisfies all the equations; stated as the negation of
the claim for real `a, b`.

Source: https://math.stackexchange.com/questions/2699800
-/

namespace OMA.S_mse_2699800

theorem main : ¬ ∀ a b : ℝ, (∀ n : ℕ, 1 ≤ n → a ^ n + b ^ n = a + b) → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 0) := by
  sorry

end OMA.S_mse_2699800

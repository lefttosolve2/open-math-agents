import Mathlib

/-!
# (a+b)^(1/n) ≤ a^(1/n) + b^(1/n)

The question asks to prove `(a+b)^(1/n) ≤ a^(1/n) + b^(1/n)`.
Formalized here for real `a b ≥ 0` and a positive natural `n`.

Source: https://math.stackexchange.com/questions/2027044
-/

namespace OMA.S_mse_2027044

theorem main : ∀ (a b : ℝ) (n : ℕ), 0 ≤ a → 0 ≤ b → 0 < n → (a + b) ^ ((1 : ℝ) / n) ≤ a ^ ((1 : ℝ) / n) + b ^ ((1 : ℝ) / n) := by
  sorry

end OMA.S_mse_2027044

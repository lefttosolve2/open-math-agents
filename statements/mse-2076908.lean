import Mathlib

/-!
# eˣ, xeˣ, x²eˣ are linearly independent over ℝ

The question: prove that `eˣ`, `xeˣ` and `x²eˣ` are linearly independent over `ℝ`. Stated as: if `a eˣ + b xeˣ + c x²eˣ = 0` for all real `x`, then `a = b = c = 0`. Dividing by `eˣ > 0` gives `a + bx + cx² = 0` for all `x`; `x = 0, 1, −1` force `a = b = c = 0`.

Source: https://math.stackexchange.com/questions/2076908
-/

namespace OMA.S_mse_2076908

theorem main : ∀ a b c : ℝ, (∀ x : ℝ, a * Real.exp x + b * (x * Real.exp x) + c * (x ^ 2 * Real.exp x) = 0) → a = 0 ∧ b = 0 ∧ c = 0 := by
  sorry

end OMA.S_mse_2076908

import Mathlib

/-!
# (1 + x/n)^n < e^x for x > 0 and positive integer n

The question asks to show that `(1 + x/n)^n < e^x` when `n` is a positive integer and `x > 0`.
Formalized here exactly so, with `x` real and `n` natural.

Source: https://math.stackexchange.com/questions/1645220
-/

namespace OMA.S_mse_1645220

theorem main : ∀ x : ℝ, ∀ n : ℕ, 0 < x → 0 < n → (1 + x / n) ^ n < Real.exp x := by
  sorry

end OMA.S_mse_1645220

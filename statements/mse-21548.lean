import Mathlib

/-!
# n⁵/5 + n³/3 + 7n/15 is an integer for every integer n

The question asks to show that `(1/5)n⁵ + (1/3)n³ + (7/15)n` is an integer for every integer `n`.
Formalized here with the expression evaluated in ℚ.

Source: https://math.stackexchange.com/questions/21548
-/

namespace OMA.S_mse_21548

theorem main : ∀ n : ℤ, ∃ k : ℤ, (1 / 5 : ℚ) * n ^ 5 + (1 / 3 : ℚ) * n ^ 3 + (7 / 15 : ℚ) * n = k := by
  sorry

end OMA.S_mse_21548

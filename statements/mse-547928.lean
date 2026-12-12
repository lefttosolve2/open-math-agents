import Mathlib

/-!
# min of a + b + 1/(ab) for a, b > 0 with a^2 + b^2 = 1 is 2 + √2

The question asks for the minimum of `a + b + 1/(ab)` when `a^2 + b^2 = 1`, for positive `a, b` (the case the question works in).
Formalized here as `IsLeast`: the minimum is `2 + √2`.

Source: https://math.stackexchange.com/questions/547928
-/

namespace OMA.S_mse_547928

theorem main : IsLeast {v : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧ v = a + b + 1 / (a * b)} (2 + Real.sqrt 2) := by
  sorry

end OMA.S_mse_547928

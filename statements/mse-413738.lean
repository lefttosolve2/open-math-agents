import Mathlib

/-!
# An identity for (a-b)^3 + (b-c)^3 + (c-a)^3

The question asks to prove `(a-b)^3 + (b-c)^3 + (c-a)^3 - 3(a-b)(b-c)(c-a) = 0`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/413738
-/

namespace OMA.S_mse_413738

theorem main : ∀ a b c : ℝ, (a - b) ^ 3 + (b - c) ^ 3 + (c - a) ^ 3 - 3 * (a - b) * (b - c) * (c - a) = 0 := by
  sorry

end OMA.S_mse_413738

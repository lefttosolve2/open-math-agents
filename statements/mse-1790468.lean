import Mathlib

/-!
# 5Z + 3Z = Z

The question asks how to show `5ℤ + 3ℤ = ℤ`.
Formalized here: every integer `n` can be written as `5 a + 3 b` with integers `a, b`.

Source: https://math.stackexchange.com/questions/1790468
-/

namespace OMA.S_mse_1790468

theorem main : ∀ n : ℤ, ∃ a b : ℤ, n = 5 * a + 3 * b := by
  sorry

end OMA.S_mse_1790468

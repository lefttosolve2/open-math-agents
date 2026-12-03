import Mathlib

/-!
# 12x^2 - y^2 = 1 has no integer solutions

The question asks for a proof that `12x^2 - y^2 = 1` has no integer solutions.
Formalized here: for all integers `x, y`, `12x^2 - y^2 ≠ 1` (reduce modulo `3`).

Source: https://math.stackexchange.com/questions/1886225
-/

namespace OMA.S_mse_1886225

theorem main : ∀ x y : ℤ, 12 * x ^ 2 - y ^ 2 ≠ 1 := by
  sorry

end OMA.S_mse_1886225

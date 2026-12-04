import Mathlib

/-!
# Reals x, y > 1 with x^2/(y−1) + y^2/(x−1) = 8

The question asks to find all real numbers `x, y > 1` such that `x^2/(y-1) + y^2/(x-1) = 8`.
Formalized here with the answer: the only solution is `x = y = 2`.

Source: https://math.stackexchange.com/questions/1596327
-/

namespace OMA.S_mse_1596327

theorem main : ∀ x y : ℝ, 1 < x → 1 < y → (x ^ 2 / (y - 1) + y ^ 2 / (x - 1) = 8 ↔ x = 2 ∧ y = 2) := by
  sorry

end OMA.S_mse_1596327

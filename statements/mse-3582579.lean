import Mathlib

/-!
# If 3^(15a) = 5^(5b) = 15^(3c) then 5ab - bc - 3ac = 0

The question asks to show `5ab - bc - 3ac = 0` given `3^(15a) = 5^(5b) = 15^(3c)`.
Formalized here for real `a b c` with real powers, as two equations.

Source: https://math.stackexchange.com/questions/3582579
-/

namespace OMA.S_mse_3582579

theorem main : ∀ a b c : ℝ, (3 : ℝ) ^ (15 * a) = (5 : ℝ) ^ (5 * b) → (5 : ℝ) ^ (5 * b) = (15 : ℝ) ^ (3 * c) → 5 * a * b - b * c - 3 * a * c = 0 := by
  sorry

end OMA.S_mse_3582579

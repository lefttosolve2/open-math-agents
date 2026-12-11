import Mathlib

/-!
# If x < y < 0 then x² > y²

The question asks for a proof that `x < y < 0` implies `x² > y²`.
Formalized here: for real `x, y`, that implication.

Source: https://math.stackexchange.com/questions/2916168
-/

namespace OMA.S_mse_2916168

theorem main : ∀ x y : ℝ, x < y → y < 0 → y ^ 2 < x ^ 2 := by
  sorry

end OMA.S_mse_2916168

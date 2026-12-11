import Mathlib

/-!
# 11 is not a sum of 4's and 5's

The question asks for a proof that `11` is not a sum of `4`'s and `5`'s.
Formalized here: there are no natural numbers `x, y` with `4x + 5y = 11`.

Source: https://math.stackexchange.com/questions/3113437
-/

namespace OMA.S_mse_3113437

theorem main : ¬ ∃ x y : ℕ, 4 * x + 5 * y = 11 := by
  sorry

end OMA.S_mse_3113437

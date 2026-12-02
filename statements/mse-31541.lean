import Mathlib

/-!
# A real number equal to its cube plus its square plus 1

The question asks how to show that there is a real number that equals its cube plus its square plus `1`.
Formalized here: there is a real `x` with `x = x ^ 3 + x ^ 2 + 1`.

Source: https://math.stackexchange.com/questions/31541
-/

namespace OMA.S_mse_31541

theorem main : ∃ x : ℝ, x = x ^ 3 + x ^ 2 + 1 := by
  sorry

end OMA.S_mse_31541

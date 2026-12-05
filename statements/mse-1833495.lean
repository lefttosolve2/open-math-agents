import Mathlib

/-!
# The only natural solution of 10^x = 11^y - 1 is x = y = 1

The question asks for all solutions of `10^x = 11^y - 1`. Formalized over natural numbers `x, y`: the equation holds exactly when `x = 1` and `y = 1`.

Source: https://math.stackexchange.com/questions/1833495
-/

namespace OMA.S_mse_1833495

theorem main : ∀ x y : ℕ, 10 ^ x = 11 ^ y - 1 ↔ x = 1 ∧ y = 1 := by
  sorry

end OMA.S_mse_1833495

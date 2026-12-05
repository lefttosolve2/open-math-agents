import Mathlib

/-!
# x² - y³ = 1 has integer solutions

The question asks how to show that an equation of the form `x² − y³ = 1` has solutions in `ℤ`.
Formalized here: there are integers `x, y` with `x ^ 2 - y ^ 3 = 1`.

Source: https://math.stackexchange.com/questions/406249
-/

namespace OMA.S_mse_406249

theorem main : ∃ x y : ℤ, x ^ 2 - y ^ 3 = 1 := by
  sorry

end OMA.S_mse_406249

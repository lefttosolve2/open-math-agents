import Mathlib

/-!
# x² - 33y³ = 10 has no integer solutions

The question asks for a proof that `x² − 33y³ = 10` has no solutions.
Formalized here: there are no integers `x, y` with `x ^ 2 - 33 * y ^ 3 = 10`.

Source: https://math.stackexchange.com/questions/774563
-/

namespace OMA.S_mse_774563

theorem main : ∀ x y : ℤ, x ^ 2 - 33 * y ^ 3 ≠ 10 := by
  sorry

end OMA.S_mse_774563

import Mathlib

/-!
# (a+b)/(c+d) cannot be reduced if ad - bc = ±1

The question asks for a proof that the fraction `(a+b)/(c+d)` cannot be reduced when `ad - bc = ±1`.
Formalized here: for integers `a b c d` with `a * d - b * c = 1` or `a * d - b * c = -1`, `Int.gcd (a + b) (c + d) = 1`.

Source: https://math.stackexchange.com/questions/2020050
-/

namespace OMA.S_mse_2020050

theorem main : ∀ a b c d : ℤ, a * d - b * c = 1 ∨ a * d - b * c = -1 → Int.gcd (a + b) (c + d) = 1 := by
  sorry

end OMA.S_mse_2020050

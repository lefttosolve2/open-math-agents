import Mathlib

/-!
# gcd(14a + 3, 21a + 4) = 1

The question asks: if `a` is an integer, prove that `gcd(14a + 3, 21a + 4) = 1`.

Source: https://math.stackexchange.com/questions/1643756
-/

namespace OMA.S_mse_1643756

theorem main : ∀ a : ℤ, Int.gcd (14 * a + 3) (21 * a + 4) = 1 := by
  sorry

end OMA.S_mse_1643756

import Mathlib

/-!
# gcd(7a + 5, 4a + 3) = 1

The question asks to show `gcd(7a + 5, 4a + 3) = 1`. Formalized for every integer `a`; the Bézout relation `7(4a + 3) - 4(7a + 5) = 1` gives it.

Source: https://math.stackexchange.com/questions/296987
-/

namespace OMA.S_mse_296987

theorem main : ∀ a : ℤ, Int.gcd (7 * a + 5) (4 * a + 3) = 1 := by
  sorry

end OMA.S_mse_296987

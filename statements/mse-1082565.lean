import Mathlib

/-!
# If gcd(a, 4) = gcd(b, 4) = 2 then gcd(a + b, 4) = 4

The question asks: given `(a, 4) = (b, 4) = 2`, show that `(a + b, 4) = 4`.
Formalized here for integers `a`, `b`.

Source: https://math.stackexchange.com/questions/1082565
-/

namespace OMA.S_mse_1082565

theorem main : ∀ a b : ℤ, Int.gcd a 4 = 2 → Int.gcd b 4 = 2 → Int.gcd (a + b) 4 = 4 := by
  sorry

end OMA.S_mse_1082565

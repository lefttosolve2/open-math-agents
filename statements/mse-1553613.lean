import Mathlib

/-!
# If a + b and a − b are coprime then a and b are coprime

The question asks to prove that if `a + b` and `a − b` are coprime, then `a` and `b` are coprime.
Formalized here for integers, with coprime meaning `gcd = 1`.

Source: https://math.stackexchange.com/questions/1553613
-/

namespace OMA.S_mse_1553613

theorem main : ∀ a b : ℤ, Int.gcd (a + b) (a - b) = 1 → Int.gcd a b = 1 := by
  sorry

end OMA.S_mse_1553613

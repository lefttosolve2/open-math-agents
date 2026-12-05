import Mathlib

/-!
# If gcd(a, b) = 1 then gcd(a²b³, a + b) = 1

The question asks: let `a` and `b` be coprime integers; prove that `gcd(a²b³, a + b) = 1`.

Source: https://math.stackexchange.com/questions/2044909
-/

namespace OMA.S_mse_2044909

theorem main : ∀ a b : ℤ, Int.gcd a b = 1 → Int.gcd (a ^ 2 * b ^ 3) (a + b) = 1 := by
  sorry

end OMA.S_mse_2044909

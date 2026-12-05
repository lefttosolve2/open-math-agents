import Mathlib

/-!
# If gcd(a, b) = 1 then gcd(a² + b², a²b²) = 1

The question asks: if `a` and `b` are coprime, prove that `a² + b²` and `a²b²` are coprime.
Formalized here for integers.

Source: https://math.stackexchange.com/questions/2816679
-/

namespace OMA.S_mse_2816679

theorem main : ∀ a b : ℤ, Int.gcd a b = 1 → Int.gcd (a ^ 2 + b ^ 2) (a ^ 2 * b ^ 2) = 1 := by
  sorry

end OMA.S_mse_2816679

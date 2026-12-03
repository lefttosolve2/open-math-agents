import Mathlib

/-!
# If gcd(a,b) = 1 then gcd(a^2,b^2) = 1

The question asks for a proof that `gcd(a,b) = 1` implies `gcd(a^2,b^2) = 1`.
Formalized here: that statement for natural numbers.

Source: https://math.stackexchange.com/questions/512924
-/

namespace OMA.S_mse_512924

theorem main : ∀ a b : ℕ, Nat.gcd a b = 1 → Nat.gcd (a ^ 2) (b ^ 2) = 1 := by
  sorry

end OMA.S_mse_512924

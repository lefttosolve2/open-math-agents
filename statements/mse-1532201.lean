import Mathlib

/-!
# gcd(a, 18) = gcd(a + 18, gcd(a, 18))

The question asks for a proof that `gcd(a, 18) = gcd(a + 18, gcd(a, 18))`.
Formalized here: for every natural number `a`, that identity.

Source: https://math.stackexchange.com/questions/1532201
-/

namespace OMA.S_mse_1532201

theorem main : ∀ a : ℕ, Nat.gcd a 18 = Nat.gcd (a + 18) (Nat.gcd a 18) := by
  sorry

end OMA.S_mse_1532201

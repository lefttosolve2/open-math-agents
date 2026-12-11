import Mathlib

/-!
# gcd(a, b) = gcd(a, b/2) for odd a and even b

The question asks to show that if `a` is an odd integer and `b` is an even integer then `gcd(a, b) = gcd(a, b/2)`. Formalized for natural numbers `a, b`.

Source: https://math.stackexchange.com/questions/674540
-/

namespace OMA.S_mse_674540

theorem main : ∀ a b : ℕ, Odd a → Even b → Nat.gcd a b = Nat.gcd a (b / 2) := by
  sorry

end OMA.S_mse_674540

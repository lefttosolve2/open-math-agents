import Mathlib

/-!
# gcd of an odd and an even integer is odd

The question asks to show that the gcd of an odd integer and an even integer is odd.
Formalized here: for natural numbers `a` odd and `b` even, `Nat.gcd a b` is odd.

Source: https://math.stackexchange.com/questions/527563
-/

namespace OMA.S_mse_527563

theorem main : ∀ a b : ℕ, Odd a → Even b → Odd (Nat.gcd a b) := by
  sorry

end OMA.S_mse_527563

import Mathlib

/-!
# gcd(a,b) = c implies c^2 divides ab

The question asks to prove that if `gcd(a, b) = c` then `c^2 ∣ ab`. Formalized for natural numbers.

Source: https://math.stackexchange.com/questions/463092
-/

namespace OMA.S_mse_463092

theorem main : ∀ a b c : ℕ, Nat.gcd a b = c → c ^ 2 ∣ a * b := by
  sorry

end OMA.S_mse_463092

import Mathlib

/-!
# gcd(a, b) = lcm(a, b) if and only if a = b

The question asks to show that `gcd(a, b) = lcm(a, b)` if and only if `a = b`. Formalized for natural numbers `a, b`.

Source: https://math.stackexchange.com/questions/502571
-/

namespace OMA.S_mse_502571

theorem main : ∀ a b : ℕ, Nat.gcd a b = Nat.lcm a b ↔ a = b := by
  sorry

end OMA.S_mse_502571

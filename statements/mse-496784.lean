import Mathlib

/-!
# If a divides bc then a divides gcd(a,b)·gcd(a,c)

The question asks for a proof that if `a ∣ bc` then `a ∣ gcd(a,b) gcd(a,c)`.
Formalized here: for natural numbers `a, b, c`, `a ∣ b * c` implies `a ∣ Nat.gcd a b * Nat.gcd a c`.

Source: https://math.stackexchange.com/questions/496784
-/

namespace OMA.S_mse_496784

theorem main : ∀ a b c : ℕ, a ∣ b * c → a ∣ Nat.gcd a b * Nat.gcd a c := by
  sorry

end OMA.S_mse_496784

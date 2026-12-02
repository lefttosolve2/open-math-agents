import Mathlib

/-!
# If a | bc then a | gcd(a,b)c

The question asks for a proof that `a ∣ b c` implies `a ∣ gcd(a, b) c`.
Formalized here: for natural numbers `a b c`, `a ∣ b * c → a ∣ Nat.gcd a b * c`.

Source: https://math.stackexchange.com/questions/434164
-/

namespace OMA.S_mse_434164

theorem main : ∀ a b c : ℕ, a ∣ b * c → a ∣ Nat.gcd a b * c := by
  sorry

end OMA.S_mse_434164

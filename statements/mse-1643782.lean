import Mathlib

/-!
# If gcd(a,c) = 1 and b | c then gcd(a,b) = 1

The question asks to prove that if `gcd(a, c) = 1` and `b ∣ c` then `gcd(a, b) = 1`.
Formalized here: for natural numbers, `Nat.gcd a c = 1 → b ∣ c → Nat.gcd a b = 1`.

Source: https://math.stackexchange.com/questions/1643782
-/

namespace OMA.S_mse_1643782

theorem main : ∀ a b c : ℕ, Nat.gcd a c = 1 → b ∣ c → Nat.gcd a b = 1 := by
  sorry

end OMA.S_mse_1643782

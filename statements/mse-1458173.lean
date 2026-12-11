import Mathlib

/-!
# gcd(b, c) = 1 and a ∣ b + c imply gcd(a, b) = gcd(a, c) = 1

The question asks to prove that if `b, c` are relatively prime positive integers and `a ∣ b + c`, then `gcd(a, b) = 1` and `gcd(a, c) = 1`. Formalized for natural numbers `a`.

Source: https://math.stackexchange.com/questions/1458173
-/

namespace OMA.S_mse_1458173

theorem main : ∀ a b c : ℕ, 0 < b → 0 < c → Nat.gcd b c = 1 → a ∣ b + c → Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 := by
  sorry

end OMA.S_mse_1458173

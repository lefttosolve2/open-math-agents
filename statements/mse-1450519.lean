import Mathlib

/-!
# a | (b + c) and gcd(b, c) = 1 imply gcd(a, b) = 1

The question asks: to prove `gcd(a,b) = 1` from `a ∣ b + c` and `gcd(b,c) = 1`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1450519
-/

namespace OMA.S_mse_1450519

theorem main : ∀ a b c : ℕ, a ∣ b + c → Nat.gcd b c = 1 → Nat.gcd a b = 1 := by
  sorry

end OMA.S_mse_1450519

import Mathlib

/-!
# 23 divides a^154 - 1 when gcd(a, 23) = 1

The question asks for a proof that for any integer `a > 1` with `gcd(a, 23) = 1`, `23` divides `a^154 - 1`.
Formalized here: for a natural number `a > 1` with `Nat.gcd a 23 = 1`, `23 ∣ a ^ 154 - 1`.

Source: https://math.stackexchange.com/questions/7049
-/

namespace OMA.S_mse_7049

theorem main : ∀ a : ℕ, 1 < a → Nat.gcd a 23 = 1 → 23 ∣ a ^ 154 - 1 := by
  sorry

end OMA.S_mse_7049

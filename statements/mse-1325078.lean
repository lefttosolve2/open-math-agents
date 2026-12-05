import Mathlib

/-!
# If a ∣ b + c and gcd(b, c) = 1 then gcd(a, b) = gcd(a, c) = 1

The question asks: if `a ∣ b + c` and `gcd(b, c) = 1`, prove `gcd(a, b) = gcd(a, c) = 1`.
Formalized here for integers.

Source: https://math.stackexchange.com/questions/1325078
-/

namespace OMA.S_mse_1325078

theorem main : ∀ a b c : ℤ, a ∣ b + c → Int.gcd b c = 1 → Int.gcd a b = 1 ∧ Int.gcd a c = 1 := by
  sorry

end OMA.S_mse_1325078

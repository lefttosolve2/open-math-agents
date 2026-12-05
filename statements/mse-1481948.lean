import Mathlib

/-!
# a ∣ b - d and a ∣ c - e imply a ∣ bc - de

The question asks to show that for any positive integers `a, b, c, d, e`, if `a ∣ b - d` and `a ∣ c - e`, then `a ∣ bc - de`.

Source: https://math.stackexchange.com/questions/1481948
-/

namespace OMA.S_mse_1481948

theorem main : ∀ a b c d e : ℤ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → a ∣ b - d → a ∣ c - e → a ∣ b * c - d * e := by
  sorry

end OMA.S_mse_1481948

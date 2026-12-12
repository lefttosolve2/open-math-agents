import Mathlib

/-!
# If 3 divides a^2 + b^2 then 3 divides a and b

The question asks to prove that for integers `a, b`, if `3 ∣ a^2 + b^2` then `3 ∣ a` and `3 ∣ b`.

Source: https://math.stackexchange.com/questions/1188819
-/

namespace OMA.S_mse_1188819

theorem main : ∀ a b : ℤ, (3 : ℤ) ∣ a ^ 2 + b ^ 2 → (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  sorry

end OMA.S_mse_1188819

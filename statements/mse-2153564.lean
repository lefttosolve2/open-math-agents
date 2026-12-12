import Mathlib

/-!
# If 9 divides a^3 + b^3 + c^3 then 3 divides a, b or c

The question asks: for integers `a, b, c` with `9 ∣ a^3 + b^3 + c^3`, show that `3 ∣ a` or `3 ∣ b` or `3 ∣ c`.

Source: https://math.stackexchange.com/questions/2153564
-/

namespace OMA.S_mse_2153564

theorem main : ∀ a b c : ℤ, (9 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 → (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b ∨ (3 : ℤ) ∣ c := by
  sorry

end OMA.S_mse_2153564

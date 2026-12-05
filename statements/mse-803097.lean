import Mathlib

/-!
# 2^15 - 2^3 divides a^15 - a^3

The question asks to prove that `2^15 - 2^3` divides `a^15 - a^3` for any integer `a`, with the hint `2^15 - 2^3 = 5 · 7 · 8 · 9 · 13`.

Source: https://math.stackexchange.com/questions/803097
-/

namespace OMA.S_mse_803097

theorem main : ∀ a : ℤ, ((2 : ℤ) ^ 15 - 2 ^ 3) ∣ a ^ 15 - a ^ 3 := by
  sorry

end OMA.S_mse_803097

import Mathlib

/-!
# 2^15 - 2^3 divides a^15 - a^3

The question asks to show that for all `a`, `2^15 - 2^3` divides `a^15 - a^3`. Formalized for integers `a`; since `2^15 - 2^3 = 8 · 9 · 5 · 7 · 13`, each factor is checked separately.

Source: https://math.stackexchange.com/questions/1729015
-/

namespace OMA.S_mse_1729015

theorem main : ∀ a : ℤ, ((2 : ℤ) ^ 15 - 2 ^ 3) ∣ a ^ 15 - a ^ 3 := by
  sorry

end OMA.S_mse_1729015

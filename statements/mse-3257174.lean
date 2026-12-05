import Mathlib

/-!
# 6 divides a + b + c iff 6 divides a^3 + b^3 + c^3

The question asks to prove that `6 ∣ a + b + c` if and only if `6 ∣ a^3 + b^3 + c^3`. Formalized for integers `a, b, c`.

Source: https://math.stackexchange.com/questions/3257174
-/

namespace OMA.S_mse_3257174

theorem main : ∀ a b c : ℤ, (6 : ℤ) ∣ a + b + c ↔ (6 : ℤ) ∣ a ^ 3 + b ^ 3 + c ^ 3 := by
  sorry

end OMA.S_mse_3257174

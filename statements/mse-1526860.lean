import Mathlib

/-!
# 7 divides abc(a^3-b^3)(b^3-c^3)(c^3-a^3)

The question asks to prove that `7 ∣ abc(a^3 - b^3)(b^3 - c^3)(c^3 - a^3)`.
Formalized here for all integers `a, b, c`.

Source: https://math.stackexchange.com/questions/1526860
-/

namespace OMA.S_mse_1526860

theorem main : ∀ a b c : ℤ, 7 ∣ a * b * c * (a ^ 3 - b ^ 3) * (b ^ 3 - c ^ 3) * (c ^ 3 - a ^ 3) := by
  sorry

end OMA.S_mse_1526860

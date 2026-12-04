import Mathlib

/-!
# abc(a^2 + b^2 + c^2) <= 3 when a + b + c = 3, a, b, c >= 0

The question asks to prove that for non-negative reals `a, b, c` with `a + b + c = 3`, `abc(a^2 + b^2 + c^2) ≤ 3`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/1124019
-/

namespace OMA.S_mse_1124019

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 3 → a * b * c * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 3 := by
  sorry

end OMA.S_mse_1124019

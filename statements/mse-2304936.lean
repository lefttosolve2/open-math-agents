import Mathlib

/-!
# a^3 + b^3 + c^3 = 0 implies a^3 b^3 + 2 b^3 c^3 + 3 a^3 c^3 <= 0

The question asks: for `a^3 + b^3 + c^3 = 0`, prove that `a^3 b^3 + 2 b^3 c^3 + 3 a^3 c^3 ≤ 0`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/2304936
-/

namespace OMA.S_mse_2304936

theorem main : ∀ a b c : ℝ, a ^ 3 + b ^ 3 + c ^ 3 = 0 → a ^ 3 * b ^ 3 + 2 * b ^ 3 * c ^ 3 + 3 * a ^ 3 * c ^ 3 ≤ 0 := by
  sorry

end OMA.S_mse_2304936

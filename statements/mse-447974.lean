import Mathlib

/-!
# x + y + z = 4 and x² + y² + z² = 6 put each variable in [2/3, 2]

The question asks for a proof that if `x + y + z = 4` and `x² + y² + z² = 6`, then each of `x, y, z`
lies in the closed interval `[2/3, 2]`.
Formalized here: that statement for real `x, y, z`.

Source: https://math.stackexchange.com/questions/447974
-/

namespace OMA.S_mse_447974

theorem main : ∀ x y z : ℝ, x + y + z = 4 → x ^ 2 + y ^ 2 + z ^ 2 = 6 →
    (2 / 3 ≤ x ∧ x ≤ 2) ∧ (2 / 3 ≤ y ∧ y ≤ 2) ∧ (2 / 3 ≤ z ∧ z ≤ 2) := by
  sorry

end OMA.S_mse_447974

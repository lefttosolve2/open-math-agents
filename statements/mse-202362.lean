import Mathlib

/-!
# Neither x^2y^2 + y^2z^2 + z^2x^2 >= x^3y + y^3z + z^3x nor <= holds for all reals

The question asks to prove or disprove that `x^2y^2 + y^2z^2 + z^2x^2` is `≥` (or `≤`) `x^3y + y^3z + z^3x` for real `x, y, z`.
Formalized here as the answer: neither inequality holds for all real `x, y, z`.

Source: https://math.stackexchange.com/questions/202362
-/

namespace OMA.S_mse_202362

theorem main : ¬ (∀ x y z : ℝ, x ^ 3 * y + y ^ 3 * z + z ^ 3 * x ≤ x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) ∧ ¬ (∀ x y z : ℝ, x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≤ x ^ 3 * y + y ^ 3 * z + z ^ 3 * x) := by
  sorry

end OMA.S_mse_202362

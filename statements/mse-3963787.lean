import Mathlib

/-!
# Minimum of 2x^2 + y^2 + z^2 subject to x + y + z = 10

The question asks for the maximum and minimum of `2x^2 + y^2 + z^2` subject to `x + y + z = 10`. There is no maximum; the minimum is `40` at `(2, 4, 4)`.
Formalized here: the set of values has least element `40`.

Source: https://math.stackexchange.com/questions/3963787
-/

namespace OMA.S_mse_3963787

theorem main : IsLeast {t : ℝ | ∃ x y z : ℝ, x + y + z = 10 ∧ t = 2 * x ^ 2 + y ^ 2 + z ^ 2} 40 := by
  sorry

end OMA.S_mse_3963787

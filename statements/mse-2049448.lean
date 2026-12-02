import Mathlib

/-!
# Greatest value of a^2 b^3 with a + b = 10

The question asks for the greatest value of `a^2 b^3` for positive reals `a, b` with `a + b = 10`.
Formalized here: the set of such values has greatest element `3456` (at `a = 4`, `b = 6`).

Source: https://math.stackexchange.com/questions/2049448
-/

namespace OMA.S_mse_2049448

theorem main : IsGreatest {z : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 10 ∧ z = a ^ 2 * b ^ 3} 3456 := by
  sorry

end OMA.S_mse_2049448

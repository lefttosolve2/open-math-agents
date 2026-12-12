import Mathlib

/-!
# For A, B > 0, A/(x−1) + B/(x−2) = 0 has a solution in (1, 2)

The question: if `A` and `B` are positive constants, show that `A/(x−1) + B/(x−2) = 0` has a solution on the open interval `(1, 2)`. The point `x = (2A + B)/(A + B)` lies in `(1, 2)` and solves it.

Source: https://math.stackexchange.com/questions/1872541
-/

namespace OMA.S_mse_1872541

theorem main : ∀ A B : ℝ, 0 < A → 0 < B → ∃ x ∈ Set.Ioo (1 : ℝ) 2, A / (x - 1) + B / (x - 2) = 0 := by
  sorry

end OMA.S_mse_1872541

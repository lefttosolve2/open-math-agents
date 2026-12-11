import Mathlib

/-!
# Solve x/(3x - 5) ≤ 2/(x - 1)

The question asks to solve `x/(3x - 5) ≤ 2/(x - 1)` over the reals.
Formalized with the domain conditions `x ≠ 1` and `x ≠ 5/3` stated explicitly (Lean sets `t/0 = 0`); the solution set is `(1, 5/3) ∪ [2, 5]`.

Source: https://math.stackexchange.com/questions/482518
-/

namespace OMA.S_mse_482518

theorem main : {x : ℝ | x ≠ 1 ∧ x ≠ 5 / 3 ∧ x / (3 * x - 5) ≤ 2 / (x - 1)} = Set.Ioo 1 (5 / 3) ∪ Set.Icc 2 5 := by
  sorry

end OMA.S_mse_482518

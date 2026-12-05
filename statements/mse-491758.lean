import Mathlib

/-!
# Solve √(-7x+1) - √(x+10) > 7

The question asks to solve the inequality `√(-7x + 1) - √(x + 10) > 7` over the reals.
Formalized here with the domain `-10 ≤ x ≤ 1/7` made explicit: the solution set is `[-10, -9)`.

Source: https://math.stackexchange.com/questions/491758
-/

namespace OMA.S_mse_491758

theorem main : {x : ℝ | -10 ≤ x ∧ x ≤ 1 / 7 ∧ Real.sqrt (-7 * x + 1) - Real.sqrt (x + 10) > 7} = Set.Ico (-10) (-9) := by
  sorry

end OMA.S_mse_491758

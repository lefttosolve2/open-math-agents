import Mathlib

/-!
# Solve (1-x)(x+3)/((x+1)(2-x)) <= 0

The question asks to solve `(1-x)(x+3)/((x+1)(2-x)) ≤ 0` and give the answer in interval notation.
Formalized here over `ℝ`, on the domain `x ≠ -1, 2`: the solution set is `[-3, -1) ∪ [1, 2)`.

Source: https://math.stackexchange.com/questions/4246144
-/

namespace OMA.S_mse_4246144

theorem main : ∀ x : ℝ, (x ≠ -1 ∧ x ≠ 2 ∧ (1 - x) * (x + 3) / ((x + 1) * (2 - x)) ≤ 0) ↔ ((-3 ≤ x ∧ x < -1) ∨ (1 ≤ x ∧ x < 2)) := by
  sorry

end OMA.S_mse_4246144

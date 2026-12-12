import Mathlib

/-!
# Solve (x+1)/(2x-3) < 1/(x-3)

The question asks for the set of real `x` with `(x+1)/(2x-3) < 1/(x-3)`.
Formalized here over `ℝ`, with `x ≠ 3/2` and `x ≠ 3` stated so both fractions are defined: the set is `(0, 3/2) ∪ (3, 4)`.

Source: https://math.stackexchange.com/questions/1786865
-/

namespace OMA.S_mse_1786865

theorem main : {x : ℝ | x ≠ 3 / 2 ∧ x ≠ 3 ∧ (x + 1) / (2 * x - 3) < 1 / (x - 3)} = Set.Ioo 0 (3 / 2) ∪ Set.Ioo 3 4 := by
  sorry

end OMA.S_mse_1786865

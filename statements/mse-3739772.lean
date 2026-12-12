import Mathlib

/-!
# 2x^3 - 9x^2 - 10x + 13 at x = 3 + sqrt 5

The question asks for the value of `2x^3 - 9x^2 - 10x + 13` at `x = 3 + √5` (it is `1`) and an efficient way to see it.
Formalized here: for `x = 3 + √5`, the expression equals `1`.

Source: https://math.stackexchange.com/questions/3739772
-/

namespace OMA.S_mse_3739772

theorem main : ∀ x : ℝ, x = 3 + Real.sqrt 5 → 2 * x ^ 3 - 9 * x ^ 2 - 10 * x + 13 = 1 := by
  sorry

end OMA.S_mse_3739772

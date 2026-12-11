import Mathlib

/-!
# All solutions of 12x^3 - 23x^2 - 3x + 2 = 0

The question asks for all solutions, other than `2`, of `12x^3 - 23x^2 - 3x + 2 = 0`.
Formalized here over `ℝ` as the full solution set `{2, 1/4, -1/3}`.

Source: https://math.stackexchange.com/questions/173099
-/

namespace OMA.S_mse_173099

theorem main : {x : ℝ | 12 * x ^ 3 - 23 * x ^ 2 - 3 * x + 2 = 0} = {2, 1 / 4, -1 / 3} := by
  sorry

end OMA.S_mse_173099

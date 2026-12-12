import Mathlib

/-!
# All x with |x^2 + 2| = |x^2 - 11|

The question asks for all numbers `x` with `|x^2 + 2| = |x^2 - 11|`.
Formalized here over `ℝ`: the solution set is `{3/√2, -3/√2}`.

Source: https://math.stackexchange.com/questions/3247025
-/

namespace OMA.S_mse_3247025

theorem main : {x : ℝ | |x ^ 2 + 2| = |x ^ 2 - 11|} = {3 / Real.sqrt 2, -(3 / Real.sqrt 2)} := by
  sorry

end OMA.S_mse_3247025

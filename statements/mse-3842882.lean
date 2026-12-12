import Mathlib

/-!
# All real x with |x^2| > |3x - 2|

The question asks for all real `x` with `|x^2| > |3x - 2|`.
Formalized here as the solution set over `ℝ`: `x < (-3 - √17)/2`, or `(-3 + √17)/2 < x < 1`, or `x > 2`.

Source: https://math.stackexchange.com/questions/3842882
-/

namespace OMA.S_mse_3842882

theorem main : {x : ℝ | |x ^ 2| > |3 * x - 2|} = {x : ℝ | x < (-3 - Real.sqrt 17) / 2} ∪ Set.Ioo ((-3 + Real.sqrt 17) / 2) 1 ∪ Set.Ioi 2 := by
  sorry

end OMA.S_mse_3842882

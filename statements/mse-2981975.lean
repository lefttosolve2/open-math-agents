import Mathlib

/-!
# |x - 1| + |x + 1| ≥ 2

The question asks how to prove `|x-1| + |x+1| ≥ 2` for all real `x`.
Formalized here: for every real `x`, `2 ≤ |x - 1| + |x + 1|`.

Source: https://math.stackexchange.com/questions/2981975
-/

namespace OMA.S_mse_2981975

theorem main : ∀ x : ℝ, 2 ≤ |x - 1| + |x + 1| := by
  sorry

end OMA.S_mse_2981975

import Mathlib

/-!
# The infimum of {6 - 1/n} is 5

The question asks how to prove that the infimum of `A = {6 − 1/n : n ∈ ℕ}` is `5`.
Formalized here: `sInf` of the set of `6 − 1/(n+1)` over natural `n` is `5`.

Source: https://math.stackexchange.com/questions/3123192
-/

namespace OMA.S_mse_3123192

theorem main : sInf (Set.range fun n : ℕ => (6 : ℝ) - 1 / ((n : ℝ) + 1)) = 5 := by
  sorry

end OMA.S_mse_3123192

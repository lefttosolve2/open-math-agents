import Mathlib

/-!
# The sum of 1/(sqrt(i+1) + sqrt(i)) for i = 1..99 is 9

The question asks how to compute `∑_{i=1}^{99} 1/(sqrt(i+1) + sqrt(i))`, found to be `9`.
Formalized here: the sum indexed from `0` as `1/(sqrt(k+2) + sqrt(k+1))` for `k < 99` equals `9`.

Source: https://math.stackexchange.com/questions/1832538
-/

namespace OMA.S_mse_1832538

theorem main : ∑ k ∈ Finset.range 99, 1 / (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) = 9 := by
  sorry

end OMA.S_mse_1832538

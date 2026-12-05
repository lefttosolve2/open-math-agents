import Mathlib

/-!
# 2^x + 3^x - 4^x + 6^x - 9^x ≤ 1 for all real x

The question: prove `2^x + 3^x - 4^x + 6^x - 9^x ≤ 1` for every real `x` (real powers).

Source: https://math.stackexchange.com/questions/838857
-/

namespace OMA.S_mse_838857

theorem main : ∀ x : ℝ, (2 : ℝ) ^ x + (3 : ℝ) ^ x - (4 : ℝ) ^ x + (6 : ℝ) ^ x - (9 : ℝ) ^ x ≤ 1 := by
  sorry

end OMA.S_mse_838857

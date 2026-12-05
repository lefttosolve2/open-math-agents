import Mathlib

/-!
# 2^(1+√5) ≠ 9

The question: prove, without a calculator, that `2^(1+√5) ≠ 9`. The proof shows `2^(1+√5) > 2^(16/5) > 9`, using `√5 > 11/5` and `2¹⁶ > 9⁵`.

Source: https://math.stackexchange.com/questions/2400776
-/

namespace OMA.S_mse_2400776

theorem main : (2 : ℝ) ^ (1 + Real.sqrt 5) ≠ 9 := by
  sorry

end OMA.S_mse_2400776

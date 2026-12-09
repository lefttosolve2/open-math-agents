import Mathlib

/-!
# log₈ 9 < log₇ 8

The question: how to see `log₇ 8 > log₈ 9` without a calculator? Stated with `Real.logb`. The claim is `log 9 · log 7 < (log 8)²`, and by AM-GM `log 7 · log 9 ≤ ((log 63)/2)² < ((log 64)/2)² = (log 8)²`.

Source: https://math.stackexchange.com/questions/140337
-/

namespace OMA.S_mse_140337

theorem main : Real.logb 8 9 < Real.logb 7 8 := by
  sorry

end OMA.S_mse_140337

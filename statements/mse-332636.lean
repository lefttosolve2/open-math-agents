import Mathlib

/-!
# log_4(√(2+√3) + √(2-√3)) = (log_4 6)/2

The question asks to simplify `log_4(√(2+√3) + √(2-√3))`.
Formalized here over `ℝ`: since `√(2+√3) + √(2-√3) = √6`, the value is `(log_4 6)/2`.

Source: https://math.stackexchange.com/questions/332636
-/

namespace OMA.S_mse_332636

theorem main : Real.logb 4 (Real.sqrt (2 + Real.sqrt 3) + Real.sqrt (2 - Real.sqrt 3)) = Real.logb 4 6 / 2 := by
  sorry

end OMA.S_mse_332636

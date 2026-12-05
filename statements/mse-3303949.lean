import Mathlib

/-!
# √(2 + √3) = (√6 + √2)/2

The question asks how to show `√(2 + √3) = (√6 + √2)/2`.

Source: https://math.stackexchange.com/questions/3303949
-/

namespace OMA.S_mse_3303949

theorem main : Real.sqrt (2 + Real.sqrt 3) = (Real.sqrt 6 + Real.sqrt 2) / 2 := by
  sorry

end OMA.S_mse_3303949

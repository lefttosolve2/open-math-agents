import Mathlib

/-!
# √(2 − √2) ∈ ℚ(√(2 + √2))

The question: show that `√(2 − √2) ∈ ℚ(√(2 + √2))`. With `α = √(2 + √2)`, `α² − 2 = √2` and `α · √(2 − √2) = √((2 + √2)(2 − √2)) = √2`, so `√(2 − √2) = (α² − 2)/α`, which lies in `ℚ(α)`.

Source: https://math.stackexchange.com/questions/2744071
-/

namespace OMA.S_mse_2744071

theorem main : Real.sqrt (2 - Real.sqrt 2) ∈ IntermediateField.adjoin ℚ {Real.sqrt (2 + Real.sqrt 2)} := by
  sorry

end OMA.S_mse_2744071

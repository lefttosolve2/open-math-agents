import Mathlib

/-!
# x eˣ = 2 for some x ∈ (0, 1)

The question: prove `xeˣ = 2` for some `x ∈ (0, 1)`. The function `x ↦ xeˣ` is continuous, equals `0 < 2` at `0` and `e > 2` at `1`, so the intermediate value theorem on `[0, 1]` gives such an `x` in the open interval.

Source: https://math.stackexchange.com/questions/1282950
-/

namespace OMA.S_mse_1282950

theorem main : ∃ x ∈ Set.Ioo (0 : ℝ) 1, x * Real.exp x = 2 := by
  sorry

end OMA.S_mse_1282950

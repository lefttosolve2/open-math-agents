import Mathlib

/-!
# √(5 + √24) = √3 + √2

The question: show that `√(5 + √24) = √3 + √2`. Since `√24 = 2√3√2`, `(√3 + √2)² = 3 + 2√3√2 + 2 = 5 + √24`, and `√3 + √2 ≥ 0`.

Source: https://math.stackexchange.com/questions/757917
-/

namespace OMA.S_mse_757917

theorem main : Real.sqrt (5 + Real.sqrt 24) = Real.sqrt 3 + Real.sqrt 2 := by
  sorry

end OMA.S_mse_757917

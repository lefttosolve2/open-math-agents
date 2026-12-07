import Mathlib

/-!
# √6 + √3 is irrational

The question: prove `√6 + √3` is not rational. If `√6 + √3 = q` were rational, then `q² = 9 + 2√18 = 9 + 6√2`, so `√2 = (q² − 9)/6` would be rational.

Source: https://math.stackexchange.com/questions/4280801
-/

namespace OMA.S_mse_4280801

theorem main : Irrational (Real.sqrt 6 + Real.sqrt 3) := by
  sorry

end OMA.S_mse_4280801

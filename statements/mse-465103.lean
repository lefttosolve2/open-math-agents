import Mathlib

/-!
# (√5 + √6 + √7)(−√5 + √6 + √7)(√5 − √6 + √7)(√5 + √6 − √7) = 104

The question: simplify `(√5 + √6 + √7)(−√5 + √6 + √7)(√5 − √6 + √7)(√5 + √6 − √7)` without a calculator. The value is `104`: the product is `2a²b² + 2a²c² + 2b²c² − a⁴ − b⁴ − c⁴` with `a² = 5`, `b² = 6`, `c² = 7`.

Source: https://math.stackexchange.com/questions/465103
-/

namespace OMA.S_mse_465103

theorem main : (Real.sqrt 5 + Real.sqrt 6 + Real.sqrt 7) * (-Real.sqrt 5 + Real.sqrt 6 + Real.sqrt 7) * (Real.sqrt 5 - Real.sqrt 6 + Real.sqrt 7) * (Real.sqrt 5 + Real.sqrt 6 - Real.sqrt 7) = 104 := by
  sorry

end OMA.S_mse_465103

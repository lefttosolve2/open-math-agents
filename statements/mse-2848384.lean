import Mathlib

/-!
# tan 15° = 2 − √3

The question: prove `tan 15° = 2 − √3` (the question suggests the triple-angle formulas; any proof is accepted). In radians `15° = π/12 = π/4 − π/6`; the subtraction formulas give `sin(π/12) = (√2/4)(√3 − 1)` and `cos(π/12) = (√2/4)(√3 + 1)`, and `(√3 − 1)/(√3 + 1) = 2 − √3`.

Source: https://math.stackexchange.com/questions/2848384
-/

namespace OMA.S_mse_2848384

theorem main : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  sorry

end OMA.S_mse_2848384

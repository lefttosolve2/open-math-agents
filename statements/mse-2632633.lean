import Mathlib

/-!
# tan(½ arcsin(3/4)) = (4 − √7)/3

The question: prove `tan(½ sin⁻¹(3/4)) = (4 − √7)/3`. With `t = ½ arcsin(3/4)`, `sin 2t = 3/4` and `cos 2t = √7/4` (as `arcsin(3/4) ∈ [−π/2, π/2]`), and `cos t > 0`. Then `3 sin t = (4 − √7) cos t` follows from these and `sin² t + cos² t = 1`.

Source: https://math.stackexchange.com/questions/2632633
-/

namespace OMA.S_mse_2632633

theorem main : Real.tan (Real.arcsin (3 / 4) / 2) = (4 - Real.sqrt 7) / 3 := by
  sorry

end OMA.S_mse_2632633

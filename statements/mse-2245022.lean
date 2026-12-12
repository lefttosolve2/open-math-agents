import Mathlib

/-!
# e^x > x(x+1) for x > 0

The question asks for a proof that `e^x > x(x+1)` for `x > 0`.
Formalized here: for every real `x > 0`, `x * (x + 1) < exp x`.

Source: https://math.stackexchange.com/questions/2245022
-/

namespace OMA.S_mse_2245022

theorem main : ∀ x : ℝ, 0 < x → x * (x + 1) < Real.exp x := by
  sorry

end OMA.S_mse_2245022

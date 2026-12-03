import Mathlib

/-!
# The period of the tangent function is π

The question asks how to show algebraically that the period of `tan` is `π`.
Formalized here: `tan (x + π) = tan x` for all `x`.

Source: https://math.stackexchange.com/questions/941803
-/

namespace OMA.S_mse_941803

theorem main : Function.Periodic Real.tan Real.pi := by
  sorry

end OMA.S_mse_941803

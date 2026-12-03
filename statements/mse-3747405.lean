import Mathlib

/-!
# The inverse of 2 modulo 7

The question asks what `2⁻¹` is modulo `7`.
Formalized here: in `ZMod 7`, the only `x` with `2 * x = 1` is `x = 4`.

Source: https://math.stackexchange.com/questions/3747405
-/

namespace OMA.S_mse_3747405

theorem main : ∀ x : ZMod 7, 2 * x = 1 → x = 4 := by
  sorry

end OMA.S_mse_3747405

import Mathlib

/-!
# |x| is continuous

The question asks to prove that `x ↦ |x|` is continuous.
Formalized here as `Continuous` on `ℝ`.

Source: https://math.stackexchange.com/questions/4368283
-/

namespace OMA.S_mse_4368283

theorem main : Continuous (fun x : ℝ => |x|) := by
  sorry

end OMA.S_mse_4368283

import Mathlib

/-!
# |x| is uniformly continuous on the reals

The question asks to show that `f(x) = |x|` is uniformly continuous on `ℝ`.
Formalized here: `fun x : ℝ => |x|` is uniformly continuous.

Source: https://math.stackexchange.com/questions/590663
-/

namespace OMA.S_mse_590663

theorem main : UniformContinuous (fun x : ℝ => |x|) := by
  sorry

end OMA.S_mse_590663

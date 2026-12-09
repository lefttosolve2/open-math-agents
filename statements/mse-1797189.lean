import Mathlib

/-!
# ln x is not uniformly continuous on (0, ∞)

The question: show that `f(x) = ln(x)` is not uniformly continuous on `(0, ∞)`. Take `ε = 1`. For any `δ > 0`, the points `x = δ/2` and `y = e·δ/2` satisfy `|y − x| = (e − 1)δ/2 < δ` but `ln y − ln x = 1`.

Source: https://math.stackexchange.com/questions/1797189
-/

namespace OMA.S_mse_1797189

theorem main : ¬ UniformContinuousOn Real.log (Set.Ioi 0) := by
  sorry

end OMA.S_mse_1797189

import Mathlib

/-!
# 1/x is unbounded on (0, 1)

The question asks how to prove that `f(x) = 1/x` is unbounded on `(0, 1)`.
Formalized here: the image of `(0, 1)` is not bounded above.

Source: https://math.stackexchange.com/questions/3114336
-/

namespace OMA.S_mse_3114336

theorem main : ¬ BddAbove ((fun x : ℝ => 1 / x) '' Set.Ioo 0 1) := by
  sorry

end OMA.S_mse_3114336

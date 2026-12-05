import Mathlib

/-!
# [0,1] is closed

The question asks to show that `[0,1]` is closed.
Formalized here: `Set.Icc (0 : ℝ) 1` is closed in `ℝ`.

Source: https://math.stackexchange.com/questions/676481
-/

namespace OMA.S_mse_676481

theorem main : IsClosed (Set.Icc (0 : ℝ) 1) := by
  sorry

end OMA.S_mse_676481

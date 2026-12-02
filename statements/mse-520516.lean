import Mathlib

/-!
# The supremum of [0, 1] is 1

The question asks for a proof that `sup [0, 1] = 1`.
Formalized here: `sSup (Set.Icc 0 1) = 1` in the reals.

Source: https://math.stackexchange.com/questions/520516
-/

namespace OMA.S_mse_520516

theorem main : sSup (Set.Icc (0 : ℝ) 1) = 1 := by
  sorry

end OMA.S_mse_520516

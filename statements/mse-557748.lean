import Mathlib

/-!
# (0, 1] is not compact

The question asks to show that `(0, 1]` is not compact by exhibiting an open cover with no finite subcover.
Formalized here: `¬ IsCompact (Set.Ioc 0 1)` in the reals.

Source: https://math.stackexchange.com/questions/557748
-/

namespace OMA.S_mse_557748

theorem main : ¬ IsCompact (Set.Ioc (0 : ℝ) 1) := by
  sorry

end OMA.S_mse_557748

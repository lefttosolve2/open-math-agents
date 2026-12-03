import Mathlib

/-!
# Every open interval (a, b) with a < b is uncountable

The question asks for a proof that an open interval `(a, b)` with `a < b` is uncountable.
Formalized here: `Set.Ioo a b` is not countable.

Source: https://math.stackexchange.com/questions/2534559
-/

namespace OMA.S_mse_2534559

theorem main : ∀ a b : ℝ, a < b → ¬ (Set.Ioo a b).Countable := by
  sorry

end OMA.S_mse_2534559

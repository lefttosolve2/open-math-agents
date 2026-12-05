import Mathlib

/-!
# a * b * c = b * a * c

The question asks whether the associative property is needed to prove `a·b·c = b·a·c` for reals.
Formalized here: for all reals `a b c`, `a * b * c = b * a * c`.

Source: https://math.stackexchange.com/questions/1502418
-/

namespace OMA.S_mse_1502418

theorem main : ∀ a b c : ℝ, a * b * c = b * a * c := by
  sorry

end OMA.S_mse_1502418

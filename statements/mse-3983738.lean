import Mathlib

/-!
# log(1 + x) < x for x > 0

The question asks for a proof of `log(1 + x) < x`.
Formalized here: for every real `x > 0`, `log (1 + x) < x`.

Source: https://math.stackexchange.com/questions/3983738
-/

namespace OMA.S_mse_3983738

theorem main : ∀ x : ℝ, 0 < x → Real.log (1 + x) < x := by
  sorry

end OMA.S_mse_3983738

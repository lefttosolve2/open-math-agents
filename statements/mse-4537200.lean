import Mathlib

/-!
# a ≤ |a|

The question asks whether a case-split proof of `a ≤ |a|` is valid.
Formalized here: for every real `a`, `a ≤ |a|`.

Source: https://math.stackexchange.com/questions/4537200
-/

namespace OMA.S_mse_4537200

theorem main : ∀ a : ℝ, a ≤ |a| := by
  sorry

end OMA.S_mse_4537200

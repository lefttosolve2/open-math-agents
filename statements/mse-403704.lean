import Mathlib

/-!
# |sin x| ≤ |x|

The question asks for a proof that `|sin x| ≤ |x|`.
Formalized here: for every real `x`, `|Real.sin x| ≤ |x|`.

Source: https://math.stackexchange.com/questions/403704
-/

namespace OMA.S_mse_403704

theorem main : ∀ x : ℝ, |Real.sin x| ≤ |x| := by
  sorry

end OMA.S_mse_403704

import Mathlib

/-!
# |1 + x| ≥ 1 - |x| for all x

The question asks whether `|1 + x| ≥ 1 - |x|` holds for all real `x`.
Formalized here: for every real `x`, `1 - |x| ≤ |1 + x|`.

Source: https://math.stackexchange.com/questions/4769278
-/

namespace OMA.S_mse_4769278

theorem main : ∀ x : ℝ, 1 - |x| ≤ |1 + x| := by
  sorry

end OMA.S_mse_4769278

import Mathlib

/-!
# |x − 1| < 1/10 ⟹ |x² − 1|/|x + 3| < 1/13

The question asks to prove: if `|x − 1| < 1/10` then `|x² − 1|/|x + 3| < 1/13`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/1835452
-/

namespace OMA.S_mse_1835452

theorem main : ∀ x : ℝ, |x - 1| < 1 / 10 → |x ^ 2 - 1| / |x + 3| < 1 / 13 := by
  sorry

end OMA.S_mse_1835452

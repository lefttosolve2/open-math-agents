import Mathlib

/-!
# |ab + 1| > |a + b| for |a| < 1 and |b| < 1

The question asks for a proof that `|ab + 1| > |a + b|` for real `a, b` with `|a| < 1` and `|b| < 1`.
Formalized here: for real `a b` with `|a| < 1` and `|b| < 1`, `|a + b| < |a * b + 1|`.

Source: https://math.stackexchange.com/questions/1535052
-/

namespace OMA.S_mse_1535052

theorem main : ∀ a b : ℝ, |a| < 1 → |b| < 1 → |a + b| < |a * b + 1| := by
  sorry

end OMA.S_mse_1535052

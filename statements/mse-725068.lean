import Mathlib

/-!
# |a+b| / |1+ab| < 1 when |a|, |b| < 1

The question asks to prove that if `|a| < 1` and `|b| < 1` then `|a+b| / |1+ab| < 1`.
Formalized here for real `a` and `b`.

Source: https://math.stackexchange.com/questions/725068
-/

namespace OMA.S_mse_725068

theorem main : ∀ a b : ℝ, |a| < 1 → |b| < 1 → |a + b| / |1 + a * b| < 1 := by
  sorry

end OMA.S_mse_725068

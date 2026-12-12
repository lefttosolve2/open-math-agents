import Mathlib

/-!
# |(a + b) / (1 + ab)| < 1 when |a| < 1 and |b| < 1

The question asks for a proof that `|(a+b)/(1+ab)| < 1` when `|a| < 1` and `|b| < 1`.
Formalized here: the inequality for real `a, b`.

Source: https://math.stackexchange.com/questions/3860567
-/

namespace OMA.S_mse_3860567

theorem main : ∀ a b : ℝ, |a| < 1 → |b| < 1 → |(a + b) / (1 + a * b)| < 1 := by
  sorry

end OMA.S_mse_3860567

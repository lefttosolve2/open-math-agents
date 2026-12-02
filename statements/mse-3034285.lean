import Mathlib

/-!
# |a| + |b| ≤ 2|a + ib|

The question asks whether `|a| + |b| ≤ 2|a + ib|` holds for all real `a`, `b`.
Formalized here: for all real `a` and `b`, `|a| + |b| ≤ 2 * ‖(a : ℂ) + b * Complex.I‖`.

Source: https://math.stackexchange.com/questions/3034285
-/

namespace OMA.S_mse_3034285

theorem main : ∀ a b : ℝ, |a| + |b| ≤ 2 * ‖(a : ℂ) + b * Complex.I‖ := by
  sorry

end OMA.S_mse_3034285

import Mathlib

/-!
# cos²x sin³x = (2 sin x + sin 3x − sin 5x)/16

The question: prove `cos²x sin³x = (1/16)(2 sin x + sin 3x − sin 5x)`. The proof expands `sin 5x = sin(3x + 2x)` and the triple- and double-angle formulas.

Source: https://math.stackexchange.com/questions/179294
-/

namespace OMA.S_mse_179294

theorem main : ∀ x : ℝ, Real.cos x ^ 2 * Real.sin x ^ 3 = (1 / 16) * (2 * Real.sin x + Real.sin (3 * x) - Real.sin (5 * x)) := by
  sorry

end OMA.S_mse_179294

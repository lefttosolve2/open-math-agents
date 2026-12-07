import Mathlib

/-!
# f(x) = 2eˣ + 3x² − 2x + 5 is not surjective

The question: show that `f : ℝ → ℝ`, `f(x) = 2eˣ + 3x² − 2x + 5`, is not surjective. `f(x) = 2eˣ + (x − 1)² + 2x² + 4 > 0`, so `0` is not a value.

Source: https://math.stackexchange.com/questions/43253
-/

namespace OMA.S_mse_43253

theorem main : ¬ Function.Surjective (fun x : ℝ => 2 * Real.exp x + 3 * x ^ 2 - 2 * x + 5) := by
  sorry

end OMA.S_mse_43253

import Mathlib

/-!
# The range of x² + 3x + 2 is [-1/4, ∞)

The question asks for the range of `f : ℝ → ℝ`, `f(x) = x² + 3x + 2`.
Formalized here: the range is `[-1/4, ∞)`.

Source: https://math.stackexchange.com/questions/4484252
-/

namespace OMA.S_mse_4484252

theorem main : Set.range (fun x : ℝ => x ^ 2 + 3 * x + 2) = Set.Ici (-1 / 4) := by
  sorry

end OMA.S_mse_4484252

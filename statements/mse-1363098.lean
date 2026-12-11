import Mathlib

/-!
# f(xy) is continuous at (0, 0) if f is continuous at 0

The question asks whether `g(x, y) = f(xy)` is continuous at `(0, 0)` when `f` is continuous at `0`.
Formalized here: for `f : ℝ → ℝ` continuous at `0`, `(x, y) ↦ f (x * y)` is continuous at `(0, 0)`.

Source: https://math.stackexchange.com/questions/1363098
-/

namespace OMA.S_mse_1363098

theorem main : ∀ f : ℝ → ℝ, ContinuousAt f 0 → ContinuousAt (fun p : ℝ × ℝ => f (p.1 * p.2)) (0, 0) := by
  sorry

end OMA.S_mse_1363098

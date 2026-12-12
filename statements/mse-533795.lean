import Mathlib

/-!
# d(x, y) = min{1, |x − y|} is a metric on ℝ

The question: show that `d(x, y) = min{1, |x − y|}` is a metric on `ℝ`. Stated as the metric axioms: `d(x, y) = 0` exactly when `x = y`, symmetry, and the triangle inequality (nonnegativity is immediate). For the triangle inequality, if either term on the right is `1` the bound holds since `d ≤ 1`; otherwise it follows from `|x − z| ≤ |x − y| + |y − z|`.

Source: https://math.stackexchange.com/questions/533795
-/

namespace OMA.S_mse_533795

theorem main : (∀ x y : ℝ, min 1 |x - y| = 0 ↔ x = y) ∧ (∀ x y : ℝ, min 1 |x - y| = min 1 |y - x|) ∧ (∀ x y z : ℝ, min 1 |x - z| ≤ min 1 |x - y| + min 1 |y - z|) := by
  sorry

end OMA.S_mse_533795

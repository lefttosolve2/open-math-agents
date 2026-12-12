import Mathlib

/-!
# (x² + xy + y²)/√(x² + y²) → 0 as (x, y) → (0, 0)

The question: prove `lim_{(x,y)→(0,0)} (x² + xy + y²)/√(x² + y²) = 0`. The limit is taken over points other than the origin. Since `|xy| ≤ (x² + y²)/2`, `|x² + xy + y²| ≤ (3/2)(x² + y²)`, so the quotient is at most `(3/2)√(x² + y²)` in absolute value.

Source: https://math.stackexchange.com/questions/3098132
-/

namespace OMA.S_mse_3098132

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_3098132

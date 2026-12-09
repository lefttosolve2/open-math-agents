import Mathlib

/-!
# √((s+u)² + (t+v)²) ≤ √(s² + t²) + √(u² + v²)

The question: prove the Euclidean norm `‖(s, t)‖ = √(s² + t²)` satisfies the triangle inequality `‖p + q‖ ≤ ‖p‖ + ‖q‖`. Stated with coordinates `p = (s, t)`, `q = (u, v)`. Square both sides; it reduces to `su + tv ≤ √(s² + t²) √(u² + v²)`, which is Cauchy–Schwarz: `(s² + t²)(u² + v²) − (su + tv)² = (sv − tu)²`.

Source: https://math.stackexchange.com/questions/1522665
-/

namespace OMA.S_mse_1522665

theorem main : ∀ s t u v : ℝ, Real.sqrt ((s + u) ^ 2 + (t + v) ^ 2) ≤ Real.sqrt (s ^ 2 + t ^ 2) + Real.sqrt (u ^ 2 + v ^ 2) := by
  sorry

end OMA.S_mse_1522665

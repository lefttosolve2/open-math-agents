import Mathlib

/-!
# A contraction of a metric space is continuous

The question: show that a contraction mapping `f` on a metric space is continuous. Stated with `d(f(x), f(y)) ≤ r·d(x, y)` for some `r < 1`. Given `ε > 0`, take `δ = ε`: `d(f(a), f(b)) ≤ r·d(a, b) ≤ d(a, b) < ε`.

Source: https://math.stackexchange.com/questions/1799921
-/

namespace OMA.S_mse_1799921

theorem main : ∀ (X : Type) [MetricSpace X] (f : X → X) (r : ℝ), r < 1 → (∀ x y, dist (f x) (f y) ≤ r * dist x y) → Continuous f := by
  sorry

end OMA.S_mse_1799921

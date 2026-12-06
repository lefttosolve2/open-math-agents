import Mathlib

/-!
# −√2 ≤ sin θ + cos θ ≤ √2

The question: prove `−√2 ≤ sin θ + cos θ ≤ √2` without calculus. `(sin θ + cos θ)² = 2 − (sin θ − cos θ)² ≤ 2`, so `|sin θ + cos θ| ≤ √2`.

Source: https://math.stackexchange.com/questions/1432196
-/

namespace OMA.S_mse_1432196

theorem main : ∀ θ : ℝ, -Real.sqrt 2 ≤ Real.sin θ + Real.cos θ ∧ Real.sin θ + Real.cos θ ≤ Real.sqrt 2 := by
  sorry

end OMA.S_mse_1432196

import Mathlib

/-!
# If 9 sin θ + 40 cos θ = 41, then 41 cos θ = 40

The question: if `9 sin θ + 40 cos θ = 41`, prove that `41 cos θ = 40`. Since `(40 sin θ − 9 cos θ)² = 41²(sin²θ + cos²θ) − (9 sin θ + 40 cos θ)² = 0`, `40 sin θ = 9 cos θ`, and solving the two linear equations gives `cos θ = 40/41`.

Source: https://math.stackexchange.com/questions/1008487
-/

namespace OMA.S_mse_1008487

theorem main : ∀ θ : ℝ, 9 * Real.sin θ + 40 * Real.cos θ = 41 → 41 * Real.cos θ = 40 := by
  sorry

end OMA.S_mse_1008487

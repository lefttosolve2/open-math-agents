import Mathlib

/-!
# M = {x + y√5 : x, y ∈ ℚ} is closed under division

The question: for `z₁, z₂ ∈ M = {x + y√5 | x, y ∈ ℚ}` with `z₂ ≠ 0`, show `z₁/z₂ ∈ M`. With `z₂ = x₂ + y₂√5`, `d = x₂² − 5y₂² ≠ 0` (else `√5` would be rational or `z₂ = 0`), and `z₁/z₂ = ((x₁x₂ − 5y₁y₂) + (y₁x₂ − x₁y₂)√5)/d`.

Source: https://math.stackexchange.com/questions/1429995
-/

namespace OMA.S_mse_1429995

theorem main : ∀ x1 y1 x2 y2 : ℚ, (x2 : ℝ) + y2 * Real.sqrt 5 ≠ 0 → ∃ x y : ℚ, ((x1 : ℝ) + y1 * Real.sqrt 5) / ((x2 : ℝ) + y2 * Real.sqrt 5) = x + y * Real.sqrt 5 := by
  sorry

end OMA.S_mse_1429995

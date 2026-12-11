import Mathlib

/-!
# If Re(z w̄) = 1, then |z+w|⁴ = |z|⁴ + |w|⁴ + 2|z|²|w|² + 4|z|² + 4|w|² + 4

The question: for complex `z, w` with `Re(z w̄) = 1`, prove `|z + w|⁴ = |z|⁴ + |w|⁴ + 2|z|²|w|² + 4|z|² + 4|w|² + 4`. Since `|z + w|² = |z|² + |w|² + 2 Re(z w̄) = |z|² + |w|² + 2`, squaring gives the identity.

Source: https://math.stackexchange.com/questions/2025480
-/

namespace OMA.S_mse_2025480

theorem main : ∀ z w : ℂ, (z * (starRingEnd ℂ) w).re = 1 → ‖z + w‖ ^ 4 = ‖z‖ ^ 4 + ‖w‖ ^ 4 + 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2 + 4 * ‖z‖ ^ 2 + 4 * ‖w‖ ^ 2 + 4 := by
  sorry

end OMA.S_mse_2025480

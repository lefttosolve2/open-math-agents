import Mathlib

/-!
# ⌊x⌋⌊y⌋ ≤ ⌊xy⌋ for positive x, y

The question asks how to prove that for positive `x, y`, `⌊x⌋⌊y⌋ ≤ ⌊xy⌋`.
Formalized here for positive reals with the integer floor.

Source: https://math.stackexchange.com/questions/514407
-/

namespace OMA.S_mse_514407

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → ⌊x⌋ * ⌊y⌋ ≤ ⌊x * y⌋ := by
  sorry

end OMA.S_mse_514407

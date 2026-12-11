import Mathlib

/-!
# tan(160°) and tan(110°) in terms of p = tan(20°)

The question sets `p = tan 20°` and asks for `(tan 160° - tan 110°) / (1 + tan 160° tan 110°)`; the expected answer is `(1 - p²) / (2p)`.
Formalized here with degrees written as multiples of `π / 180`.

Source: https://math.stackexchange.com/questions/1279195
-/

namespace OMA.S_mse_1279195

theorem main : ∀ p : ℝ, Real.tan (20 * Real.pi / 180) = p → (Real.tan (160 * Real.pi / 180) - Real.tan (110 * Real.pi / 180)) / (1 + Real.tan (160 * Real.pi / 180) * Real.tan (110 * Real.pi / 180)) = (1 - p ^ 2) / (2 * p) := by
  sorry

end OMA.S_mse_1279195

import Mathlib

/-!
# If |z| ≥ 2, then |z⁸ + 135| ≥ 121

The question: suppose `|z| ≥ 2` for a complex number `z`; prove `|z⁸ + 135| ≥ 121`. The modulus is written `‖·‖`. By the reverse triangle inequality, `|z⁸ + 135| ≥ |z|⁸ − 135 ≥ 256 − 135 = 121`.

Source: https://math.stackexchange.com/questions/3160387
-/

namespace OMA.S_mse_3160387

theorem main : ∀ z : ℂ, 2 ≤ ‖z‖ → 121 ≤ ‖z ^ 8 + 135‖ := by
  sorry

end OMA.S_mse_3160387

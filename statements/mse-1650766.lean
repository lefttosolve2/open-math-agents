import Mathlib

/-!
# cos²θ sin⁴θ = (cos 6θ − cos 2θ + 2 − 2 cos 4θ)/32

The question: prove `cos²θ sin⁴θ = (cos 6θ − cos 2θ + 2 − 2cos 4θ)/32`. Writing `cos 6θ` and `cos 4θ` through `c = cos 2θ` gives `(4c³ − 4c² − 4c + 4)/32 = (c − 1)²(c + 1)/8`, and with `c = 2cos²θ − 1` this is `cos²θ(1 − cos²θ)²`.

Source: https://math.stackexchange.com/questions/1650766
-/

namespace OMA.S_mse_1650766

theorem main : ∀ θ : ℝ, Real.cos θ ^ 2 * Real.sin θ ^ 4 = (Real.cos (6 * θ) - Real.cos (2 * θ) + 2 - 2 * Real.cos (4 * θ)) / 32 := by
  sorry

end OMA.S_mse_1650766

import Mathlib

/-!
# cos(3x/2) − cos(x/2) = −2 sin(x/2) sin x

The question: prove `cos(3x/2) − cos(x/2) = −2 sin(x/2) sin x`. With `x = 2t` this is `cos 3t − cos t = −2 sin t sin 2t`; expanding `cos(2t + t)` and using `sin²t + cos²t = 1` gives it.

Source: https://math.stackexchange.com/questions/2049793
-/

namespace OMA.S_mse_2049793

theorem main : ∀ x : ℝ, Real.cos (3 * x / 2) - Real.cos (x / 2) = -2 * Real.sin (x / 2) * Real.sin x := by
  sorry

end OMA.S_mse_2049793

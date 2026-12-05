import Mathlib

/-!
# No real 3 × 3 matrix satisfies A² + I = 0

The question: show that there is no `3 × 3` real matrix `A` with `A² + I = 0`. Taking determinants of `A² = −I` gives `(det A)² = (−1)³ = −1`, impossible for a real number.

Source: https://math.stackexchange.com/questions/752133
-/

namespace OMA.S_mse_752133

theorem main : ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ^ 2 + 1 = 0 := by
  sorry

end OMA.S_mse_752133

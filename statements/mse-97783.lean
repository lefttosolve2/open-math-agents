import Mathlib

/-!
# No nonzero reals a, b have √(a² + b²) = ∛(a³ + b³)

The question: show that there are no nonzero real numbers `a, b` with `√(a² + b²) = ∛(a³ + b³)`. The real cube root `∛t` is the unique real `s` with `s³ = t`, so the equation reads `√(a² + b²)³ = a³ + b³`. Squaring gives `(a² + b²)³ = (a³ + b³)²`, but the difference is `a²b²(3a² − 2ab + 3b²) > 0`.

Source: https://math.stackexchange.com/questions/97783
-/

namespace OMA.S_mse_97783

theorem main : ¬ ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ Real.sqrt (a ^ 2 + b ^ 2) ^ 3 = a ^ 3 + b ^ 3 := by
  sorry

end OMA.S_mse_97783

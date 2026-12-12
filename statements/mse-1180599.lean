import Mathlib

/-!
# ∛(7 + √50) + ∛(7 − 5√2) = 2, a rational number

The question: show `∛(7 + √50) + ∛(7 − 5√2)` is rational. The cube roots are the real numbers `u, v` with `u³ = 7 + √50` and `v³ = 7 − 5√2` (the second radicand is negative). `√50 = 5√2`, `(1 + √2)³ = 7 + 5√2` and `(1 − √2)³ = 7 − 5√2`; cubing is injective on the reals, so `u + v = 2`.

Source: https://math.stackexchange.com/questions/1180599
-/

namespace OMA.S_mse_1180599

theorem main : ∀ u v : ℝ, u ^ 3 = 7 + Real.sqrt 50 → v ^ 3 = 7 - 5 * Real.sqrt 2 → u + v = 2 := by
  sorry

end OMA.S_mse_1180599

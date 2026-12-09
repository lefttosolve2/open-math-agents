import Mathlib

/-!
# √(∛5 − ∛4) = (∛2 + ∛20 − ∛25)/3

The question: denest `√(∛5 − ∛4)`. Stated: `√(∛5 − ∛4) = (∛2 + ∛20 − ∛25)/3`, with real cube roots written as `x ^ (1/3)` for `x > 0`. With `u = ∛2`, `v = ∛5`: `∛4 = u²`, `∛20 = u²v`, `∛25 = v²`, and `(u + u²v − v²)² = 9(v − u²)` using `u³ = 2`, `v³ = 5`; the right side is positive.

Source: https://math.stackexchange.com/questions/194030
-/

namespace OMA.S_mse_194030

theorem main : Real.sqrt ((5 : ℝ) ^ ((1 : ℝ) / 3) - (4 : ℝ) ^ ((1 : ℝ) / 3)) = ((2 : ℝ) ^ ((1 : ℝ) / 3) + (20 : ℝ) ^ ((1 : ℝ) / 3) - (25 : ℝ) ^ ((1 : ℝ) / 3)) / 3 := by
  sorry

end OMA.S_mse_194030

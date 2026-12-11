import Mathlib

/-!
# √3 is not of the form a + b√2 with a, b rational

The question: show that `√3` is not an element of `ℚ(√2)`. As the question says, `ℚ(√2) = {a + b√2 : a, b ∈ ℚ}`, so the claim is that `a + b√2 ≠ √3` for all rationals `a`, `b`. Squaring gives `a² + 2b² + 2ab√2 = 3`; if `ab ≠ 0` then `√2` would be rational; if `a = 0` then `2b = √6`; if `b = 0` then `a = √3`; `√2`, `√3` and `√6` are irrational.

Source: https://math.stackexchange.com/questions/2692648
-/

namespace OMA.S_mse_2692648

theorem main : ¬ ∃ a b : ℚ, (a : ℝ) + b * Real.sqrt 2 = Real.sqrt 3 := by
  sorry

end OMA.S_mse_2692648

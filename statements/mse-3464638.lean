import Mathlib

/-!
# The golden ratio is less than ∑ 1/n² = π²/6

The question: prove analytically that the golden ratio is less than `π²/6`, that is, `(1 + √5)/2 < ∑_{n=1}^{∞} 1/n²`. The series is written over `n ≥ 0` with `n + 1` in place of `n`. `∑ 1/n² = π²/6`; `√5 < 2.24` and `π > 3.14` give `(1 + √5)/2 < 1.62 < 3.14²/6`.

Source: https://math.stackexchange.com/questions/3464638
-/

namespace OMA.S_mse_3464638

theorem main : (1 + Real.sqrt 5) / 2 < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  sorry

end OMA.S_mse_3464638

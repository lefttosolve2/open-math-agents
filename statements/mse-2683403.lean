import Mathlib

/-!
# 3x − 2 sin x + 7 has exactly one real zero

The question: use the intermediate value theorem and the mean value theorem to show `f(x) = 3x − 2sin x + 7` has exactly one zero. `f(−5) = −8 + 2sin 5 < 0 < 7 = f(0)` gives a zero; `|sin y − sin x| ≤ |y − x|` makes `f` strictly increasing, so the zero is unique.

Source: https://math.stackexchange.com/questions/2683403
-/

namespace OMA.S_mse_2683403

theorem main : ∃! x : ℝ, 3 * x - 2 * Real.sin x + 7 = 0 := by
  sorry

end OMA.S_mse_2683403

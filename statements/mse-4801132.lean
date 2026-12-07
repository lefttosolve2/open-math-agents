import Mathlib

/-!
# (1 − x) cos x = sin x has a solution in (0, 1)

The question: show that the equation `(1 − x) cos x = sin x` has at least one solution in `(0, 1)`. `f(x) = (1 − x) cos x − sin x` is continuous with `f(0) = 1 > 0` and `f(1) = −sin 1 < 0`, so the intermediate value theorem gives a zero in `(0, 1)`.

Source: https://math.stackexchange.com/questions/4801132
-/

namespace OMA.S_mse_4801132

theorem main : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (1 - x) * Real.cos x = Real.sin x := by
  sorry

end OMA.S_mse_4801132

import Mathlib

/-!
# x = 4 − (x + sin x)/3 has exactly one real solution

The question: prove that `x = 4 − (x + sin x)/3` has exactly one solution in `ℝ`. The equation is `4x − 12 + sin x = 0`. Existence: the left side is `−12` at `0` and `4 + sin 4 > 0` at `4`. Uniqueness: two solutions `y, c` give `4|y − c| = |sin c − sin y| ≤ |y − c|`.

Source: https://math.stackexchange.com/questions/4324839
-/

namespace OMA.S_mse_4324839

theorem main : ∃! x : ℝ, x = 4 - (x + Real.sin x) / 3 := by
  sorry

end OMA.S_mse_4324839

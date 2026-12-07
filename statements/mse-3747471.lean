import Mathlib

/-!
# eˣ − x² − 2x − 2 has exactly one real zero

The question: show that `f(x) = eˣ − x² − 2x − 2` has exactly one zero on `ℝ`. For `x ≤ 0`, `f(x) = eˣ − (x + 1)² − 1 < 0`. `f(0) < 0 < f(3)` gives a zero. If `0 < x < y` and `f(x) = 0`, then `e^y = (x² + 2x + 2)e^(y−x) ≥ (x² + 2x + 2)(1 + d + d²/2)` with `d = y − x`, which exceeds `y² + 2y + 2` by `dx² + d²(x² + 2x)/2 > 0`.

Source: https://math.stackexchange.com/questions/3747471
-/

namespace OMA.S_mse_3747471

theorem main : ∃! x : ℝ, Real.exp x - x ^ 2 - 2 * x - 2 = 0 := by
  sorry

end OMA.S_mse_3747471

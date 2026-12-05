import Mathlib

/-!
# ⋃_{n ≥ 2} [1/n, 1 − 1/n] = (0, 1)

The question: prove that `⋃_{n=2}^∞ [1/n, 1 − 1/n] = (0, 1)`. Indexed here by `n + 2` for `n ∈ ℕ`. Each interval lies inside `(0, 1)`; conversely, for `0 < x < 1`, any `n` with `n > 1/x` and `n > 1/(1−x)` gives `1/n ≤ x ≤ 1 − 1/n`.

Source: https://math.stackexchange.com/questions/707604
-/

namespace OMA.S_mse_707604

theorem main : (⋃ n : ℕ, Set.Icc (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2))) = Set.Ioo 0 1 := by
  sorry

end OMA.S_mse_707604

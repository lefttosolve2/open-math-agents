import Mathlib

/-!
# ∑ (−1)ⁿ n/(n + 2) diverges

The question: prove the series `∑_{n=1}^∞ (−1)ⁿ n/(n+2)` diverges. Stated with the index from `0` (the `n = 0` term is `0`), as `¬ Summable`. A convergent series has terms tending to `0`, but `|(−1)ⁿ n/(n+2)| = 1 − 2/(n+2) → 1`.

Source: https://math.stackexchange.com/questions/1714656
-/

namespace OMA.S_mse_1714656

theorem main : ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n * n / (n + 2)) := by
  sorry

end OMA.S_mse_1714656

import Mathlib

/-!
# ⋃ₙ [0, 1 − 1/n] = [0, 1)

The question: prove `⋃_{n ∈ ℕ} [0, 1 − 1/n] = [0, 1)`. Natural numbers start at `1`, written `n + 1` with `n : ℕ`. Each `1 − 1/n < 1`; and for `0 ≤ x < 1` some `1/n < 1 − x`.

Source: https://math.stackexchange.com/questions/3300185
-/

namespace OMA.S_mse_3300185

theorem main : (⋃ n : ℕ, Set.Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))) = Set.Ico 0 1 := by
  sorry

end OMA.S_mse_3300185

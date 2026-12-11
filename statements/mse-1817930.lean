import Mathlib

/-!
# ⋂ₙ (−1/n, 1/n) = {0}

The question: show `⋂_{n=1}^∞ (−1/n, 1/n) = {0}`. Indexed as `n + 1` over `n ∈ ℕ`, so that `n` runs over the positive integers. `0` lies in every interval; a nonzero `x` has `1/(n + 1) < |x|` for some `n` (Archimedean property), so it misses that interval.

Source: https://math.stackexchange.com/questions/1817930
-/

namespace OMA.S_mse_1817930

theorem main : (⋂ n : ℕ, Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} := by
  sorry

end OMA.S_mse_1817930

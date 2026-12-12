import Mathlib

/-!
# sup {(−1)ⁿ/n : n ∈ ℕ} = 1/2

The question: show that `sup S = 1/2` where `S = {(−1)ⁿ/n : n ∈ ℕ}`, with `n ≥ 1`. Stated as `IsLUB S (1/2)`. For even `n ≥ 2` the term is `1/n ≤ 1/2`, for odd `n` it is negative, and `n = 2` attains `1/2`.

Source: https://math.stackexchange.com/questions/2918133
-/

namespace OMA.S_mse_2918133

theorem main : IsLUB {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (-1) ^ n / n} (1 / 2) := by
  sorry

end OMA.S_mse_2918133

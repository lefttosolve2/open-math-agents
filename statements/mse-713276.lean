import Mathlib

/-!
# sup { n/(n+m) : m, n ∈ ℕ } = 1

The question: let `B = {n/(n+m) : m, n ∈ ℕ}`; find the supremum and prove it. Stated for positive integers `m, n`; the supremum is `1`. Every element is below `1`, and for `w < 1`, taking `m = 1` and `n = k + 1` with `k > 1/(1 − w)` gives an element above `w`.

Source: https://math.stackexchange.com/questions/713276
-/

namespace OMA.S_mse_713276

theorem main : sSup {x : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = (n : ℝ) / ((n : ℝ) + (m : ℝ))} = 1 := by
  sorry

end OMA.S_mse_713276

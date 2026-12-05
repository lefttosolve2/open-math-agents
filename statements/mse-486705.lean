import Mathlib

/-!
# (n + 1)² < 2n² for n ≥ 3

The question: use induction to prove `(n+1)² < 2n²` for `n ≥ 3`. The base case is `16 < 18`; the step from `k` to `k + 1` needs `(k+2)² < 2(k+1)²`, that is `2 < k²`.

Source: https://math.stackexchange.com/questions/486705
-/

namespace OMA.S_mse_486705

theorem main : ∀ n : ℕ, 3 ≤ n → (n + 1) ^ 2 < 2 * n ^ 2 := by
  sorry

end OMA.S_mse_486705

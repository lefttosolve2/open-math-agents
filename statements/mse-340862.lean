import Mathlib

/-!
# C(n,k) <= n^k / 2^(k-1) for 1 <= k <= n

The question asks to show that for integers `1 ≤ k ≤ n`, `C(n,k) ≤ n^k / 2^(k-1)`.
Formalized here for naturals `n, k` with `1 ≤ k ≤ n`, the inequality taken in `ℝ`.

Source: https://math.stackexchange.com/questions/340862
-/

namespace OMA.S_mse_340862

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (n.choose k : ℝ) ≤ (n : ℝ) ^ k / 2 ^ (k - 1) := by
  sorry

end OMA.S_mse_340862

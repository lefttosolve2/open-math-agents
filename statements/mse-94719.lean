import Mathlib

/-!
# k·C(n,k) = n·C(n-1,k-1)

For `1 ≤ k`, `k · C(n, k) = n · C(n - 1, k - 1)`.

Source: https://math.stackexchange.com/questions/94719
-/

namespace OMA.S_mse_94719

theorem main : ∀ n k : ℕ, 1 ≤ k → k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  sorry

end OMA.S_mse_94719

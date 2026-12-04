import Mathlib

/-!
# sum_(k=0)^(n-2) C(n-k, 2) = C(n+1, 3)

The question asks to prove `∑_{k=0}^{n-2} C(n-k, 2) = C(n+1, 3)`.
Formalized here for natural `n ≥ 2`, so that the upper index `n - 2` is a natural number; the sum runs over `k ∈ {0, …, n - 2}`.

Source: https://math.stackexchange.com/questions/2257156
-/

namespace OMA.S_mse_2257156

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.range (n - 1), (n - k).choose 2 = (n + 1).choose 3 := by
  sorry

end OMA.S_mse_2257156

import Mathlib

/-!
# N_{1,n} = 1, N_{k+1,n} = Σ_{i=k+1}^{n-1} N_{k,i}: N_{k,n} = C(n-2, k-1)

The question asks for an explicit formula for `N_{k,n}` given `N_{1,n} = 1` and `N_{k+1,n} = Σ_{i=k+1}^{n-1} N_{k,i}`.
Formalized here for `N : ℕ → ℕ → ℕ` with the sum over `k + 1 ≤ i < n`: `N_{k,n} = C(n - 2, k - 1)` for all `k ≥ 1` and `n ≥ 2`.

Source: https://math.stackexchange.com/questions/3322899
-/

namespace OMA.S_mse_3322899

theorem main : ∀ N : ℕ → ℕ → ℕ, (∀ n, N 1 n = 1) → (∀ k n, 1 ≤ k → N (k + 1) n = ∑ i ∈ Finset.Ico (k + 1) n, N k i) → ∀ k n, 1 ≤ k → 2 ≤ n → N k n = (n - 2).choose (k - 1) := by
  sorry

end OMA.S_mse_3322899

import Mathlib

/-!
# Σ_{k=1}^n (2k-1)² = n(2n-1)(2n+1)/3

The question: prove by induction that `Σ_{k=1}^n (2k-1)^2 = n(2n-1)(2n+1)/3`. Stated over ℚ so the division is exact.

Source: https://math.stackexchange.com/questions/930797
-/

namespace OMA.S_mse_930797

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) n, (2 * (k : ℚ) - 1) ^ 2 = (n : ℚ) * (2 * n - 1) * (2 * n + 1) / 3 := by
  sorry

end OMA.S_mse_930797

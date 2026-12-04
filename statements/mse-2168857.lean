import Mathlib

/-!
# 3 + 8 + ... + (n^2 - 1) = n(n-1)(2n+5)/6 for n >= 2

The question asks to prove by induction that `3 + 8 + ⋯ + (n^2 − 1) = (1/6) n (n − 1)(2n + 5)` for all integers `n ≥ 2`.
Formalized here as the sum of `k^2 - 1` over `k = 2, …, n`, evaluated in the rationals.

Source: https://math.stackexchange.com/questions/2168857
-/

namespace OMA.S_mse_2168857

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, ((k : ℚ) ^ 2 - 1) = 1 / 6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) + 5) := by
  sorry

end OMA.S_mse_2168857

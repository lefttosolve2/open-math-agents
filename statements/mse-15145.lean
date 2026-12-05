import Mathlib

/-!
# Σ_{k=3}^n (k-1)(k-2)(k-3)/6 = n(n-1)(n-2)(n-3)/24

The question asks for a simpler formula for `Σ_{k=3}^n (k-1)(k-2)(k-3)/6`. Answer: `n(n-1)(n-2)(n-3)/24`, for `n ≥ 3`; formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/15145
-/

namespace OMA.S_mse_15145

theorem main : ∀ n : ℕ, 3 ≤ n → ∑ k ∈ Finset.Icc 3 n, ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3) / 6 = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  sorry

end OMA.S_mse_15145

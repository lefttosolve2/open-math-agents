import Mathlib

/-!
# Product of (k^2 - 1)/k^2 for k = 2..n equals (n+1)/(2n)

The question asks for a formula for `P_n = ∏_{k=2}^{n} (k²-1)/k²`, `n ≥ 2`.
Formalized here over `ℚ`: `P_n = (n+1)/(2n)` for every `n ≥ 2`.

Source: https://math.stackexchange.com/questions/311745
-/

namespace OMA.S_mse_311745

theorem main : ∀ n : ℕ, 2 ≤ n → (∏ k ∈ Finset.Icc 2 n, (((k : ℚ) ^ 2 - 1) / (k : ℚ) ^ 2)) = ((n : ℚ) + 1) / (2 * n) := by
  sorry

end OMA.S_mse_311745

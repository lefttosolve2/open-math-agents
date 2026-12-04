import Mathlib

/-!
# ∏_{i=2}^n (1 - 1/i^2) = (n + 1) / (2n)

The question asks to prove by induction that `∏_{i=2}^{n} (1 - 1/i^2) = (n+1)/(2n)` for `n ≥ 2`.
Formalized over the reals with the product over `Finset.Icc 2 n`.

Source: https://math.stackexchange.com/questions/1051587
-/

namespace OMA.S_mse_1051587

theorem main : ∀ n : ℕ, 2 ≤ n → ∏ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℝ) ^ 2) = ((n : ℝ) + 1) / (2 * n) := by
  sorry

end OMA.S_mse_1051587

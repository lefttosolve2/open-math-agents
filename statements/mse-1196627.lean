import Mathlib

/-!
# The product of (1 - 1/i^2) from i = 1 to n is not (n+1)/(2n)

The question asks whether `∏_{i=1}^n (1 - 1/i²) = (n+1)/(2n)` holds for all integers `n ≥ 2`.
Formalized here: it does not hold for all `n ≥ 2`, because the factor at `i = 1` is zero.

Source: https://math.stackexchange.com/questions/1196627
-/

namespace OMA.S_mse_1196627

theorem main : ¬ ∀ n : ℕ, 2 ≤ n → ∏ i ∈ Finset.Icc 1 n, (1 - 1 / (i : ℚ) ^ 2) = ((n : ℚ) + 1) / (2 * n) := by
  sorry

end OMA.S_mse_1196627

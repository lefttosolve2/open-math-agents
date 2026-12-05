import Mathlib

/-!
# Product of (1 − 1/i²)

The question asks: to find and prove a formula for `∏_{i=2}^n (1 − 1/i²)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1497661
-/

namespace OMA.S_mse_1497661

theorem main : ∀ n : ℕ, 2 ≤ n → ∏ i ∈ Finset.Icc 2 n, (1 - 1 / (i : ℚ) ^ 2) = ((n : ℚ) + 1) / (2 * n) := by
  sorry

end OMA.S_mse_1497661

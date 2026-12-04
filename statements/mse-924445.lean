import Mathlib

/-!
# Sum of 1/i^2 is at most 2 - 1/n

The question asks to prove that for `n ≥ 1`, `∑_{i=1}^n 1/i^2 ≤ 2 - 1/n`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/924445
-/

namespace OMA.S_mse_924445

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  sorry

end OMA.S_mse_924445

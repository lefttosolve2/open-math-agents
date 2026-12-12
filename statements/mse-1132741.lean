import Mathlib

/-!
# Exactly one n with sum of cubes plus sum equal to 8 times sum of squares

The question asks to show that there is exactly one positive integer `n` for which `∑_{r=1}^n r^3 + ∑_{r=1}^n r = 8 ∑_{r=1}^n r^2`.
Formalized here over the natural numbers (the unique value is `n = 10`).

Source: https://math.stackexchange.com/questions/1132741
-/

namespace OMA.S_mse_1132741

theorem main : ∃! n : ℕ, 0 < n ∧ ∑ r ∈ Finset.Icc 1 n, r ^ 3 + ∑ r ∈ Finset.Icc 1 n, r = 8 * ∑ r ∈ Finset.Icc 1 n, r ^ 2 := by
  sorry

end OMA.S_mse_1132741

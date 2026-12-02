import Mathlib

/-!
# A floor-sum test for integrality

The question asks to show that a real number x is an integer if and only if [x] + [2x] + ... + [nx] = n([x] + [nx])/2 for every natural number n, where [·] is the floor function.
Formalized here: a real x equals an integer if and only if for every natural number n ≥ 1, twice the sum of ⌊kx⌋ over k = 1, …, n equals n(⌊x⌋ + ⌊nx⌋).

Source: https://math.stackexchange.com/questions/1110127
-/

namespace OMA.S_mse_1110127

theorem main : ∀ x : ℝ, (∃ m : ℤ, x = m) ↔
    ∀ n : ℕ, 1 ≤ n → 2 * ∑ k ∈ Finset.Icc 1 n, ⌊(k : ℝ) * x⌋ = (n : ℤ) * (⌊x⌋ + ⌊(n : ℝ) * x⌋) := by
  sorry

end OMA.S_mse_1110127

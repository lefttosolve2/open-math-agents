import Mathlib

/-!
# The distinct integers 10 and 40 have integer arithmetic, geometric and harmonic means

The question: are there distinct reals `a, b` whose arithmetic, geometric and harmonic means are all integers, and, more strongly, distinct integers? Both are answered by one pair of distinct positive integers: `a = 10`, `b = 40` have arithmetic mean `25`, geometric mean `√400 = 20` and harmonic mean `2·10·40/50 = 16`.

Source: https://math.stackexchange.com/questions/2739592
-/

namespace OMA.S_mse_2739592

theorem main : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ (∃ m : ℕ, ((a : ℝ) + b) / 2 = m) ∧ (∃ g : ℕ, Real.sqrt ((a : ℝ) * b) = g) ∧ (∃ h : ℕ, 2 * (a : ℝ) * b / (a + b) = h) := by
  sorry

end OMA.S_mse_2739592

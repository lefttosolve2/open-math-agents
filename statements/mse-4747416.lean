import Mathlib

/-!
# Three non-integers whose pairwise products and total product are integers

The question (Chartrand, Polimeni and Zhang, Exercise 8.81) asks to show that there exist three distinct positive real numbers `a, b, c`, none of which is an integer, such that `ab`, `ac`, `bc` and `abc` are all integers.

Source: https://math.stackexchange.com/questions/4747416
-/

namespace OMA.S_mse_4747416

theorem main : ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (¬ ∃ n : ℤ, (n : ℝ) = a) ∧ (¬ ∃ n : ℤ, (n : ℝ) = b) ∧ (¬ ∃ n : ℤ, (n : ℝ) = c) ∧ (∃ n : ℤ, (n : ℝ) = a * b) ∧ (∃ n : ℤ, (n : ℝ) = a * c) ∧ (∃ n : ℤ, (n : ℝ) = b * c) ∧ (∃ n : ℤ, (n : ℝ) = a * b * c) := by
  sorry

end OMA.S_mse_4747416

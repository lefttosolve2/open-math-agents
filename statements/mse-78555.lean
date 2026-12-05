import Mathlib

/-!
# n³/3 + n⁵/5 + 7n/15 is an integer

The question: prove that `n³/3 + n⁵/5 + 7n/15` is an integer for every integer `n ≥ 1`.

Source: https://math.stackexchange.com/questions/78555
-/

namespace OMA.S_mse_78555

theorem main : ∀ n : ℤ, 1 ≤ n → ∃ m : ℤ, (n : ℝ) ^ 3 / 3 + (n : ℝ) ^ 5 / 5 + 7 * (n : ℝ) / 15 = m := by
  sorry

end OMA.S_mse_78555

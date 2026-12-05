import Mathlib

/-!
# cosh x = sum of x^(2n)/(2n)!

The question asks to show that `cosh x = ∑ x^(2n)/(2n)!`.
Formalized here: for every real `x`, the series `∑ x^(2n)/(2n)!` has sum `Real.cosh x`.

Source: https://math.stackexchange.com/questions/1050661
-/

namespace OMA.S_mse_1050661

theorem main : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ)) (Real.cosh x) := by
  sorry

end OMA.S_mse_1050661

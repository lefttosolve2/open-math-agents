import Mathlib

/-!
# ∑ xⁿ/(2n)! converges for every real x

The question: show that the series `∑ xⁿ/(2n)!` is convergent for all `x ∈ ℝ`. Since `n! ≤ (2n)!`, the terms are bounded in absolute value by `|x|ⁿ/n!`, whose series converges.

Source: https://math.stackexchange.com/questions/2910587
-/

namespace OMA.S_mse_2910587

theorem main : ∀ x : ℝ, Summable (fun n : ℕ => x ^ n / ((2 * n).factorial : ℝ)) := by
  sorry

end OMA.S_mse_2910587

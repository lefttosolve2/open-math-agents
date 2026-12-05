import Mathlib

/-!
# Σ 1/(2ⁿ + 1) converges

The question: prove that `∑_{n=1}^∞ 1/(2ⁿ + 1)` converges. Stated as summability over `n ∈ ℕ` (adding the `n = 0` term does not change convergence). Compare with the geometric series: `0 < 1/(2ⁿ + 1) ≤ (1/2)ⁿ`.

Source: https://math.stackexchange.com/questions/833142
-/

namespace OMA.S_mse_833142

theorem main : Summable (fun n : ℕ => 1 / ((2 : ℝ) ^ n + 1)) := by
  sorry

end OMA.S_mse_833142

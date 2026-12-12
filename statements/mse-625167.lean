import Mathlib

/-!
# Σ (1 − cos(1/n)) converges

The question: does `Σ_{n≥1} (1 − cos(1/n))` converge? Yes; convergence is read as summability over `ℕ`, where the `n = 0` term is `1 − cos(1/0) = 1 − cos 0 = 0`. Since `1 − x²/2 ≤ cos x`, the terms satisfy `0 ≤ 1 − cos(1/n) ≤ (1/n²)/2`.

Source: https://math.stackexchange.com/questions/625167
-/

namespace OMA.S_mse_625167

theorem main : Summable (fun n : ℕ => 1 - Real.cos (1 / (n : ℝ))) := by
  sorry

end OMA.S_mse_625167

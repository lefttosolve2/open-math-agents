import Mathlib

/-!
# Σ_{k≥0} 1/(2ᵏ·e^(k−2)) = 2e³/(2e − 1)

The question: why does `Σ_{k=0}^∞ 1/(2ᵏ e^(k−2)) = 2e³/(2e − 1)`? The `k`-th term is `e²·(1/(2e))ᵏ`, a geometric series with ratio `1/(2e) < 1`, so the sum is `e²/(1 − 1/(2e)) = 2e³/(2e − 1)`.

Source: https://math.stackexchange.com/questions/419605
-/

namespace OMA.S_mse_419605

theorem main : HasSum (fun k : ℕ => 1 / (2 ^ k * Real.exp ((k : ℝ) - 2))) (2 * Real.exp 1 ^ 3 / (2 * Real.exp 1 - 1)) := by
  sorry

end OMA.S_mse_419605

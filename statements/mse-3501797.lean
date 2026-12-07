import Mathlib

/-!
# ∑_{n≥0} (−1)ⁿ (log 2)ⁿ / n! = 1/2

The question: show that `∑_{n=0}^{∞} (−1)ⁿ (log 2)ⁿ / n! = 1/2`. `(−1)ⁿ(log 2)ⁿ = (−log 2)ⁿ`, so the series is the exponential series at `−log 2`, with sum `e^{−log 2} = 1/2`.

Source: https://math.stackexchange.com/questions/3501797
-/

namespace OMA.S_mse_3501797

theorem main : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * Real.log 2 ^ n / (Nat.factorial n : ℝ)) (1 / 2) := by
  sorry

end OMA.S_mse_3501797

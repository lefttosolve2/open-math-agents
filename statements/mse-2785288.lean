import Mathlib

/-!
# 2ⁿ − (2 + 1/n)ⁿ → −∞

The question: show that `aₙ = 2ⁿ − (2 + 1/n)ⁿ` tends to `−∞`. For `n ≥ 1`, `(2 + 1/n)ⁿ = 2ⁿ(1 + 1/(2n))ⁿ ≥ 2ⁿ(1 + n/(2n)) = (3/2)2ⁿ` by Bernoulli, so `aₙ ≤ −2ⁿ/2`, which tends to `−∞`.

Source: https://math.stackexchange.com/questions/2785288
-/

namespace OMA.S_mse_2785288

theorem main : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n - (2 + 1 / (n : ℝ)) ^ n) Filter.atTop Filter.atBot := by
  sorry

end OMA.S_mse_2785288

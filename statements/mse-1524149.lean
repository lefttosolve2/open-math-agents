import Mathlib

/-!
# The sequence 1 + (−1)ⁿ/n converges (to 1)

The question: show that `x_n = 1 + (−1)ⁿ/n` is convergent. Stated as `x_n → 1` (with `n` natural; the `n = 0` term is `1` under division by zero, which does not affect the limit). `|(−1)ⁿ/n| = 1/n → 0`.

Source: https://math.stackexchange.com/questions/1524149
-/

namespace OMA.S_mse_1524149

theorem main : Filter.Tendsto (fun n : ℕ => 1 + (-1 : ℝ) ^ n / n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1524149

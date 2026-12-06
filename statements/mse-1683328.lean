import Mathlib

/-!
# |(e^{−ht} − 1)/h| ≤ t for h > 0

The question: prove `|(e^{−ht} − 1)/h| ≤ t` for `h > 0`. Stated with `t ≥ 0`, which the question assumes (for `t < 0` the left side is positive and the inequality fails). `e^{−ht} ≤ 1` and `e^{−ht} ≥ 1 − ht`, so `|e^{−ht} − 1| = 1 − e^{−ht} ≤ ht`.

Source: https://math.stackexchange.com/questions/1683328
-/

namespace OMA.S_mse_1683328

theorem main : ∀ h t : ℝ, 0 < h → 0 ≤ t → |(Real.exp (-h * t) - 1) / h| ≤ t := by
  sorry

end OMA.S_mse_1683328

import Mathlib

/-!
# |(r − x)/(1 − xr)| ≤ r for 0 ≤ x < r < 1

The question: for `0 < r < 1` and `f(x) = (r − x)/(1 − xr)` on `[0, r)`, prove `|f(x)| ≤ r`. Here `1 − xr > 0` and `r − x ≥ 0`, and `r − x ≤ r(1 − xr)` is `x(1 − r²) ≥ 0`.

Source: https://math.stackexchange.com/questions/4331197
-/

namespace OMA.S_mse_4331197

theorem main : ∀ r x : ℝ, 0 < r → r < 1 → 0 ≤ x → x < r → |(r - x) / (1 - x * r)| ≤ r := by
  sorry

end OMA.S_mse_4331197

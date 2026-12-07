import Mathlib

/-!
# If a/b = b/c = c/d, then a/d = (a³ + b³ + c³)/(b³ + c³ + d³)

The question: if `a, b, c, d` are in continued proportion, `a/b = b/c = c/d`, prove `a/d = (a³ + b³ + c³)/(b³ + c³ + d³)`. Real numbers with `b, c, d ≠ 0` so the ratios are defined. With `k = c/d`: `c = kd`, `b = k²d`, `a = k³d`, and both sides equal `k³` (the denominator `d³(k⁶ + k³ + 1)` is never `0`).

Source: https://math.stackexchange.com/questions/4719156
-/

namespace OMA.S_mse_4719156

theorem main : ∀ a b c d : ℝ, b ≠ 0 → c ≠ 0 → d ≠ 0 → a / b = b / c → b / c = c / d → a / d = (a ^ 3 + b ^ 3 + c ^ 3) / (b ^ 3 + c ^ 3 + d ^ 3) := by
  sorry

end OMA.S_mse_4719156

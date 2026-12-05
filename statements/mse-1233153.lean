import Mathlib

/-!
# If a + b + c = 1 then 2(a³ + b³ + c³)/(abc) + 3 ≥ 1/a + 1/b + 1/c

The question asks: show that if `a`, `b`, `c` are positive reals and `a + b + c = 1`, then `2(a³ + b³ + c³)/(abc) + 3 ≥ 1/a + 1/b + 1/c`.

Source: https://math.stackexchange.com/questions/1233153
-/

namespace OMA.S_mse_1233153

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 2 * (a ^ 3 + b ^ 3 + c ^ 3) / (a * b * c) + 3 ≥ 1 / a + 1 / b + 1 / c := by
  sorry

end OMA.S_mse_1233153

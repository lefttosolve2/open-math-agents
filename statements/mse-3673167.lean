import Mathlib

/-!
# 1/a + 1/b + 1/c ≤ 3 + 2(a³+b³+c³)/(abc) when a + b + c = 1

The question asks for a proof that `1/a + 1/b + 1/c ≤ 3 + 2(a³+b³+c³)/(abc)` for `a, b, c > 0` with `a + b + c = 1`.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/3673167
-/

namespace OMA.S_mse_3673167

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 1 / a + 1 / b + 1 / c ≤ 3 + 2 * (a ^ 3 + b ^ 3 + c ^ 3) / (a * b * c) := by
  sorry

end OMA.S_mse_3673167

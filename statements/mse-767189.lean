import Mathlib

/-!
# 36 ≤ 4Σa³ − Σa⁴ ≤ 48 when Σa = 6, Σa² = 12

The question asks: for real `a, b, c, d` with `a+b+c+d = 6` and `a²+b²+c²+d² = 12`, prove `36 ≤ 4(a³+b³+c³+d³) − (a⁴+b⁴+c⁴+d⁴) ≤ 48`.
Formalized here as the conjunction of the two bounds.

Source: https://math.stackexchange.com/questions/767189
-/

namespace OMA.S_mse_767189

theorem main : ∀ a b c d : ℝ, a + b + c + d = 6 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 12 → 36 ≤ 4 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) - (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) ∧ 4 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) - (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) ≤ 48 := by
  sorry

end OMA.S_mse_767189

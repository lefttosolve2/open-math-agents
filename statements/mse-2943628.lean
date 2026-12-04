import Mathlib

/-!
# a/√(a^2+1) + b/√(b^2+1) + c/√(c^2+1) <= 3/2 when ab + bc + ca = 1

The question asks to prove that for positive reals `a, b, c` with `ab + bc + ca = 1`, `a/√(a^2+1) + b/√(b^2+1) + c/√(c^2+1) ≤ 3/2`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/2943628
-/

namespace OMA.S_mse_2943628

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b + b * c + c * a = 1 → a / Real.sqrt (a ^ 2 + 1) + b / Real.sqrt (b ^ 2 + 1) + c / Real.sqrt (c ^ 2 + 1) ≤ 3 / 2 := by
  sorry

end OMA.S_mse_2943628

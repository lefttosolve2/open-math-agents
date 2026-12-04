import Mathlib

/-!
# 17/4 <= a + b + c <= 1 + √32 when abc = 1 and ab + bc + ca = 5

The question asks to prove that for positive reals `a, b, c` with `abc = 1` and `ab + bc + ca = 5`, `17/4 ≤ a + b + c ≤ 1 + √32`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/1126345
-/

namespace OMA.S_mse_1126345

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → a * b + b * c + c * a = 5 → 17 / 4 ≤ a + b + c ∧ a + b + c ≤ 1 + Real.sqrt 32 := by
  sorry

end OMA.S_mse_1126345

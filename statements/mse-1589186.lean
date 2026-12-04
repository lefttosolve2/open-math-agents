import Mathlib

/-!
# ab/(a^5+b^5+ab) + bc/(b^5+c^5+bc) + ca/(c^5+a^5+ca) <= 1 when abc = 1

The question asks to prove `ab/(a^5+b^5+ab) + bc/(b^5+c^5+bc) + ca/(c^5+a^5+ca) ≤ 1` for positive reals `a, b, c` with `abc = 1`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/1589186
-/

namespace OMA.S_mse_1589186

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → a * b / (a ^ 5 + b ^ 5 + a * b) + b * c / (b ^ 5 + c ^ 5 + b * c) + c * a / (c ^ 5 + a ^ 5 + c * a) ≤ 1 := by
  sorry

end OMA.S_mse_1589186

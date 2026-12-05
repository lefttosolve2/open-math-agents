import Mathlib

/-!
# a/((1+b)(1+c)) + b/((1+a)(1+c)) + c/((1+a)(1+b)) >= 3/4 when abc = 1

The question asks to prove `a/((1+b)(1+c)) + b/((1+a)(1+c)) + c/((1+a)(1+b)) ≥ 3/4` for positive `a, b, c` with `abc = 1`.
Formalized here over `ℝ` exactly so.

Source: https://math.stackexchange.com/questions/1594638
-/

namespace OMA.S_mse_1594638

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → 3 / 4 ≤ a / ((1 + b) * (1 + c)) + b / ((1 + a) * (1 + c)) + c / ((1 + a) * (1 + b)) := by
  sorry

end OMA.S_mse_1594638

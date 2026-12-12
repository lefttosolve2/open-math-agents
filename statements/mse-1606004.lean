import Mathlib

/-!
# 0 < a,b,c < 1 implies √(abc) + √((1-a)(1-b)(1-c)) < 1

The question asks to prove that if `0 < a, b, c < 1` then `√(abc) + √((1-a)(1-b)(1-c)) < 1`.
Formalized for real `a, b, c`.

Source: https://math.stackexchange.com/questions/1606004
-/

namespace OMA.S_mse_1606004

theorem main : ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 → Real.sqrt (a * b * c) + Real.sqrt ((1 - a) * (1 - b) * (1 - c)) < 1 := by
  sorry

end OMA.S_mse_1606004

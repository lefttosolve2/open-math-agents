import Mathlib

/-!
# 1 + 3/(a+b+c) >= 6/(ab+bc+ca) when abc = 1

The question asks to prove that for positive reals `a, b, c` with `abc = 1`, `1 + 3/(a+b+c) ≥ 6/(ab+bc+ca)`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/484263
-/

namespace OMA.S_mse_484263

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → 6 / (a * b + b * c + c * a) ≤ 1 + 3 / (a + b + c) := by
  sorry

end OMA.S_mse_484263

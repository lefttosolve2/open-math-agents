import Mathlib

/-!
# ab/(a+b) + cd/(c+d) <= (a+c)(b+d)/(a+b+c+d)

The question asks for a proof that `ab/(a+b) + cd/(c+d) ≤ (a+c)(b+d)/(a+b+c+d)` for positive reals.
Formalized here: for positive reals `a b c d`, that inequality.

Source: https://math.stackexchange.com/questions/2448601
-/

namespace OMA.S_mse_2448601

theorem main : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a * b / (a + b) + c * d / (c + d) ≤ (a + c) * (b + d) / (a + b + c + d) := by
  sorry

end OMA.S_mse_2448601

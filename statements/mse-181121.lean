import Mathlib

/-!
# a + b + c ≥ abc + 2 when ab + bc + ca = 3

The question asks to prove `a + b + c ≥ abc + 2` for positive reals with `ab + bc + ca = 3`.
Formalized here for real `a b c`.

Source: https://math.stackexchange.com/questions/181121
-/

namespace OMA.S_mse_181121

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b + b * c + c * a = 3 → a + b + c ≥ a * b * c + 2 := by
  sorry

end OMA.S_mse_181121

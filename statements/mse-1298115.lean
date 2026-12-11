import Mathlib

/-!
# ab + bc + ca >= 3 when abc = 1

The question asks to prove `ab + bc + ca ≥ 3` for positive reals `a, b, c` with `abc = 1`.

Source: https://math.stackexchange.com/questions/1298115
-/

namespace OMA.S_mse_1298115

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → 3 ≤ a * b + b * c + c * a := by
  sorry

end OMA.S_mse_1298115

import Mathlib

/-!
# (a + b)(b + c)(c + a) = 1 ⟹ ab + bc + ca ≤ 3/4

The question asks: let `a, b, c` be positive real numbers such that `(a + b)(b + c)(c + a) = 1`; show that `ab + bc + ca ≤ 3/4`.

Source: https://math.stackexchange.com/questions/3198470
-/

namespace OMA.S_mse_3198470

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a + b) * (b + c) * (c + a) = 1 → a * b + b * c + c * a ≤ 3 / 4 := by
  sorry

end OMA.S_mse_3198470

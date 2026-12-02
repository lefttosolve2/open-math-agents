import Mathlib

/-!
# |x - y| < ε iff x - ε < y < x + ε

The question asks to show `|x - y| < ε` iff `x - ε < y < x + ε`.
Formalized here for real `x y ε`.

Source: https://math.stackexchange.com/questions/2165035
-/

namespace OMA.S_mse_2165035

theorem main : ∀ x y ε : ℝ, |x - y| < ε ↔ (x - ε < y ∧ y < x + ε) := by
  sorry

end OMA.S_mse_2165035

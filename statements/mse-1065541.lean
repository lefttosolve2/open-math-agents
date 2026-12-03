import Mathlib

/-!
# sqrt 5 is both irrational and algebraic

The question asks for a proof that `√5` is both irrational and algebraic.
Formalized here: `Irrational √5` and `√5` is algebraic over `ℚ`.

Source: https://math.stackexchange.com/questions/1065541
-/

namespace OMA.S_mse_1065541

theorem main : Irrational (Real.sqrt 5) ∧ IsAlgebraic ℚ (Real.sqrt 5) := by
  sorry

end OMA.S_mse_1065541
